module

public import DepthReduction.Uniform.TerminalMergeTransferExecutor

/-! # Write the three native transfer clocks in extraction order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TransferExecutor


/-- State shared across all three output clocks. -/
structure TransferTotals where
  width : ℕ
  targets : ℕ
  gates : ℕ

/-- The gate family in one round is indexed by the common local resource rank. -/
structure TransferBlock where
  first : ℕ
  second : ℕ
  gates : ℕ

inductive TransferControl where
  | start
  | totalFresh (declared : ℕ)
  | width (totals : TransferTotals)
  | clocks (totals : TransferTotals)
  | row (totals : TransferTotals) (clock : ℕ)
  | rounds (totals : TransferTotals) (clock round : ℕ)
  | afterFresh (totals : TransferTotals) (clock round fresh : ℕ)
  | afterFreshNext (totals : TransferTotals) (clock round fresh count : ℕ)
  | afterOld (totals : TransferTotals) (clock round fresh count old : ℕ)
  | afterOldNext (totals : TransferTotals) (clock round fresh count old : ℕ)
  | gate (totals : TransferTotals) (clock round : ℕ) (block : TransferBlock) (rank : ℕ)
  | first (totals : TransferTotals) (clock round : ℕ) (block : TransferBlock) (rank : ℕ)
  | second (totals : TransferTotals) (clock round : ℕ) (block : TransferBlock) (rank : ℕ)

def transferResume (n : ℕ) : TransferControl → ℕ → TransferControl
  | .start, declared => .totalFresh declared
  | .totalFresh declared, fresh => .width ⟨n+declared+fresh,n+declared,fresh⟩
  | .rounds a clock round, fresh => .afterFresh a clock round fresh
  | .afterFresh a clock round fresh, next => .afterFreshNext a clock round fresh (next-fresh)
  | .afterFreshNext a clock round fresh count, old => .afterOld a clock round fresh count old
  | .afterOld a clock round fresh count old, next => .afterOldNext a clock round fresh count (next-old)
  | .afterOldNext a clock round fresh count old, declared =>
    let source := n+declared+old
    let dest := a.targets+fresh
    let block : TransferBlock := if clock = 1 then ⟨dest,source,count⟩ else ⟨source,dest,count⟩
    .gate a clock round block 0
  | s, _ => s

/-- A fixed controller. Numeric results are read by prefix queries.
The doubled prefix read also handles the first round with an empty prefix. -/
def transferStep (k : ℕ) : TransferControl → Instruction TransferControl WidthRequest
  | .start => .ask (.declared,k) .start
  | .totalFresh declared => .ask (.fresh,k) (.totalFresh declared)
  | .width a => .writeNat a.width (.clocks a)
  | .clocks a => .writeNat 3 (.row a 0)
  | .row a clock => if clock < 3 then .writeNat a.gates (.rounds a clock 0) else .done
  | .rounds a clock i =>
    if i < k then .ask (.fresh,i) (.rounds a clock i) else .continue (.row a (clock+1))
  | .afterFresh a clock i f => .ask (.fresh,i+1) (.afterFresh a clock i f)
  | .afterFreshNext a clock i f count => .ask (.exteriorOld,i) (.afterFreshNext a clock i f count)
  | .afterOld a clock i f count old => .ask (.exteriorOld,i+1) (.afterOld a clock i f count old)
  | .afterOldNext a clock i f count old => .ask (.declared,i) (.afterOldNext a clock i f count old)
  | .gate a clock i block r =>
    if r < block.gates then .writeNat 3 (.first a clock i block r)
    else .continue (.rounds a clock (i+1))
  | .first a clock i block r => .writeNat (block.first+r) (.second a clock i block r)
  | .second a clock i block r => .writeNat (block.second+r) (.gate a clock i block (r+1))

/-- The prefix value used in the proof is a sum of the actual per-round
measurements. The controller does not compute this list. -/
def transferPrefix (value : PreparationWidthField → ℕ → ℕ) (field : PreparationWidthField) (i : ℕ) :=
  ∑ r ∈ Finset.range i, value field r

theorem transferPrefix_step (value : PreparationWidthField → ℕ → ℕ)
    (field : PreparationWidthField) (i : ℕ) :
    transferPrefix value field (i+1) = transferPrefix value field i + value field i :=
  Finset.sum_range_succ _ _

def transferCodePairs (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) (round : ℕ) :
    List (ℕ × ℕ) :=
  (List.range (value .fresh round)).map fun r =>
    (n+transferPrefix value .declared round+value .exteriorOld round+r,
     n+transferPrefix value .declared k+transferPrefix value .fresh round+r)

def transferQueryCode (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) : CircuitCode :=
  let pairs := (List.range k).flatMap (transferCodePairs value n k)
  let forward := pairs.map fun (src,dst) => GateCode.cnot src dst
  let reverse := pairs.map fun (src,dst) => GateCode.cnot dst src
  ⟨n+transferPrefix value .declared k+transferPrefix value .fresh k,[forward,reverse,forward]⟩

private def gateBytes (block : TransferBlock) (r : ℕ) : List Bool :=
  putGate (.cnot (block.first+r) (block.second+r))

private def roundBlock (value : PreparationWidthField → ℕ → ℕ) (n k clock i : ℕ) : TransferBlock :=
  let src := n+transferPrefix value .declared i+value .exteriorOld i
  let dst := n+transferPrefix value .declared k+transferPrefix value .fresh i
  if clock = 1 then ⟨dst,src,value .fresh i⟩ else ⟨src,dst,value .fresh i⟩

@[no_expose] def clockBytes (value : PreparationWidthField → ℕ → ℕ) (n k clock : ℕ) : List Bool :=
  putNat (transferPrefix value .fresh k) ++
    (List.range k).flatMap fun i => (List.range (value .fresh i)).flatMap (gateBytes (roundBlock value n k clock i))

def transferBytes (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) : List Bool :=
  putNat (n+transferPrefix value .declared k+transferPrefix value .fresh k) ++ putNat 3 ++
    (List.range 3).flatMap (clockBytes value n k)

private theorem flatPairs_length (value : PreparationWidthField → ℕ → ℕ) (n k count : ℕ) :
    ((List.range count).flatMap (transferCodePairs value n k)).length = transferPrefix value .fresh count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,transferPrefix_step]
    simp [transferCodePairs]

theorem transferBytes_eq (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) :
    transferBytes value n k = (transferQueryCode value n k).bits := by
  have row (clock : ℕ) :
      clockBytes value n k clock = putList putGate
        (((List.range k).flatMap (transferCodePairs value n k)).map fun (src,dst) =>
          if clock = 1 then GateCode.cnot dst src else GateCode.cnot src dst) := by
    simp only [clockBytes,putList,List.length_map,flatPairs_length,List.flatMap_map,List.flatMap_assoc,
      transferCodePairs]
    congr 1
    apply List.flatMap_congr
    intro i _
    apply List.flatMap_congr
    rintro r _
    by_cases h : clock = 1 <;> simp [h,gateBytes,roundBlock]
  unfold transferBytes transferQueryCode bits
  rw [show List.range 3 = [0,1,2] from rfl,putList]
  simp [row, List.flatMap_cons, List.flatMap_nil]


def specifiedAnswer (value : PreparationWidthField → ℕ → ℕ) (k : ℕ) (r : WidthRequest) : Option ℕ :=
  if r.2 ≤ k then some (transferPrefix value r.1 r.2) else none

private theorem run_block (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ)
    (a : TransferTotals) (clock i : ℕ) (b : TransferBlock) (r : ℕ)
    {tail : List Bool}
    (h : SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k)
      (.rounds a clock (i+1)) tail) :
    SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k) (.gate a clock i b r)
      (((List.range' r (b.gates-r)).flatMap (gateBytes b)) ++ tail) := by
  generalize e : b.gates-r = left
  induction left generalizing r with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [transferStep,show ¬r < b.gates by omega]) h
  | succ left ih =>
    have valid : r < b.gates := by omega
    rw [List.range'_succ,List.flatMap_cons]
    simp only [gateBytes,putGate,List.append_assoc]
    apply SourceRuns.writeNat (next := .first a clock i b r) (by simp [transferStep,valid])
    apply SourceRuns.writeNat (step := transferStep k) rfl
    apply SourceRuns.writeNat (step := transferStep k) rfl
    exact ih (r+1) (by omega)

private theorem run_rounds (value : PreparationWidthField → ℕ → ℕ) (n k clock i : ℕ)
    (a : TransferTotals) (ha : a.targets = n+transferPrefix value .declared k)
    {tail : List Bool}
    (h : SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k) (.row a (clock+1)) tail) :
    SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k) (.rounds a clock i)
      (((List.range' i (k-i)).flatMap fun j =>
        (List.range (value .fresh j)).flatMap (gateBytes (roundBlock value n k clock j))) ++ tail) := by
  generalize e : k-i = left
  induction left generalizing i with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [transferStep,show ¬i < k by omega]) h
  | succ left ih =>
    have valid : i < k := by omega
    rw [List.range'_succ,List.flatMap_cons,List.append_assoc]
    have freshSub : transferPrefix value .fresh (i+1)-transferPrefix value .fresh i = value .fresh i := by
      rw [transferPrefix_step,Nat.add_sub_cancel_left]
    have oldSub : transferPrefix value .exteriorOld (i+1)-transferPrefix value .exteriorOld i =
        value .exteriorOld i := by
      rw [transferPrefix_step,Nat.add_sub_cancel_left]
    have read (field : PreparationWidthField) (r : ℕ) (hr : r ≤ k) :
        specifiedAnswer value k (field,r) = some (transferPrefix value field r) := ite_eq_left hr
    apply SourceRuns.ask (next := .rounds a clock i) (by simp [transferStep,valid]) (read .fresh i valid.le)
    apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (read .fresh (i+1) (by omega))
    apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (read .exteriorOld i valid.le)
    apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (read .exteriorOld (i+1) (by omega))
    apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (read .declared i valid.le)
    simp only [transferResume,freshSub,oldSub,ha]
    change SourceRuns _ _ _ (TransferControl.gate a clock i (roundBlock value n k clock i) 0) _
    have hg : (roundBlock value n k clock i).gates = value .fresh i := by
      unfold roundBlock
      split <;> rfl
    simpa only [hg,Nat.sub_zero,List.range_eq_range'] using
      run_block value n k a clock i (roundBlock value n k clock i) 0 (ih (i+1) (by omega))

private theorem run_rows (value : PreparationWidthField → ℕ → ℕ) (n k clock : ℕ) (a : TransferTotals)
    (ha : a.targets = n+transferPrefix value .declared k) (hg : a.gates = transferPrefix value .fresh k) :
    SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k) (.row a clock)
      ((List.range' clock (3-clock)).flatMap (clockBytes value n k)) := by
  generalize e : 3-clock = left
  induction left generalizing clock with
  | zero => exact .done (by simp [transferStep,show ¬clock < 3 by omega])
  | succ left ih =>
    rw [List.range'_succ,List.flatMap_cons]
    rw [show clockBytes value n k clock = putNat a.gates ++
      (List.range k).flatMap (fun i => (List.range (value .fresh i)).flatMap
        (gateBytes (roundBlock value n k clock i))) by rw [hg]; rfl, List.append_assoc]
    apply SourceRuns.writeNat (next := .rounds a clock 0) (by simp [transferStep,show clock < 3 by omega])
    simpa only [Nat.sub_zero,List.range_eq_range'] using
      run_rounds value n k clock 0 a ha (ih (clock+1) (by omega))

/-- The controller writes exactly the circuit serialization, using the
numeric reply specification solely in this trace proposition. -/
theorem transferControl_exact (value : PreparationWidthField → ℕ → ℕ) (n k : ℕ) :
    SourceRuns (transferStep k) (transferResume n) (specifiedAnswer value k) .start
      (transferQueryCode value n k).bits := by
  rw [← transferBytes_eq]
  unfold transferBytes
  rw [List.append_assoc]
  apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (show specifiedAnswer value k (.declared,k) = _ from ite_eq_left le_rfl)
  apply SourceRuns.ask (step := transferStep k) (resume := transferResume n) rfl (show specifiedAnswer value k (.fresh,k) = _ from ite_eq_left le_rfl)
  apply SourceRuns.writeNat (step := transferStep k) rfl
  apply SourceRuns.writeNat (step := transferStep k) rfl
  simpa only [Nat.sub_zero,List.range_eq_range'] using
    run_rows value n k 0
      ⟨n+transferPrefix value .declared k+transferPrefix value .fresh k,
        n+transferPrefix value .declared k,transferPrefix value .fresh k⟩ rfl rfl

end DepthReduction.Uniform.TerminalMergeReceiver
