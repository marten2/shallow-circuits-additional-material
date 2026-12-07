module

public import DepthReduction.Uniform.TerminalMergeTransferExecutor
public import DepthReduction.Uniform.ShorCountTreeGateFields

/-! # Write parallel native clocks with variable-length gate records -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay

open CircuitCode TransferExecutor ShorCountTree

inductive Request where
  | width
  | gateCount (clock round : ℕ)
  | fieldCount (clock round gate : ℕ)
  | field (clock round gate field : ℕ)

inductive Control where
  | start
  | header (width : ℕ)
  | clockHeader
  | clock (clock : ℕ)
  | count (clock round total : ℕ)
  | countReply (clock round total : ℕ)
  | rowHeader (clock total : ℕ)
  | round (clock round : ℕ)
  | roundReply (clock round : ℕ)
  | gate (clock round index remaining : ℕ)
  | fieldCountReply (clock round index remaining : ℕ)
  | field (clock round index remaining field fieldsLeft : ℕ)
  | fieldReply (clock round index remaining field fieldsLeft : ℕ)
  | fieldValue (clock round index remaining field fieldsLeft value : ℕ)

def resume : Control → ℕ → Control
  | .start, w => .header w
  | .countReply c r total, n => .count c (r+1) (total+n)
  | .roundReply c r, n => .gate c r 0 n
  | .fieldCountReply c r i left, n => .field c r i left 0 n
  | .fieldReply c r i left f fieldsLeft, v => .fieldValue c r i left f fieldsLeft v
  | s, _ => s

/-- Count a row in one pass and emit all fields in a second pass.
Only one row total and one current gate/field cursor are retained. -/
def step (d k : ℕ) : Control → Instruction Control Request
  | .start => .ask .width .start
  | .header w => .writeNat w .clockHeader
  | .clockHeader => .writeNat d (.clock 0)
  | .clock c => if c < d then .continue (.count c 0 0) else .done
  | .count c r p => if r < k then .ask (.gateCount c r) (.countReply c r p) else .continue (.rowHeader c p)
  | .rowHeader c p => .writeNat p (.round c 0)
  | .round c r => if r < k then .ask (.gateCount c r) (.roundReply c r) else .continue (.clock (c+1))
  | .gate c r i left =>
      if left = 0 then .continue (.round c (r+1))
      else .ask (.fieldCount c r i) (.fieldCountReply c r i left)
  | .field c r i left f fieldsLeft =>
      if fieldsLeft = 0 then .continue (.gate c r (i+1) (left-1))
      else .ask (.field c r i f) (.fieldReply c r i left f fieldsLeft)
  | .fieldValue c r i left f fieldsLeft v => .writeNat v (.field c r i left (f+1) (fieldsLeft-1))
  | _ => .done

def answer (width : ℕ) (rows : ℕ → ℕ → List GateCode) : Request → Option ℕ
  | .width => some width
  | .gateCount c r => some (rows c r).length
  | .fieldCount c r i => (rows c r)[i]?.map fun g => (nativeGateFields g).length
  | .field c r i f => (rows c r)[i]?.bind fun g => (nativeGateFields g)[f]?

def inRange (d k : ℕ) : Request → Prop
  | .width => True
  | .gateCount c r | .fieldCount c r _ | .field c r _ _ => c < d ∧ r < k

instance (d k : ℕ) (req : Request) : Decidable (inRange d k req) := by
  cases req <;> unfold inRange <;> infer_instance

def boundedAnswer (width d k : ℕ) (rows : ℕ → ℕ → List GateCode) (req : Request) : Option ℕ :=
  if inRange d k req then answer width rows req else none

def row (k : ℕ) (rows : ℕ → ℕ → List GateCode) (c : ℕ) : List GateCode :=
  (List.range k).flatMap (rows c)

def code (width d k : ℕ) (rows : ℕ → ℕ → List GateCode) : CircuitCode :=
  ⟨width,(List.range d).map (row k rows)⟩

variable (width d k : ℕ) (rows : ℕ → ℕ → List GateCode)

private abbrev Trace := SourceRuns (step d k) resume (boundedAnswer width d k rows)

private theorem fields_exact (c r i left f remaining : ℕ)
    (fitC : c < d) (fitR : r < k) {g : GateCode} (seen : (rows c r)[i]? = some g)
    (count : (nativeGateFields g).length-f = remaining) {tail : List Bool}
    (next : Trace width d k rows (.gate c r (i+1) (left-1)) tail) :
    Trace width d k rows (.field c r i left f remaining) (((nativeGateFields g).drop f).flatMap putNat ++ tail) := by
  induction remaining generalizing f with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega),List.flatMap_nil,List.nil_append]
    exact .continue rfl next
  | succ rem ih =>
    have fit : f < (nativeGateFields g).length := by omega
    rw [show (nativeGateFields g).drop f = (nativeGateFields g)[f] :: (nativeGateFields g).drop (f+1) from
      List.cons_getElem_drop_succ.symm,List.flatMap_cons,List.append_assoc]
    apply SourceRuns.ask (next := .fieldReply c r i left f (rem+1)) (by simp [step])
      (show boundedAnswer width d k rows (.field c r i f) = some (nativeGateFields g)[f] by
        simp [boundedAnswer,inRange,fitC,fitR,answer,seen,List.getElem?_eq_getElem fit])
    apply SourceRuns.writeNat (step := step d k) rfl
    exact ih (f+1) (by omega)

private theorem gates_exact (c r i : ℕ) (left : ℕ) (eq : (rows c r).length-i = left)
    (fitC : c < d) (fitR : r < k) {tail : List Bool}
    (next : Trace width d k rows (.round c (r+1)) tail) :
    Trace width d k rows (.gate c r i left) (((rows c r).drop i).flatMap putGate ++ tail) := by
  induction left generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega),List.flatMap_nil,List.nil_append]
    exact .continue rfl next
  | succ left ih =>
    have fit : i < (rows c r).length := by omega
    have drop : (rows c r).drop i = (rows c r)[i] :: (rows c r).drop (i+1) :=
      List.cons_getElem_drop_succ.symm
    have get : (rows c r)[i]? = some (rows c r)[i] := List.getElem?_eq_getElem fit
    rw [drop,List.flatMap_cons,List.append_assoc,← nativeGateFields_bytes]
    apply SourceRuns.ask (next := .fieldCountReply c r i (left+1)) (by simp [step])
      (show boundedAnswer width d k rows (.fieldCount c r i) = some (nativeGateFields (rows c r)[i]).length by
        simp [boundedAnswer,inRange,fitC,fitR,answer,get])
    simpa only [resume,List.drop_zero,Nat.sub_zero,Nat.add_sub_cancel] using
      fields_exact width d k rows c r i (left+1) 0 (nativeGateFields (rows c r)[i]).length
        fitC fitR get (by simp) (ih (i+1) (by omega))

private theorem rounds_exact (c r : ℕ) (fitC : c < d)
    {tail : List Bool} (next : Trace width d k rows (.clock (c+1)) tail) :
    Trace width d k rows (.round c r)
      ((((List.range' r (k-r)).flatMap (rows c)).flatMap putGate) ++ tail) := by
  generalize eq : k-r = rem
  induction rem generalizing r with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [step,show ¬r < k by omega]) next
  | succ rem ih =>
    have fit : r < k := by omega
    rw [List.range'_succ,List.flatMap_cons,List.flatMap_append,List.append_assoc]
    apply SourceRuns.ask (next := .roundReply c r) (by simp [step,fit])
      (show boundedAnswer width d k rows (.gateCount c r) = some (rows c r).length by
        simp [boundedAnswer,inRange,fitC,fit,answer])
    simpa only [resume,List.drop_zero,Nat.sub_zero] using
      gates_exact width d k rows c r 0 (rows c r).length (by simp) fitC fit (ih (r+1) (by omega))

private theorem counts_exact (c r acc : ℕ) (fitC : c < d) {tail : List Bool}
    (next : Trace width d k rows (.rowHeader c (acc + ((List.range' r (k-r)).flatMap (rows c)).length)) tail) :
    Trace width d k rows (.count c r acc) tail := by
  generalize eq : k-r = rem at next
  induction rem generalizing r acc with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.length_nil,Nat.add_zero] at next
    exact .continue (by simp [step,show ¬r < k by omega]) next
  | succ rem ih =>
    have fit : r < k := by omega
    apply SourceRuns.ask (next := .countReply c r acc) (by simp [step,fit])
      (show boundedAnswer width d k rows (.gateCount c r) = some (rows c r).length by
        simp [boundedAnswer,inRange,fitC,fit,answer])
    apply ih (r+1) _ (by omega)
    simpa only [List.range'_succ,List.flatMap_cons,List.length_append,Nat.add_assoc] using next

private theorem clocks_exact (c : ℕ) :
    Trace width d k rows (.clock c) ((List.range' c (d-c)).flatMap (fun j => putList putGate (row k rows j))) := by
  generalize eq : d-c = rem
  induction rem generalizing c with
  | zero => exact .done (by simp [step,show ¬c < d by omega])
  | succ rem ih =>
    have fit : c < d := by omega
    rw [List.range'_succ,List.flatMap_cons,putList,List.append_assoc]
    apply SourceRuns.continue (next := .count c 0 0) (by simp [step,fit])
    apply counts_exact (fitC := fit)
    rw [Nat.zero_add,Nat.sub_zero,← List.range_eq_range']
    apply SourceRuns.writeNat (step := step d k) (next := Control.round c 0)
      (s := Control.rowHeader c (row k rows c).length) rfl
    simpa only [Nat.sub_zero,← List.range_eq_range',row] using
      rounds_exact width d k rows c 0 fit (ih (c+1) (by omega))

/-- The controller writes exactly the requested rows on the shared chart. -/
theorem control_exact_bounded :
    SourceRuns (step d k) resume (boundedAnswer width d k rows) .start (code width d k rows).bits := by
  change Trace width d k rows .start
    (putNat width ++ putList (putList putGate) ((List.range d).map (row k rows)))
  rw [putList,List.length_map,List.length_range,List.flatMap_map]
  apply SourceRuns.ask (step := step d k) (resume := resume) (next := .start) rfl
    (show boundedAnswer width d k rows .width = some width from rfl)
  apply SourceRuns.writeNat (step := step d k) (next := Control.clockHeader) rfl
  apply SourceRuns.writeNat (step := step d k) (next := Control.clock 0) rfl
  simpa only [Nat.sub_zero,← List.range_eq_range',Function.comp_def] using clocks_exact width d k rows 0

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationOverlay
