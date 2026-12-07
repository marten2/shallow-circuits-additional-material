module

public import DepthReduction.Uniform.ShorCRTEqualityFlags
public import DepthReduction.Uniform.ShorRawCRTArmTape
public import DepthReduction.Uniform.ShorFrameSerial

/-! # The source-emitted comparison-copy clock of the CRT equality selector -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityCopyEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityFlags (Address Candidate RowInput RowWork)
open ShorRawCRTArm ShorWideCorrectionTape ShorFrameSerial TerminalSeedSerialize TerminalSource
open ShorCountingSeed (probeWidthQuery probeWidthQuery_eval)

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def mod := Query.arithAt .mod

/-- The short address width is derived from the source modulus bank bound. -/
@[no_expose] def sourceAddressWidth : Query :=
  .pullback probeWidthQuery sourceCRTBound (blankLength sourceCRTBound).bitQuery

theorem sourceAddressWidth_eval (src : Source) (i : ℕ) :
    sourceAddressWidth.eval src.tape i = addressWidth src := by
  change probeWidthQuery.eval ((blankLength sourceCRTBound).output src.tape) i = _
  rw [probeWidthQuery_eval]
  change Nat.clog 2 (sourceCRTBound.eval src.tape 0+1) = _
  rw [sourceCRTBound_eval]

/-- Number of postorder work coordinates in one comparator tree. -/
@[no_expose] def sourceNodeCount : Query :=
  sub (.pullback (.reindex rowCountPower (N 0)) sourceAddressWidth
    (blankLength sourceAddressWidth).bitQuery) (N 1)

theorem sourceNodeCount_eval (src : Source) (i : ℕ) :
    sourceNodeCount.eval src.tape i = ShorCountingReadout.nodes (ShorCountingReadout.height (addressWidth src)) := by
  let t := (blankLength sourceAddressWidth).output src.tape
  change rowCountPower.eval t ((N 0).eval t i) - (N 1).eval src.tape i = _
  rw [show (N 0).eval t i = 0 from smallQuery_eval 0 t i,rowCountPower_eval]
  change 2^(Nat.clog 2 (sourceAddressWidth.eval src.tape 0+1)+1) - (N 1).eval src.tape i = _
  rw [sourceAddressWidth_eval,show (N 1).eval src.tape i = 1 from smallQuery_eval 1 src.tape i]
  change 2^(ShorCountingReadout.height (addressWidth src)+1)-1 = _
  rw [← ShorCountingReadout.nodes_formula (ShorCountingReadout.height (addressWidth src))]
  omega

abbrev tailWidth (n : ℕ) :=
  2^n+(2^n*(n+1)+2^n*ShorCountingReadout.nodes (ShorCountingReadout.height n))

private def rowSize := add sourceAddressWidth (N 1)
private def copySize := mul sourceAddressRows rowSize
private def scratchSize := mul sourceAddressRows sourceNodeCount
@[no_expose] def sourceTailWidth : Query := add sourceAddressRows (add copySize scratchSize)

theorem sourceTailWidth_eval (src : Source) (i : ℕ) :
    sourceTailWidth.eval src.tape i = tailWidth (addressWidth src) := by
  simp [sourceTailWidth,copySize,scratchSize,rowSize,add,mul,N,Query.eval,Arith.eval,
    sourceAddressWidth_eval,sourceAddressRows_eval,sourceNodeCount_eval]

abbrev wholeWidth (n : ℕ) := n+tailWidth n

def tailChart (n : ℕ) : Candidate n ⊕ ShorCRTEqualityFlags.Scratch n ≃ Fin (tailWidth n) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv

def splitChart (n : ℕ) : ShorCRTEqualityFlags.Wires n ≃ Address n ⊕ Fin (tailWidth n) :=
  (Equiv.sumAssoc (Address n) (Candidate n) (ShorCRTEqualityFlags.Scratch n)).trans
    (Equiv.sumCongr (Equiv.refl _) (tailChart n))

/-- The scatter frame puts the original address first, then flags, row copies,
and private trees. These positions are identical to the selector's chart. -/
def scatterChart (n : ℕ) : ShorCRTEqualityFlags.Wires n ≃ Fin (wholeWidth n) :=
  (splitChart n).trans finSumFinEquiv

theorem chart_numeric (n : ℕ) (j : ShorCRTEqualityFlags.Wires n) :
    (scatterChart n j).val = (ShorCRTEqualityFlags.chart n j).val := by
  rcases j with (j|j)|(j|j)
  · rfl
  · rfl
  · change n+(2^n+(finProdFinEquiv j).val) = n+2^n+(finProdFinEquiv j).val
    omega
  · change n+(2^n+(2^n*(n+1)+(finProdFinEquiv j).val)) =
      n+2^n+(2^n*(n+1)+(finProdFinEquiv j).val)
    omega

def scatterOrigin (n : ℕ) (j : Fin (tailWidth n)) : Option (Address n) :=
  if j.val < 2^n then none
  else if j.val < 2^n+2^n*(n+1) then
    let lane := (j.val-2^n)%(n+1)
    if h : lane<n then some ⟨lane,h⟩ else none
  else none

theorem scatterOrigin_flag (n : ℕ) (i : Candidate n) :
    scatterOrigin n (tailChart n (.inl i)) = none :=
  ite_eq_left i.isLt

theorem scatterOrigin_copy (n : ℕ) (j : RowInput n) :
    scatterOrigin n (tailChart n (.inr (.inl j))) = ShorCRTEqualityFlags.copyOrigin j := by
  obtain ⟨r,k⟩ := j
  have jr : r.val+1 ≤ 2^n := Nat.succ_le_of_lt r.isLt
  have jk : k.val < n+1 := k.isLt
  have p := Nat.mul_le_mul_right (n+1) jr
  rw [Nat.add_mul,Nat.one_mul] at p
  have a : (tailChart n (.inr (.inl (r,k)))).val = 2^n+((n+1)*r.val+k.val) := by
    change 2^n+(k.val+(n+1)*r.val) = _
    omega
  have rsmall : 2^n+((n+1)*r.val+k.val) < 2^n+2^n*(n+1) := by
    rw [Nat.mul_comm (n+1) r.val]
    omega
  simp only [scatterOrigin,a,ite_eq_right (by omega : ¬ 2^n+((n+1)*r.val+k.val) < 2^n),
    ite_eq_left rsmall,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt jk,
    ShorCRTEqualityFlags.copyOrigin]

theorem scatterOrigin_work (n : ℕ) (j : Candidate n × RowWork n) :
    scatterOrigin n (tailChart n (.inr (.inr j))) = none := by
  have a : (tailChart n (.inr (.inr j))).val = 2^n+(2^n*(n+1)+(finProdFinEquiv j).val) := rfl
  simp only [scatterOrigin,a,ite_eq_right (by omega : ¬ 2^n+(2^n*(n+1)+(finProdFinEquiv j).val) < 2^n),
    ite_eq_right (by omega : ¬ 2^n+(2^n*(n+1)+(finProdFinEquiv j).val) < 2^n+2^n*(n+1))]

private def field : Query :=
  let j := positionQuery 6
  let v := sub j sourceAddressRows
  let lane := mod v rowSize
  chooseQuery (lessQuery j sourceAddressRows) (N 0)
    (chooseQuery (lessQuery j (add sourceAddressRows copySize))
      (chooseQuery (lessQuery lane sourceAddressWidth) (add lane (N 1)) (N 0)) (N 0))

private theorem tail_fit (src : Source) : tailWidth (addressWidth src) ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have kL : src.crtBound+1 ≤ L := K.trans (by omega)
  have nL : addressWidth src+1 ≤ L := (Nat.add_le_add_right (addressWidth_le src) 1).trans (by
    change src.crtBound+1+1 ≤ L
    omega)
  calc
    tailWidth (addressWidth src) ≤ ShorCRTEqualityFlags.width (addressWidth src) := by
      unfold tailWidth ShorCRTEqualityFlags.width
      omega
    _ ≤ addressWidth src + 10*(src.crtBound+1)*(addressWidth src+1) := ShorCRTEqualityFlags.sourceWidth_bound src
    _ ≤ L + 10*L*L :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left _ kL) nL)
    _ ≤ L^6 := by
      have lower : 9 ≤ L := by dsimp [L]; omega
      have one : L ≤ L^2 := by nlinarith
      have c : 11 ≤ L^4 := by have := Nat.pow_le_pow_left lower 4; omega
      calc
        _ ≤ 11*L^2 := by nlinarith
        _ ≤ L^4*L^2 := Nat.mul_le_mul_right _ c
        _ = _ := by ring

private theorem field_eval (src : Source) (j : Fin (tailWidth (addressWidth src))) :
    field.eval src.tape j.val = (scatterOrigin (addressWidth src) j).elim 0 (fun k => k.val+1) := by
  let i := j.val
  let n := addressWidth src
  have p := positionQuery_eval 6 src.tape i (j.isLt.trans_le (tail_fit src))
  have b (x y : Query) : (lessQuery x y).eval src.tape i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [field,chooseQuery_eval _ _ _ _ _ (b _ _),chooseQuery_eval _ _ _ _ _ (b _ _),
    chooseQuery_eval _ _ _ _ _ (b _ _)]
  simp only [lessQuery_eval,add,sub,mod,mul,p,sourceAddressWidth_eval,sourceAddressRows_eval,
    rowSize,copySize,N,Query.eval,Arith.eval,smallQuery_eval]
  change (if (decide (i<2^n)).toNat = 1 then 0
    else if (decide (i<2^n+2^n*(n+1))).toNat = 1 then
      if (decide ((i-2^n)%(n+1)<n)).toNat = 1 then (i-2^n)%(n+1)+1 else 0
    else 0) = _
  by_cases lo : i<2^n <;> by_cases hi : i<2^n+2^n*(n+1) <;>
    by_cases small : (i-2^n)%(n+1)<n <;> simp [scatterOrigin,lo,hi,small,i,n] at *

/-- A fixed transducer emitting the native one-clock equality fanout. No wire
description or truth table is provided on its read-only source tape. -/
@[no_expose] def emit : Transducer := emitScatter sourceAddressWidth sourceTailWidth field

def flatCopy (n : ℕ) : Program (Fin (wholeWidth n)) :=
  [(generatedLayer (scatterOrigin n)).rename finSumFinEquiv.toEmbedding]

theorem emit_output (src : Source) :
    emit.output src.tape = Input.ofList (encode (flatCopy (addressWidth src))).bits := by
  exact emitScatter_output _ _ _ _ _ (sourceAddressWidth_eval src 0)
    (sourceTailWidth_eval src 0) (field_eval src)

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨wholeWidth (addressWidth src),flatCopy (addressWidth src)⟩ := by
  rw [emit_output,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

open NativeBank
open Exact.VasconcelosWideCircuit (relabel_basis)
open ShorResidueSource (residueScatter_basis residuePlaced_basis)

def move {n : ℕ} (u : ShorCRTEqualityFlags.Wires n → Bool) : ShorCRTEqualityFlags.Wires n → Bool :=
  fun j =>
    match j with
    | .inr (.inl r) => xor (u j) (ShorCRTEqualityFlags.padded
        (fun i => u (.inl (.inl i))) r.2)
    | w => u w

private theorem typedCopy_basis (n : ℕ) (u : ShorCRTEqualityFlags.Wires n → Bool) :
    run (ShorCRTEqualityFlags.copy n) (basis u) = basis (move u) := by
  unfold ShorCRTEqualityFlags.copy
  apply residuePlaced_basis
  · rw [residueScatter_basis]
    congr 1
    funext j
    rcases j with j|j
    · rfl
    · by_cases h : j.2.val < n <;>
        simp [Scatter.copyWord,ShorCRTEqualityFlags.copyOrigin,ShorCRTEqualityFlags.padded,
          move,ShorCRTEqualityFlags.copyPorts,h,Function.comp_def]
  · intro j off
    rcases j with (j|j)|(j|j)
    · rfl
    · rfl
    · exact (off ⟨.inr j,rfl⟩).elim
    · rfl

private theorem typedScatter (n : ℕ) (u : ShorCRTEqualityFlags.Wires n → Bool) :
    Scatter.copyWord (scatterOrigin n) (u ∘ (splitChart n).symm) =
      move u ∘ (splitChart n).symm := by
  funext j
  obtain ⟨i,rfl⟩ := (splitChart n).surjective j
  have inv (w : ShorCRTEqualityFlags.Wires n) :
      (splitChart n).symm (splitChart n w) = w := (splitChart n).symm_apply_apply _
  simp only [Function.comp_apply,inv]
  rcases i with (i|i)|(i|i)
  · change (u ∘ (splitChart n).symm) (.inl i) = _
    change (u ∘ (splitChart n).symm) (splitChart n (.inl (.inl i))) = _
    rw [Function.comp_apply,inv]
    rfl
  · change Scatter.copyWord (scatterOrigin n) (u ∘ (splitChart n).symm)
      (.inr (tailChart n (.inl i))) = _
    simp only [Scatter.copyWord,Sum.elim_inr,scatterOrigin_flag,Option.map_none,Option.getD_none,Bool.xor_false]
    change u ((splitChart n).symm (splitChart n (.inl (.inr i)))) = u (.inl (.inr i))
    rw [inv]
  · change Scatter.copyWord (scatterOrigin n) (u ∘ (splitChart n).symm)
      (.inr (tailChart n (.inr (.inl i)))) = _
    simp only [Scatter.copyWord,Sum.elim_inr,scatterOrigin_copy]
    by_cases h : i.2.val < n
    · simp [ShorCRTEqualityFlags.copyOrigin,ShorCRTEqualityFlags.padded,move,h,Function.comp_def,
        show (splitChart n).symm (.inl ⟨i.2.val,h⟩) = .inl (.inl ⟨i.2.val,h⟩) from rfl,
        show (splitChart n).symm (.inr (tailChart n (.inr (.inl i)))) = .inr (.inl i) from inv (.inr (.inl i))]
    · simp [ShorCRTEqualityFlags.copyOrigin,ShorCRTEqualityFlags.padded,move,h,Function.comp_def,
        show (splitChart n).symm (.inr (tailChart n (.inr (.inl i)))) = .inr (.inl i) from inv (.inr (.inl i))]
  · change Scatter.copyWord (scatterOrigin n) (u ∘ (splitChart n).symm)
      (.inr (tailChart n (.inr (.inr i)))) = _
    simp only [Scatter.copyWord,Sum.elim_inr,scatterOrigin_work,Option.map_none,Option.getD_none,Bool.xor_false]
    change u ((splitChart n).symm (splitChart n (.inr (.inr i)))) = u (.inr (.inr i))
    rw [inv]

/-- On arbitrary basis labels, the emitted numerical clock is exactly the
physical comparator fanout in the previously verified selector. -/
theorem flatCopy_basis (n : ℕ) (u : ShorCRTEqualityFlags.Wires n → Bool) :
    run (flatCopy n) (relabel (scatterChart n) (basis u)) =
      relabel (scatterChart n) (run (ShorCRTEqualityFlags.copy n) (basis u)) := by
  rw [typedCopy_basis]
  have ren (v : ShorCRTEqualityFlags.Wires n → Bool) :
      relabel (scatterChart n) (basis v) =
        relabel finSumFinEquiv (basis (v ∘ (splitChart n).symm)) := by
    rw [relabel_basis,relabel_basis]
    rfl
  rw [ren,ren,flatCopy,← List.map_singleton,rename_run,generatedLayer_action,residueScatter_basis,typedScatter]

end DepthReduction.Uniform.ShorCRTEqualityCopyEmit
