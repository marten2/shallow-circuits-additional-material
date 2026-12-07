module

public import DepthReduction.Uniform.ShorProductReciprocalRows
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Streaming the geometric reciprocal

Build the shifted powers of the reciprocal gap on demand, then run
the checked column adder on their binary rows.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductReciprocalSum

open CircuitCode ShorWideArithmetic ShorColumnSum ShorPowerTape
open ShorWideCorrectionTape ShorProductCoefficientBasis ShorProductTrialSource
open ShorProductCandidateTape ShorProductCoefficientStream
open ShorProductReciprocalNormalization ShorProductReciprocalRows

private def one : Query := smallConstant 1
private def zero : Query := smallConstant 0

private def sQuery : Query := .reindex normalWidth zero

private def stepsQuery : Query := .arithAt .add operandWidth one

/-- Width of one geometric-series term and of the final reciprocal. -/
@[no_expose] def reciprocalWidth : Query := .arithAt .mul sQuery stepsQuery

private def matrixLength : Query := .arithAt .mul stepsQuery reciprocalWidth

private def matPosition : Query := .counter ⟨0,matrixLength.outputDegree,.set 0 .position⟩

private def rowIndex : Query := .arithAt .div matPosition reciprocalWidth

private def columnIndex : Query := .arithAt .mod matPosition reciprocalWidth

private def shiftOffset : Query :=
  .arithAt .mul sQuery (.arithAt .sub (.arithAt .sub stepsQuery one) rowIndex)

private def matrixBit : Query :=
  let before := Query.arithAt .less columnIndex shiftOffset
  let delta := Query.arithAt .sub columnIndex shiftOffset
  .arithAt .mul (.arithAt .sub one before) (.reindex gapPowerBit (packAddress 4 rowIndex delta))

private def matrix : Transducer := ⟨matrixLength,matrixBit⟩

private def seriesTape : Transducer :=
  (emitUnary stepsQuery).append ((emitUnary reciprocalWidth).append matrix)

/-- Emit the exact geometric reciprocal, low bit first. -/
@[no_expose] def reciprocal : Transducer :=
  ⟨reciprocalWidth,.pullback sumBitQuery seriesTape.lengthQuery seriesTape.bitQuery⟩

private theorem seriesMeta {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) (i : ℕ) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    sQuery.eval t i = s ∧ stepsQuery.eval t i = steps ∧
      reciprocalWidth.eval t i = s*steps ∧ matrixLength.eval t i = steps*(s*steps) := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  have a : sQuery.eval t i = s := by
    change normalWidth.eval t (zero.eval t i) = _
    rw [show zero.eval t i = 0 from smallConstant_eval _ _ _ (by decide),normalWidth_eval factors divisor positive]
  have b : stepsQuery.eval t i = steps := by
    change operandWidth.eval t i + one.eval t i = _
    rw [operandWidth_eval factors divisor,show one.eval t i = 1 from smallConstant_eval _ _ _ (by decide)]
  have c : reciprocalWidth.eval t i = s*steps := by
    change sQuery.eval t i * stepsQuery.eval t i = _
    rw [a,b]
  have d : matrixLength.eval t i = steps*(s*steps) := by
    change stepsQuery.eval t i * reciprocalWidth.eval t i = _
    rw [b,c]
  exact ⟨a,b,c,d⟩

theorem reciprocalWidth_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    reciprocalWidth.eval t 0 = (divisor.toNat.log2+1)*(t.length.log2+1+r*w+1) :=
  (seriesMeta factors divisor positive 0).2.2.1

private theorem s_le_storage {b : ℕ} (divisor : BitVec b) (positive : 0 < divisor.toNat) :
    divisor.toNat.log2+1 ≤ b := by
  have low := Nat.log2_self_le (Nat.ne_of_gt positive)
  have fits := divisor.isLt
  by_contra h
  exact (not_le_of_gt fits) ((Nat.pow_le_pow_right (by decide)
    (by omega : b ≤ divisor.toNat.log2)).trans low)

private theorem matrixBit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    let gap := 2^s-divisor.toNat
    ∀ j : Fin (steps*(s*steps)), (matrixBit.eval t j.val).testBit 0 =
      (reciprocalTerm s gap steps (finProdFinEquiv.symm j).1).getLsbD
        (finProdFinEquiv.symm j).2.val := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  let gap := 2^s-divisor.toNat
  change ∀ j : Fin (steps*(s*steps)), (matrixBit.eval t j.val).testBit 0 =
    (reciprocalTerm s gap steps (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val
  intro j
  let row : Fin steps := (finProdFinEquiv.symm j).1
  let col : Fin (s*steps) := (finProdFinEquiv.symm j).2
  change (matrixBit.eval t j.val).testBit 0 = (reciprocalTerm s gap steps row).getLsbD col.val
  obtain ⟨sv,nv,wv,len⟩ := seriesMeta factors divisor positive j.val
  have bound := (matrixLength.eval_lt t j.val)
  change matrixLength.eval t j.val < _ at bound
  rw [len] at bound
  have actual : j.val < (t.length+2)^matrixLength.outputDegree := j.isLt.trans bound
  have pos : matPosition.eval t j.val = j.val := by
    change j.val%(t.length+2)^(matrixLength.outputDegree+1) = j.val
    exact Nat.mod_eq_of_lt (actual.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have rowVal : rowIndex.eval t j.val = row.val := by
    change matPosition.eval t j.val / reciprocalWidth.eval t j.val = _
    rw [pos,wv]
    rfl
  have colVal : columnIndex.eval t j.val = col.val := by
    change matPosition.eval t j.val % reciprocalWidth.eval t j.val = _
    rw [pos,wv]
    rfl
  have shift : shiftOffset.eval t j.val = s*(steps-1-row.val) := by
    change sQuery.eval t j.val * (stepsQuery.eval t j.val-one.eval t j.val-rowIndex.eval t j.val) = _
    rw [sv,nv,rowVal,show one.eval t j.val = 1 from smallConstant_eval _ _ _ (by decide)]
  have rowFit : row.val < (t.length+2)^2 := row.isLt.trans (operandWidth_bound factors divisor)
  have colFit : col.val < (t.length+2)^4 := by
    have lenTape := operandTape_length factors divisor
    change t.length = _ at lenTape
    have le : s ≤ b := s_le_storage divisor positive
    have w : steps < (t.length+2)^2 := operandWidth_bound factors divisor
    have b' : b ≤ (t.length+2)^2 := by nlinarith
    calc
      col.val < s*steps := col.isLt
      _ ≤ (t.length+2)^2*(t.length+2)^2 := Nat.mul_le_mul (le.trans b') w.le
      _ = _ := by ring
  have power := gapPowerBit_eval factors divisor row.val (col.val-s*(steps-1-row.val))
    rowFit ((Nat.sub_le ..).trans_lt colFit) positive
  change (gapPowerBit.eval t (powerBitPosition t row.val (col.val-s*(steps-1-row.val)))).testBit 0 =
    (gap^row.val).testBit (col.val-s*(steps-1-row.val)) at power
  rw [reciprocalTerm_bit s gap steps row col]
  change (((one.eval t j.val-(if columnIndex.eval t j.val < shiftOffset.eval t j.val then 1 else 0))*gapPowerBit.eval t
    ((packAddress 4 rowIndex (.arithAt .sub columnIndex shiftOffset)).eval t j.val))).testBit 0 = _
  rw [packAddress_eval,rowVal]
  change (((one.eval t j.val-(if columnIndex.eval t j.val < shiftOffset.eval t j.val then 1 else 0))*gapPowerBit.eval t
    (addressOf t 4 row.val (columnIndex.eval t j.val-shiftOffset.eval t j.val)))).testBit 0 = _
  rw [colVal,shift,show one.eval t j.val = 1 from smallConstant_eval _ _ _ (by decide)]
  by_cases low : col.val < s*(steps-1-row.val)
  · simp [low,show ¬ s*(steps-1-row.val) ≤ col.val by omega]
  · rw [ite_eq_right low,Nat.sub_zero,Nat.one_mul]
    change (gapPowerBit.eval t (powerBitPosition t row.val
      (col.val-s*(steps-1-row.val)))).testBit 0 = _
    rw [power]
    simp [show s*(steps-1-row.val) ≤ col.val by omega]

private theorem matrix_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    let gap := 2^s-divisor.toNat
    matrix.output t = Input.ofList (List.ofFn fun j : Fin (steps*(s*steps)) =>
      (reciprocalTerm s gap steps (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val) := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  let gap := 2^s-divisor.toNat
  let spec := Input.ofList (List.ofFn fun j : Fin (steps*(s*steps)) =>
    (reciprocalTerm s gap steps (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val)
  have len : (matrix.output t).length = steps*(s*steps) := (seriesMeta factors divisor positive 0).2.2.2
  change matrix.output t = spec
  have size : spec.length = steps*(s*steps) := List.length_ofFn
  apply Input.eq_of_read (len.trans size.symm)
  intro i
  by_cases hi : i < steps*(s*steps)
  · rw [Input.read,dite_eq_left (by rwa [len]), Input.read,dite_eq_left (by rwa [size])]
    change (matrixBit.eval t i).testBit 0 = (List.ofFn (fun j : Fin (steps*(s*steps)) => (reciprocalTerm s gap steps
      (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val))[i]'(List.length_ofFn.symm ▸ hi)
    rw [List.getElem_ofFn]
    exact matrixBit_eval factors divisor positive ⟨i,hi⟩
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [size])]

private theorem seriesTape_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    let gap := 2^s-divisor.toNat
    seriesTape.output t = sumTape (reciprocalTerm s gap steps) [] := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  let gap := 2^s-divisor.toNat
  have mat := matrix_output factors divisor positive
  obtain ⟨_,ns,ws,_⟩ := seriesMeta factors divisor positive 0
  change seriesTape.output t = sumTape (reciprocalTerm s gap steps) []
  rw [seriesTape,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,ns,ws,mat]
  simp only [Input.append_ofList,sumTape,factorTape,Function.comp_def,List.append_nil,List.append_assoc]
  rfl

set_option maxHeartbeats 1500000 in
/-- The reciprocal is computed solely from the padded input divisor
and the length-derived number of series terms. -/
theorem reciprocal_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    let gap := 2^s-divisor.toNat
    reciprocal.output t =
      (⟨s*steps, fun i => (scaledReciprocal (2^s) gap steps).testBit i.val⟩ : Input) := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  let gap := 2^s-divisor.toNat
  let out : Input := ⟨s*steps, fun i => (scaledReciprocal (2^s) gap steps).testBit i.val⟩
  have len : (reciprocal.output t).length = s*steps := reciprocalWidth_eval factors divisor positive
  change reciprocal.output t = out
  apply Input.eq_of_read len
  intro i
  by_cases inside : i < s*steps
  · rw [Input.read,dite_eq_left (by rwa [len]),Input.read,dite_eq_left (show i < out.length from inside)]
    change (sumBitQuery.eval (seriesTape.output t) i).testBit 0 =
      (scaledReciprocal (2^s) gap steps).testBit i
    rw [show seriesTape.output t = sumTape (reciprocalTerm s gap steps) [] from
      seriesTape_output factors divisor positive]
    have fit : i ≤ (sumTape (reciprocalTerm s gap steps) []).length := by
      rw [sumTape,factorTape_length]
      omega
    have gapFit : gap < 2^s := by
      have p := Nat.two_pow_pos s
      dsimp [gap]
      omega
    rw [scaledReciprocal_sumBit s gap steps (by dsimp [s]; omega) gapFit [] i fit]
    cases (scaledReciprocal (2^s) gap steps).testBit i <;> decide
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (show ¬i < out.length from inside)]

/-- The streamed width retains every bit of the geometric reciprocal. -/
theorem scaledReciprocal_lt_storage (divisor steps : ℕ) (positive : 0 < divisor) :
    let s := divisor.log2+1
    scaledReciprocal (2^s) (2^s-divisor) steps < 2^(s*steps) := by
  let s := divisor.log2+1
  let gap := 2^s-divisor
  let R := scaledReciprocal (2^s) gap steps
  have lt : divisor < 2^s := Nat.lt_log2_self
  have gapPositive : 0 < gap := by dsimp [gap]; omega
  have sum : divisor+gap = 2^s := by dsimp [gap]; omega
  have exactSeries : divisor*R+gap^steps = (2^s)^steps := by
    simpa only [sum] using scaledReciprocal_exact divisor gap steps
  have low : R ≤ divisor*R := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right R (show 1 ≤ divisor by omega)
  have gapPower : 0 < gap^steps := Nat.pow_pos gapPositive
  change R < 2^(s*steps)
  rw [Nat.pow_mul]
  omega

/-- Read an arbitrary column, including the zero-padded region. -/
theorem reciprocal_read {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (positive : 0 < divisor.toNat) (i : ℕ) :
    let t := operandTape factors divisor
    let s := divisor.toNat.log2+1
    let steps := t.length.log2+1+r*w+1
    let gap := 2^s-divisor.toNat
    (reciprocal.output t).read i = (scaledReciprocal (2^s) gap steps).testBit i := by
  let t := operandTape factors divisor
  let s := divisor.toNat.log2+1
  let steps := t.length.log2+1+r*w+1
  let gap := 2^s-divisor.toNat
  let R := scaledReciprocal (2^s) gap steps
  change (reciprocal.output t).read i = R.testBit i
  rw [reciprocal_output factors divisor positive]
  by_cases fit : i < s*steps
  · rw [Input.read,dite_eq_left fit]
  · rw [Input.read,dite_eq_right fit]
    have small : R < 2^(s*steps) := scaledReciprocal_lt_storage divisor.toNat steps positive
    exact (Nat.testBit_lt_two_pow (small.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : s*steps ≤ i)))).symm

theorem reciprocal_workspace : ∃ C, ∀ n,
    reciprocal.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, reciprocal.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductReciprocalSum
