module

public import DepthReduction.Uniform.ShorProductQuotientTape
public import DepthReduction.Uniform.ShorProductRemainderExtension
public import Mathlib.Data.Nat.Bitwise

/-! # Binary product bits from the serialized operands -/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductBitSource

open ShorProductTrialSource ShorProductCandidateTape ShorProductQuotientTape
open ShorProductRemainderExtension ShorProductOriginalCoefficient
open ShorProductCoefficientStream ShorProductCoefficientBasis ShorWideArithmetic
open ShorProductExtensionPacking

private def dividendTape : Transducer :=
  reindexTape 4 originalTape (packedRequest 2 2)

private def produce : Query :=
  digitFromTapes 4 dividendTape (quotientTape remainder) (shiftedTape remainder)

private def digitQuery : Query := packedOffset 2 2

private def hasDigit : Query := .arithAt .less digitQuery operandWidth

/-- Return an arbitrary bit of the scaled selected product, including
zero at positions beyond its source-derived binary width. -/
@[no_expose] def sourceProductBit : Query := .arithAt .mul hasDigit produce

theorem digitPosition_bound {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit < ((operandTape factors divisor).length+2)^2) :
    let t := operandTape factors divisor
    digitPosition t deleted scale bit < (t.length+2)^4 :=
  addressOf_bound _ (dividendPosition_bound factors divisor deleted scale hd hs) hb

theorem sourceProductBit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit < ((operandTape factors divisor).length+2)^2) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    (sourceProductBit.eval t (digitPosition t deleted scale bit)).testBit 0 = X.testBit bit := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let X := scale*∏ i, selectedFactors factors deleted i
  let req := digitPosition t deleted scale bit
  let old := dividendPosition t deleted scale
  have oldFit := dividendPosition_bound factors divisor deleted scale hd hs
  have reqFit := digitPosition_bound factors divisor deleted scale bit hd hs hb
  obtain ⟨arg, db⟩ := packedSplit_eval 2 2 t old bit oldFit hb
  have flag : hasDigit.eval t req = if bit < W then 1 else 0 := by
    change (if digitQuery.eval t req < operandWidth.eval t req then 1 else 0) = _
    rw [show digitQuery.eval t req = bit from db,
      show operandWidth.eval t req = W from operandWidth_eval factors divisor req]
  change (hasDigit.eval t req * produce.eval t req).testBit 0 = _
  rw [flag]
  by_cases inWidth : bit < W
  · rw [ite_eq_left inWidth, Nat.one_mul]
    have left :=
      reindexTape_output 4 2 originalTape (packedRequest 2 2) t req old reqFit oldFit arg
    have data := quotientTapes_output factors divisor deleted scale bit hd hs inWidth.le remainder
      (fun i => remainder_eval factors divisor deleted scale bit i hd hs inWidth.le)
    have dividend := left.trans (originalTape_output factors divisor deleted scale hd hs)
    exact digitFromTapes_eval factors divisor deleted scale bit hs inWidth 4 req dividendTape
      (quotientTape remainder) (shiftedTape remainder) dividend data
  · simp only [ite_eq_right inWidth, Nat.zero_mul, Nat.zero_testBit]
    symm
    exact Nat.testBit_eq_false_of_lt ((scaledProduct_bound factors divisor deleted scale hs).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inWidth)))

theorem sourceProductBit_workspace (n : ℕ) :
    sourceProductBit.workspaceBits n ≤
      sourceProductBit.workWords*sourceProductBit.workDegree*Nat.clog 2 (n+2) :=
  sourceProductBit.workspaceBits_le n

/-- Stream the little-endian binary product, with the deletion and
scale in the outer request and the local bit in the output position. -/
def productWordAt : Transducer :=
  let k := operandWidth.outputDegree
  ⟨operandWidth, .reindex sourceProductBit (packAddress 2 (packedRequest 2 k) (packedOffset 2 k))⟩

theorem productWordAt_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let X := scale*∏ i, selectedFactors factors deleted i
    indexedOutput 2 productWordAt t (dividendPosition t deleted scale) =
      (⟨W, fun i => X.testBit i.val⟩ : Input) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let req := dividendPosition t deleted scale
  let p := indexedOutput 2 productWordAt t req
  let X := scale*∏ i, selectedFactors factors deleted i
  let expected : Input := ⟨W, fun i => X.testBit i.val⟩
  have valid : req < (t.length+2)^2 := dividendPosition_bound factors divisor deleted scale hd hs
  have len : p.length = W := by
    change operandWidth.eval t (req%(t.length+2)^2) = W
    rw [Nat.mod_eq_of_lt valid]
    exact operandWidth_eval factors divisor req
  apply Input.eq_of_read len
  intro i
  by_cases inside : i < W
  · have ip : i < p.length := by rwa [len]
    have we : operandWidth.eval t req = W := operandWidth_eval factors divisor req
    have bound : i < (t.length+2)^operandWidth.outputDegree :=
      (inside.trans_eq we.symm).trans (operandWidth.eval_lt t req)
    have bitFit : i < (t.length+2)^2 := by
      have wFit : W+1 < (t.length+2)^2 := operandWidth_bound factors divisor
      omega
    obtain ⟨rq, off⟩ := packedSplit_eval 2 operandWidth.outputDegree t req i valid bound
    rw [Input.read, dite_eq_left ip, Input.read, dite_eq_left inside]
    change (sourceProductBit.eval t ((packAddress 2 (packedRequest 2 operandWidth.outputDegree)
      (packedOffset 2 operandWidth.outputDegree)).eval t
      (Query.requestAddress 2 operandWidth.outputDegree t.length req i))).testBit 0 = _
    rw [show Query.requestAddress 2 operandWidth.outputDegree t.length req i =
          addressOf t operandWidth.outputDegree req i by
          simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt valid],
        packAddress_eval, rq, off]
    exact sourceProductBit_eval factors divisor deleted scale i hd hs bitFit
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right inside]

open CircuitCode SerializedScan ShorPowerTape

private def operandRows : Query :=
  .counter ⟨1, 1, .seq (unary 0 1) (.set 0 (.reg 1))⟩

private theorem operandRows_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (i : ℕ) : operandRows.eval (operandTape factors divisor) i = r := by
  let t := operandTape factors divisor
  let cap := (t.length+2)^2
  have fit : t.length+2 < cap := by dsimp [cap]; nlinarith
  let tags : Fin 2 → Fin cap := fun _ => ⟨0, by omega⟩
  let tail := putNat w ++ List.ofFn
    (fun j : Fin (r*w) => (factors (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val) ++
      (putNat b ++ List.ofFn (fun j : Fin b => divisor.getLsbD j.val))
  have raw : t = Input.ofList ([] ++ putNat r ++ tail) := by
    simp only [t, operandTape, factorTape, tail, Function.comp_def, List.nil_append, List.append_assoc]
  have v := unary_correct t i (show 1 < cap by omega) tags 0 1 (by decide) [] tail r raw
    (by omega) rfl
  exact v.2.1

private def allRequest : Query :=
  .arithAt .add (packAddress 1 operandRows (smallConstant 0)) (smallConstant 1)

/-- Multiply the entire streamed row matrix of an operand tape. The
divisor field is available to other stages on the same source. -/
@[no_expose] def allFactors : Transducer := reindexTape 0 productWordAt allRequest

theorem allFactors_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let X := ∏ i, (factors i).toNat
    allFactors.output t = (⟨W, fun i => X.testBit i.val⟩ : Input) := by
  let t := operandTape factors divisor
  have fit : (1 : ℕ) ≤ t.length := by
    have := operandTape_length factors divisor
    change t.length = _ at this
    omega
  have w := dividendPosition_bound factors divisor r 1 le_rfl fit
  have req : allRequest.eval t 0 = dividendPosition t r 1 := by
    change (packAddress 1 operandRows (smallConstant 0)).eval t 0 + (smallConstant 1).eval t 0 = _
    rw [packAddress_eval, operandRows_eval factors divisor, smallConstant_eval _ _ _ (by decide),
      smallConstant_eval _ _ _ (by decide)]
    simp [dividendPosition, addressOf]
  have out : allFactors.output t = indexedOutput 0 allFactors t 0 := by
    simp [indexedOutput, Transducer.output, Query.requestAddress]
  dsimp only
  rw [out, allFactors, reindexTape_output 0 2 productWordAt allRequest t 0 _ (by simp) w req,
    productWordAt_output factors divisor r 1 le_rfl fit, Nat.one_mul, selectedProduct_all]

end DepthReduction.Uniform.ShorProductBitSource
