module

public import DepthReduction.Uniform.ShorProductCandidateTape
public import DepthReduction.Uniform.ShorProductOriginalCoefficient
public import DepthReduction.Uniform.ShorProductDenominatorCofactor

/-! # Source addresses for the denominator-basis trial streams -/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductTrialSource

open ShorProductCandidateTape ShorProductCoefficientStream ShorProductExtensionPacking
open ShorProductCoefficientBasis ShorProductCoefficientCofactor ShorProductOriginalCoefficient
open ShorProductPrimePool ShorWideArithmetic ShorProductGrid ShorProductReconstruct
open ShorProductDenominatorCofactor DepthReduction.Exact.CatalyticQFT

def dividendPosition (t : Input) (deleted scale : ℕ) : ℕ :=
  deleted*(t.length+2)+scale

def digitPosition (t : Input) (deleted scale digit : ℕ) : ℕ :=
  addressOf t 2 (dividendPosition t deleted scale) digit

def contextPosition (t : Input) (deleted scale digit reference : ℕ) : ℕ :=
  addressOf t 2 (digitPosition t deleted scale digit) reference

def candidatePosition (t : Input) (deleted scale digit reference candidate : ℕ) : ℕ :=
  addressOf t 9 (contextPosition t deleted scale digit reference) candidate

theorem addressOf_bound (t : Input) {k d r i : ℕ}
    (hr : r < (t.length+2)^k) (hi : i < (t.length+2)^d) :
    addressOf t d r i < (t.length+2)^(k+d) := by
  simpa only [addressOf, Query.requestAddress, Nat.mod_eq_of_lt hr] using
    Query.requestAddress_lt (degree := k) (request := r) hi

theorem operandWidth_bound {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    let t := operandTape factors divisor
    t.length.log2+1+r*w+1 < (t.length+2)^2 := by
  let t := operandTape factors divisor
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have log := Nat.log2_le_self t.length
  change t.length.log2+1+r*w+1 < _
  nlinarith

theorem dividendPosition_bound {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    dividendPosition t deleted scale < (t.length+2)^2 := by
  let t := operandTape factors divisor
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have hd' : deleted < t.length+2 := by omega
  have hs' : scale < t.length+2 := by change scale ≤ t.length at hs; omega
  have h := addressOf_bound (k := 1) (d := 1) t (by simpa using hd') (by simpa using hs')
  simpa [addressOf, dividendPosition] using h

def digitOfContext : Query := packedRequest 4 2

def referenceOfContext : Query := packedOffset 4 2

def digitFromContext : Query := .reindex (packedOffset 2 2) digitOfContext

theorem contextPosition_fields {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit ref : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hr : ref < (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    let p := contextPosition t deleted scale digit ref
    p < (t.length+2)^6 ∧ digitOfContext.eval t p = digitPosition t deleted scale digit ∧
      referenceOfContext.eval t p = ref ∧ digitFromContext.eval t p = digit := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let p := contextPosition t deleted scale digit ref
  have bound : W+1 < (t.length+2)^2 := operandWidth_bound factors divisor
  have fit0 := dividendPosition_bound factors divisor deleted scale hd hs
  have digitFit : digit < (t.length+2)^2 := by change digit ≤ W at hb; omega
  have refFit : ref < (t.length+2)^2 := by change ref < W at hr; omega
  have fit1 : digitPosition t deleted scale digit < (t.length+2)^4 :=
    addressOf_bound t fit0 digitFit
  have fit2 : p < (t.length+2)^6 := addressOf_bound t fit1 refFit
  obtain ⟨rq, rf⟩ := packedSplit_eval 4 2 t _ ref fit1 refFit
  obtain ⟨_, bt⟩ := packedSplit_eval 2 2 t _ digit fit0 digitFit
  refine ⟨fit2, rq, rf, ?_⟩
  change (packedOffset 2 2).eval t (digitOfContext.eval t p) = digit
  rw [show digitOfContext.eval t p = _ from rq]
  exact bt

private def radix (d : ℕ) : Query := packAddress d (smallConstant 1) (smallConstant 0)

private theorem radix_eval (d : ℕ) (t : Input) (i : ℕ) :
    (radix d).eval t i = (t.length+2)^d := by
  rw [radix, packAddress_eval, smallConstant_eval _ _ _ (by decide), smallConstant_eval _ _ _ (by decide)]
  simp [addressOf]

def extensionCount : Query := .reindex operandReferencePrime referenceOfContext

def trialContext : Query := packedRequest 6 9

def trialCoordinate : Query := packedOffset 6 9

private def trialDigit : Query := .reindex digitFromContext trialContext

@[no_expose] def trialRowCount : Query :=
  .arithAt .add (smallConstant 1) (.arithAt .mul trialDigit operandWidth)

def trialPrecision (t : Input) (n : ℕ) : ℕ := (8*(t.length+2)+1)*n

@[no_expose] def trialPrecisionQuery : Query :=
  .arithAt .mul (.arithAt .add (.arithAt .mul (smallConstant 8) (radix 1)) (smallConstant 1))
    trialRowCount

@[no_expose] def trialWidth : Query :=
  .arithAt .add (radix 9) (.arithAt .add trialPrecisionQuery (.arithAt .add trialRowCount (smallConstant 2)))

def rowTrial : Query := packedRequest 15 trialRowCount.outputDegree

def rowIndex : Query := packedOffset 15 trialRowCount.outputDegree

def rowContext : Query := .reindex trialContext rowTrial

def rowDigit : Query := .reindex digitFromContext rowContext

def rowReference : Query := .reindex referenceOfContext rowContext

def rowCandidate : Query := .reindex trialCoordinate rowTrial

private def zeroTag : Query := .arithAt .less rowIndex (smallConstant 1)

def trialCofactorAddress : Query :=
  packAddress 4 (packAddress 2 rowDigit rowReference) rowIndex

def trialPrime : Query :=
  .reindex augmentedPrime trialCofactorAddress

def trialNumeratorAddress : Query :=
  packAddress 9 (.reindex digitOfContext rowContext) trialPrime

@[no_expose] def trialObservation (numerator : Query) : Query :=
  .arithAt .add (.arithAt .mul zeroTag rowCandidate)
    (.arithAt .mul (.arithAt .sub (smallConstant 1) zeroTag)
      (.reindex numerator trialNumeratorAddress))

def trialCoefficient (numerator cofactor : Query) : Query :=
  coefficientAt (15+trialRowCount.outputDegree) trialPrime (trialObservation numerator)
    (.reindex cofactor trialCofactorAddress)

@[no_expose] def candidateTape (numerator cofactor : Query) : Transducer :=
  pairTape 15 trialRowCount trialPrecisionQuery trialWidth trialPrime
    (trialCoefficient numerator cofactor)

@[no_expose] def benchmarkTape : Transducer :=
  pairTape 15 trialRowCount trialPrecisionQuery trialWidth trialPrime zeroTag

theorem trialMetadata_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hc : candidate < ((operandTape factors divisor).length+2)^9) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let ctx := contextPosition t deleted scale digit ref.val
    let s := candidatePosition t deleted scale digit ref.val candidate
    s < (t.length+2)^15 ∧ extensionCount.eval t ctx = auxiliaryPrime 0 W ref ∧
      trialRowCount.eval t s = digit*W+1 ∧
      trialPrecisionQuery.eval t s = trialPrecision t (digit*W+1) ∧
      trialWidth.eval t s = (t.length+2)^9+trialPrecision t (digit*W+1)+(digit*W+1+2) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let ctx := contextPosition t deleted scale digit ref.val
  let s := candidatePosition t deleted scale digit ref.val candidate
  obtain ⟨ctxFits, _, refVal, bitVal⟩ :=
    contextPosition_fields factors divisor deleted scale digit ref.val hd hs hb ref.isLt
  obtain ⟨rq, _⟩ := packedSplit_eval 6 9 t ctx candidate ctxFits hc
  have rows : trialRowCount.eval t s = digit*W+1 := by
    change (smallConstant 1).eval t s + digitFromContext.eval t (trialContext.eval t s) *
      operandWidth.eval t s = _
    rw [smallConstant_eval _ _ _ (by decide), show trialContext.eval t s = ctx from rq, bitVal,
      show operandWidth.eval t s = W from operandWidth_eval factors divisor s, Nat.add_comm]
  have prec : trialPrecisionQuery.eval t s = trialPrecision t (digit*W+1) := by
    change ((smallConstant 8).eval t s*(radix 1).eval t s+(smallConstant 1).eval t s) *
      trialRowCount.eval t s = _
    rw [smallConstant_eval _ _ _ (by decide), smallConstant_eval _ _ _ (by decide), radix_eval, pow_one, rows]
    rfl
  refine ⟨addressOf_bound t ctxFits hc, ?_, rows, prec, ?_⟩
  · change operandReferencePrime.eval t (referenceOfContext.eval t ctx) = _
    rw [refVal]
    exact operandReferencePrime_eval factors divisor ref
  · change (radix 9).eval t s + (trialPrecisionQuery.eval t s +
      (trialRowCount.eval t s + (smallConstant 2).eval t s)) = _
    rw [radix_eval, prec, rows, smallConstant_eval _ _ _ (by decide)]
    rw [← Nat.add_assoc]

private theorem trialRow_fields {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate j : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hc : candidate < ((operandTape factors divisor).length+2)^9)
    (hj : j < digit*((operandTape factors divisor).length.log2+1+r*w)+1) :
    let t := operandTape factors divisor
    let s := candidatePosition t deleted scale digit ref.val candidate
    let pos := addressOf t trialRowCount.outputDegree s j
    rowDigit.eval t pos = digit ∧ rowReference.eval t pos = ref.val ∧
      rowIndex.eval t pos = j ∧ rowCandidate.eval t pos = candidate ∧
      rowContext.eval t pos = contextPosition t deleted scale digit ref.val ∧
      zeroTag.eval t pos = (if j = 0 then 1 else 0) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let ctx := contextPosition t deleted scale digit ref.val
  let s := candidatePosition t deleted scale digit ref.val candidate
  let pos := addressOf t trialRowCount.outputDegree s j
  obtain ⟨ct, _, refVal, bitVal⟩ :=
    contextPosition_fields factors divisor deleted scale digit ref.val hd hs hb ref.isLt
  obtain ⟨sFit, _, count, _, _⟩ := trialMetadata_eval factors divisor deleted scale digit ref candidate hd hs hb hc
  have jf : j < (t.length+2)^trialRowCount.outputDegree :=
    (hj.trans_eq count.symm).trans (trialRowCount.eval_lt t s)
  obtain ⟨outer, inner⟩ := packedSplit_eval 15 trialRowCount.outputDegree t s j sFit jf
  obtain ⟨tr, cc⟩ := packedSplit_eval 6 9 t ctx candidate ct hc
  have context : rowContext.eval t pos = ctx := by
    change trialContext.eval t (rowTrial.eval t pos) = _
    rw [show rowTrial.eval t pos = s from outer]
    exact tr
  have digitV : rowDigit.eval t pos = digit := by
    change digitFromContext.eval t (rowContext.eval t pos) = _
    rw [context, bitVal]
  have refV : rowReference.eval t pos = ref.val := by
    change referenceOfContext.eval t (rowContext.eval t pos) = _
    rw [context, refVal]
  have candV : rowCandidate.eval t pos = candidate := by
    change trialCoordinate.eval t (rowTrial.eval t pos) = _
    rw [show rowTrial.eval t pos = s from outer]
    exact cc
  have idx : rowIndex.eval t pos = j := inner
  have zero : zeroTag.eval t pos = if j = 0 then 1 else 0 := by
    change (if rowIndex.eval t pos < (smallConstant 1).eval t pos then 1 else 0) = _
    rw [idx, smallConstant_eval _ _ _ (by decide)]
    simp only [Nat.lt_one_iff]
  exact ⟨digitV, refV, idx, candV, context, zero⟩

theorem trialCofactorAddress_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hc : candidate < ((operandTape factors divisor).length+2)^9)
    (i : Fin (digit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    let s := candidatePosition t deleted scale digit ref.val candidate
    trialCofactorAddress.eval t (addressOf t trialRowCount.outputDegree s i.val) =
      cofactorPosition t digit ref.val i.val := by
  let t := operandTape factors divisor
  let s := candidatePosition t deleted scale digit ref.val candidate
  let pos := addressOf t trialRowCount.outputDegree s i.val
  obtain ⟨di, re, ix, _, _, _⟩ :=
    trialRow_fields factors divisor deleted scale digit ref candidate i.val hd hs hb hc i.isLt
  change (packAddress 4 (packAddress 2 rowDigit rowReference) rowIndex).eval t pos = _
  rw [packAddress_eval, packAddress_eval, di, re, ix]
  rfl

theorem trialPrime_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hc : candidate < ((operandTape factors divisor).length+2)^9)
    (i : Fin (digit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let s := candidatePosition t deleted scale digit ref.val candidate
    trialPrime.eval t (addressOf t trialRowCount.outputDegree s i.val) =
      augmentedBasis digit W ref i := by
  dsimp only
  rw [show trialPrime = .reindex augmentedPrime trialCofactorAddress from rfl, Query.eval,
    trialCofactorAddress_eval factors divisor deleted scale digit ref candidate hd hs hb hc i]
  exact augmentedPrime_eval factors divisor digit hb ref i

theorem auxiliaryBound_fit {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (digit : ℕ) (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    primePoolBound 0 ((digit+1)*W) ≤ (t.length+2)^8 := by
  let t := operandTape factors divisor
  let B := t.length+2
  let W := t.length.log2+1+r*w
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have log := Nat.log2_le_self t.length
  have width : W+1 ≤ 2*B := by dsimp [W, B]; omega
  have count : (digit+1)*W ≤ (2*B)*(2*B) := by
    change digit ≤ W at hb
    exact Nat.mul_le_mul (by omega) (by omega)
  have baseSq : 25 ≤ B^2 := by
    exact Nat.pow_le_pow_left (show 5 ≤ B by dsimp [B]; omega) 2
  have rhs : 25*B^2 ≤ B^4 := by
    rw [show B^4 = B^2*B^2 by ring]
    exact Nat.mul_le_mul_right _ baseSq
  have bound : 2*((digit+1)*W+2) ≤ B^4 := by
    have cb : (digit+1)*W ≤ 4*B^2 := by
      calc
        _ ≤ _ := count
        _ = _ := by ring
    omega
  change primePoolBound 0 ((digit+1)*W) ≤ B^8
  calc
    _ = (2*((digit+1)*W+2))^2 := by unfold primePoolBound; ring
    _ ≤ (B^4)^2 := Nat.pow_le_pow_left bound 2
    _ = _ := by rw [← Nat.pow_mul]

theorem trialPrime_bound {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (i : Fin (digit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let W := (operandTape factors divisor).length.log2+1+r*w
    augmentedBasis digit W ref i ≤ primePoolBound 0 ((digit+1)*W) := by
  dsimp only
  rw [augmentedBasis_row]
  exact (auxiliaryPrime_bounds _ _ _).2.1

theorem trialPrecision_enough {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let n := digit*W+1
    n*product (augmentedBasis digit W ref) < 2^(trialPrecision t n) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let n := digit*W+1
  let q := augmentedBasis digit W ref
  have small (i : Fin n) : q i ≤ 2^(8*(t.length+2)) := by
    calc
      _ ≤ primePoolBound 0 ((digit+1)*W) := trialPrime_bound factors divisor digit ref i
      _ ≤ (t.length+2)^8 := auxiliaryBound_fit factors divisor digit hb
      _ ≤ (2^(t.length+2))^8 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm (t.length+2) 8]
  change n*product q < 2^((8*(t.length+2)+1)*n)
  rw [Nat.add_mul (8*(t.length+2)) 1 n, Nat.one_mul]
  exact dyadic_precision q small

theorem trialNumeratorAddress_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (hc : candidate < ((operandTape factors divisor).length+2)^9)
    (i : Fin (digit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let s := candidatePosition t deleted scale digit ref.val candidate
    trialNumeratorAddress.eval t (addressOf t trialRowCount.outputDegree s i.val) =
      addressOf t 9 (digitPosition t deleted scale digit) (augmentedBasis digit W ref i) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let s := candidatePosition t deleted scale digit ref.val candidate
  let pos := addressOf t trialRowCount.outputDegree s i.val
  let ctx := contextPosition t deleted scale digit ref.val
  obtain ⟨_, _, _, _, co, _⟩ :=
    trialRow_fields factors divisor deleted scale digit ref candidate i.val hd hs hb hc i.isLt
  obtain ⟨_, dp, _, _⟩ :=
    contextPosition_fields factors divisor deleted scale digit ref.val hd hs hb ref.isLt
  change (packAddress 9 (.reindex digitOfContext rowContext) trialPrime).eval t pos = _
  rw [packAddress_eval, trialPrime_eval factors divisor deleted scale digit ref candidate hd hs hb hc i]
  change addressOf t 9 (digitOfContext.eval t (rowContext.eval t pos)) _ = _
  rw [co, dp]

/-- Assemble both coefficient producers. The only missing producer here
is a short observation of the lifted numerator at each old prime. -/
theorem candidateTapes_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit Y : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (candidate : Fin (auxiliaryPrime 0 _ ref))
    (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (numerator : Query)
    (observed : ∀ i : Fin (digit*((operandTape factors divisor).length.log2+1+r*w)),
      let t := operandTape factors divisor
      let W := t.length.log2+1+r*w
      let p := denominatorBasis digit W i
      numerator.eval t (addressOf t 9 (digitPosition t deleted scale digit) p) = Y%p) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let s := candidatePosition t deleted scale digit ref.val candidate.val
    let n := digit*W+1
    let q := augmentedBasis digit W ref
    let u := coefficients q (augmentedBasis_pairwise digit W ref)
      (Fin.cases candidate.val (fun i => Y%denominatorBasis digit W i))
    indexedOutput 15 (candidateTape numerator augmentedShortCofactor) t s =
      coefficientTape (trialPrecision t n) (coefficientRows q u) ∧
    indexedOutput 15 benchmarkTape t s =
      coefficientTape (trialPrecision t n) (coefficientRows q (Fin.cases 1 (fun _ => 0))) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let c := candidate.val
  let p := auxiliaryPrime 0 W ref
  let s := candidatePosition t deleted scale digit ref.val c
  let n := digit*W+1
  let q := augmentedBasis digit W ref
  let pair := augmentedBasis_pairwise digit W ref
  let obs : Fin n → ℕ := Fin.cases c (fun i => Y%denominatorBasis digit W i)
  let u := coefficients q pair obs
  let v : Fin n → ℕ := Fin.cases 1 (fun _ => 0)
  let d := trialPrecision t n
  have primeBound := auxiliaryBound_fit factors divisor digit hb
  have qBound (i : Fin n) : q i ≤ (t.length+2)^8 :=
    (trialPrime_bound factors divisor digit ref i).trans primeBound
  have cFit : c < (t.length+2)^9 := by
    have cp : c < q 0 := candidate.isLt
    exact (cp.trans_le (qBound 0)).trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨sFit, _, count, prec, width⟩ :=
    trialMetadata_eval factors divisor deleted scale digit ref c hd hs hb cFit
  have primeEval (i : Fin n) :
      trialPrime.eval t (addressOf t trialRowCount.outputDegree s i.val) = q i :=
    trialPrime_eval factors divisor deleted scale digit ref c hd hs hb cFit i
  have tag (i : Fin n) :
      zeroTag.eval t (addressOf t trialRowCount.outputDegree s i.val) = v i := by
    have h := (trialRow_fields factors divisor deleted scale digit ref c i.val hd hs hb cFit i.isLt).2.2.2.2.2
    change zeroTag.eval t (addressOf t trialRowCount.outputDegree s i.val) = _ at h
    rw [h]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [v]
  have obsBound (i : Fin n) : obs i < q i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact candidate.isLt
    · exact Nat.mod_lt _ (augmentedBasis_positive digit W ref j.succ)
  have obsEval (i : Fin n) :
      (trialObservation numerator).eval t (addressOf t trialRowCount.outputDegree s i.val) =
        obs i := by
    let j := addressOf t trialRowCount.outputDegree s i.val
    have cand := (trialRow_fields factors divisor deleted scale digit ref c i.val hd hs hb cFit i.isLt).2.2.2.1
    change zeroTag.eval t j * rowCandidate.eval t j + ((smallConstant 1).eval t j-zeroTag.eval t j)*
      numerator.eval t (trialNumeratorAddress.eval t j) = _
    rw [show zeroTag.eval t j = _ from tag i, show rowCandidate.eval t j = _ from cand,
      smallConstant_eval _ _ _ (by decide)]
    dsimp only [j]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [v, obs]
    · have addr := trialNumeratorAddress_eval factors divisor deleted scale digit ref c hd hs hb cFit i.succ
      simp only [v, obs, Fin.cases_succ, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
      dsimp only at addr
      rw [addr]
      exact observed i
  have co (i : Fin n) :
      (Query.reindex augmentedShortCofactor trialCofactorAddress).eval t
        (addressOf t trialRowCount.outputDegree s i.val) = cofactor q i % q i := by
    rw [Query.eval, trialCofactorAddress_eval factors divisor deleted scale digit ref c hd hs hb cFit i]
    exact augmentedShortCofactor_eval factors divisor digit hb ref i
  have coeff (i : Fin n) :
      (trialCoefficient numerator augmentedShortCofactor).eval t
        (addressOf t trialRowCount.outputDegree s i.val) = u i := by
    have rowFit : i.val < (t.length+2)^trialRowCount.outputDegree :=
      (i.isLt.trans_eq count.symm).trans (trialRowCount.eval_lt t s)
    have h := coefficientAt_eval (15+trialRowCount.outputDegree) trialPrime (trialObservation numerator)
      (.reindex augmentedShortCofactor trialCofactorAddress) t _ (q i) (obs i) (cofactor q i)
      (addressOf_bound t sFit rowFit) (augmentedBasis_positive _ _ _ _)
      (maskCRTWeight_coprime q pair i) (primeEval i)
      ((obsEval i).trans (Nat.mod_eq_of_lt (obsBound i)).symm) (co i)
    rw [trialCoefficient, h, Nat.mod_eq_of_lt (obsBound i)]
    rfl
  have countFit : n+1 < trialWidth.eval t s := by rw [width]; change n+1 < (t.length+2)^9+d+(n+2); omega
  have precFit : d < trialWidth.eval t s := by rw [width]; change d < (t.length+2)^9+d+(n+2); omega
  have primeFit (i : Fin n) : q i < trialWidth.eval t s := by
    have h := qBound i
    have pow : (t.length+2)^8 ≤ (t.length+2)^9 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [width]
    change q i < (t.length+2)^9+d+(n+2)
    exact (h.trans pow).trans_lt (by omega)
  have uFit (i : Fin n) : u i < q i :=
    (maskCRTTable_modEq _ _ _ _ (augmentedBasis_positive digit W ref i)).1
  have vFit (i : Fin n) : v i < trialWidth.eval t s := by
    have h : v i ≤ 1 := by refine Fin.cases ?_ (fun j => ?_) i <;> simp [v]
    omega
  exact ⟨pairTape_output _ _ _ _ _ _ _ _ _ sFit q u count prec countFit precFit primeEval coeff
      (fun i => ⟨primeFit i, (uFit i).trans (primeFit i)⟩),
    pairTape_output _ _ _ _ _ _ _ _ _ sFit q v count prec countFit precFit primeEval tag
      (fun i => ⟨primeFit i, vFit i⟩)⟩

end DepthReduction.Uniform.ShorProductTrialSource
