module

public import DepthReduction.Uniform.ShorWideMultiplyStream
public import DepthReduction.Uniform.ShorWideDivision
public import DepthReduction.Uniform.ShorWideStream
public import DepthReduction.Uniform.ShorProductReciprocalNormalization
public import DepthReduction.Uniform.ShorWideSubtractStreamSigned

/-! # Source-local binary streams for wide quotient and remainder correction -/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideDivisionSource

open ShorWideArithmetic ShorWideBatch ShorWideStream
open ShorWideSubtractStream ShorWideMultiplyStream ShorProductReciprocalNormalization
open ShorProductBitSource ShorProductTrialSource ShorProductCoefficientBasis
open ShorProductCandidateTape (smallConstant smallConstant_eval reindexTape reindexTape_output)
open ShorProductCoefficientStream ShorProductExtensionPacking ShorRemainderRows

private def zero : Query := smallConstant 0

private def ambientWidth : Query := .reindex gridLength zero

private theorem ambientWidth_eval (t : Input) (r : ℕ) : ambientWidth.eval t r = gridSize t := by
  change gridLength.eval t (zero.eval t r) = _
  rw [show zero.eval t r = 0 from smallConstant_eval _ _ _ (by decide), gridLength_eval]

private def contextFree (m : Transducer) : Transducer := reindexTape 2 m zero

private theorem contextFree_output (m : Transducer) (t : Input) (r : ℕ)
    (hr : r < (t.length+2)^2) :
    indexedOutput 2 (contextFree m) t r = m.output t := by
  rw [contextFree, reindexTape_output 2 0 m zero t r 0 hr (by simp)
    (smallConstant_eval _ _ _ (by decide))]
  simp [indexedOutput, Transducer.output, Query.requestAddress]

private theorem word_read {n : ℕ} (x : BitVec n) (i : ℕ) :
    (wordInput x []).read i = x.toNat.testBit i := by
  by_cases h : i < n
  · exact wordInput_read x [] ⟨i,h⟩
  · have h' : ¬ i < (wordInput x []).length := by simpa [wordInput_length] using h
    rw [Input.read, dite_eq_right h']
    symm
    exact Nat.testBit_eq_false_of_lt
      (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))

private theorem word_eq (a : Input) (w N : ℕ) (len : a.length = w)
    (bits : ∀ i < w, a.read i = N.testBit i) :
    a = wordInput (BitVec.ofNat w N) [] := by
  have len' : (wordInput (BitVec.ofNat w N) []).length = w := by
    rw [wordInput_length]; rfl
  apply Input.eq_of_read (len.trans len'.symm)
  intro i
  by_cases h : i < w
  · rw [bits i h, word_read]
    change N.testBit i = (BitVec.ofNat w N).getLsbD i
    simp only [BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read, dite_eq_right (by rwa [len'])]

private theorem pad_output (source : Transducer) (t : Input) (req N : ℕ)
    (valid : req < (t.length+2)^2)
    (bits : ∀ i, (indexedOutput 2 source t req).read i = N.testBit i) :
    indexedOutput 2 (indexedWindow 2 source zero ambientWidth) t req =
      wordInput (BitVec.ofNat (gridSize t) N) [] := by
  rw [indexedWindow_output _ _ _ _ _ _ valid, ambientWidth_eval]
  apply word_eq _ _ _ rfl
  intro i h
  rw [Input.read, dite_eq_left h]
  change (indexedOutput 2 source t req).read (zero.eval t req+i) = _
  rw [show zero.eval t req = 0 from smallConstant_eval _ _ _ (by decide), Nat.zero_add, bits]

private def dividendWord : Transducer := indexedWindow 2 productWordAt zero ambientWidth

private def divisorWord : Transducer := indexedWindow 2 (contextFree divisorTape) zero ambientWidth

private theorem dividendWord_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    indexedOutput 2 dividendWord t (dividendPosition t deleted scale) =
      wordInput (BitVec.ofNat (gridSize t) X) [] := by
  let t := operandTape factors divisor
  let X := scale*∏ i, selectedFactors factors deleted i
  let W := t.length.log2+1+r*w
  let req := dividendPosition t deleted scale
  have valid := dividendPosition_bound factors divisor deleted scale hd hs
  have exactWord := productWordAt_output factors divisor deleted scale hd hs
  have small : X < 2^W := scaledProduct_bound factors divisor deleted scale hs
  apply pad_output _ _ _ _ valid
  intro i
  change (indexedOutput 2 productWordAt t req).read i = _
  rw [exactWord]
  by_cases h : i < W
  · rw [Input.read, dite_eq_left h]
  · rw [Input.read, dite_eq_right h]
    symm
    exact Nat.testBit_eq_false_of_lt (small.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))

private theorem divisorWord_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (req : ℕ) (valid : req < ((operandTape factors divisor).length+2)^2) :
    let t := operandTape factors divisor
    indexedOutput 2 divisorWord t req = wordInput (BitVec.ofNat (gridSize t) divisor.toNat) [] := by
  let t := operandTape factors divisor
  apply pad_output _ _ _ _ valid
  intro i
  rw [contextFree_output _ _ _ valid, divisorTape_output factors divisor]
  simpa only [wordInput, List.append_nil] using word_read divisor i

/-- Subtract the tentative quotient's product, then test and subtract
one divisor. The same source request drives every intermediate stream. -/
@[no_expose] def unsignedCorrection (tentative : Transducer) : Transducer :=
  let pair := indexedJoin 2 tentative divisorWord
  let qn := indexedWindow 2 (indexedComp 2 multiplyWords pair) zero ambientWidth
  let diff := indexedComp 2 differenceWord (indexedJoin 2 dividendWord qn)
  let trial := indexedJoin 2 diff divisorWord
  let take := Query.pullbackAt 2 compare trial.lengthQuery trial.bitQuery
  indexedChoice 2 ambientWidth take (indexedComp 2 differenceWord trial) diff

theorem unsignedCorrection_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (positive : 0 < divisor.toNat) (tentative : Transducer)
    (tape : let t := operandTape factors divisor
            let X := scale*∏ i, selectedFactors factors deleted i
            let W := t.length.log2+1+r*w
            indexedOutput 2 tentative t (dividendPosition t deleted scale) =
              wordInput (BitVec.ofNat (gridSize t) (approximateQuotient X divisor.toNat W)) []) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    indexedOutput 2 (unsignedCorrection tentative) t (dividendPosition t deleted scale) =
      wordInput (BitVec.ofNat (gridSize t) (X%divisor.toNat)) [] := by
  let t := operandTape factors divisor
  let X := scale*∏ i, selectedFactors factors deleted i
  let W := t.length.log2+1+r*w
  let K := gridSize t
  let N := divisor.toNat
  let Q := approximateQuotient X N W
  let D := X-Q*N
  let req := dividendPosition t deleted scale
  let word := fun n => BitVec.ofNat K n
  let pair := indexedJoin 2 tentative divisorWord
  let product := indexedComp 2 multiplyWords pair
  let qn := indexedWindow 2 product zero ambientWidth
  let diff := indexedComp 2 differenceWord (indexedJoin 2 dividendWord qn)
  let trial := indexedJoin 2 diff divisorWord
  let take := Query.pullbackAt 2 compare trial.lengthQuery trial.bitQuery
  let second := indexedComp 2 differenceWord trial
  have valid := dividendPosition_bound factors divisor deleted scale hd hs
  have XBound : X < 2^W := scaledProduct_bound factors divisor deleted scale hs
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have WB := operandWidth_bound factors divisor
  have pow : (t.length+2)^2 ≤ K := Nat.pow_le_pow_right (by omega) (by decide)
  have WK : W ≤ K := by change W+1 < (t.length+2)^2 at WB; omega
  have bK : b ≤ K := by
    have p : t.length+2 ≤ (t.length+2)^2 := by nlinarith
    omega
  have XK : X < 2^K := XBound.trans_le (Nat.pow_le_pow_right (by decide) WK)
  have NK : N < 2^K := divisor.isLt.trans_le (Nat.pow_le_pow_right (by decide) bK)
  have ⟨qN, _, corrected⟩ := tentativeDifference_mod X N W positive XBound
  have qBound : Q ≤ X := (Nat.le_mul_of_pos_right _ positive).trans qN
  have val (z : ℕ) (hz : z < 2^K) : (word z).toNat = z := Nat.mod_eq_of_lt hz
  have dK : D < 2^K := (Nat.sub_le _ _).trans_lt XK
  have vX := val X XK
  have vN := val N NK
  have vQ := val Q (qBound.trans_lt XK)
  have vP := val (Q*N) (qN.trans_lt XK)
  have vD := val D dK
  have left : indexedOutput 2 dividendWord t req = wordInput (word X) [] :=
    dividendWord_output factors divisor deleted scale hd hs
  have right : indexedOutput 2 divisorWord t req = wordInput (word N) [] :=
    divisorWord_output factors divisor req valid
  have pairEval : indexedOutput 2 pair t req = pairTape (word Q) (word N) := by
    rw [indexedJoin_output _ _ _ _ _ valid, tape, right]
    rfl
  have productRead (j : ℕ) : (indexedOutput 2 product t req).read j = (Q*N).testBit j := by
    rw [indexedComp_output _ _ _ _ _ valid, pairEval, multiplyWords_read, vQ, vN]
  have prodWord : indexedOutput 2 qn t req = wordInput (word (Q*N)) [] :=
    pad_output _ _ _ _ valid productRead
  have diffEval : indexedOutput 2 diff t req = wordInput (word D) [] := by
    rw [indexedComp_output _ _ _ _ _ valid, indexedJoin_output _ _ _ _ _ valid, left, prodWord]
    change differenceWord.output (pairTape (word X) (word (Q*N))) = _
    rw [differenceWord_output, vX, vP]
  have trialEval : indexedOutput 2 trial t req = pairTape (word D) (word N) := by
    rw [indexedJoin_output _ _ _ _ _ valid, diffEval, right]
    rfl
  have secondEval : indexedOutput 2 second t req = wordInput (word (D-N)) [] := by
    rw [indexedComp_output _ _ _ _ _ valid, trialEval, differenceWord_output, vD, vN]
  have flag : take.eval t req = (decide (N ≤ D)).toNat := by
    change compare.eval (indexedOutput 2 trial t req) 0 = _
    rw [trialEval, compare_value, vD, vN]
  have secondW : (indexedOutput 2 second t req).length = ambientWidth.eval t req := by
    rw [secondEval, wordInput_length, ambientWidth_eval]
    rfl
  have diffW : (indexedOutput 2 diff t req).length = ambientWidth.eval t req := by
    rw [diffEval, wordInput_length, ambientWidth_eval]
    rfl
  change indexedOutput 2 (indexedChoice 2 ambientWidth take second diff) t req = _
  rw [indexedChoice_output _ _ _ _ _ _ _ valid _ flag secondW diffW, secondEval, diffEval]
  change (if N ≤ D then D-N else D) = X%N at corrected
  by_cases h : N ≤ D
  · have rem : D-N = X%N := by simpa only [h, ite_true] using corrected
    simp only [decide_eq_true h, ite_true, rem]
    rfl
  · have rem : D = X%N := by simpa only [h, ite_false] using corrected
    rw [ite_eq_right (show ¬ decide (N ≤ D) = true by simp [h]), rem]

private def reciprocalShift : Query :=
  .arithAt .mul (.reindex normalWidth zero) (.arithAt .add operandWidth (smallConstant 1))

/-- Multiply by the reciprocal series, then drop its fixed-point
fraction bits to obtain the tentative quotient. -/
@[no_expose] def tentativeQuotient (reciprocal : Transducer) : Transducer :=
  let s := indexedWindow 2 (contextFree reciprocal) zero ambientWidth
  let prod := indexedComp 2 multiplyWords (indexedJoin 2 dividendWord s)
  indexedWindow 2 prod reciprocalShift ambientWidth

theorem tentativeQuotient_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (positive : 0 < divisor.toNat) (reciprocal : Transducer)
    (series : let t := operandTape factors divisor
              let s := divisor.toNat.log2+1
              let W := t.length.log2+1+r*w
              reciprocal.output t = (⟨s*(W+1), fun i =>
                (scaledReciprocal (2^s) (2^s-divisor.toNat) (W+1)).testBit i.val⟩ : Input)) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    let W := t.length.log2+1+r*w
    indexedOutput 2 (tentativeQuotient reciprocal) t (dividendPosition t deleted scale) =
      wordInput (BitVec.ofNat (gridSize t) (approximateQuotient X divisor.toNat W)) [] := by
  let t := operandTape factors divisor
  let X := scale*∏ i, selectedFactors factors deleted i
  let W := t.length.log2+1+r*w
  let K := gridSize t
  let N := divisor.toNat
  let s := N.log2+1
  let steps := W+1
  let T := s*steps
  let S := scaledReciprocal (2^s) (2^s-N) steps
  let req := dividendPosition t deleted scale
  let word := fun n => BitVec.ofNat K n
  let seriesPad := indexedWindow 2 (contextFree reciprocal) zero ambientWidth
  let prod := indexedComp 2 multiplyWords (indexedJoin 2 dividendWord seriesPad)
  have valid := dividendPosition_bound factors divisor deleted scale hd hs
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have sFit : s ≤ b := by
    by_contra! h
    have lead : 2^N.log2 ≤ N := Nat.log2_self_le (by omega)
    have bound : 2^b ≤ 2^N.log2 := Nat.pow_le_pow_right (by decide) (by dsimp [s] at h; omega)
    exact (not_le_of_gt divisor.isLt) (bound.trans lead)
  have wBound : W+1 < (t.length+2)^2 := operandWidth_bound factors divisor
  have TK : T ≤ K := by
    change s*steps ≤ (t.length+2)^4
    have p : s ≤ t.length+2 := by omega
    calc
      s*steps ≤ (t.length+2)*(t.length+2)^2 :=
        Nat.mul_le_mul p wBound.le
      _ = (t.length+2)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have WK : W ≤ K := by
    have h : (t.length+2)^2 ≤ K := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have base : N < 2^s := Nat.lt_log2_self
  have seriesSmall : S < 2^T := by
    have seriesEq := scaledReciprocal_exact N (2^s-N) steps
    rw [show N+(2^s-N) = 2^s by omega] at seriesEq
    change N*S+(2^s-N)^steps = _ at seriesEq
    have pos : 0 < (2^s-N)^steps := Nat.pow_pos (by omega)
    have less : S ≤ N*S := Nat.le_mul_of_pos_left _ positive
    rw [Nat.pow_mul]
    omega
  have seriesEval : indexedOutput 2 seriesPad t req = wordInput (word S) [] := by
    apply pad_output _ _ _ _ valid
    intro i
    rw [contextFree_output _ _ _ valid, series]
    by_cases h : i < T
    · rw [Input.read, dite_eq_left h]
    · rw [Input.read, dite_eq_right h]
      exact (Nat.testBit_eq_false_of_lt (seriesSmall.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))).symm
  have xEval : indexedOutput 2 dividendWord t req = wordInput (word X) [] :=
    dividendWord_output factors divisor deleted scale hd hs
  have prodRead (i : ℕ) : (indexedOutput 2 prod t req).read i = (X*S).testBit i := by
    rw [indexedComp_output _ _ _ _ _ valid, indexedJoin_output _ _ _ _ _ valid, xEval, seriesEval]
    change (multiplyWords.output (pairTape (word X) (word S))).read i = _
    rw [multiplyWords_read]
    have hX : X < 2^K := (scaledProduct_bound factors divisor deleted scale hs).trans_le
      (Nat.pow_le_pow_right (by decide) WK)
    have hS : S < 2^K := seriesSmall.trans_le (Nat.pow_le_pow_right (by decide) TK)
    change ((X%2^K)*(S%2^K)).testBit i = _
    rw [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hS]
  have shift : reciprocalShift.eval t req = T := by
    change normalWidth.eval t (zero.eval t req) * (operandWidth.eval t req+(smallConstant 1).eval t req) = _
    rw [show zero.eval t req = 0 from smallConstant_eval _ _ _ (by decide),
      normalWidth_eval factors divisor positive, operandWidth_eval factors divisor,
      smallConstant_eval _ _ _ (by decide)]
  have quot : approximateQuotient X N W = (X*S) >>> T := by
    change X*S/(2^s)^steps = (X*S) >>> T
    rw [Nat.shiftRight_eq_div_pow]
    change X*S/(2^s)^steps = X*S/2^(s*steps)
    rw [Nat.pow_mul]
  change indexedOutput 2 (indexedWindow 2 prod reciprocalShift ambientWidth) t req = _
  rw [indexedWindow_output _ _ _ _ _ _ valid, shift, ambientWidth_eval, quot]
  apply word_eq _ _ _ rfl
  intro i h
  rw [Input.read, dite_eq_left h]
  change (indexedOutput 2 prod t req).read (T+i) = _
  rw [prodRead, Nat.testBit_shiftRight]

open ShorWideSubtractStreamSigned

private def requestWord : Query := .counter ⟨0, 4, .set 0 .position⟩
private def inputRadix : Query := .arithAt .add keepTape.lengthQuery (smallConstant 1)
private def beforeDigit : Query := .arithAt .div requestWord inputRadix
private def productRequest : Query := .arithAt .div beforeDigit (smallConstant 2)

private def dividendRequest : Query :=
  packAddress 1 (.arithAt .div productRequest inputRadix) (.arithAt .mod productRequest inputRadix)

private def localRequest : Query :=
  .arithAt .add (.arithAt .mul (.arithAt .mod requestWord inputRadix) (smallConstant 2))
    (.arithAt .mod beforeDigit (smallConstant 2))

private theorem packedDecode (a d j : ℕ) (fit : j < d) :
    (a*d+j)/d = a ∧ (a*d+j)%d = j := by
  have positive : 0 < d := by omega
  rw [Nat.mul_comm a d, Nat.add_comm (d*a), Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt fit, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit]
  exact ⟨rfl,rfl⟩

private theorem signedRequest_decode (t : Input) (deleted scale bit : ℕ) (negative : Bool)
    (hd : deleted ≤ t.length) (hs : scale ≤ t.length) (hb : bit ≤ t.length) :
    let p := requestPosition t deleted scale negative bit
    dividendRequest.eval t p = dividendPosition t deleted scale ∧
      localRequest.eval t p = signedBitPosition bit negative := by
  let p := requestPosition t deleted scale negative bit
  let d := t.length+1
  let r := deleted*d+scale
  have fit := requestPosition_lt t deleted scale bit negative hd hs hb
  have raw : requestWord.eval t p = p := by
    change p%(t.length+2)^5 = _
    exact Nat.mod_eq_of_lt (fit.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  have radix : inputRadix.eval t p = d := by
    change keepTape.lengthQuery.eval t p + (smallConstant 1).eval t p = _
    have l : keepTape.lengthQuery.eval t p = t.length := by
      change t.length%(t.length+2)^2 = _
      exact Nat.mod_eq_of_lt (by nlinarith)
    rw [l, smallConstant_eval _ _ _ (by decide)]
  have form : p = (r*2+negative.toNat)*d+bit := rfl
  obtain ⟨upper, j⟩ := packedDecode (r*2+negative.toNat) d bit (by omega)
  obtain ⟨ctx, sign⟩ := packedDecode r 2 negative.toNat (by cases negative <;> decide)
  obtain ⟨deletedVal, scaleVal⟩ := packedDecode deleted d scale (by omega)
  have top : beforeDigit.eval t p = r*2+negative.toNat := by
    change requestWord.eval t p / inputRadix.eval t p = _
    rw [raw, radix, form, upper]
  have prefixValue : productRequest.eval t p = r := by
    change beforeDigit.eval t p / (smallConstant 2).eval t p = _
    rw [top, smallConstant_eval _ _ _ (by decide), ctx]
  refine ⟨?_, ?_⟩
  · rw [dividendRequest, packAddress_eval]
    change addressOf t 1 (productRequest.eval t p/inputRadix.eval t p)
      (productRequest.eval t p%inputRadix.eval t p) = _
    rw [prefixValue, radix, show r/d = deleted from deletedVal, show r%d = scale from scaleVal]
    simp [addressOf, dividendPosition]
  · change (requestWord.eval t p%inputRadix.eval t p)*(smallConstant 2).eval t p +
      (beforeDigit.eval t p%(smallConstant 2).eval t p) = _
    rw [raw, radix, show p%d = bit by rw [form, j], top, smallConstant_eval _ _ _ (by decide), sign]
    rfl

/-- Select the unsigned remainder or its modular negation after the
source-local division stages. This query uses the public product
remainder request convention. -/
@[no_expose] def signedAfterTrial (tentative : Transducer) : Query :=
  let pair := indexedJoin 2 divisorWord (unsignedCorrection tentative)
  let signed := Query.pullbackIndexed 2 2 signedCorrectionBit pair.lengthQuery pair.bitQuery
  .reindex signed (packAddress 2 dividendRequest localRequest)

theorem signedAfterTrial_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (negative : Bool) (bit : Fin b)
    (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (positive : 0 < divisor.toNat) (tentative : Transducer)
    (tape : let t := operandTape factors divisor
            let X := scale*∏ i, selectedFactors factors deleted i
            let W := t.length.log2+1+r*w
            indexedOutput 2 tentative t (dividendPosition t deleted scale) =
              wordInput (BitVec.ofNat (gridSize t) (approximateQuotient X divisor.toNat W)) []) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    ((signedAfterTrial tentative).eval t (requestPosition t deleted scale negative bit.val)).testBit 0 =
      (signedResidue X divisor.toNat negative).testBit bit.val := by
  let t := operandTape factors divisor
  let X := scale*∏ i, selectedFactors factors deleted i
  let K := gridSize t
  let N := divisor.toNat
  let req := dividendPosition t deleted scale
  let p := requestPosition t deleted scale negative bit.val
  let u := signedBitPosition bit.val negative
  let pair := indexedJoin 2 divisorWord (unsignedCorrection tentative)
  let word := fun z => BitVec.ofNat K z
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have bnd := bit.isLt
  obtain ⟨ctx, pos⟩ := signedRequest_decode t deleted scale bit.val negative (by omega) hs (by omega)
  have valid : req < (t.length+2)^2 := dividendPosition_bound factors divisor deleted scale hd hs
  have localFit : u < (t.length+2)^2 := by
    have sign : negative.toNat ≤ 1 := by cases negative <;> decide
    change bit.val*2+negative.toNat < _
    nlinarith
  let address := addressOf t 2 req u
  have pack : address < (t.length+2)^(2+2) := addressOf_bound t valid localFit
  have code : address = Query.requestAddress 2 2 t.length req u := by
    simp [address, addressOf, Query.requestAddress, Nat.mod_eq_of_lt valid]
  obtain ⟨rq, off⟩ := Query.requestAddress_decode (degree := 2) (request := req) localFit
  rw [← code, Nat.mod_eq_of_lt valid] at rq
  rw [← code] at off
  change ((Query.pullbackIndexed 2 2 signedCorrectionBit pair.lengthQuery pair.bitQuery).eval t
    ((packAddress 2 dividendRequest localRequest).eval t p)).testBit 0 = _
  rw [packAddress_eval, ctx, pos]
  change ((Query.pullbackIndexed 2 2 signedCorrectionBit pair.lengthQuery pair.bitQuery).eval t address).testBit 0 = _
  have hit : (Query.pullbackIndexed 2 2 signedCorrectionBit pair.lengthQuery pair.bitQuery).eval t address =
      signedCorrectionBit.eval (indexedOutput 2 pair t req) u := by
    rw [Query.eval, Nat.mod_eq_of_lt pack, rq, off]
    dsimp only [indexedOutput]
    rw [Nat.mod_eq_of_lt valid]
  rw [hit, indexedJoin_output _ _ _ _ _ valid, divisorWord_output factors divisor req valid,
    unsignedCorrection_output factors divisor deleted scale hd hs positive tentative tape]
  change (signedCorrectionBit.eval (pairTape (word N) (word (X%N))) u).testBit 0 = _
  have bFit : b ≤ K := by
    change b ≤ (t.length+2)^4
    apply (show b ≤ t.length+2 by omega).trans
    exact Nat.le_self_pow (by decide) _
  have inK : N < 2^K := divisor.isLt.trans_le (Nat.pow_le_pow_right (by decide) bFit)
  have nVal : (word N).toNat = N := Nat.mod_eq_of_lt inK
  have rVal : (word (X%N)).toNat = X%N := Nat.mod_eq_of_lt ((Nat.mod_lt _ positive).trans inK)
  let j : Fin K := ⟨bit.val, bit.isLt.trans_le bFit⟩
  have res := signedResidueBit_eval (word N) (word (X%N)) X j negative (by rwa [nVal])
    (by rw [nVal, rVal])
  simpa only [nVal] using res

end DepthReduction.Uniform.ShorWideDivisionSource
