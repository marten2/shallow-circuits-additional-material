module

public import DepthReduction.Uniform.ShorProductNumeratorSource
public import DepthReduction.Uniform.ShorProductTrialSource

/-! # Reference-basis quotient coefficient tapes

The numerator and denominator are evaluated as short residues at the
reference primes. The only input interface is a query for the numerator's
canonical remainder modulo the denominator, reduced at each reference prime.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductQuotientTape

open CircuitCode SerializedScan ShorProductCandidateTape ShorProductCoefficientStream
open ShorProductCoefficientBasis ShorProductCoefficientCofactor ShorProductExtensionPacking
open ShorProductTrialSource ShorProductNumeratorSource ShorProductNumeratorSourceContext
open ShorProductDivisionResidue ShorProductHalve ShorProductExtraction ShorProductOriginalCoefficient
open ShorProductDenominatorCofactor ShorProductPrimePool ShorProductGrid ShorProductReconstruct
open ShorWideArithmetic DepthReduction.Exact.CatalyticQFT

def referencePrime : Query := .reindex operandReferencePrime referenceOfContext

private def referenceCofactor : Query := .reindex operandReferenceCofactor referenceOfContext

private def modulusAddress : Query := packAddress 9 digitOfContext referencePrime

private def numerator : Query := .reindex sourceNumerator modulusAddress

private def denominator : Query := .reindex sourceDenominator modulusAddress

/-- The reference coordinate of the rounded quotient. -/
@[no_expose] def quotientResidue (remainder : Query) : Query :=
  readRecordAt 6 quotientResidueQuery [referencePrime,numerator,remainder,denominator]

/-- Read the short shift record with the existing three
unary-field readers. The last field is the exponent of the shift. -/
private def shiftRecord (p q j : ℕ) : Input :=
  Input.ofList (putNat p ++ putNat q ++ putNat j)

private theorem shiftRecord_fields (p q j : ℕ) :
    let t := shiftRecord p q j
    contextModulus.eval t 0 = p ∧ contextDividend.eval t 0 = q ∧ contextCount.eval t 0 = j := by
  let t := shiftRecord p q j
  let cap := (t.length+2)^2
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t 0 z
  let b := (unary 0 2).run h t 0 a
  let c := (unary 0 3).run h t 0 b
  obtain ⟨a0,a1,_⟩ := unary_correct t 0 (by omega) z 0 1 (by decide) []
    (putNat q ++ putNat j) p (by simp [t,shiftRecord,List.append_assoc]) (by omega) rfl
  obtain ⟨b0,b2,bf⟩ := unary_correct t 0 (by omega) a 0 2 (by decide) (putNat p)
    (putNat j) q (by simp [t,shiftRecord,List.append_assoc]) (by omega)
    (by simpa only [List.length_nil,Nat.zero_add] using a0)
  obtain ⟨_,c3,cf⟩ := unary_correct t 0 (by omega) b 0 3 (by decide) (putNat p ++ putNat q)
    [] j (by simp [t,shiftRecord]) (by omega)
    (by simpa only [List.length_append] using b0)
  change (c 1).val = p ∧ (c 2).val = q ∧ (c 3).val = j
  exact ⟨(congrArg Fin.val ((cf 1 (by decide) (by decide)).trans
      (bf 1 (by decide) (by decide)))).trans a1,
    (congrArg Fin.val (cf 2 (by decide) (by decide))).trans b2,c3⟩

private def shiftQuery : Query := shiftedResidue contextModulus contextDividend contextCount

private theorem shiftQuery_eval (p Q j : ℕ) (positive : 0 < p) (odd : Odd p) :
    shiftQuery.eval (shiftRecord p (Q%p) j) 0 = (Q*2^j)%p := by
  obtain ⟨hp,hq,hj⟩ := shiftRecord_fields p (Q%p) j
  exact shiftedResidue_eval _ _ _ _ _ _ _ positive odd hp hq hj

/-- Shift the quotient by the requested number of bits, locally modulo
the short reference prime. -/
@[no_expose] def shiftedQuotientResidue (remainder : Query) : Query :=
  readRecordAt 6 shiftQuery [referencePrime,quotientResidue remainder,digitFromContext]

private def quotientCoefficient (observation : Query) : Query :=
  coefficientAt 6 referencePrime observation referenceCofactor

private def radix (d : ℕ) : Query := packAddress d (smallConstant 1) (smallConstant 0)

private theorem radix_eval (d : ℕ) (t : Input) (i : ℕ) :
    (radix d).eval t i = (t.length+2)^d := by
  rw [radix, packAddress_eval, smallConstant_eval _ _ _ (by decide), smallConstant_eval _ _ _ (by decide)]
  simp [addressOf]

private def precision : Query :=
  .arithAt .mul (.arithAt .add (.arithAt .mul (smallConstant 8) (radix 1)) (smallConstant 1))
    operandWidth

private def tapeWidth : Query :=
  .arithAt .add (radix 9) (.arithAt .add precision (.arithAt .add operandWidth (smallConstant 2)))

/-- Coefficient tape for the rounded quotient on the reference basis. -/
@[no_expose] def quotientTape (remainder : Query) : Transducer :=
  pairTape 4 operandWidth precision tapeWidth referencePrime
    (quotientCoefficient (quotientResidue remainder))

/-- Coefficient tape for the quotient multiplied by the binary shift. -/
@[no_expose] def shiftedTape (remainder : Query) : Transducer :=
  pairTape 4 operandWidth precision tapeWidth referencePrime
    (quotientCoefficient (shiftedQuotientResidue remainder))

private theorem tapeMetadata {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) (i : ℕ) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    operandWidth.eval t i = W ∧ precision.eval t i = referencePrecision t W ∧
      tapeWidth.eval t i = (t.length+2)^9 + (referencePrecision t W + (W+2)) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  have width : operandWidth.eval t i = W := operandWidth_eval factors divisor i
  have prec : precision.eval t i = referencePrecision t W := by
    change ((smallConstant 8).eval t i*(radix 1).eval t i+(smallConstant 1).eval t i)*
      operandWidth.eval t i = _
    rw [radix_eval,width,smallConstant_eval _ _ _ (by decide),smallConstant_eval _ _ _ (by decide)]
    simp [referencePrecision]
  refine ⟨width,prec,?_⟩
  change (radix 9).eval t i + (precision.eval t i + (operandWidth.eval t i +
    (smallConstant 2).eval t i)) = _
  rw [radix_eval,prec,width,smallConstant_eval _ _ _ (by decide)]

private theorem primeData {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let p := auxiliaryPrime 0 W i
    0 < p ∧ Odd p ∧ p ≤ primePoolBound 0 ((bit+1)*W) := by
  let W := (operandTape factors divisor).length.log2+1+r*w
  obtain ⟨_,bound,prime,notTwo⟩ := auxiliaryPrime_bounds 0 W i
  refine ⟨prime.pos,prime.odd_of_ne_two notTwo,bound.trans ?_⟩
  have h : W ≤ (bit+1)*W := Nat.le_mul_of_pos_left _ (by omega)
  change primePoolBound 0 W ≤ primePoolBound 0 ((bit+1)*W)
  unfold primePoolBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem contextData {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 W
    let ctx := contextPosition t deleted scale bit i.val
    ctx < (t.length+2)^6 ∧ digitFromContext.eval t ctx = bit ∧
      referencePrime.eval t ctx = q i ∧ referenceCofactor.eval t ctx = cofactor q i % q i ∧
      modulusAddress.eval t ctx = ShorProductNumeratorSource.position t deleted scale bit (q i) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let ctx := contextPosition t deleted scale bit i.val
  obtain ⟨fit,digitAddr,index,digitVal⟩ :=
    contextPosition_fields factors divisor deleted scale bit i.val hd hs hb i.isLt
  have p : referencePrime.eval t ctx = q i := by
    change operandReferencePrime.eval t (referenceOfContext.eval t ctx) = _
    rw [show referenceOfContext.eval t ctx = _ from index]
    exact operandReferencePrime_eval factors divisor i
  have co : referenceCofactor.eval t ctx = cofactor q i % q i := by
    change operandReferenceCofactor.eval t (referenceOfContext.eval t ctx) = _
    rw [show referenceOfContext.eval t ctx = _ from index]
    exact operandReferenceCofactor_eval factors divisor i
  refine ⟨fit,digitVal,p,co,?_⟩
  rw [modulusAddress,packAddress_eval,digitAddr,p]
  rfl

theorem quotientResidue_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) (remainder : Query)
    (hrem : let t := operandTape factors divisor
            let W := t.length.log2+1+r*w
            let A := extractionBlocks 0 W bit
            let X := scale*∏ j, selectedFactors factors deleted j
            remainder.eval t (contextPosition t deleted scale bit i.val) =
              ((X*halvedProduct A)%A.prod)%auxiliaryPrime 0 W i) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let A := extractionBlocks 0 W bit
    let X := scale*∏ j, selectedFactors factors deleted j
    (quotientResidue remainder).eval t (contextPosition t deleted scale bit i.val) =
      approximateQuotient X A % auxiliaryPrime 0 W i := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let A := extractionBlocks 0 W bit
  let X := scale*∏ j, selectedFactors factors deleted j
  let p := auxiliaryPrime 0 W i
  let ctx := contextPosition t deleted scale bit i.val
  obtain ⟨fit,_,prime,_,addr⟩ := contextData factors divisor deleted scale bit hd hs hb i
  obtain ⟨pos,odd,bound⟩ := primeData factors divisor bit i
  have np : numerator.eval t ctx = (X*halvedProduct A)%p := by
    change sourceNumerator.eval t (modulusAddress.eval t ctx) = _
    rw [show modulusAddress.eval t ctx = _ from addr]
    exact sourceNumerator_eval factors divisor deleted scale bit p hd hs hb pos odd bound
  have dp : denominator.eval t ctx = A.prod%p := by
    change sourceDenominator.eval t (modulusAddress.eval t ctx) = _
    rw [show modulusAddress.eval t ctx = _ from addr]
    exact sourceDenominator_eval factors divisor deleted scale bit p hd hs hb pos bound
  have cop : A.prod.Coprime p := by
    rw [← denominatorProduct_eq_blocks]
    exact denominatorProduct_coprime bit W i
  exact quotientAt_eval 6 referencePrime numerator remainder denominator t ctx p
    (X*halvedProduct A) A.prod fit pos cop prime np hrem dp

set_option maxHeartbeats 1000000 in
theorem shiftedQuotientResidue_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) (remainder : Query)
    (hrem : let t := operandTape factors divisor
            let W := t.length.log2+1+r*w
            let A := extractionBlocks 0 W bit
            let X := scale*∏ j, selectedFactors factors deleted j
            remainder.eval t (contextPosition t deleted scale bit i.val) =
              ((X*halvedProduct A)%A.prod)%auxiliaryPrime 0 W i) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let A := extractionBlocks 0 W bit
    let X := scale*∏ j, selectedFactors factors deleted j
    (shiftedQuotientResidue remainder).eval t (contextPosition t deleted scale bit i.val) =
      (approximateQuotient X A*2^A.length) % auxiliaryPrime 0 W i := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let A := extractionBlocks 0 W bit
  let X := scale*∏ j, selectedFactors factors deleted j
  let p := auxiliaryPrime 0 W i
  let ctx := contextPosition t deleted scale bit i.val
  obtain ⟨fit,digitVal,prime,_,_⟩ := contextData factors divisor deleted scale bit hd hs hb i
  obtain ⟨pos,odd,_⟩ := primeData factors divisor bit i
  have q := quotientResidue_eval factors divisor deleted scale bit hd hs hb i remainder hrem
  change (shiftedQuotientResidue remainder).eval t ctx = (approximateQuotient X A*2^A.length)%p
  have quotient : (quotientResidue remainder).eval t ctx = approximateQuotient X A%p := q
  have modulus : referencePrime.eval t ctx = p := prime
  have digit : digitFromContext.eval t ctx = bit := digitVal
  have alen : A.length = bit := by simp [A,extractionBlocks]
  refine (readRecordAt_eval 6 shiftQuery
    [referencePrime,quotientResidue remainder,digitFromContext] t ctx fit).trans ?_
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [modulus,quotient,digit,alen]
  simpa only [shiftRecord,List.append_assoc] using shiftQuery_eval p (approximateQuotient X A) bit pos odd

private theorem referenceTape_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit X : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit ≤ (operandTape factors divisor).length.log2+1+r*w) (observation : Query)
    (observed : ∀ i : Fin ((operandTape factors divisor).length.log2+1+r*w),
      let t := operandTape factors divisor
      let W := t.length.log2+1+r*w
      observation.eval t (contextPosition t deleted scale bit i.val) = X%auxiliaryPrime 0 W i) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 W
    indexedOutput 4 (pairTape 4 operandWidth precision tapeWidth referencePrime
      (quotientCoefficient observation)) t (digitPosition t deleted scale bit) =
      coefficientTape (referencePrecision t W)
        (coefficientRows q (coefficients q (referenceCoprime W) (fun i => X%q i))) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let u := coefficients q (referenceCoprime W) (fun i => X%q i)
  let req := digitPosition t deleted scale bit
  have qb : bit < (t.length+2)^2 := by
    have bound := operandWidth_bound factors divisor
    change W+1 < (t.length+2)^2 at bound
    change bit ≤ W at hb
    omega
  have reqFit : req < (t.length+2)^4 :=
    addressOf_bound t (dividendPosition_bound factors divisor deleted scale hd hs) qb
  obtain ⟨rows,prec,width⟩ := tapeMetadata factors divisor req
  change tapeWidth.eval t req = (t.length+2)^9+(referencePrecision t W+(W+2)) at width
  change indexedOutput 4 _ t req = _
  apply pairTape_output 4 operandWidth precision tapeWidth referencePrime
    (quotientCoefficient observation) t req (referencePrecision t W) reqFit q u rows prec
  · rw [width]; omega
  · rw [width]; omega
  · intro i
    exact (contextData factors divisor deleted scale bit hd hs hb i).2.2.1
  · intro i
    let ctx := contextPosition t deleted scale bit i.val
    obtain ⟨fit,_,prime,co,_⟩ := contextData factors divisor deleted scale bit hd hs hb i
    have cop := maskCRTWeight_coprime q (referenceCoprime W) i
    exact coefficientAt_eval 6 referencePrime observation referenceCofactor t ctx (q i) X
      (cofactor q i) fit (primeData factors divisor bit i).1 cop prime (observed i) co
  · intro i
    rw [width]
    have positive := (primeData factors divisor bit i).1
    have short : u i < q i := (maskCRTTable_modEq _ _ _ _ positive).1
    have bound := (primeData factors divisor bit i).2.2.trans (auxiliaryBound_fit factors divisor bit hb)
    have cap : (t.length+2)^8 ≤ (t.length+2)^9 := Nat.pow_le_pow_right (by omega) (by decide)
    change q i ≤ (t.length+2)^8 at bound
    omega

theorem quotientTapes_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : bit ≤ (operandTape factors divisor).length.log2+1+r*w) (remainder : Query)
    (hrem : ∀ i : Fin ((operandTape factors divisor).length.log2+1+r*w),
      let t := operandTape factors divisor
      let W := t.length.log2+1+r*w
      let A := extractionBlocks 0 W bit
      let X := scale*∏ j, selectedFactors factors deleted j
      remainder.eval t (contextPosition t deleted scale bit i.val) =
        ((X*halvedProduct A)%A.prod)%auxiliaryPrime 0 W i) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 W
    let A := extractionBlocks 0 W bit
    let X := scale*∏ j, selectedFactors factors deleted j
    let Q := approximateQuotient X A
    let req := digitPosition t deleted scale bit
    indexedOutput 4 (quotientTape remainder) t req = coefficientTape (referencePrecision t W)
      (coefficientRows q (coefficients q (referenceCoprime W) (fun i => Q%q i))) ∧
    indexedOutput 4 (shiftedTape remainder) t req = coefficientTape (referencePrecision t W)
      (coefficientRows q (coefficients q (referenceCoprime W) (fun i => (Q*2^A.length)%q i))) := by
  exact ⟨referenceTape_output factors divisor deleted scale bit _ hd hs hb (quotientResidue remainder)
      (fun i => quotientResidue_eval factors divisor deleted scale bit hd hs hb i remainder (hrem i)),
    referenceTape_output factors divisor deleted scale bit _ hd hs hb (shiftedQuotientResidue remainder)
      (fun i => shiftedQuotientResidue_eval factors divisor deleted scale bit hd hs hb i remainder (hrem i))⟩

end DepthReduction.Uniform.ShorProductQuotientTape
