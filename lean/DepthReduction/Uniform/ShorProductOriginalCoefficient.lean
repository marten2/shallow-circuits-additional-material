module

public import DepthReduction.Uniform.ShorProductCoefficientStream
public import DepthReduction.Uniform.ShorProductCoefficientObservation
public import DepthReduction.Uniform.ShorProductCoefficientCofactor

/-! # Original-dividend coefficients on the operand tape

A request selects the deleted row, scale and reference-basis coordinate.
Both the observation and cofactor are short residues computed on demand.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductOriginalCoefficient

open ShorProductCoefficientStream ShorProductCoefficientObservation
open ShorProductCoefficientCofactor ShorProductCoefficientBasis
open ShorProductPrimePool ShorProductReconstruct
open ShorProductResidueRange ShorProductResidues ShorProductResidueBits ShorWideArithmetic
open ShorWideBatch DepthReduction.Exact.CatalyticQFT

def position (t : Input) (deleted scale row : ℕ) : ℕ :=
  (deleted*(t.length+2)+scale)*(t.length+2)^2+row

private def base : Query := .counter ⟨0, 1, .set 0 (.arith .add .length (.const 2))⟩

private def stride : Query := .arithAt .mul base base

private def incoming : Query := .counter ⟨0, 4, .set 0 .position⟩

private def shortRow : Query := .arithAt .mod incoming stride

private def parameters : Query := .arithAt .div incoming stride

private def deletedRow : Query := .arithAt .div parameters base

private def rowScale : Query := .arithAt .mod parameters base

private theorem position_decoded (t : Input) (d a i : ℕ)
    (hd : d < t.length+2) (ha : a < t.length+2) (hi : i < (t.length+2)^2) :
    let p := position t d a i
    p < (t.length+2)^4 ∧
      shortRow.eval t p = i ∧ deletedRow.eval t p = d ∧ rowScale.eval t p = a := by
  let B := t.length+2
  let p := position t d a i
  have bp : 0 < B := by dsimp [B]; omega
  have bound2 : d*B+a < B^2 := by
    calc
      _ < (d+1)*B := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left ha _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have bound : p < B^4 := by
    change (d*B+a)*B^2+i < B^4
    calc
      _ < (d*B+a+1)*B^2 := by
        rw [show (d*B+a+1)*B^2 = (d*B+a)*B^2+B^2 by ring]
        exact Nat.add_lt_add_left hi _
      _ ≤ _ := by
        rw [show B^4 = B^2*B^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨bound, ?_⟩
  have read : incoming.eval t p = p := by
    change p % B^5 = p
    exact Nat.mod_eq_of_lt (bound.trans_le (Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)))
  have baseSize : B < B^2 := by rw [pow_two]; dsimp [B]; nlinarith
  have baseVal : base.eval t p = B := by
    change ((t.length%B^2 + 2%B^2)%B^2) = B
    rw [Nat.mod_eq_of_lt (show t.length < B^2 by dsimp [B] at *; omega),
      Nat.mod_eq_of_lt (show 2 < B^2 by dsimp [B] at *; omega)]
    exact Nat.mod_eq_of_lt baseSize
  change incoming.eval t p % (base.eval t p * base.eval t p) = _ ∧
    (incoming.eval t p / (base.eval t p * base.eval t p)) / base.eval t p = _ ∧
    (incoming.eval t p / (base.eval t p * base.eval t p)) % base.eval t p = _
  rw [read, baseVal, ← pow_two, show p = i + B^2*(d*B+a) by dsimp [p, position, B]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (Nat.pow_pos bp), Nat.div_eq_of_lt hi, Nat.zero_add,
    show d*B+a = a+B*d by ring,
    Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  exact ⟨rfl, rfl, rfl⟩

private def prime : Query := .reindex operandReferencePrime shortRow

private def shortCofactor : Query := .reindex operandReferenceCofactor shortRow

private def paddedBase : Query :=
  .arithAt .add (.reindex expandedOperands.lengthQuery basisZero) basisTwo

private def paddedStride : Query :=
  .arithAt .add (.arithAt .mul paddedBase paddedBase) basisOne

private def observationPosition : Query :=
  .arithAt .add (.arithAt .mul
    (.arithAt .add (.arithAt .mul deletedRow paddedStride) prime) paddedBase) rowScale

private def observation : Query := .reindex expandedScaledProductResidue observationPosition

/-- The dividend coefficient query on the original factor/divisor tape. -/
@[no_expose] def originalCoefficient : Query := coefficientAt 4 prime observation shortCofactor

private theorem prime_fits {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    let t := operandTape factors divisor
    primePoolBound 0 (t.length.log2+1+r*w) ≤ gridSize t ^ 2 := by
  let t := operandTape factors divisor
  have size := operandTape_length factors divisor
  change t.length = _ at size
  have logs := Nat.log2_le_self t.length
  have room : 2*(0+(t.length.log2+1+r*w)+2) ≤ (t.length+2)^4 := by
    have rwFit : r*w ≤ t.length := by omega
    have sq : 4*(t.length+2) ≤ (t.length+2)^4 := by
      calc
        _ ≤ (t.length+2)^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  change 4*(0+(t.length.log2+1+r*w)+2)^2 ≤ ((t.length+2)^4)^2
  rw [show 4*(0+(t.length.log2+1+r*w)+2)^2 = (2*(0+(t.length.log2+1+r*w)+2))^2 by ring]
  exact Nat.pow_le_pow_left room 2

theorem referenceCoprime (width : ℕ) :
    Pairwise (fun i j : Fin width => (auxiliaryPrime 0 width i).Coprime
      (auxiliaryPrime 0 width j)) := by
  intro i j neq
  exact (Nat.coprime_primes
    (auxiliaryPrime_bounds 0 width i).2.2.1 (auxiliaryPrime_bounds 0 width j).2.2.1).mpr
      (fun h => neq (auxiliaryPrime_injective 0 width h))

theorem originalCoefficient_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (i : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (valid : deleted ≤ r) (scaleFits : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    let q := auxiliaryPrime 0 (t.length.log2+1+r*w)
    let X := scale*∏ j, selectedFactors factors deleted j
    originalCoefficient.eval t (position t deleted scale i.val) =
      coefficients q (referenceCoprime _) (fun j => X % q j) i := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let X := scale*∏ j, selectedFactors factors deleted j
  let request := position t deleted scale i.val
  have size := operandTape_length factors divisor
  change t.length = _ at size
  have rowFit : i.val < (t.length+2)^2 := by
    have n := i.isLt
    have lg := Nat.log2_le_self t.length
    have rwFit : r*w ≤ t.length := by omega
    rw [pow_two]
    nlinarith
  have scaleRoom : scale < t.length+2 := by change scale ≤ t.length at scaleFits; omega
  obtain ⟨fit, row, del, scaleVal⟩ := position_decoded t deleted scale i.val
    (by omega) scaleRoom rowFit
  have pValue : prime.eval t request = q i := by
    change operandReferencePrime.eval t (shortRow.eval t request) = _
    rw [row]
    exact operandReferencePrime_eval factors divisor i
  have cValue : shortCofactor.eval t request = cofactor q i % q i := by
    change operandReferenceCofactor.eval t (shortRow.eval t request) = _
    rw [row]
    exact operandReferenceCofactor_eval factors divisor i
  have padding : paddedBase.eval t request = (expandedOperands.output t).length+2 := by
    change expandedOperands.lengthQuery.eval t 0 + 2%(t.length+2)^2 = _
    rw [Nat.mod_eq_of_lt (by nlinarith : 2 < (t.length+2)^2)]
    rfl
  have obsPos : observationPosition.eval t request = expandedScaledPosition t deleted (q i) scale := by
    have strideVal :
        paddedStride.eval t request = auxiliaryBound (expandedOperands.output t)+1 := by
      change paddedBase.eval t request*paddedBase.eval t request+1%(t.length+2)^2 = _
      rw [padding, Nat.mod_eq_of_lt (by nlinarith : 1 < (t.length+2)^2), auxiliaryBound, pow_two]
    change (deletedRow.eval t request * paddedStride.eval t request + prime.eval t request) *
      paddedBase.eval t request + rowScale.eval t request = _
    rw [del, strideVal, pValue, padding, scaleVal]
    rfl
  have props := auxiliaryPrime_bounds 0 W i
  have obsValue : observation.eval t request = X % q i := by
    change expandedScaledProductResidue.eval t (observationPosition.eval t request) = _
    rw [obsPos]
    exact expandedScaledProductResidue_eval factors divisor deleted (q i) scale valid
      props.2.2.1.pos (props.2.1.trans (prime_fits factors divisor)) scaleFits
  change (coefficientAt 4 prime observation shortCofactor).eval t request =
    coefficients q (referenceCoprime _) (fun j => X % q j) i
  have co : (cofactor q i).Coprime (q i) :=
    maskCRTWeight_coprime q (referenceCoprime _) i
  exact coefficientAt_eval 4 prime observation shortCofactor t request (q i) X (cofactor q i)
    fit props.2.2.1.pos co pValue obsValue cValue

theorem originalCoefficient_workspace (n : ℕ) :
    originalCoefficient.workspaceBits n ≤ originalCoefficient.workWords *
      originalCoefficient.workDegree * Nat.clog 2 (n+2) :=
  originalCoefficient.workspaceBits_le n

open ShorProductGrid ShorProductExtensionPacking CircuitCode
open ShorProductHalve ShorProductExtraction

/-- A common comparison precision for the reference basis, derived
solely from the length and its generated basis width. -/
def referencePrecision (t : Input) (width : ℕ) : ℕ := (8*(t.length+2)+1)*width

theorem referencePrecision_enough {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    W*product (auxiliaryPrime 0 W) < 2^(referencePrecision t W) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  have short (i : Fin W) : auxiliaryPrime 0 W i ≤ 2^(8*(t.length+2)) := by
    have b := (auxiliaryPrime_bounds 0 W i).2.1.trans (prime_fits factors divisor)
    change auxiliaryPrime 0 W i ≤ ((t.length+2)^4)^2 at b
    rw [← Nat.pow_mul] at b
    calc
      _ ≤ (t.length+2)^8 := b
      _ ≤ (2^(t.length+2))^8 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t.length+2)).le 8
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm (t.length+2) 8]
  change W*product (auxiliaryPrime 0 W) < 2^((8*(t.length+2)+1)*W)
  rw [Nat.add_mul (8*(t.length+2)) 1 W, Nat.one_mul]
  exact dyadic_precision (auxiliaryPrime 0 W) short

/-- Within the output width, the reference primes alone have room for
both comparison operands. The quotient needs no second basis extension. -/
theorem referenceComparisonRanges (W bit X : ℕ) (bitFits : bit < W) (xFits : X < 2^W) :
    let q := auxiliaryPrime 0 W
    let A := extractionBlocks 0 W bit
    let Q := approximateQuotient X A
    X < product q ∧ Q < product q ∧ Q*2^A.length < product q := by
  let q := auxiliaryPrime 0 W
  let A := extractionBlocks 0 W bit
  let Q := approximateQuotient X A
  have low : 3^W ≤ product q := by
    calc
      _ = ∏ _ : Fin W, (3 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ => by
        obtain ⟨_, _, prime, notTwo⟩ := auxiliaryPrime_bounds 0 W i
        change 3 ≤ auxiliaryPrime 0 W i
        have h := prime.two_le
        omega
  have len : A.length = bit := by simp [A, extractionBlocks]
  have room : X+2^A.length < product q := by
    have bitLe : bit ≤ W-1 := by omega
    have halves : 2^W = 2^(W-1)*2 := by
      conv_lhs => rw [show W = W-1+1 by omega, pow_succ]
    have pack : 2^(W-1)*3 ≤ 3^W := by
      conv_rhs => rw [show W = W-1+1 by omega, pow_succ]
      exact Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (by decide) _)
    calc
      _ < 2^W+2^(W-1) := Nat.add_lt_add_of_lt_of_le xFits
        (len.symm ▸ Nat.pow_le_pow_right (by decide) bitLe)
      _ = 2^(W-1)*3 := by rw [halves]; ring
      _ ≤ _ := pack.trans low
  have prodFit : Q*2^A.length < product q :=
    (approximateProduct_bound X A (extractionBlocks_odd _ _ _)
      (extractionBlocks_large _ _ _ _ xFits)).trans_lt room
  have trial : Q ≤ Q*2^A.length :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact ⟨(Nat.le_add_right ..).trans_lt room, trial.trans_lt prodFit, prodFit⟩

private def dims (a : ℕ) : Query := .counter ⟨0, 4, .set 0 (.const a)⟩

private theorem dims_eval (t : Input) (i a : ℕ) (small : a ≤ 8) : (dims a).eval t i = a := by
  change a%(t.length+2)^5 = a
  exact Nat.mod_eq_of_lt ((small.trans_lt (show 8 < 2^5 by decide)).trans_le
    (Nat.pow_le_pow_left (by omega) _))

private theorem base_eval (t : Input) (i : ℕ) : base.eval t i = t.length+2 := by
  let B := t.length+2
  change ((t.length%B^2 + 2%B^2)%B^2) = B
  have h : B < B^2 := by dsimp [B]; nlinarith
  rw [Nat.mod_eq_of_lt (show t.length < B^2 by dsimp [B] at *; omega),
    Nat.mod_eq_of_lt (show 2 < B^2 by dsimp [B] at *; omega)]
  exact Nat.mod_eq_of_lt h

private def fieldCount : Query :=
  .arithAt .add (dims 2) (.arithAt .mul (dims 2) operandWidth)

private def precision : Query :=
  .arithAt .mul (.arithAt .add (.arithAt .mul (dims 8) base) (dims 1)) operandWidth

private def primeBound : Query :=
  let W : Query := .arithAt .add operandWidth (dims 2)
  .arithAt .mul (dims 4) (.arithAt .mul W W)

private def originalWidth : Query :=
  .arithAt .add (.arithAt .add primeBound precision) (.arithAt .add operandWidth (dims 2))

private def originalField : Query :=
  let coord := packedOffset 2 fieldCount.outputDegree
  let request := packedRequest 2 fieldCount.outputDegree
  let header := fun k => Query.arithAt .less coord (dims k)
  let lane := Query.arithAt .sub coord (dims 2)
  let row := Query.arithAt .div lane (dims 2)
  let sameRow := Query.arithAt .add (.arithAt .mul request stride) row
  let odd := Query.arithAt .mod lane (dims 2)
  let pair := Query.arithAt .add
    (.arithAt .mul (.arithAt .sub (dims 1) odd) (.reindex operandReferencePrime row))
    (.arithAt .mul odd (.reindex originalCoefficient sameRow))
  .arithAt .add (.arithAt .mul (header 1) (.arithAt .add operandWidth (dims 1)))
    (.arithAt .add (.arithAt .mul (.arithAt .sub (header 2) (header 1)) precision)
      (.arithAt .mul (.arithAt .sub (dims 1) (header 2)) pair))

/-- The indexed comparison tape of the scaled dividend. Its external
request carries only the deleted factor row and scale. -/
@[no_expose] def originalTape : Transducer :=
  indexedUnaryBank 2 fieldCount originalWidth originalField

private theorem reference_meta {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) (i : ℕ) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    fieldCount.eval t i = 2+2*W ∧
      precision.eval t i = referencePrecision t W ∧
      originalWidth.eval t i = primePoolBound 0 W + referencePrecision t W+(W+2) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  have width : operandWidth.eval t i = W := operandWidth_eval factors divisor i
  have n (a : ℕ) (h : a ≤ 8) := dims_eval t i a h
  have width0 : precision.eval t i = referencePrecision t W := by
    change (((dims 8).eval t i * base.eval t i)+(dims 1).eval t i) *
      operandWidth.eval t i = _
    rw [width, n 8 le_rfl, n 1 (by decide), base_eval]
    rfl
  refine ⟨?_, width0, ?_⟩
  · change (dims 2).eval t i+(dims 2).eval t i*operandWidth.eval t i = _
    rw [width, n 2 (by decide)]
  · change (primeBound.eval t i + precision.eval t i) +
      (operandWidth.eval t i + (dims 2).eval t i) = _
    rw [width0, width, n 2 (by decide)]
    congr 2
    change (dims 4).eval t i * ((operandWidth.eval t i+(dims 2).eval t i)*
      (operandWidth.eval t i+(dims 2).eval t i)) = _
    rw [n 4 (by decide), width, n 2 (by decide), primePoolBound, Nat.zero_add, pow_two]

private theorem tapeField_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale j : ℕ) (valid : deleted ≤ r) (scaleFit : scale ≤ (operandTape factors divisor).length)
    (slotFit : j < 2+2*((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 W
    let X := scale*∏ i, selectedFactors factors deleted i
    let u := coefficients q (referenceCoprime _) (fun i => X % q i)
    let slot := addressOf t fieldCount.outputDegree (deleted*(t.length+2)+scale) j
    originalField.eval t slot = if j < 1 then W+1 else if j < 2 then referencePrecision t W
      else if (j-2)%2=0 then q ⟨(j-2)/2, by
        have h := slotFit
        change j < 2+2*W at h
        omega⟩ else u ⟨(j-2)/2, by
        have h := slotFit
        change j < 2+2*W at h
        omega⟩ := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let X := scale*∏ i, selectedFactors factors deleted i
  let u := coefficients q (referenceCoprime _) (fun i => X % q i)
  let req := deleted*(t.length+2)+scale
  let slot := addressOf t fieldCount.outputDegree req j
  change j < 2+2*W at slotFit
  have sz := operandTape_length factors divisor
  change t.length = _ at sz
  have scaleSmall : scale < t.length+2 := by change scale ≤ t.length at scaleFit; omega
  have reqFit : req < (t.length+2)^2 := by
    calc
      _ < (deleted+1)*(t.length+2) := by
        change deleted*(t.length+2)+scale < _
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left scaleSmall _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have fits : j < (t.length+2)^fieldCount.outputDegree := by
    have c := (reference_meta factors divisor req).1
    rw [← c] at slotFit
    exact slotFit.trans (fieldCount.eval_lt t req)
  obtain ⟨request, offset⟩ := packedSplit_eval 2 fieldCount.outputDegree t req j reqFit fits
  let a := (j-2)/2
  let odd := (j-2)%2
  have num (n : ℕ) (h : n ≤ 8) := dims_eval t slot n h
  have metadata :=  reference_meta factors divisor slot
  have lookup : (Query.arithAt .add (.arithAt .mul (packedRequest 2 fieldCount.outputDegree) stride)
      (.arithAt .div (.arithAt .sub (packedOffset 2 fieldCount.outputDegree) (dims 2)) (dims 2))).eval t slot =
      position t deleted scale a := by
    change (packedRequest 2 fieldCount.outputDegree).eval t slot *
      (base.eval t slot*base.eval t slot) +
      (((packedOffset 2 fieldCount.outputDegree).eval t slot-(dims 2).eval t slot)/(dims 2).eval t slot) = _
    rw [request, base_eval, offset, num 2 (by decide), ← pow_two]
    rfl
  have row : (Query.arithAt .div
      (.arithAt .sub (packedOffset 2 fieldCount.outputDegree) (dims 2)) (dims 2)).eval t slot = a := by
    change ((packedOffset 2 fieldCount.outputDegree).eval t slot-(dims 2).eval t slot)/(dims 2).eval t slot = _
    rw [offset, num 2 (by decide)]
  have parity : (Query.arithAt .mod
      (.arithAt .sub (packedOffset 2 fieldCount.outputDegree) (dims 2)) (dims 2)).eval t slot = odd := by
    change ((packedOffset 2 fieldCount.outputDegree).eval t slot-(dims 2).eval t slot)%(dims 2).eval t slot = _
    rw [offset, num 2 (by decide)]
  have occ : a < W := by change (j-2)/2 < W; omega
  let idx : Fin W := ⟨a, occ⟩
  have rp : operandReferencePrime.eval t a = q idx := operandReferencePrime_eval factors divisor idx
  have co : originalCoefficient.eval t (position t deleted scale a) = u idx :=
    originalCoefficient_eval factors divisor deleted scale idx valid scaleFit
  have live (k : ℕ) (h : k ≤ 8) :
      (Query.arithAt .less (packedOffset 2 fieldCount.outputDegree) (dims k)).eval t slot =
        if j < k then 1 else 0 := by
    change (if (packedOffset 2 fieldCount.outputDegree).eval t slot < (dims k).eval t slot
      then 1 else 0) = _
    rw [offset, num k h]
  let coord := packedOffset 2 fieldCount.outputDegree
  let head := fun k => Query.arithAt .less coord (dims k)
  let lane := Query.arithAt .sub coord (dims 2)
  let rowQ := Query.arithAt .div lane (dims 2)
  let oddQ := Query.arithAt .mod lane (dims 2)
  let same := Query.arithAt .add
    (.arithAt .mul (packedRequest 2 fieldCount.outputDegree) stride) rowQ
  change (head 1).eval t slot * (operandWidth.eval t slot+(dims 1).eval t slot) +
    (((head 2).eval t slot-(head 1).eval t slot)*precision.eval t slot +
      (((dims 1).eval t slot-(head 2).eval t slot)*
        (((dims 1).eval t slot-oddQ.eval t slot)*operandReferencePrime.eval t (rowQ.eval t slot) +
          oddQ.eval t slot*originalCoefficient.eval t (same.eval t slot)))) = _
  rw [show (head 1).eval t slot = _ from live 1 (by decide),
    show (head 2).eval t slot = _ from live 2 (by decide),
    operandWidth_eval factors divisor slot, metadata.2.1, num 1 (by decide),
    show rowQ.eval t slot = a from row, rp,
    show same.eval t slot = position t deleted scale a from lookup, co,
    show oddQ.eval t slot = odd from parity]
  change _ = if j < 1 then W+1 else if j < 2 then referencePrecision t W
    else if odd = 0 then q idx else u idx
  by_cases early : j < 1
  · simp [early, show j < 2 by omega]
    rfl
  by_cases header : j < 2
  · simp [early, header]
    rfl
  have binary : odd = 0 ∨ odd = 1 := by dsimp [odd]; omega
  rcases binary with h | h <;> simp [early, header, h]

private theorem two_slots {α : Type} (F : ℕ → List α) (n : ℕ) :
    (List.range (2*n)).flatMap F =
      (List.range n).flatMap (fun i => F (2*i) ++ F (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [List.range_succ (n := n), List.flatMap_append]
    rw [Nat.mul_succ, List.range_add, List.flatMap_append, ih, show List.range 2 = [0,1] by decide]
    simp

theorem originalTape_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (valid : deleted ≤ r) (scaleFit : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 W
    let X := scale*∏ i, selectedFactors factors deleted i
    indexedOutput 2 originalTape t (deleted*(t.length+2)+scale) =
      coefficientTape (referencePrecision t W) (coefficientRows q
        (coefficients q (referenceCoprime _) (fun i => X % q i))) := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let X := scale*∏ i, selectedFactors factors deleted i
  let u := coefficients q (referenceCoprime _) (fun i => X % q i)
  let request := deleted*(t.length+2)+scale
  let d := referencePrecision t W
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have smallScale : scale < t.length+2 := by change scale ≤ t.length at scaleFit; omega
  have requestFits : request < (t.length+2)^2 := by
    calc
      _ < (deleted+1)*(t.length+2) := by
        change deleted*(t.length+2)+scale < _
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left smallScale _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨fieldsNum, _, width⟩ := reference_meta factors divisor request
  have positive : 0 < originalWidth.eval t request := by rw [width]; omega
  have get (j : ℕ) (hj : j < 2+2*W) :=
    tapeField_eval factors divisor deleted scale j valid scaleFit hj
  have small (j : ℕ) (hj : j < fieldCount.eval t request) :
      originalField.eval t (request*(t.length+2)^fieldCount.outputDegree+j) <
        originalWidth.eval t request := by
    have inside : j < 2+2*W := hj.trans_eq fieldsNum
    have item := get j inside
    change originalField.eval t (addressOf t fieldCount.outputDegree request j) < _
    rw [item, width]
    by_cases h0 : j < 1
    · simp [h0]
      omega
    by_cases h1 : j < 2
    · simp [h0, h1]
      omega
    let i : Fin W := ⟨(j-2)/2, by omega⟩
    have pBound : q i ≤ primePoolBound 0 W := (auxiliaryPrime_bounds 0 W i).2.1
    have coeffBound : u i < q i := (maskCRTTable_modEq _ _ _ _
      (auxiliaryPrime_bounds 0 W i).2.2.1.pos).1
    change (if j < 1 then W+1 else if j < 2 then d else if (j-2)%2=0 then q i else u i) <
      primePoolBound 0 W+d+(W+2)
    simp only [h0, h1, ite_false]
    split <;> omega
  change indexedOutput 2 (indexedUnaryBank 2 fieldCount originalWidth originalField) t request =
    coefficientTape d (coefficientRows q u)
  rw [indexedUnaryBank_output _ _ _ _ _ _ requestFits positive small, fieldsNum]
  let a := fun j => originalField.eval t (addressOf t fieldCount.outputDegree request j)
  change Input.ofList ((List.range (2+2*W)).flatMap (putNat ∘ a)) = _
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  change Input.ofList ((List.range 2).flatMap (putNat ∘ a) ++
    (List.range (2*W)).flatMap (fun j => putNat (a (2+j)))) = _
  rw [two_slots (fun j => putNat (a (2+j))) W]
  have head0 : a 0 = W+1 := by simpa [a] using get 0 (by omega)
  have head1 : a 1 = d := by simpa [a, d] using get 1 (by omega)
  have rows :
      (List.range W).flatMap (fun i => putNat (a (2+2*i)) ++ putNat (a (2+(2*i+1)))) =
        (coefficientRows q u).flatMap pairBits := by
    let rows := List.range W
    have field0 (i : Fin W) : a (2+2*i.val) = q i := by
      have h := get (2+2*i.val) (by have hi := i.isLt; omega)
      change a (2+2*i.val) = _ at h
      simpa only [show ¬ 2+2*i.val < 1 by omega, show ¬ 2+2*i.val < 2 by omega,
        ite_false, show (2+2*i.val-2)%2=0 by omega, ite_true, show (2+2*i.val-2)/2=i.val by omega]
        using h
    have field1 (i : Fin W) : a (2+(2*i.val+1)) = u i := by
      have h := get (2+(2*i.val+1)) (by have hi := i.isLt; omega)
      change a (2+(2*i.val+1)) = _ at h
      simpa only [show ¬ 2+(2*i.val+1) < 1 by omega, show ¬ 2+(2*i.val+1) < 2 by omega,
        ite_false, show ¬ (2+(2*i.val+1)-2)%2=0 by omega, show (2+(2*i.val+1)-2)/2=i.val by omega]
        using h
    have zip :
        rows.map (fun i => putNat (a (2+2*i)) ++ putNat (a (2+(2*i+1)))) =
          (coefficientRows q u).map pairBits := by
      apply List.ext_getElem
      · simp [rows, coefficientRows]
      · intro n hn hn'
        have within : n < W := by simpa [rows, coefficientRows] using hn
        let i : Fin W := ⟨n, within⟩
        simp only [List.getElem_map, rows, List.getElem_range, coefficientRows, List.getElem_finRange]
        change _ = pairBits (q i,u i)
        rw [pairBits, field0 i, field1 i]
    exact congrArg List.flatten zip
  rw [rows]
  rw [show List.range 2 = [0,1] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, Function.comp_apply, head0, head1, List.append_nil,
    coefficientTape, header, coefficientRows, List.length_map, List.length_finRange]

open ShorProductGridParity ShorProductExtensionFrames

/-- Read the low quotient bit and correct it by comparing the
dividend to the shifted quotient on the reference basis. -/
def digitFromTapes (k : ℕ) (dividend quotient shifted : Transducer) : Query :=
  let frame := packFrames k dividend shifted
  .arithAt .add (.pullbackAt k crtParity quotient.lengthQuery quotient.bitQuery)
    (.pullbackAt k compareFrame frame.lengthQuery frame.bitQuery)

@[no_expose] def sourceDigit (quotient shifted : Transducer) : Query :=
  digitFromTapes 2 originalTape quotient shifted

theorem digitFromTapes_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFits : bit < (operandTape factors divisor).length.log2+1+r*w)
    (k request : ℕ) (dividend quotient shifted : Transducer)
    (left : let t := operandTape factors divisor
            let W := t.length.log2+1+r*w
            let q := auxiliaryPrime 0 W
            let X := scale*∏ i, selectedFactors factors deleted i
            indexedOutput k dividend t request = coefficientTape (referencePrecision t W)
              (coefficientRows q (coefficients q (referenceCoprime _) (fun i => X % q i))))
    (h : let t := operandTape factors divisor
         let W := t.length.log2+1+r*w
         let q := auxiliaryPrime 0 W
         let X := scale*∏ i, selectedFactors factors deleted i
         let A := extractionBlocks 0 W bit
         let Q := approximateQuotient X A
         indexedOutput k quotient t request = coefficientTape (referencePrecision t W)
           (coefficientRows q (coefficients q (referenceCoprime _) (fun i => Q % q i))) ∧
         indexedOutput k shifted t request = coefficientTape (referencePrecision t W)
           (coefficientRows q (coefficients q (referenceCoprime _) (fun i => (Q*2^A.length) % q i)))) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    ((digitFromTapes k dividend quotient shifted).eval t request).testBit 0 = X.testBit bit := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let q := auxiliaryPrime 0 W
  let X := scale*∏ i, selectedFactors factors deleted i
  let A := extractionBlocks 0 W bit
  let Q := approximateQuotient X A
  let d := referencePrecision t W
  let pair := referenceCoprime W
  let frame := packFrames k dividend shifted
  let S := Q*2^A.length
  let U := coefficients q pair (fun i => X % q i)
  let V := coefficients q pair (fun i => S % q i)
  have width : X < 2^W := scaledProduct_bound factors divisor deleted scale scaleFit
  obtain ⟨hx, hq, hs⟩ := referenceComparisonRanges W bit X bitFits width
  have precision : W*product q < 2^d := referencePrecision_enough factors divisor
  have positive (i : Fin W) : 0 < q i := (auxiliaryPrime_bounds 0 W i).2.2.1.pos
  have odd (i : Fin W) : q i % 2 = 1 := by
    obtain ⟨_,_,p,notTwo⟩ := auxiliaryPrime_bounds 0 W i
    exact Nat.odd_iff.mp (p.odd_of_ne_two notTwo)
  have short (Y : ℕ) (i : Fin W) : coefficients q pair (fun j => Y%q j) i < q i :=
    (maskCRTTable_modEq _ _ _ _ (positive i)).1
  have pPos : 0 < product q := product_pos q positive
  have bias : W < 2^d := (Nat.le_mul_of_pos_right _ pPos).trans_lt precision
  have parity : (crtParity.eval (indexedOutput k quotient t request) 0).testBit 0 = Q.testBit 0 := by
    rw [h.1]
    exact crtParity_canonical q d Q pair odd precision hq
  have comparison : (compareFrame.eval (indexedOutput k frame t request) 0).testBit 0 =
      decide (X < S) := by
    rw [packFrames_output, left, h.2]
    have seen := compareFrame_eval q U V d odd (short X) (short S) bias
    have compares := fraction_compare q pair positive (2^d) X S precision hx hs
    change fraction q U (2^d) < fraction q V (2^d) ↔ X < S at compares
    have agrees : decide (fraction q U (2^d) < fraction q V (2^d)) = decide (X < S) := by
      by_cases order : X < S
      · rw [decide_eq_true (compares.mpr order), decide_eq_true order]
      · rw [decide_eq_false (order ∘ compares.mp), decide_eq_false order]
    rw [agrees] at seen
    exact seen
  change Nat.bodd (crtParity.eval (indexedOutput k quotient t request) 0 +
    compareFrame.eval (indexedOutput k frame t request) 0) = X.testBit bit
  rw [Nat.bodd_add]
  change xor ((crtParity.eval (indexedOutput k quotient t request) 0).testBit 0)
    ((compareFrame.eval (indexedOutput k frame t request) 0).testBit 0) = _
  rw [parity, comparison, Nat.testBit_zero]
  have correct := bitFromTentativeParity X A (extractionBlocks_odd _ _ _)
    (extractionBlocks_large _ _ _ _ width)
  change xor (decide (Q%2=1)) (decide (X < S)) = X.testBit A.length at correct
  rw [show A.length = bit by simp [A, extractionBlocks]] at correct
  exact correct

theorem sourceDigit_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale bit : ℕ) (valid : deleted ≤ r) (scaleFit : scale ≤ (operandTape factors divisor).length)
    (bitFits : bit < (operandTape factors divisor).length.log2+1+r*w)
    (quotient shifted : Transducer)
    (h : let t := operandTape factors divisor
         let W := t.length.log2+1+r*w
         let q := auxiliaryPrime 0 W
         let request := deleted*(t.length+2)+scale
         let X := scale*∏ i, selectedFactors factors deleted i
         let A := extractionBlocks 0 W bit
         let Q := approximateQuotient X A
         indexedOutput 2 quotient t request = coefficientTape (referencePrecision t W)
           (coefficientRows q (coefficients q (referenceCoprime _) (fun i => Q % q i))) ∧
         indexedOutput 2 shifted t request = coefficientTape (referencePrecision t W)
           (coefficientRows q (coefficients q (referenceCoprime _) (fun i => (Q*2^A.length) % q i)))) :
    let t := operandTape factors divisor
    let X := scale*∏ i, selectedFactors factors deleted i
    ((sourceDigit quotient shifted).eval t (deleted*(t.length+2)+scale)).testBit 0 = X.testBit bit := by
  exact digitFromTapes_eval factors divisor deleted scale bit scaleFit bitFits 2
    (deleted*((operandTape factors divisor).length+2)+scale) originalTape quotient shifted
    (originalTape_output factors divisor deleted scale valid scaleFit) h

end DepthReduction.Uniform.ShorProductOriginalCoefficient
