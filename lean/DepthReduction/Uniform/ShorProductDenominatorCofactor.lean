module

public import DepthReduction.Uniform.ShorProductCoefficientCofactor
public import DepthReduction.Uniform.ShorProductCoefficientStream
public import DepthReduction.Uniform.ShorProductExtraction

/-! # Cofactors for the augmented denominator basis

Block zero of the auxiliary pool is the reference basis. The
remaining blocks form the denominator. To append one selected
reference prime, remove the other reference factors by short
modular inversion. No wide product or cofactor is on the tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductDenominatorCofactor

open ShorProductCoefficientBasis ShorProductCoefficientCofactor ShorProductCoefficientStream
open ShorProductCoefficientSlice ShorProductReconstruct ShorProductPrimePool ShorProductExtraction
open ShorProductDivisionResidue ShorWideArithmetic ShorProductResidues
open DepthReduction.Exact.CatalyticQFT

private theorem poolSize (bit W : ℕ) : (bit+1)*W = W+bit*W := by ring

private def refRow (bit W : ℕ) (i : Fin W) : Fin ((bit+1)*W) :=
  Fin.cast (poolSize bit W).symm (Fin.castAdd (bit*W) i)

private def denRow (bit W : ℕ) (i : Fin (bit*W)) : Fin ((bit+1)*W) :=
  Fin.cast (poolSize bit W).symm (Fin.natAdd W i)

/-- The consecutive auxiliary prime rows after block zero. -/
@[no_expose] def denominatorBasis (bit W : ℕ) (i : Fin (bit*W)) : ℕ :=
  auxiliaryPrime 0 ((bit+1)*W) (denRow bit W i)

/-- The reference coordinate precedes the denominator coordinates. -/
def augmentedBasis (bit W : ℕ) (ref : Fin W) : Fin (bit*W+1) → ℕ :=
  extensionModuli (denominatorBasis bit W) (auxiliaryPrime 0 W ref)

@[no_expose] def augmentedRow (bit W : ℕ) (ref : Fin W) : Fin (bit*W+1) → Fin ((bit+1)*W) :=
  Fin.cases (refRow bit W ref) (denRow bit W)

private theorem referenceChart (bit W : ℕ) (i : Fin W) :
    auxiliaryPrime 0 ((bit+1)*W) (refRow bit W i) = auxiliaryPrime 0 W i := by
  rw [referencePrime_eq_blockZero 0 bit W]
  unfold auxiliaryBlock
  congr 1

/-- The augmented indices refer to these exact rows of the full pool. -/
theorem augmentedBasis_row (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    augmentedBasis bit W ref j = auxiliaryPrime 0 ((bit+1)*W) (augmentedRow bit W ref j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (referenceChart bit W ref).symm
  · rfl

private theorem augmentedRow_injective (bit W : ℕ) (ref : Fin W) :
    Function.Injective (augmentedRow bit W ref) := by
  intro a b h
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b =>
      have v := congrArg Fin.val h
      change ref.val = W+b.val at v
      have := ref.isLt
      omega
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      have v := congrArg Fin.val h
      change W+a.val = ref.val at v
      have := ref.isLt
      omega
    | succ b =>
      have v := congrArg Fin.val h
      change W+a.val = W+b.val at v
      exact congrArg Fin.succ (Fin.ext (by omega))

theorem augmentedBasis_pairwise (bit W : ℕ) (ref : Fin W) :
    Pairwise (fun i j => (augmentedBasis bit W ref i).Coprime (augmentedBasis bit W ref j)) := by
  intro i j ne
  rw [augmentedBasis_row, augmentedBasis_row]
  exact (Nat.coprime_primes (auxiliaryPrime_bounds ..).2.2.1
      (auxiliaryPrime_bounds ..).2.2.1).mpr
    (fun h => ne (augmentedRow_injective bit W ref (auxiliaryPrime_injective 0 _ h)))

theorem augmentedBasis_positive (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    0 < augmentedBasis bit W ref j := by
  rw [augmentedBasis_row]
  exact (auxiliaryPrime_bounds ..).2.2.1.pos

theorem augmentedBasis_odd (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    (augmentedBasis bit W ref j)%2 = 1 := by
  rw [augmentedBasis_row]
  have pr := (auxiliaryPrime_bounds 0 ((bit+1)*W) (augmentedRow bit W ref j)).2.2
  exact (Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2))

/-- The whole denominator is coprime to its selected reference modulus. -/
theorem denominatorProduct_coprime (bit W : ℕ) (ref : Fin W) :
    (product (denominatorBasis bit W)).Coprime (auxiliaryPrime 0 W ref) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  exact augmentedBasis_pairwise bit W ref (show i.succ ≠ 0 by simp)

private theorem wholeProduct (bit W : ℕ) :
    product (auxiliaryPrime 0 ((bit+1)*W)) =
      product (auxiliaryPrime 0 W)*product (denominatorBasis bit W) := by
  let q := auxiliaryPrime 0 ((bit+1)*W)
  let e : Fin (W+bit*W) ≃ Fin ((bit+1)*W) := finCongr (poolSize bit W).symm
  change (∏ i, q i) = _
  rw [← e.prod_comp, Fin.prod_univ_add]
  change (∏ i : Fin W, q (refRow bit W i))*(∏ i : Fin (bit*W), q (denRow bit W i)) = _
  simp only [q, referenceChart, denominatorBasis, product]

private theorem product_pos_aux (bit W : ℕ) :
    0 < product (auxiliaryPrime 0 ((bit+1)*W)) :=
  product_pos _ fun i => (auxiliaryPrime_bounds 0 ((bit+1)*W) i).2.2.1.pos

private theorem cofactor_product {s : ℕ} (q : Fin s → ℕ) (i : Fin s) :
    q i*cofactor q i = product q :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

/-- A whole-pool cofactor factors as the desired augmented
cofactor times the reference factors that must be discarded.
For a denominator row, insert the selected reference prime in the
numerator first. -/
theorem cofactorFactor (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    (if j.val = 0 then 1 else auxiliaryPrime 0 W ref) *
      cofactor (auxiliaryPrime 0 ((bit+1)*W)) (augmentedRow bit W ref j) =
    cofactor (augmentedBasis bit W ref) j *
      (if j.val = 0 then cofactor (auxiliaryPrime 0 W) ref else product (auxiliaryPrime 0 W)) := by
  let q := auxiliaryPrime 0 ((bit+1)*W)
  let R := auxiliaryPrime 0 W
  let D := denominatorBasis bit W
  let a := augmentedBasis bit W ref
  have m : product q = product R*product D := wholeProduct bit W
  have pa : product a = product D*R ref := extensionProduct _ _
  refine Fin.cases ?_ (fun i => ?_) j
  · have head : a 0 = R ref := rfl
    have ca := cofactor_product a 0
    have cq := cofactor_product q (refRow bit W ref)
    have cr := cofactor_product R ref
    have qp : q (refRow bit W ref) = R ref := referenceChart bit W ref
    have rpos : 0 < R ref := (auxiliaryPrime_bounds 0 W ref).2.2.1.pos
    change 1*cofactor q (refRow bit W ref) = cofactor a 0*cofactor R ref
    rw [one_mul]
    apply Nat.eq_of_mul_eq_mul_left rpos
    rw [← qp, cq, qp, m, ← cr]
    calc
      _ = product a*cofactor R ref := by rw [pa]; ring
      _ = _ := by rw [← ca, head]; ring
  · have atDen : a i.succ = q (denRow bit W i) := rfl
    have cq := cofactor_product q (denRow bit W i)
    have ca := cofactor_product a i.succ
    change (if i.succ.val = 0 then 1 else R ref)*cofactor q (denRow bit W i) =
      cofactor a i.succ*(if i.succ.val = 0 then cofactor R ref else product R)
    simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false]
    apply Nat.eq_of_mul_eq_mul_left (augmentedBasis_positive bit W ref i.succ)
    change a i.succ*(R ref*cofactor q (denRow bit W i)) = a i.succ*(cofactor a i.succ*product R)
    calc
      _ = R ref*(q (denRow bit W i)*cofactor q (denRow bit W i)) := by rw [atDen]; ring
      _ = product a*product R := by rw [cq,m,pa]; ring
      _ = _ := by rw [← ca]; ring

theorem denominatorProduct_eq_blocks (bit W : ℕ) :
    product (denominatorBasis bit W) = (extractionBlocks 0 W bit).prod := by
  let D := denominatorBasis bit W
  unfold product extractionBlocks
  rw [List.prod_ofFn, ← (finProdFinEquiv : Fin bit × Fin W ≃ Fin (bit*W)).prod_comp D,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold D denominatorBasis auxiliaryBlock
  congr 1
  apply Fin.ext
  change W+(j.val+W*i.val) = j.val+W*(i.val+1)
  ring


/-- Position packs the desired binary digit, the selected reference
coordinate, and the augmented-basis coordinate in that order. -/
def cofactorPosition (t : Input) (bit ref j : ℕ) : ℕ :=
  (bit*(t.length+2)^2+ref)*(t.length+2)^4+j

private def address : Query := .counter ⟨0,8,.set 0 .position⟩
private def base : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 2))⟩
private def base2 : Query := .arithAt .mul base base
private def base4 : Query := .arithAt .mul base2 base2
private def high : Query := .arithAt .div address base4

@[no_expose] def queryRow : Query := .arithAt .mod address base4
@[no_expose] def queryRef : Query := .arithAt .mod high base2
@[no_expose] def queryBit : Query := .arithAt .div high base2
def queryWidth : Query := .reindex operandBasisCount basisZero

private theorem base_eval (t : Input) (k : ℕ) : base.eval t k = t.length+2 := by
  let B := t.length+2
  have room : B < B^2 := by dsimp [B]; nlinarith
  change (((t.length%B^2)+(2%B^2))%B^2) = B
  rw [Nat.mod_eq_of_lt (by dsimp [B] at *; omega : t.length < B^2),
    Nat.mod_eq_of_lt (by dsimp [B] at *; omega : 2 < B^2)]
  exact Nat.mod_eq_of_lt room

private theorem zero_eval (t : Input) (k : ℕ) : basisZero.eval t k = 0 := rfl

private theorem one_eval (t : Input) (k : ℕ) : basisOne.eval t k = 1 := by
  change 1%(t.length+2)^2 = 1
  exact Nat.mod_eq_of_lt (by nlinarith [Nat.zero_le t.length])

/-- Exact unpacking of the common digit/reference/row layout. -/
theorem cofactorPosition_decode (t : Input) (bit ref j : ℕ)
    (hb : bit < (t.length+2)^2) (hr : ref < (t.length+2)^2) (hj : j < (t.length+2)^4) :
    let k := cofactorPosition t bit ref j
    k < (t.length+2)^8 ∧ queryRow.eval t k = j ∧ queryRef.eval t k = ref ∧ queryBit.eval t k = bit := by
  let B := t.length+2
  let k := cofactorPosition t bit ref j
  change bit < B^2 at hb
  change ref < B^2 at hr
  change j < B^4 at hj
  change bit < B^2 at hb
  change ref < B^2 at hr
  change j < B^4 at hj
  have b2 : 0 < B^2 := by positivity
  have b4 : 0 < B^4 := by positivity
  have h : bit*B^2+ref < B^4 := by
    calc
      _ < (bit+1)*B^2 := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ B^2*B^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ki : k < B^8 := by
    change (bit*B^2+ref)*B^4+j < B^8
    calc
      _ < (bit*B^2+ref+1)*B^4 := by
        rw [show (bit*B^2+ref+1)*B^4 = (bit*B^2+ref)*B^4+B^4 by ring]
        exact Nat.add_lt_add_left hj _
      _ ≤ B^4*B^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have raw : address.eval t k = k := by
    change k%B^9 = k
    exact Nat.mod_eq_of_lt (ki.trans_le (Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)))
  have left : k/B^4 = bit*B^2+ref := by
    rw [show k = j+B^4*(bit*B^2+ref) by dsimp [k, cofactorPosition, B]; ring,
      Nat.add_mul_div_left _ _ b4, Nat.div_eq_of_lt hj, zero_add]
  have right : k%B^4 = j := by
    rw [show k = j+B^4*(bit*B^2+ref) by dsimp [k, cofactorPosition, B]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have rr : (bit*B^2+ref)%B^2 = ref := by
    rw [show bit*B^2+ref = ref+B^2*bit by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have bb : (bit*B^2+ref)/B^2 = bit := by
    rw [show bit*B^2+ref = ref+B^2*bit by ring, Nat.add_mul_div_left _ _ b2,
      Nat.div_eq_of_lt hr, zero_add]
  have sq : base2.eval t k = B^2 := by
    change base.eval t k*base.eval t k = _
    rw [base_eval, pow_two]
  have fourth : base4.eval t k = B^4 := by
    change base2.eval t k*base2.eval t k = _
    rw [sq]; ring
  change k < B^8 ∧ address.eval t k%base4.eval t k = _ ∧
    (address.eval t k/base4.eval t k)%base2.eval t k = _ ∧
    (address.eval t k/base4.eval t k)/base2.eval t k = _
  rw [raw, fourth, sq, left, right, rr, bb]
  exact ⟨ki, rfl, rfl, rfl⟩

private def chooseZero (q a b : Query) : Query :=
  .arithAt .add (.arithAt .mul (.arithAt .less q basisOne) a)
    (.arithAt .mul (.arithAt .less basisZero q) b)

private theorem chooseZero_eval (q a b : Query) (t : Input) (i : ℕ) :
    (chooseZero q a b).eval t i = if q.eval t i = 0 then a.eval t i else b.eval t i := by
  simp only [chooseZero, Query.eval, Arith.eval, zero_eval, one_eval]
  by_cases h : q.eval t i = 0
  · simp [h]
  · have pos : 0 < q.eval t i := Nat.pos_of_ne_zero h
    have not : ¬ q.eval t i < 1 := by omega
    simp [h,pos,not]

private def fullIndex : Query :=
  chooseZero queryRow queryRef (.arithAt .sub (.arithAt .add queryWidth queryRow) basisOne)

private def auxRequest : Query := .arithAt .add (.arithAt .mul queryBit base4) fullIndex

/-- Prime of the augmented row, in the common cofactor chart. -/
@[no_expose] def augmentedPrime : Query := .reindex operandAuxiliaryPrime auxRequest

private def poolCofactor : Query := .reindex operandAuxiliaryCofactor auxRequest

private def refFactor : Query :=
  chooseZero queryRow basisOne (.reindex operandReferencePrime queryRef)

private def numerator : Query :=
  .arithAt .mod (.arithAt .mul refFactor poolCofactor) augmentedPrime

private def blockCount : Query := .arithAt .mul (.arithAt .add queryBit basisOne) queryWidth

private def discardIndex : Query := chooseZero queryRow queryRef queryWidth

private def discardResidue : Query :=
  readRecordAt 8 recordedBlockResidue
    [basisZero, blockCount, queryWidth, basisZero, discardIndex, augmentedPrime]

/-- Divide the adjusted whole-pool cofactor by the discarded reference
factors using only their residues at the augmented row's prime. -/
@[no_expose] def augmentedShortCofactor : Query :=
  readRecordAt 8 quotientResidueQuery [augmentedPrime, numerator, basisZero, discardResidue]

/-- The midpoint layout and all counter bounds hold for the native
operand tape. -/
private theorem operandChart {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (j : Fin (bit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let k := cofactorPosition t bit ref.val j.val
    k < (t.length+2)^8 ∧ queryRow.eval t k = j.val ∧ queryRef.eval t k = ref.val ∧
      queryBit.eval t k = bit ∧ queryWidth.eval t k = W ∧
      auxRequest.eval t k = operandAuxiliaryPosition t bit (augmentedRow bit W ref j).val := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let k := cofactorPosition t bit ref.val j.val
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have lg := Nat.log2_le_self t.length
  have limit : W+1 < (t.length+2)^2 := by dsimp [W]; nlinarith
  change bit ≤ W at fits
  have bl : bit < (t.length+2)^2 := by omega
  have refFit : ref.val < W := ref.isLt
  have re : ref.val < (t.length+2)^2 := by omega
  have jl : j.val < (t.length+2)^4 := by
    have p : bit*W ≤ (t.length+2)^2*W := Nat.mul_le_mul_right _ bl.le
    have q : (t.length+2)^2*W+1 ≤ (t.length+2)^2*(t.length+2)^2 := by
      have h := Nat.mul_le_mul_left ((t.length+2)^2) (show W+1 ≤ (t.length+2)^2 by omega)
      rw [Nat.mul_add, mul_one] at h
      have z : 1 ≤ (t.length+2)^2 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [show (t.length+2)^4 = (t.length+2)^2*(t.length+2)^2 by ring]
    have js : j.val < bit*W+1 := j.isLt
    exact js.trans_le (by omega)
  obtain ⟨valid,jval,rval,bval⟩ := cofactorPosition_decode t bit ref.val j.val bl re jl
  have wid : queryWidth.eval t k = W := by
    change operandBasisCount.eval t (basisZero.eval t k) = W
    rw [zero_eval, operandBasisCount_eval factors divisor 0 (Nat.zero_le _)]
    simp [W,t]
  have row : fullIndex.eval t k = (augmentedRow bit W ref j).val := by
    rw [fullIndex, chooseZero_eval, jval, rval]
    simp only [Query.eval, Arith.eval, wid, one_eval]
    rw [show queryRow.eval t k = j.val from jval]
    cases j using Fin.cases with
    | zero => simp [augmentedRow, refRow]
    | succ i =>
      change (if i.val+1 = 0 then _ else W+(i.val+1)-1) = W+i.val
      rw [ite_eq_right (by omega)]
      omega
  have B : base.eval t k = t.length+2 := base_eval t k
  have bound4 : base4.eval t k = (t.length+2)^4 := by
    have bound2 : base2.eval t k = (t.length+2)^2 := by
      change base.eval t k*base.eval t k = _
      rw [B,pow_two]
    change base2.eval t k*base2.eval t k = _
    rw [bound2]; ring
  have aux : auxRequest.eval t k = operandAuxiliaryPosition t bit (augmentedRow bit W ref j).val := by
    change queryBit.eval t k*base4.eval t k+fullIndex.eval t k = _
    rw [bval, bound4, row]
    unfold operandAuxiliaryPosition Query.requestAddress
    rw [Nat.mod_eq_of_lt bl]
  exact ⟨valid,jval,rval,bval,wid,aux⟩

theorem augmentedPrime_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (j : Fin (bit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    augmentedPrime.eval t (cofactorPosition t bit ref.val j.val) = augmentedBasis bit _ ref j := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let k := cofactorPosition t bit ref.val j.val
  have aux := (operandChart factors divisor bit fits ref j).2.2.2.2.2
  change operandAuxiliaryPrime.eval t (auxRequest.eval t k) = _
  rw [show auxRequest.eval t k = _ from aux, operandAuxiliaryPrime_eval factors divisor bit fits,
    ← augmentedBasis_row]


private def discarded (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) : ℕ :=
  if j.val = 0 then cofactor (auxiliaryPrime 0 W) ref else product (auxiliaryPrime 0 W)

private theorem pool_pairwise (n : ℕ) :
    Pairwise (fun i j : Fin n => (auxiliaryPrime 0 n i).Coprime (auxiliaryPrime 0 n j)) := by
  intro i j ne
  exact (Nat.coprime_primes (auxiliaryPrime_bounds 0 n i).2.2.1
    (auxiliaryPrime_bounds 0 n j).2.2.1).mpr (fun h => ne (auxiliaryPrime_injective 0 n h))

private theorem discardedCoprime (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    (discarded bit W ref j).Coprime (augmentedBasis bit W ref j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact maskCRTWeight_coprime (auxiliaryPrime 0 W) (pool_pairwise W) ref
  · change Nat.Coprime (if i.succ.val = 0 then cofactor (auxiliaryPrime 0 W) ref
      else product (auxiliaryPrime 0 W)) (denominatorBasis bit W i)
    simp only [Fin.val_succ,Nat.succ_ne_zero,ite_false]
    apply Nat.coprime_prod_left_iff.mpr
    intro z _
    have ne : refRow bit W z ≠ denRow bit W i := by
      intro h
      have e := congrArg Fin.val h
      change z.val = W+i.val at e
      have := z.isLt
      omega
    rw [← referenceChart bit W z]
    exact pool_pairwise ((bit+1)*W) ne

private theorem erasedProduct {s : ℕ} (q : Fin s → ℕ) (r : Fin s) :
    (∏ j : Fin s, if j.val = r.val then 1 else q j) = cofactor q r := by
  unfold cofactor
  rw [show Finset.univ.erase r = Finset.univ.filter (fun i => i ≠ r) by ext; simp,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : i = r
  · simp [e]
  · have n : i.val ≠ r.val := fun h => e (Fin.ext h)
    simp [n,e]

private theorem discardedProduct (bit W : ℕ) (ref : Fin W) (j : Fin (bit*W+1)) :
    (∏ i : Fin W, if i.val = (if j.val = 0 then ref.val else W)
      then 1 else auxiliaryBlock 0 (bit+1) W 0 i) = discarded bit W ref j := by
  have refChart (i : Fin W) : auxiliaryBlock 0 (bit+1) W 0 i = auxiliaryPrime 0 W i :=
    (referencePrime_eq_blockZero 0 bit W i).symm
  simp_rw [refChart]
  refine Fin.cases ?_ (fun i => ?_) j
  · exact erasedProduct _ ref
  · simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false, discarded, product]
    apply Finset.prod_congr rfl
    intro k _
    simp [Nat.ne_of_lt k.isLt]

/-- Emit the exact short cofactor of the selected augmented row from
the binary operands. The auxiliary cofactor and block query run
virtually; their only materialized fields are small residues. -/
theorem augmentedShortCofactor_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (j : Fin (bit*((operandTape factors divisor).length.log2+1+r*w)+1)) :
    let t := operandTape factors divisor
    let q := augmentedBasis bit _ ref
    augmentedShortCofactor.eval t (cofactorPosition t bit ref.val j.val) =
      cofactor q j % q j := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let k := cofactorPosition t bit ref.val j.val
  let q := augmentedBasis bit W ref
  let p := q j
  let R := auxiliaryPrime 0 W
  let U := auxiliaryPrime 0 ((bit+1)*W)
  let h := augmentedRow bit W ref j
  let mult := if j.val = 0 then 1 else R ref
  let N := mult*cofactor U h
  let D := discarded bit W ref j
  obtain ⟨addressFit, jval, rval, bval, wid, aux⟩ := operandChart factors divisor bit fits ref j
  have pval : augmentedPrime.eval t k = p := augmentedPrime_eval factors divisor bit fits ref j
  have ppos : 0 < p := augmentedBasis_positive bit W ref j
  have pFit : p ≤ primePoolBound 0 ((bit+1)*W) := by
    change augmentedBasis bit W ref j ≤ _
    rw [augmentedBasis_row]
    exact (auxiliaryPrime_bounds 0 ((bit+1)*W) h).2.1
  have pChart : p = U h := augmentedBasis_row bit W ref j
  have uval : poolCofactor.eval t k = cofactor U h % p := by
    change operandAuxiliaryCofactor.eval t (auxRequest.eval t k) = _
    rw [aux, operandAuxiliaryCofactor_eval factors divisor bit fits h, pChart]
  have multiplier : refFactor.eval t k = mult := by
    rw [refFactor, chooseZero_eval, jval, one_eval]
    change (if j.val = 0 then 1 else operandReferencePrime.eval t (queryRef.eval t k)) = _
    rw [rval, operandReferencePrime_eval factors divisor ref]
  have num : numerator.eval t k = N%p := by
    change (refFactor.eval t k*poolCofactor.eval t k)%augmentedPrime.eval t k = _
    rw [multiplier, uval, pval]
    exact (Nat.ModEq.refl mult).mul (Nat.mod_modEq _ _)
  have blocks : blockCount.eval t k = (bit+1)*W := by
    change (queryBit.eval t k+basisOne.eval t k)*queryWidth.eval t k = _
    rw [bval,wid,one_eval]
  let deleted := if j.val = 0 then ref.val else W
  have deletedValue : discardIndex.eval t k = deleted := by
    rw [discardIndex, chooseZero_eval, jval, rval, wid]
  have delFit : deleted ≤ W := by
    dsimp [deleted]
    split
    · exact ref.isLt.le
    · exact le_rfl
  have den : discardResidue.eval t k = D%p := by
    have value := blockResidueAt_eval 8 basisZero blockCount queryWidth basisZero discardIndex augmentedPrime
      t k 0 (bit+1) W (0 : Fin (bit+1)) deleted p addressFit delFit ppos pFit
        (zero_eval t k) blocks wid (zero_eval t k) deletedValue pval
    change (readRecordAt 8 recordedBlockResidue _).eval t k = _
    rw [value]
    exact congrArg (· % p) (discardedProduct bit W ref j)
  have cop : D.Coprime p := discardedCoprime bit W ref j
  have prodEq : N = cofactor q j*D := cofactorFactor bit W ref j
  have eq := quotientAt_eval 8 augmentedPrime numerator basisZero discardResidue
    t k p N D addressFit ppos cop pval num (by rw [prodEq]; simp [zero_eval]) den
  change (readRecordAt 8 quotientResidueQuery _).eval t k = _
  have dpos : 0 < D := by
    unfold D discarded
    split
    · exact Finset.prod_pos fun i _ => (auxiliaryPrime_bounds 0 W i).2.2.1.pos
    · exact product_pos _ fun i => (auxiliaryPrime_bounds 0 W i).2.2.1.pos
  rw [eq, prodEq, Nat.mul_div_cancel _ dpos]

theorem augmentedShortCofactor_workspace (n : ℕ) :
    augmentedShortCofactor.workspaceBits n ≤ augmentedShortCofactor.workWords *
      augmentedShortCofactor.workDegree * Nat.clog 2 (n+2) :=
  augmentedShortCofactor.workspaceBits_le n

end DepthReduction.Uniform.ShorProductDenominatorCofactor
