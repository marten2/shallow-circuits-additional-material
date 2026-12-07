module

public import DepthReduction.Uniform.ShorProductCoefficientBasis
public import DepthReduction.Uniform.ShorProductBasisTape
public import DepthReduction.Uniform.ShorProductReconstruct

/-! # Indexed primes and cofactors for the auxiliary bases

The reference pool is emitted from the original operand tape. At a
requested row the short cofactor producer selects its prime and sends
the omission request to the generated basis product query.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCoefficientCofactor

open ShorProductCoefficientBasis ShorProductBasisTape ShorProductPrimeQuery ShorProductPrimePool
open ShorProductResidues ShorProductReconstruct ShorWideArithmetic CircuitCode
open ShorCRTBankRank ShorCRTBankQuery

def currentRow : Query := .counter ⟨0,1,.set 0 .position⟩

def basisLengthBase : Query :=
  .arithAt .add (.reindex generatedBasisTape.lengthQuery basisZero) basisTwo

def basisResidueStride : Query :=
  .arithAt .add (.arithAt .mul basisLengthBase basisLengthBase) basisOne

def basisCofactorAddress : Query :=
  .arithAt .add (.arithAt .mul currentRow basisResidueStride) auxiliaryPrimeFromHeader

def basisCofactorAt : Query := .reindex basisProductResidue basisCofactorAddress

theorem basisCofactorAddress_eval (lower count : ℕ) (i : Fin count) :
    let header := poolHeader lower count
    let t := generatedBasisTape.output header
    basisCofactorAddress.eval header i.val =
      productResiduePosition t i.val (auxiliaryPrime lower count i) := by
  let header := poolHeader lower count
  let t := generatedBasisTape.output header
  have len : header.length = lower+count+2 := by simp [header,poolHeader,Input.ofList,putNat]; omega
  have bounds : 2 < (header.length+2)^2 := by rw [pow_two]; nlinarith
  have row : currentRow.eval header i.val = i.val := by
    change i.val % (header.length+2)^2 = _
    apply Nat.mod_eq_of_lt
    have h := i.isLt
    rw [len,pow_two]
    nlinarith
  have base : basisLengthBase.eval header i.val = t.length+2 := by
    change generatedBasisTape.lengthQuery.eval header 0 + 2%(header.length+2)^2 = _
    rw [Nat.mod_eq_of_lt bounds]
    rfl
  have stride : basisResidueStride.eval header i.val = auxiliaryBound t+1 := by
    change basisLengthBase.eval header i.val*basisLengthBase.eval header i.val+1%(header.length+2)^2 = _
    rw [base,Nat.mod_eq_of_lt (show 1 < (header.length+2)^2 by omega),auxiliaryBound,pow_two]
  change currentRow.eval header i.val*basisResidueStride.eval header i.val +
    auxiliaryPrimeFromHeader.eval header i.val = _
  rw [row,stride,show auxiliaryPrimeFromHeader.eval header i.val = _ from auxiliaryPrimeFromHeader_eval lower count i]
  rfl

theorem basisCofactorAt_eval (lower count : ℕ) (i : Fin count) :
    let q := auxiliaryPrime lower count
    basisCofactorAt.eval (poolHeader lower count) i.val = cofactor q i % q i := by
  let header := poolHeader lower count
  let q := auxiliaryPrime lower count
  have bounds := auxiliaryPrime_bounds lower count i
  have positive : 0 < q i := bounds.2.2.1.pos
  change basisProductResidue.eval header (basisCofactorAddress.eval header i.val) = _
  rw [show basisCofactorAddress.eval header i.val = _ from basisCofactorAddress_eval lower count i,
    generatedBasisTape_output, basisProductResidue_eval lower count i.val (q i) i.isLt.le positive bounds.2.1]
  unfold cofactor
  congr 1
  rw [show Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) by ext; simp,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases eq : j = i
  · simp [eq]
  · simp [eq,Fin.val_ne_of_ne eq]

def referencePoolHeader : Transducer := ⟨operandPoolLength,operandPoolBit⟩

theorem referencePoolHeader_output {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    let t := operandTape factors divisor
    referencePoolHeader.output t = poolHeader 0 (t.length.log2+1+r*w) := by
  let t := operandTape factors divisor
  have same : referencePoolHeader.output t = operandPoolTape t 0 := by
    apply Input.eq_of_read (by simp [referencePoolHeader,operandPoolTape,Transducer.output])
    intro j
    have len : (referencePoolHeader.output t).length = (operandPoolTape t 0).length := by
      simp [referencePoolHeader,operandPoolTape,Transducer.output]
    by_cases inside : j < (referencePoolHeader.output t).length
    · have fits : j < (operandPoolTape t 0).length := by rwa [← len]
      rw [Input.read,dite_eq_left inside,Input.read,dite_eq_left fits]
      change (operandPoolBit.eval t j).testBit 0 =
        (operandPoolBit.eval t (Query.requestAddress 2 operandPoolLength.outputDegree t.length 0 j)).testBit 0
      simp [Query.requestAddress]
    · rw [Input.read,dite_eq_right inside,Input.read,dite_eq_right (by rwa [← len])]
  change referencePoolHeader.output t = _
  rw [same, operandPoolTape_eval factors divisor 0 (Nat.zero_le _)]
  simp only [Nat.zero_add, Nat.one_mul]

def operandReferencePrime : Query :=
  .pullback auxiliaryPrimeFromHeader referencePoolHeader.lengthQuery referencePoolHeader.bitQuery

def operandReferenceCofactor : Query :=
  .pullback basisCofactorAt referencePoolHeader.lengthQuery referencePoolHeader.bitQuery

theorem operandReferencePrime_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    operandReferencePrime.eval t i.val = auxiliaryPrime 0 (t.length.log2+1+r*w) i := by
  change auxiliaryPrimeFromHeader.eval (referencePoolHeader.output (operandTape factors divisor)) _ = _
  rw [referencePoolHeader_output, auxiliaryPrimeFromHeader_eval]

theorem operandReferenceCofactor_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    let q := auxiliaryPrime 0 (t.length.log2+1+r*w)
    operandReferenceCofactor.eval t i.val = cofactor q i % q i := by
  change basisCofactorAt.eval (referencePoolHeader.output (operandTape factors divisor)) _ = _
  rw [referencePoolHeader_output, basisCofactorAt_eval]

theorem operandReference_workspace (n : ℕ) :
    operandReferencePrime.workspaceBits n ≤ operandReferencePrime.workWords*operandReferencePrime.workDegree*Nat.clog 2 (n+2) ∧
      operandReferenceCofactor.workspaceBits n ≤
        operandReferenceCofactor.workWords*operandReferenceCofactor.workDegree*Nat.clog 2 (n+2) :=
  ⟨operandReferencePrime.workspaceBits_le n,operandReferenceCofactor.workspaceBits_le n⟩


/-- Enlarging the auxiliary pool leaves each earlier selected prime
at the same ascending rank. -/
theorem auxiliaryPrime_prefix (lower small large : ℕ) (order : small ≤ large)
    (i : Fin small) : auxiliaryPrime lower small i = auxiliaryPrime lower large (Fin.castLE order i) := by
  let A := primePoolBound lower small
  let B := primePoolBound lower large
  let p := auxiliaryPrime lower small i
  have inc : A ≤ B := by
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : lower+small+2 ≤ lower+large+2) 2)
  obtain ⟨_,pA,prime,notTwo⟩ := auxiliaryPrime_bounds lower small i
  have pB : p ≤ B := pA.trans inc
  let u : DepthReduction.Exact.ShorModExp.OddBankPrime B :=
    ⟨p, Finset.mem_erase.mpr ⟨notTwo,Nat.mem_primesLE.mpr ⟨pB,prime⟩⟩⟩
  let j := (sortedBank B).symm u
  have jp : sortedPrime B j = p := congrArg Subtype.val ((sortedBank B).apply_symm_apply u)
  have same : hits (mask (padding A)) p = hits (mask (padding B)) p := by
    unfold hits
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, mask_read, decide_eq_true_eq, oddPrimes,
      Finset.mem_erase,Nat.mem_primesLE]
    constructor
    · rintro ⟨lt,ne,_,xp⟩
      exact ⟨lt,ne,lt.le.trans pB,xp⟩
    · rintro ⟨lt,ne,_,xp⟩
      exact ⟨lt,ne,lt.le.trans pA,xp⟩
  have left : hits (mask (padding A)) p = (auxiliaryRank lower small i).val :=
    sortedPrime_hits A (auxiliaryRank lower small i)
  have right : hits (mask (padding B)) p = j.val := by rw [← jp]; exact sortedPrime_hits B j
  have idx : j = auxiliaryRank lower large (Fin.castLE order i) :=
    Fin.ext (right.symm.trans (same.symm.trans left))
  change p = sortedPrime B (auxiliaryRank lower large (Fin.castLE order i))
  rw [← idx,jp]

/-- The independent width-sized reference pool is the first block of
the larger extraction pool for every requested bit. -/
theorem referencePrime_eq_blockZero (lower bit width : ℕ) (i : Fin width) :
    auxiliaryPrime lower width i = auxiliaryBlock lower (bit+1) width 0 i := by
  have enough : width ≤ (bit+1)*width := Nat.le_mul_of_pos_left _ (by omega)
  rw [auxiliaryPrime_prefix lower width ((bit+1)*width) enough i]
  unfold auxiliaryBlock
  congr 1

/-- A block is an interval in the flattened prime tape. Applying the
same filter in that interval and on the block gives the same product.
In particular, omitting a flattened index gives the block cofactor. -/
theorem blockIntervalProduct {blocks width : ℕ} (block : Fin blocks)
    (q : Fin (blocks*width) → ℕ) (keep : Fin (blocks*width) → Prop) [DecidablePred keep] :
    (∏ j : Fin (blocks*width),
      if block.val*width ≤ j.val ∧ j.val < block.val*width+width ∧ keep j then q j else 1) =
      ∏ i : Fin width, if keep (finProdFinEquiv (block,i)) then q (finProdFinEquiv (block,i)) else 1 := by
  let embed : Fin width ↪ Fin (blocks*width) :=
    ⟨fun i => finProdFinEquiv (block,i), fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have val (i : Fin width) : (embed i).val = block.val*width+i.val := by
    change i.val+width*block.val = _
    ring
  have image : (Finset.univ.filter (fun i => keep (embed i))).map embed =
      Finset.univ.filter (fun j : Fin (blocks*width) =>
        block.val*width ≤ j.val ∧ j.val < block.val*width+width ∧ keep j) := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,good,rfl⟩
      rw [val]
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _,good⟩
    · rintro ⟨lo,hi,good⟩
      let i : Fin width := ⟨j.val-block.val*width,by omega⟩
      have eq : embed i = j := Fin.ext (by rw [val]; change block.val*width+(j.val-block.val*width) = _; omega)
      exact ⟨i,by rwa [eq],eq⟩
  rw [← Finset.prod_filter]
  change (∏ j ∈ _, q j) = ∏ i : Fin width, if keep (embed i) then q (embed i) else 1
  rw [← Finset.prod_filter, ← image, Finset.prod_map]


theorem blockIntervalCofactor {blocks width : ℕ} (lower : ℕ) (block : Fin blocks)
    (deleted : Fin width) :
    (∏ j : Fin (blocks*width),
      if block.val*width ≤ j.val ∧ j.val < block.val*width+width ∧
        j ≠ finProdFinEquiv (block,deleted) then auxiliaryPrime lower (blocks*width) j else 1) =
      cofactor (auxiliaryBlock lower blocks width block) deleted := by
  rw [blockIntervalProduct block (auxiliaryPrime lower (blocks*width))
    (· ≠ finProdFinEquiv (block,deleted))]
  unfold cofactor
  rw [show Finset.univ.erase deleted = Finset.univ.filter (fun j => j ≠ deleted) by ext; simp,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases eq : j = deleted
  · subst j
    simp
  · have ne : finProdFinEquiv (block,j) ≠ finProdFinEquiv (block,deleted) :=
      fun h => eq (congrArg Prod.snd (finProdFinEquiv.injective h))
    simp [ne,eq,auxiliaryBlock]

/-- The source-driven reference cofactor query uses the block-zero
coordinates of the full extraction schedule. -/
theorem operandReferenceCofactor_block_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (bit : ℕ) (i : Fin ((operandTape factors divisor).length.log2+1+r*w)) :
    let t := operandTape factors divisor
    let q := auxiliaryBlock 0 (bit+1) (t.length.log2+1+r*w) 0
    operandReferenceCofactor.eval t i.val = cofactor q i % q i := by
  dsimp only
  rw [operandReferenceCofactor_eval]
  let width := (operandTape factors divisor).length.log2+1+r*w
  have eq : auxiliaryPrime 0 width = auxiliaryBlock 0 (bit+1) width 0 :=
    funext (referencePrime_eq_blockZero 0 bit width)
  change cofactor (auxiliaryPrime 0 width) i % auxiliaryPrime 0 width i = _
  rw [eq]

/-- Request a prime coordinate of the full auxiliary basis for one
meaningful binary digit. The same address selects its short cofactor. -/
def operandAuxiliaryPosition (t : Input) (bit row : ℕ) : ℕ :=
  Query.requestAddress 2 4 t.length bit row

def operandAuxiliaryPrime : Query :=
  .pullbackIndexed 2 4 auxiliaryPrimeFromHeader operandPoolLength operandPoolBit

def operandAuxiliaryCofactor : Query :=
  .pullbackIndexed 2 4 basisCofactorAt operandPoolLength operandPoolBit

private theorem operandAuxiliary_query {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (outer : Query)
    (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (row : Fin ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    (Query.pullbackIndexed 2 4 outer operandPoolLength operandPoolBit).eval t
      (operandAuxiliaryPosition t bit row.val) =
        outer.eval (poolHeader 0 ((bit+1)*W)) row.val := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  have len := operandTape_length factors divisor
  change t.length = _ at len
  have log := Nat.log2_le_self t.length
  have width : W+1 < (t.length+2)^2 := by dsimp [W]; nlinarith
  have bitFits : bit < (t.length+2)^2 := by change bit ≤ W at fits; omega
  have rowFits : row.val < (t.length+2)^4 := by
    have bound : (bit+1)*W ≤ (t.length+2)^2*(t.length+2)^2 := by
      apply Nat.mul_le_mul <;> change bit ≤ W at fits <;> omega
    rw [show (t.length+2)^4 = (t.length+2)^2*(t.length+2)^2 by ring]
    exact row.isLt.trans_le bound
  let i := operandAuxiliaryPosition t bit row.val
  have packed : i < (t.length+2)^(2+4) := Query.requestAddress_lt rowFits
  obtain ⟨batch, index⟩ := Query.requestAddress_decode (request := bit) (degree := 2) rowFits
  change i / (t.length+2)^4 = bit % (t.length+2)^2 at batch
  change i % (t.length+2)^4 = row.val at index
  rw [Nat.mod_eq_of_lt bitFits] at batch
  change (Query.pullbackIndexed 2 4 outer operandPoolLength operandPoolBit).eval t i =
    outer.eval (poolHeader 0 ((bit+1)*W)) row.val
  rw [Query.eval, Nat.mod_eq_of_lt packed, batch, index]
  rw [← operandPoolTape_eval factors divisor bit fits]
  dsimp only [operandPoolTape]
  rw [Nat.mod_eq_of_lt bitFits]

theorem operandAuxiliaryPrime_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (row : Fin ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    operandAuxiliaryPrime.eval t (operandAuxiliaryPosition t bit row.val) =
      auxiliaryPrime 0 ((bit+1)*W) row := by
  dsimp only
  rw [operandAuxiliaryPrime, operandAuxiliary_query _ _ _ _ fits]
  exact auxiliaryPrimeFromHeader_eval _ _ row

theorem operandAuxiliaryCofactor_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (bit : ℕ) (fits : bit ≤ (operandTape factors divisor).length.log2+1+r*w)
    (row : Fin ((bit+1)*((operandTape factors divisor).length.log2+1+r*w))) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let q := auxiliaryPrime 0 ((bit+1)*W)
    operandAuxiliaryCofactor.eval t (operandAuxiliaryPosition t bit row.val) =
      cofactor q row % q row := by
  dsimp only
  rw [operandAuxiliaryCofactor, operandAuxiliary_query _ _ _ _ fits]
  exact basisCofactorAt_eval _ _ row

end DepthReduction.Uniform.ShorProductCoefficientCofactor
