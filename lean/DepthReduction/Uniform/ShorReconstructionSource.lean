module

public import DepthReduction.Uniform.ShorProductRemainderSource
public import DepthReduction.Uniform.ShorProductResidues
public import DepthReduction.Uniform.ShorProductCoefficientStream

/-! # Source-derived CRT reconstruction arm queries

The weighted reconstruction rows are indexed by a bank coordinate,
a count, and an output digit. Both halves of the lookup use the same
canonical small CRT coefficient. The large cofactor is only accessed
through the binary remainder query.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorReconstructionSource

open ShorUniform ShorCRTBankRank ShorArithmeticTape
open ShorProductCoefficientStream ShorProductResidues ShorWideArithmetic
open ShorWideCorrectionTape ShorProductRemainderSource
open ShorProductCoefficientBasis CircuitCode SerializedScan ShorTables

private theorem two_eval (t : Input) (i : ℕ) : basisTwo.eval t i = 2 := by
  change 2 % (t.length+2)^2 = 2
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_left (by omega) 2))

open DepthReduction.Exact.ShorModExp DepthReduction.Exact.CatalyticQFT
open DepthReduction.Exact.DyadicCatalysis (wordValue)

private noncomputable abbrev modulus (src : Source) := oddBankModulus src.crtBound

private theorem bankLower (src : Source) : 7 ≤ src.crtBound := by
  unfold Source.crtBound
  omega

private theorem modulusFit (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    0 < modulus src i ∧ modulus src i ≤ src.crtBound := by
  have h := oddBankPrime_properties (bankLower src) i
  exact ⟨Nat.pow_pos h.1.pos, h.2.2⟩

private def primeAt (rank : Query) : Query := .reindex sourceCRTPrime rank

private def modulusAt (rank : Query) : Query := .reindex sourceCRTModulus (primeAt rank)

private def candidateLength : Query := .reindex candidateTapeTransducer.lengthQuery basisZero

private def candidateBase : Query := .arithAt .add candidateLength basisTwo

private def shortBase : Query :=
  .arithAt .add (.arithAt .mul candidateBase candidateBase) basisOne

private def shortCofactorAt (rank : Query) : Query :=
  .reindex sourceProductResidue
    (.arithAt .add (.arithAt .mul (primeAt rank) shortBase) (modulusAt rank))

/-- The local CRT coefficient for a weighted count, in canonical sorted
bank order. All three short fields are queries on the original tape. -/
@[no_expose] def armCoefficientAt (degree : ℕ) (rank count : Query) : Query :=
  let q := modulusAt rank
  coefficientAt degree q (.arithAt .mod count q) (shortCofactorAt rank)

theorem armCoefficientAt_eval (degree : ℕ) (rank count : Query) (src : Source)
    (request y : ℕ) (i : Fin (oddBankSize src.crtBound)) (fit : request < (src.tape.length+2)^degree)
    (rankValue : rank.eval src.tape request = i.val) (countValue : count.eval src.tape request = y) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    (armCoefficientAt degree rank count).eval src.tape request =
      maskCRTTable (q j) (maskCRTWeight q j) (y%q j) (maskCRTWeight_coprime q pair j) := by
  let j := sortedPermutation src.crtBound i
  let q := modulus src
  let Q := maskCRTWeight q j
  have primeValue : (primeAt rank).eval src.tape request = oddBankPrime src.crtBound j := by
    change sourceCRTPrime.eval src.tape (rank.eval src.tape request) = _
    rw [rankValue]
    exact (sourceCRTFields_eval src i).1
  have modValue : (modulusAt rank).eval src.tape request = q j := by
    change sourceCRTModulus.eval src.tape (sourceCRTPrime.eval src.tape (rank.eval src.tape request)) = _
    rw [rankValue]
    exact (sourceCRTFields_eval src i).2.1
  have len : candidateLength.eval src.tape request = (candidateTape src).length := by
    have h := congrArg Input.length (candidateTapeTransducer_output src)
    change candidateLength.eval src.tape 0 = _ at h
    exact h
  have qcap : q j ≤ auxiliaryBound (candidateTape src) := by
    have h := (modulusFit src j).2.trans (cofactorScales_fit src)
    unfold auxiliaryBound
    exact h.trans (by nlinarith)
  have shortValue : (shortCofactorAt rank).eval src.tape request = Q%q j := by
    change sourceProductResidue.eval src.tape
      ((primeAt rank).eval src.tape request *
        ((candidateLength.eval src.tape request + basisTwo.eval src.tape request) *
          (candidateLength.eval src.tape request + basisTwo.eval src.tape request) +
          basisOne.eval src.tape request) + (modulusAt rank).eval src.tape request) = _
    rw [primeValue, modValue, len, two_eval,
      show basisOne.eval src.tape request = 1 from rfl, ← Nat.pow_two]
    exact sourceCofactorResidue_eval src j (q j) (modulusFit src j).1 qcap
  have observed : (Query.arithAt .mod count (modulusAt rank)).eval src.tape request = y%q j := by
    change count.eval src.tape request % (modulusAt rank).eval src.tape request = _
    rw [countValue, modValue]
  exact coefficientAt_eval degree (modulusAt rank) (.arithAt .mod count (modulusAt rank))
    (shortCofactorAt rank) src.tape request (q j) y Q fit (modulusFit src j).1
    (maskCRTWeight_coprime q (oddBankModulus_coprime (bankLower src)) j) modValue observed shortValue

private def roundingScale : Query := .arithAt .mul basisTwo (.reindex sourceCorrectionRows basisZero)

private theorem roundingScale_eval (src : Source) (request : ℕ) :
    roundingScale.eval src.tape request = 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2) := by
  change basisTwo.eval src.tape request * sourceCorrectionRows.eval src.tape 0 = _
  rw [two_eval, sourceCorrectionRows_eval, show Nat.clog 2 (oddBankSize src.crtBound+1)+2 =
    (Nat.clog 2 (oddBankSize src.crtBound+1)+1)+1 by omega, pow_succ]
  exact Nat.mul_comm _ _

private def roundedAt (degree : ℕ) (rank count : Query) : Query :=
  let q := modulusAt rank
  .arithAt .div (.arithAt .sub (.arithAt .add
    (.arithAt .mul roundingScale (armCoefficientAt degree rank count)) q) basisOne) q

private def halve : Code 3 := .set 1 (.arith .div (.reg 1) (.const 2))

@[no_expose] def shortBit : Query :=
  .counter ⟨2, 1, .seq (unary 0 1) (.seq (unary 0 2)
    (.seq (.repeat (.reg 2) halve) (.set 0 (.arith .mod (.reg 1) (.const 2)))))⟩

theorem shortBit_eval (value digit : ℕ) :
    shortBit.eval (Input.ofList (putNat value ++ putNat digit)) 0 = (value.testBit digit).toNat := by
  let t := Input.ofList (putNat value ++ putNat digit)
  let cap := (t.length+2)^2
  have lt : t.length+2 < cap := by dsimp [cap]; nlinarith
  have pos : 0 < cap := by omega
  let z : Fin 3 → Fin cap := fun _ => ⟨0,pos⟩
  let a := (unary 0 1).run pos t 0 z
  let b := (unary 0 2).run pos t 0 a
  obtain ⟨a0,a1,_⟩ := unary_correct t 0 (show 1 < cap by omega) z 0 1 (by decide)
    [] (putNat digit) value (by simp [t]) (by omega) rfl
  obtain ⟨_,b2,bframe⟩ := unary_correct t 0 (show 1 < cap by omega) a 0 2 (by decide)
    (putNat value) [] digit (by simp [t]) (by omega)
    (by simpa only [List.length_nil, Nat.zero_add] using a0)
  have bv : (b 1).val = value :=
    (congrArg Fin.val (bframe 1 (by decide) (by decide))).trans a1
  let step := halve.run pos t 0
  have iterate (k : ℕ) : ((step^[k] b) 1).val = value / 2^k := by
    induction k with
    | zero => simpa using bv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let s := step^[k] b
      change (((s 1).val / (2 % cap)) % cap) = _
      rw [Nat.mod_eq_of_lt (by omega : 2 < cap), Nat.mod_eq_of_lt
        ((Nat.div_le_self _ _).trans_lt (s 1).isLt), show (s 1).val = _ from ih,
        Nat.div_div_eq_div_mul, pow_succ]
  let final := step^[(b 2).val] b
  change (((final 1).val % (2%cap))%cap) = _
  rw [Nat.mod_eq_of_lt (by omega : 2 < cap),
    Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2)).trans (by omega)),
    show (final 1).val = value / 2^digit by dsimp only [final]; rw [b2, iterate],
    Nat.testBit_eq_decide_div_mod_eq]
  have casesBit := Nat.mod_lt (value / 2^digit) (by decide : 0 < 2)
  by_cases h : value / 2^digit % 2 = 1
  · simp [h]
  · simp [show value / 2^digit % 2 = 0 by omega]

/-- The rounded arm lookup bit is produced directly from the input tape,
with no inverse, count table or rounded word on that tape. -/
@[no_expose] def roundedArmBitAt (degree : ℕ) (rank count digit : Query) : Query :=
  readRecordAt degree shortBit [roundedAt degree rank count, digit]

theorem roundedArmBitAt_eval (degree : ℕ) (rank count digit : Query) (src : Source)
    (request y bit : ℕ) (i : Fin (oddBankSize src.crtBound))
    (fit : request < (src.tape.length+2)^degree)
    (rankValue : rank.eval src.tape request = i.val) (countValue : count.eval src.tape request = y)
    (digitValue : digit.eval src.tape request = bit) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let u := maskCRTTable (q j) (maskCRTWeight q j) (y%q j) (maskCRTWeight_coprime q pair j)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    ((roundedArmBitAt degree rank count digit).eval src.tape request).testBit 0 =
      (⌈(D : ℝ)*(u : ℝ)/(q j : ℝ)⌉₊ : ℕ).testBit bit := by
  let q := modulus src
  let j := sortedPermutation src.crtBound i
  let pair := oddBankModulus_coprime (bankLower src)
  let cop := maskCRTWeight_coprime q pair j
  let inv := inverseResidue (q j) (maskCRTWeight q j) cop
  let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
  have modValue : (modulusAt rank).eval src.tape request = q j := by
    change sourceCRTModulus.eval src.tape (sourceCRTPrime.eval src.tape (rank.eval src.tape request)) = _
    rw [rankValue]
    exact (sourceCRTFields_eval src i).2.1
  have coef := armCoefficientAt_eval degree rank count src request y i fit rankValue countValue
  have qpos := (modulusFit src j).1
  have val : (roundedAt degree rank count).eval src.tape request = rounded (q j) inv D y := by
    change (roundingScale.eval src.tape request * (armCoefficientAt degree rank count).eval
      src.tape request + (modulusAt rank).eval src.tape request - 1) /
      (modulusAt rank).eval src.tape request = _
    rw [roundingScale_eval, modValue, coef]
    unfold rounded inv
    rw [coefficient_eq_maskCRTTable _ _ _ _ qpos]
  rw [roundedArmBitAt, readRecordAt_eval _ _ _ _ _ fit]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, val, digitValue,
    shortBit_eval]
  change ((rounded (q j) inv D y).testBit bit).toNat.testBit 0 = _
  rw [rounded_eq_real _ _ _ _ qpos]
  unfold inv
  rw [coefficient_eq_maskCRTTable _ _ _ _ qpos]
  have toBit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
  rw [toBit]
  simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  rfl

private def wideRequestAt (degree : ℕ) (rank count digit : Query) : Query :=
  let stride := .arithAt .add candidateLength basisOne
  let omitted := .arithAt .mul (primeAt rank) stride
  let scaled := .arithAt .add omitted (armCoefficientAt degree rank count)
  .arithAt .add (.arithAt .mul (.arithAt .mul scaled basisTwo) stride) digit

/-- The wide half of the same weighted lookup requests the remainder of
the correctly scaled cofactor modulo the original binary target modulus. -/
@[no_expose] def wideArmBitAt (degree : ℕ) (rank count digit : Query) : Query :=
  .reindex (sourceWideBit productRemainderBits) (wideRequestAt degree rank count digit)

theorem wideArmBitAt_eval (degree : ℕ) (rank count digit : Query) (src : Source)
    (request y : ℕ) (bit : Fin src.residueWidth) (i : Fin (oddBankSize src.crtBound))
    (fit : request < (src.tape.length+2)^degree) (positive : 0 < src.modulus.toNat)
    (rankValue : rank.eval src.tape request = i.val) (countValue : count.eval src.tape request = y)
    (digitValue : digit.eval src.tape request = bit.val) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let u := maskCRTTable (q j) (maskCRTWeight q j) (y%q j) (maskCRTWeight_coprime q pair j)
    ((wideArmBitAt degree rank count digit).eval src.tape request).testBit 0 =
      ((u * maskCRTWeight q j) % src.modulus.toNat).testBit bit.val := by
  let q := modulus src
  let j := sortedPermutation src.crtBound i
  let pair := oddBankModulus_coprime (bankLower src)
  let u := maskCRTTable (q j) (maskCRTWeight q j) (y%q j) (maskCRTWeight_coprime q pair j)
  have coef : (armCoefficientAt degree rank count).eval src.tape request = u :=
    armCoefficientAt_eval degree rank count src request y i fit rankValue countValue
  have primeValue : (primeAt rank).eval src.tape request = oddBankPrime src.crtBound j := by
    change sourceCRTPrime.eval src.tape (rank.eval src.tape request) = _
    rw [rankValue]
    exact (sourceCRTFields_eval src i).1
  have len : candidateLength.eval src.tape request = (candidateTape src).length :=
    congrArg Input.length (candidateTapeTransducer_output src)
  have address : (wideRequestAt degree rank count digit).eval src.tape request =
      requestPosition (candidateTape src) (oddBankPrime src.crtBound j) u false bit.val := by
    change (((primeAt rank).eval src.tape request * (candidateLength.eval src.tape request+1) +
      (armCoefficientAt degree rank count).eval src.tape request) * basisTwo.eval src.tape request) *
      (candidateLength.eval src.tape request+1) + digit.eval src.tape request = _
    rw [primeValue, len, coef, two_eval, digitValue]
    rfl
  have uFit : u ≤ (candidateTape src).length :=
    ((maskCRTTable_modEq (q j) (maskCRTWeight q j) (y%q j) (maskCRTWeight_coprime q pair j)
      (modulusFit src j).1).1.le.trans (modulusFit src j).2).trans (cofactorScales_fit src)
  change ((sourceWideBit productRemainderBits).eval src.tape
    ((wideRequestAt degree rank count digit).eval src.tape request)).testBit 0 = _
  rw [address]
  exact sourceCofactorBit_eval productRemainderBits src j u bit.castSucc positive uFit

theorem armLookup_workspace (degree : ℕ) (rank count digit : Query) :
    ∃ C, ∀ n, max ((roundedArmBitAt degree rank count digit).workspaceBits n)
      ((wideArmBitAt degree rank count digit).workspaceBits n) ≤ C * Nat.clog 2 (n+2) := by
  let a := roundedArmBitAt degree rank count digit
  let b := wideArmBitAt degree rank count digit
  refine ⟨max (a.workWords * a.workDegree) (b.workWords * b.workDegree), fun n => ?_⟩
  exact max_le (le_trans (a.workspaceBits_le n) (Nat.mul_le_mul_right _ (le_max_left ..)))
    (le_trans (b.workspaceBits_le n) (Nat.mul_le_mul_right _ (le_max_right ..)))

/-- The three fields of an arm-table request use source-length strides.
Each field has two words' worth of bits in the bounded counter model. -/
def armPosition (t : Input) (rank count digit : ℕ) : ℕ :=
  addressOf t 2 (addressOf t 2 rank count) digit

private def armRank : Query := .reindex (packedRequest 2 2) (packedRequest 4 2)
private def armCountIndex : Query := .reindex (packedOffset 2 2) (packedRequest 4 2)
private def armDigit : Query := packedOffset 4 2

private theorem addressBound (t : Input) {k d r j : ℕ}
    (hr : r < (t.length+2)^k) (hj : j < (t.length+2)^d) :
    addressOf t d r j < (t.length+2)^(k+d) := by
  simpa only [addressOf, Query.requestAddress, Nat.mod_eq_of_lt hr] using
    Query.requestAddress_lt (degree := k) (request := r) hj

private theorem armPosition_fields (t : Input) (r y b : ℕ)
    (hr : r < (t.length+2)^2) (hy : y < (t.length+2)^2) (hb : b < (t.length+2)^2) :
    let p := armPosition t r y b
    p < (t.length+2)^6 ∧ armRank.eval t p = r ∧ armCountIndex.eval t p = y ∧ armDigit.eval t p = b := by
  have fit : addressOf t 2 r y < (t.length+2)^4 := addressBound t hr hy
  obtain ⟨outer, digit⟩ := packedSplit_eval 4 2 t (addressOf t 2 r y) b fit hb
  obtain ⟨rank, count⟩ := packedSplit_eval 2 2 t r y hr hy
  refine ⟨addressBound t fit hb, ?_, ?_, digit⟩
  · change (packedRequest 2 2).eval t ((packedRequest 4 2).eval t (armPosition t r y b)) = r
    rwa [armPosition, outer]
  · change (packedOffset 2 2).eval t ((packedRequest 4 2).eval t (armPosition t r y b)) = y
    rwa [armPosition, outer]

/-- Fixed truth-bit queries with no free query parameters. Callers select
the rounded or modular output bank when placing the lookup. -/
@[no_expose] def roundedArmBit : Query := roundedArmBitAt 6 armRank armCountIndex armDigit
@[no_expose] def wideArmBit : Query := wideArmBitAt 6 armRank armCountIndex armDigit

private theorem sourceSquareBounds (src : Source) (b : ℕ)
    (bfit : b ≤ src.tape.length) (i : Fin (oddBankSize src.crtBound))
    (x : Fin (oddBankSize src.crtBound) × Fin b → Bool) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    i.val < (src.tape.length+2)^2 ∧ armCount q x j < (src.tape.length+2)^2 := by
  have bound := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have s : oddBankSize src.crtBound ≤ src.tape.length := (oddBankSize_bound _).trans K
  have lt : src.tape.length^2 < (src.tape.length+2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have qfit := modulusFit src (sortedPermutation src.crtBound i)
  have h := (armCount_bound _ x _ qfit.1).trans
    (Nat.mul_le_mul bfit (qfit.2.trans (by omega : src.crtBound ≤ src.tape.length)))
  exact ⟨i.isLt.trans_le (s.trans (by nlinarith [Nat.zero_le src.tape.length])),
    (h.trans_eq (Nat.pow_two _).symm).trans_lt lt⟩

/-- On the actual occurrence count, the fixed rounded-bit query agrees
with the first half of the physical reconstruction's row function. -/
theorem roundedArmBit_row (src : Source) (b h : ℕ) (bfit : b ≤ src.tape.length)
    (x : Fin (oddBankSize src.crtBound) × Fin b → Bool)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin h) (bitfit : bit.val < (src.tape.length+2)^2) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    (roundedArmBit.eval src.tape (armPosition src.tape i.val (armCount q x j) bit.val)).testBit 0 =
      reconstructionArmBits q pair b h src.residueWidth D src.modulus.toNat x (j, .inl bit) := by
  obtain ⟨rank, count⟩ := sourceSquareBounds src b bfit i x
  obtain ⟨fit, a, y, j⟩ := armPosition_fields _ _ _ _ rank count bitfit
  dsimp only
  rw [roundedArmBit, roundedArmBitAt_eval _ _ _ _ _ _ _ _ i fit a y j]
  unfold reconstructionArmBits
  rw [armCount_modEq]
  simp only [Prod.fst, Prod.snd, Sum.elim_inl, Nat.cast_pow, Nat.cast_ofNat]

/-- On the same count and sorted bank chart, the wide-bit query agrees
with the second half of the physical reconstruction's row function. -/
theorem wideArmBit_row (src : Source) (b h : ℕ) (bfit : b ≤ src.tape.length)
    (x : Fin (oddBankSize src.crtBound) × Fin b → Bool)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin src.residueWidth) (positive : 0 < src.modulus.toNat) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    (wideArmBit.eval src.tape (armPosition src.tape i.val (armCount q x j) bit.val)).testBit 0 =
      reconstructionArmBits q pair b h src.residueWidth D src.modulus.toNat x (j, .inr bit) := by
  obtain ⟨rank,count⟩ := sourceSquareBounds src b bfit i x
  have tape := src.tape_length
  have bitfit : bit.val < (src.tape.length+2)^2 :=
    bit.isLt.trans_le ((show src.residueWidth ≤ src.tape.length by omega).trans (by nlinarith))
  obtain ⟨fit, a, y, j⟩ := armPosition_fields _ _ _ _ rank count bitfit
  dsimp only
  rw [wideArmBit, wideArmBitAt_eval _ _ _ _ _ _ _ _ i fit positive a y j]
  unfold reconstructionArmBits
  rw [armCount_modEq]
  rfl

/-- The rounded lookup consumes the binary value itself. The weighted count
used by a threshold implementation is just one way to supply its residue. -/
theorem roundedArmBit_value (src : Source) (b h : ℕ)
    (x : Fin (oddBankSize src.crtBound) × Fin b → Bool)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin h)
    (fit : (wordValue (fun k : Fin b => x (sortedPermutation src.crtBound i,k))).toNat <
      (src.tape.length+2)^2) (bitfit : bit.val < (src.tape.length+2)^2) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    let value := (wordValue (fun k : Fin b => x (j,k))).toNat
    (roundedArmBit.eval src.tape (armPosition src.tape i.val value bit.val)).testBit 0 =
      reconstructionArmBits q pair b h src.residueWidth D src.modulus.toNat x (j, .inl bit) := by
  let value := (wordValue (fun k : Fin b => x (sortedPermutation src.crtBound i,k))).toNat
  have K : src.crtBound+1 ≤ src.tape.length := by
    have := src.tape_length
    unfold Source.crtBound
    omega
  have rank : i.val < (src.tape.length+2)^2 :=
    i.isLt.trans_le ((oddBankSize_bound _).trans (K.trans (by nlinarith)))
  obtain ⟨p, r, v, j⟩ := armPosition_fields src.tape i.val value bit.val rank fit bitfit
  dsimp only
  rw [roundedArmBit,roundedArmBitAt_eval _ _ _ _ _ _ _ _ i p r v j]
  simp [reconstructionArmBits,value,Nat.cast_pow]

/-- Likewise, the modular lookup needs only the canonical residue word. -/
theorem wideArmBit_value (src : Source) (b h : ℕ)
    (x : Fin (oddBankSize src.crtBound) × Fin b → Bool)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin src.residueWidth)
    (fit : (wordValue (fun k : Fin b => x (sortedPermutation src.crtBound i,k))).toNat <
      (src.tape.length+2)^2) (positive : 0 < src.modulus.toNat) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    let value := (wordValue (fun k : Fin b => x (j,k))).toNat
    (wideArmBit.eval src.tape (armPosition src.tape i.val value bit.val)).testBit 0 =
      reconstructionArmBits q pair b h src.residueWidth D src.modulus.toNat x (j, .inr bit) := by
  let value := (wordValue (fun k : Fin b => x (sortedPermutation src.crtBound i,k))).toNat
  have K : src.crtBound+1 ≤ src.tape.length := by
    have := src.tape_length
    unfold Source.crtBound
    omega
  have rank : i.val < (src.tape.length+2)^2 :=
    i.isLt.trans_le ((oddBankSize_bound _).trans (K.trans (by nlinarith)))
  have bitfit : bit.val < (src.tape.length+2)^2 := by
    have t := src.tape_length
    exact bit.isLt.trans_le ((show src.residueWidth ≤ src.tape.length by omega).trans (by nlinarith))
  obtain ⟨p, r, v, j⟩ := armPosition_fields src.tape i.val value bit.val rank fit bitfit
  dsimp only
  rw [wideArmBit,wideArmBitAt_eval _ _ _ _ _ _ _ _ i p positive r v j]
  rfl

end DepthReduction.Uniform.ShorReconstructionSource
