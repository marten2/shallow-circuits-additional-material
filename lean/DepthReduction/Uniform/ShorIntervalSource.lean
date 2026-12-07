module

public import DepthReduction.Uniform.ShorModulusTape
public import DepthReduction.Uniform.ShorProductCoefficientBasis
public import Mathlib.Data.Nat.Bitwise

/-! # Source-generated rows for the final interval tests

A lower-than test uses one possible term per pivot bit, including the
bit just above the data word. A term is enabled when the endpoint has a
one at the pivot. It tests zero there and the endpoint's prefix above
the pivot. The two endpoint banks for each interval use the same binary
modulus on the original source tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open ShorUniform ShorProductCoefficientBasis
open DepthReduction.Exact.ShorModExp DepthReduction.Exact.DyadicCatalysis

private def paddedWidthAt : Query := .reindex paddedModulus.lengthQuery basisZero

private theorem paddedWidthAt_eval (src : Source) (request : ℕ) :
    paddedWidthAt.eval src.tape request = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length, List.length_nil, Nat.add_zero] at h
  exact h

/-- Read one bit of an endpoint using its multiple and digit requests. -/
@[no_expose] def endpointAt (multiple digit : Query) : Query :=
  .reindex sourceEndpointBit
    (.arithAt .add (.arithAt .mul multiple (.arithAt .add paddedWidthAt basisOne)) digit)

theorem endpointAt_eval (multiple digit : Query) (src : Source) (request k b : ℕ)
    (hk : multiple.eval src.tape request = k) (hb : digit.eval src.tape request = b)
    (ksmall : k ≤ src.paddedWidth) (bsmall : b < src.paddedWidth) :
    ((endpointAt multiple digit).eval src.tape request).testBit 0 =
      (k*src.modulus.toNat).testBit b := by
  change (sourceEndpointBit.eval src.tape
    (multiple.eval src.tape request*(paddedWidthAt.eval src.tape request+1)+digit.eval src.tape request)).testBit 0 = _
  rw [hk, hb, paddedWidthAt_eval]
  exact sourceEndpointBit_eval src src.paddedWidth k ⟨b,bsmall⟩ le_rfl ksmall

/-- Two enabled pivots cannot certify the same word. -/
def PivotTest (a endpoint pivot : ℕ) : Prop :=
  a.testBit pivot = false ∧ endpoint.testBit pivot = true ∧
    ∀ j, pivot < j → a.testBit j = endpoint.testBit j

theorem pivot_unique {a endpoint p q : ℕ} (first : PivotTest a endpoint p)
    (second : PivotTest a endpoint q) : p = q := by
  rcases lt_trichotomy p q with pq | eq | qp
  · have h := first.2.2 q pq
    rw [second.1, second.2.1] at h
    contradiction
  · exact eq
  · have h := second.2.2 p qp
    rw [first.1, first.2.1] at h
    contradiction

theorem lt_iff_pivot (a endpoint w : ℕ) (efit : endpoint ≤ 2^w) :
    a < endpoint ↔ ∃ p : Fin (w+1), PivotTest a endpoint p.val := by
  constructor
  · intro less
    have ne : a ^^^ endpoint ≠ 0 := by
      intro z
      have eq : a = endpoint := by
        apply Nat.eq_of_testBit_eq
        intro j
        have h := congrArg (fun t : ℕ => t.testBit j) z
        rw [Nat.testBit_xor, Nat.zero_testBit] at h
        cases ha : a.testBit j <;> cases hb : endpoint.testBit j <;> simp_all
      exact less.ne eq
    obtain ⟨p, hp, hi⟩ := Nat.exists_most_significant_bit ne
    have agree (j : ℕ) (hj : p < j) : a.testBit j = endpoint.testBit j := by
      have h := hi j hj
      rw [Nat.testBit_xor] at h
      cases ha : a.testBit j <;> cases hb : endpoint.testBit j <;> simp_all
    rw [Nat.testBit_xor] at hp
    have bits : a.testBit p = false ∧ endpoint.testBit p = true := by
      cases ha : a.testBit p <;> cases hb : endpoint.testBit p <;> simp_all
      exact (not_lt_of_ge less.le (Nat.lt_of_testBit p hb ha (fun j hj => (agree j hj).symm))).elim
    have fits : p < w+1 := by
      by_contra! bad
      have limit := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      have top : endpoint < 2^p :=
        efit.trans_lt ((Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)).trans_le limit)
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt top).symm.trans bits.2)
    exact ⟨⟨p,fits⟩,bits.1,bits.2,agree⟩
  · rintro ⟨p,h⟩
    exact Nat.lt_of_testBit p.val h.1 h.2.1 h.2.2

/-- A bounded-width clause uses only data wires below the word width.
The pivot at the word width represents the all-true term when the
endpoint is the upper boundary. -/
def Clause (endpoint w : ℕ) (p : Fin (w+1)) (x : Fin w → Bool) : Prop :=
  endpoint.testBit p.val = true ∧
    (∀ j : Fin w, j.val = p.val → x j = false) ∧
    (∀ j : Fin w, p.val < j.val → x j = endpoint.testBit j.val)

instance (endpoint w : ℕ) (p : Fin (w+1)) (x : Fin w → Bool) :
    Decidable (Clause endpoint w p x) := by
  unfold Clause
  infer_instance

theorem clause_iff_pivot (endpoint w : ℕ) (h : endpoint ≤ 2^w)
    (p : Fin (w+1)) (x : Fin w → Bool) :
    Clause endpoint w p x ↔ PivotTest (wordValue x).toNat endpoint p.val := by
  let a := wordValue x
  have cal (j : Fin w) : x j = a.toNat.testBit j.val :=
    (congrFun ((wordEquiv w).apply_symm_apply x) j).symm
  have highA {j : ℕ} (le : w ≤ j) : a.toNat.testBit j = false :=
    Nat.testBit_eq_false_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) le))
  constructor
  · rintro ⟨hp,hzero,higher⟩
    refine ⟨?_,hp,fun j hj => ?_⟩
    · by_cases lo : p.val < w
      · let i : Fin w := ⟨p.val,lo⟩
        exact (cal i).symm.trans (hzero i rfl)
      · exact highA (by omega)
    · by_cases lo : j < w
      · let i : Fin w := ⟨j,lo⟩
        exact (cal i).symm.trans (higher i hj)
      · have top : endpoint < 2^j := by
          by_cases upper : w < j
          · exact h.trans_lt (Nat.pow_lt_pow_right (by decide) upper)
          · have eq : j = w := by omega
            subst j
            apply lt_of_le_of_ne h
            intro edge
            exact (Nat.ne_of_gt hj) (by simpa only [edge, Nat.testBit_two_pow, decide_eq_true_eq] using hp)
        exact (highA (by omega)).trans (Nat.testBit_eq_false_of_lt top).symm
  · rintro ⟨hz,hp,hh⟩
    exact ⟨hp,fun j he => by rw [cal j,he,hz],fun j hj => (cal j).trans (hh _ hj)⟩

/-- Return the two dual-rail incidences for the comparison term. For
bits above the pivot, the literal is selected from the endpoint bit.
The pivot itself selects the negative rail. -/
@[no_expose] def clauseEdgeAt (positive : Bool) (multiple pivot digit : Query) : Query :=
  let above := Query.arithAt .less pivot digit
  let bit := Query.arithAt .mod (endpointAt multiple digit) basisTwo
  if positive then .arithAt .mul above bit
  else
    let below := Query.arithAt .less digit pivot
    .arithAt .sub (.arithAt .sub basisOne below) (.arithAt .mul above bit)

theorem clauseEdgeAt_eval (positive : Bool) (multiple pivot digit : Query) (src : Source)
    (request k p j : ℕ) (hk : multiple.eval src.tape request = k) (hp : pivot.eval src.tape request = p)
    (hj : digit.eval src.tape request = j) (ksmall : k ≤ src.paddedWidth) (jsmall : j < src.paddedWidth) :
    ((clauseEdgeAt positive multiple pivot digit).eval src.tape request).testBit 0 =
      if positive then decide (p < j) && (k*src.modulus.toNat).testBit j
      else decide (j = p) || (decide (p < j) && !(k*src.modulus.toNat).testBit j) := by
  have bit := endpointAt_eval multiple digit src request k j hk hj ksmall jsmall
  have even (n : ℕ) : n % 2 = (n.testBit 0).toNat := by
    rw [Nat.testBit_zero]
    have h := Nat.mod_lt n (by decide : 0 < 2)
    by_cases one : n%2 = 1
    · simp [one]
    · simp [show n%2 = 0 by omega]
  have two : basisTwo.eval src.tape request = 2 := by
    change 2 % (src.tape.length+2)^2 = 2
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide : 2 < 2^2)
      (Nat.pow_le_pow_left (by omega) 2))
  cases positive
  · change ((1 - (if digit.eval src.tape request < pivot.eval src.tape request then 1 else 0) -
      (if pivot.eval src.tape request < digit.eval src.tape request then 1 else 0) *
      ((endpointAt multiple digit).eval src.tape request % basisTwo.eval src.tape request)).testBit 0) = _
    rw [hp, hj, two, even, bit]
    rcases lt_trichotomy j p with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h]
      cases (k*src.modulus.toNat).testBit j <;> simp [h, h.ne.symm]
  · change (((if pivot.eval src.tape request < digit.eval src.tape request then 1 else 0) *
      ((endpointAt multiple digit).eval src.tape request % basisTwo.eval src.tape request)).testBit 0) = _
    rw [hp, hj, two, even, bit]
    by_cases h : p < j
    · rw [ite_eq_left h]
      cases (k*src.modulus.toNat).testBit j <;> simp [h]
    · simp [h]

/-- The disjoint pivot terms, followed by XOR of the two comparison
bits, give the exact interval flags used by the remainder circuit. -/
theorem remainderFlags_pivot (s w N : ℕ) (j : Fin (s+1)) (x : Fin w → Bool)
    (limit : (s+1)*N ≤ 2^w) :
    remainderFlags s w N x j =
      xor (decide (∃ p : Fin (w+1), Clause (j.val*N) w p x))
        (decide (∃ p : Fin (w+1), Clause ((j.val+1)*N) w p x)) := by
  let a := (wordValue x).toNat
  have bound (k : ℕ) (hk : k ≤ s+1) : k*N ≤ 2^w :=
    (Nat.mul_le_mul_right _ hk).trans limit
  have step (k : ℕ) (hk : k ≤ s+1) :
      (∃ p : Fin (w+1), Clause (k*N) w p x) ↔ a < k*N := by
    simp_rw [clause_iff_pivot (k*N) w (bound k hk)]
    exact (lt_iff_pivot a (k*N) w (bound k hk)).symm
  have decision (k : ℕ) (hk : k ≤ s+1) :
      decide (∃ p : Fin (w+1), Clause (k*N) w p x) = decide (a < k*N) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using step k hk
  rw [decision j.val j.isLt.le, decision (j.val+1) j.isLt]
  have ordered : j.val*N ≤ (j.val+1)*N := Nat.mul_le_mul_right N (Nat.le_succ j.val)
  change decide (j.val*N ≤ a ∧ a < (j.val+1)*N) =
    xor (decide (a < j.val*N)) (decide (a < (j.val+1)*N))
  by_cases lo : a < j.val*N <;> by_cases hi : a < (j.val+1)*N <;> simp [lo,hi] <;> omega

theorem sourceRemainderPivot_parameters (src : Source) (a : ℕ) (valid : src.ValidFor a) :
    let s := oddBankSize src.crtBound
    let w := src.residueWidth + Nat.clog 2 (s+1)
    (s+1)*src.modulus.toNat ≤ 2^w ∧ w < src.paddedWidth ∧ s+1 ≤ src.paddedWidth := by
  dsimp only
  let s := oddBankSize src.crtBound
  let c := Nat.clog 2 (s+1)
  have sfit : s+1 ≤ src.paddedWidth := (sourceRemainderParameters_fit src).1
  refine ⟨?_, ?_, sfit⟩
  · rw [show src.residueWidth+Nat.clog 2 (s+1) = c+src.residueWidth by dsimp [c]; omega, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) valid.2.1
  · change src.residueWidth+c < src.paddedWidth
    have ssize : s ≤ src.crtBound+1 := oddBankSize_bound src.crtBound
    have cfit : c ≤ s := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := s))
    have tape := src.tape_length
    unfold Source.paddedWidth Source.crtBound at *
    omega

end DepthReduction.Uniform.ShorIntervalSource
