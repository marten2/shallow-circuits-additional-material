module

public import DepthReduction.CatalystEncoding
public import DepthReduction.Parallel

/-! # Binary sum-coset states and their modular shift action

This is the state and translation identity of Lemma 1.1 in
`notes/exact-collapse-and-consequences.md`. -/

@[expose] public section

namespace DepthReduction.Exact.SumCoset

open Circuit BigOperators
open Catalyst.Encoding (binary half half_ne_zero)

noncomputable section

/-- The little-endian binary representation of each modular register. -/
def words (s k : ℕ) : ((Fin s × Fin k) → Bool) ≃ (Fin s → ZMod (2 ^ k)) :=
  Equiv.curry (Fin s) (Fin k) Bool |>.trans (Equiv.piCongrRight fun _ => (binary k).symm)

def total {s k : ℕ} (x : ((Fin s × Fin k) → Bool)) : ZMod (2 ^ k) :=
  ∑ i, words s k x i

/-- The real amplitude of each basis state in a uniform sum sector. -/
def coefficient (s k : ℕ) : ℝ :=
  (Real.sqrt ((2 ^ k : ℕ) ^ (s - 1) : ℕ))⁻¹

/-- Uniform superposition of binary words with prescribed modular sum. -/
def state {s k : ℕ} (q : ZMod (2 ^ k)) : Ket (Fin s × Fin k) :=
  fun x => if total x = q then (coefficient s k : ℂ) else 0

/-- Signed difference of the zero and half-modulus sectors on `k+1` bits per word. -/
def signed (s k : ℕ) : Ket (Fin s × Fin (k + 1)) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (state 0 - state (half k))

private def sectorEquiv (s k : ℕ) (q : ZMod (2 ^ k)) :
    {x : (Fin (s + 1) × Fin k) → Bool // total x = q} ≃ (Fin s → ZMod (2 ^ k)) where
  toFun x i := words (s + 1) k x.val i.succ
  invFun tail := ⟨(words (s + 1) k).symm (Fin.cons (q - ∑ i, tail i) tail), by
    simp [total, Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    apply (words (s + 1) k).injective
    rw [Equiv.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := x.property
      rw [total, Fin.sum_univ_succ] at h
      simpa using (eq_sub_of_add_eq h).symm
    · simp
  right_inv tail := by
    funext i
    simp

/-- Every prescribed-sum sector on `s+1` words has `(2^k)^s` basis labels. -/
theorem card_sector (s k : ℕ) (q : ZMod (2 ^ k)) :
    Fintype.card {x : (Fin (s + 1) × Fin k) → Bool // total x = q} = (2 ^ k) ^ s := by
  rw [Fintype.card_congr (sectorEquiv s k q)]
  simp [ZMod.card]

/-- Distinct sum sectors are orthogonal in the computational basis. -/
theorem state_orthogonal {s k : ℕ} {q r : ZMod (2 ^ k)} (h : q ≠ r) :
    ∑ x, (star (state (s := s) q x)) * state r x = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : total x = q
  · simp [state, hx, h]
  · simp [state, hx]

/-- Each uniform sum sector on a nonempty word register has squared norm one. -/
theorem state_normalized (s k : ℕ) (q : ZMod (2 ^ k)) :
    ∑ x, ‖state (s := s + 1) q x‖ ^ 2 = 1 := by
  classical
  have hp : (0 : ℝ) < ((2 ^ k : ℕ) ^ s : ℕ) := by positivity
  simp only [state, apply_ite (fun z : ℂ => ‖z‖), norm_zero,
    apply_ite (fun y : ℝ => y ^ 2), zero_pow (by decide : 2 ≠ 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, card_sector, Complex.norm_real, Real.norm_eq_abs,
    coefficient, Nat.add_sub_cancel]
  rw [sq_abs, inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']

/-- The signed difference state on a nonempty word register has squared norm one. -/
theorem signed_normalized (s k : ℕ) :
    ∑ x, ‖signed (s + 1) k x‖ ^ 2 = 1 := by
  have scale : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℂ))‖ ^ 2 = 2⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num)]
  have pointwise (x : (Fin (s + 1) × Fin (k + 1)) → Bool) :
      ‖signed (s + 1) k x‖ ^ 2 =
        2⁻¹ * (‖state 0 x‖ ^ 2 + ‖state (half k) x‖ ^ 2) := by
    change ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (state 0 x - state (half k) x)‖ ^ 2 = _
    rw [norm_mul, mul_pow, scale]
    by_cases h₀ : total x = 0
    · simp [state, h₀, Ne.symm (half_ne_zero k)]
    · simp [state, h₀]
  simp_rw [pointwise, ← Finset.mul_sum, Finset.sum_add_distrib, state_normalized]
  norm_num

/-- Independent modular translation on all words, acting on basis labels. -/
def shift {s k : ℕ} (d : Fin s → ZMod (2 ^ k)) : Equiv.Perm (((Fin s × Fin k) → Bool)) :=
  (words s k).trans ((Equiv.addRight d).trans (words s k).symm)

/-- A translation sends each sum sector to the sector with translated sum. -/
theorem state_shift {s k : ℕ} (q : ZMod (2 ^ k)) (d : Fin s → ZMod (2 ^ k)) :
    state q ∘ (shift d).symm = state (q + ∑ i, d i) := by
  funext x
  have total_shift : total ((shift d).symm x) = total x - ∑ i, d i := by
    simp [shift, total, Equiv.addRight, Finset.sum_add_distrib, sub_eq_add_neg]
  simp [state, total_shift, sub_eq_iff_eq_add]

private theorem half_add_half (k : ℕ) : half k + half k = 0 := by
  rw [← two_mul, half, ← pow_succ']
  exact_mod_cast ZMod.natCast_self (2 ^ (k + 1))

/-- Lemma 1.1, zero net shift. -/
theorem signed_shift_zero {s k : ℕ} (d : Fin s → ZMod (2 ^ (k + 1)))
    (h : ∑ i, d i = 0) :
    signed s k ∘ (shift d).symm = signed s k := by
  funext x
  have h₀ := congrFun (state_shift 0 d) x
  have h₁ := congrFun (state_shift (half k) d) x
  simp only [Function.comp_apply, h, add_zero] at h₀ h₁
  simp only [Function.comp_apply, signed, Pi.smul_apply, Pi.sub_apply, h₀, h₁]

/-- Lemma 1.1, half-modulus net shift. -/
theorem signed_shift_half {s k : ℕ} (d : Fin s → ZMod (2 ^ (k + 1)))
    (h : ∑ i, d i = half k) :
    signed s k ∘ (shift d).symm = -signed s k := by
  funext x
  have h₀ := congrFun (state_shift 0 d) x
  have h₁ := congrFun (state_shift (half k) d) x
  simp only [Function.comp_apply, h, zero_add, half_add_half] at h₀ h₁
  simp only [Function.comp_apply, signed, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, h₀, h₁,
    smul_eq_mul]
  ring

end
end DepthReduction.Exact.SumCoset
