module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic

/-! # Matrix element of the endpoint-flagged phase-gradient gadget

The sum ranges over the labels kept by the zero flag in Lemma 2.1. -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open scoped ComplexConjugate

noncomputable section

/-- Amplitude of a phase-gradient state in the computational basis. -/
def gradient (m : ℕ) (θ : ℝ) (j : Fin (m + 1)) : ℂ :=
  ((Real.sqrt (m + 1) : ℝ) : ℂ)⁻¹ * Complex.exp (-(θ * (j.val : ℝ) : ℝ) * Complex.I)

/-- The phase-gradient state has squared norm one. -/
theorem gradient_normalized (m : ℕ) (θ : ℝ) : ∑ j : Fin (m + 1), ‖gradient m θ j‖ ^ 2 = 1 := by
  have h (j : Fin (m + 1)) : ‖gradient m θ j‖ ^ 2 = ((m : ℝ) + 1)⁻¹ := by
    simp only [gradient, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      Complex.neg_im, neg_zero, mul_zero, sub_zero, Real.exp_zero, mul_one]
    rw [inv_pow, sq_abs, Real.sq_sqrt (by positivity)]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- Controlled increment within the retained sector never wraps. -/
def retainedIndex {m : ℕ} (j : Fin m) (b : Bool) : Fin (m + 1) :=
  ⟨j.val + b.toNat, by cases b <;> simp⟩

private theorem gradient_overlap (m : ℕ) (θ : ℝ) (j : Fin m) (b : Bool) :
    conj (gradient m θ (retainedIndex j b)) * gradient m θ j.castSucc =
      ((m : ℂ) + 1)⁻¹ * Complex.exp ((θ * (b.toNat : ℝ) : ℝ) * Complex.I) := by
  have hroot : (((Real.sqrt (m + 1) : ℝ) : ℂ)) ^ 2 = (m : ℂ) + 1 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  simp only [gradient, map_mul, map_inv₀, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, retainedIndex, Fin.val_castSucc, Nat.cast_add]
  rw [mul_mul_mul_comm, ← sq, inv_pow, hroot, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The exact zero-flag diagonal entry after projecting the arithmetic
gadget back onto the phase-gradient state. -/
theorem endpoint_amplitude (m : ℕ) (θ : ℝ) (b : Bool) :
    ∑ j : Fin m, conj (gradient m θ (retainedIndex j b)) * gradient m θ j.castSucc =
      (1 - ((m : ℂ) + 1)⁻¹) * Complex.exp ((θ * (b.toNat : ℝ) : ℝ) * Complex.I) := by
  simp only [gradient_overlap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

/-- For a shared modulus at least twice the number of gadgets, the product
of the exact success amplitudes is at least one half. -/
theorem success_amplitude_ge_half {s M : ℕ} (hM : 0 < M) (large : 2 * s ≤ M) :
    (1 / 2 : ℝ) ≤ (1 - (M : ℝ)⁻¹) ^ s := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have ha : 0 ≤ (1 : ℝ) - (M : ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ hm).2 hm₁)
  have hBern := one_add_mul_sub_le_pow (a := (1 : ℝ) - (M : ℝ)⁻¹) (by linarith) s
  have hsmall : (s : ℝ) / (M : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hm).2
    have he : (2 : ℝ) * s ≤ M := by exact_mod_cast large
    linarith
  rw [div_eq_mul_inv] at hsmall
  linarith

end
end DepthReduction.Exact.PhaseGradientBlock
