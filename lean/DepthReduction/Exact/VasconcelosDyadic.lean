module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Dyadic interval weights for the Vasconcelos phase block

The four intervals encode the real and imaginary parts of half of a
unit complex number. This version of the arithmetic in arXiv:2609.34659v1
Lemma 2 splits the mass equally between the two pairs before rounding.
-/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

noncomputable section

/-- Encode the real and imaginary signed interval multiplicities. -/
def dyadicCoefficient (n₀ n₁ n₂ n₃ d : ℕ) : ℂ :=
  ⟨((n₀ : ℝ)-n₁)/d, ((n₂ : ℝ)-n₃)/d⟩

private theorem half_pair (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ a b : ℕ, a+b = q ∧ |((a : ℝ)-b)/(2*(q : ℝ))-x/2| ≤ (q : ℝ)⁻¹ := by
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  let y := (q : ℝ)*(1+x)/2
  have y0 : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg qpos.le (by linarith)) (by norm_num)
  have yq : y ≤ q := by
    dsimp [y]
    nlinarith [mul_nonneg qpos.le (show 0 ≤ 1-x by linarith)]
  let a : ℕ := ⌊y⌋₊
  have low : (a : ℝ) ≤ y := Nat.floor_le y0
  have upper : y < (a : ℝ)+1 := Nat.lt_floor_add_one y
  have aq : a ≤ q := by exact_mod_cast low.trans yq
  refine ⟨a, q-a, Nat.add_sub_of_le aq, ?_⟩
  rw [Nat.cast_sub aq]
  have identity : ((a : ℝ) - ((q : ℝ)-(a : ℝ)))/(2*(q : ℝ))-x/2 =
      ((a : ℝ)-y)/(q : ℝ) := by
    dsimp [y]
    field_simp
    ring
  rw [identity, abs_div, abs_of_pos qpos, inv_eq_one_div]
  exact (div_le_div_iff_of_pos_right qpos).mpr (by rw [abs_of_nonpos (sub_nonpos.mpr low)]; linarith)

/-- Four nonnegative interval lengths with total length `2^(m+1)`
approximate half a unit complex number with error at most `2/2^m`. -/
theorem dyadic_weights (m : ℕ) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ n₀ n₁ n₂ n₃ : ℕ, n₀+n₁+n₂+n₃ = 2^(m+1) ∧
      ‖dyadicCoefficient n₀ n₁ n₂ n₃ (2^(m+1)) - (2⁻¹ : ℂ)*u‖ ≤
        2/(2:ℝ)^m := by
  let q : ℕ := 2^m
  have qpos : 0 < q := Nat.two_pow_pos m
  have re : |u.re| ≤ 1 := hu ▸ Complex.abs_re_le_norm u
  have im : |u.im| ≤ 1 := hu ▸ Complex.abs_im_le_norm u
  obtain ⟨a,b,ab,er⟩ := half_pair q qpos u.re re
  obtain ⟨c,d,cd,ei⟩ := half_pair q qpos u.im im
  have span : 2^(m+1) = 2*q := by simp [q, pow_succ, Nat.mul_comm]
  refine ⟨a,b,c,d,by rw [span]; omega, ?_⟩
  rw [span]
  let z := dyadicCoefficient a b c d (2*q) - (2⁻¹ : ℂ)*u
  have re_z : z.re = ((a : ℝ)-b)/(2*(q : ℝ))-u.re/2 := by
    simp [z, dyadicCoefficient, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq]
    ring
  have im_z : z.im = ((c : ℝ)-d)/(2*(q : ℝ))-u.im/2 := by
    simp [z, dyadicCoefficient, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq]
    ring
  change ‖z‖ ≤ _
  calc
    ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Real.norm_eq_abs]
    _ ≤ (q : ℝ)⁻¹+(q : ℝ)⁻¹ := by rw [re_z, im_z]; exact add_le_add er ei
    _ = _ := by simp [q, div_eq_mul_inv, two_mul]

/-- Six extra address bits beyond the certificate's integer precision
suffice for the allocated numerical tolerance. Further padding is allowed
so a comparison tree can use a power-of-two number of leaves. -/
theorem dyadic_weights_precision_of_le (ε : ℝ) (ε0 : 0 < ε) (u : ℂ) (hu : ‖u‖ = 1)
    (m : ℕ) (enough : ⌈Real.logb 2 ε⁻¹⌉₊+6 ≤ m) :
    ∃ n₀ n₁ n₂ n₃ : ℕ, n₀+n₁+n₂+n₃ = 2^m ∧
      ‖dyadicCoefficient n₀ n₁ n₂ n₃ (2^m) - (2⁻¹ : ℂ)*u‖ ≤ ε/16 := by
  let k := ⌈Real.logb 2 ε⁻¹⌉₊
  have p : ε⁻¹ ≤ (2 : ℝ)^k := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num) (inv_pos.mpr ε0)).mp
    exact Nat.le_ceil _
  have steps : 2/(2 : ℝ)^(k+5) ≤ ε/16 := by
    rw [pow_add, show (2:ℝ)^5 = 32 by norm_num]
    have prod : 1 ≤ (2:ℝ)^k*ε :=
      (inv_le_iff_one_le_mul₀ ε0).mp p
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have bits : k+5 ≤ m-1 := by change k+6 ≤ m at enough; omega
  have mpos : m-1+1 = m := by omega
  obtain ⟨a, b, c, d, n, e⟩ := dyadic_weights (m-1) u hu
  have refineError : 2/(2 : ℝ)^(m-1) ≤ 2/(2 : ℝ)^(k+5) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) bits
  rw [mpos] at n e
  exact ⟨a, b, c, d, n, e.trans (refineError.trans steps)⟩

/-- An unpadded address with exactly the prescribed bit count. -/
theorem dyadic_weights_precision (ε : ℝ) (ε0 : 0 < ε) (u : ℂ) (hu : ‖u‖ = 1) :
    let m := ⌈Real.logb 2 ε⁻¹⌉₊+6
    ∃ n₀ n₁ n₂ n₃ : ℕ, n₀+n₁+n₂+n₃ = 2^m ∧
      ‖dyadicCoefficient n₀ n₁ n₂ n₃ (2^m) - (2⁻¹ : ℂ)*u‖ ≤ ε/16 :=
  dyadic_weights_precision_of_le ε ε0 u hu _ le_rfl

end
end DepthReduction.Exact.Vasconcelos
