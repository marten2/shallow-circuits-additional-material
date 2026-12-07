module

public import DepthReduction.Exact.ObliviousAA

/-! # Robust oblivious amplitude amplification of a scalar unitary block

The scalar-unitary case gives a full-space error bound linear in the
deviation from half amplitude. It applies to the diagonal block in
Vasconcelos, arXiv:2609.34659v1, Section 3.3.2.
-/

@[expose] public section

namespace DepthReduction.Exact.ObliviousAA

open scoped InnerProductSpace

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A real scalar times a unitary as the compressed block determines
the amplified output as a linear combination of two full-space kets. -/
theorem amplify_scaled (J : H →ₗᵢ[ℂ] K) (Q : K ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (r : ℝ)
    (block : ∀ x, ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J x)) = (r : ℂ) • U x)
    (ψ : H) :
    -Q (reflect J (Q.symm (reflect J (Q (J ψ))))) =
      (1 - 4*(r : ℂ)^2) • Q (J ψ) + (2*(r : ℂ)) • J (U ψ) := by
  let P := ContinuousLinearMap.adjoint J.toContinuousLinearMap
  have inverse_block : P (Q.symm (J (U ψ))) = (r : ℂ) • ψ := by
    apply ext_inner_left ℂ
    intro x
    calc
      ⟪x, P (Q.symm (J (U ψ)))⟫_ℂ = ⟪J x, Q.symm (J (U ψ))⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪Q (J x), J (U ψ)⟫_ℂ := (Q.inner_map_eq_flip _ _).symm
      _ = ⟪P (Q (J x)), U ψ⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap (U ψ) (Q (J x))).symm
      _ = _ := by
        change ⟪ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J x)), U ψ⟫_ℂ = _
        rw [block, inner_smul_left, inner_smul_right, U.inner_map_map, Complex.conj_ofReal]
  have embed : P (J ψ) = ψ := by
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact J.inner_map_map y ψ
  have first : Q.symm (reflect J (Q (J ψ))) = J ψ - (2*(r : ℂ)) • Q.symm (J (U ψ)) := by
    simp only [reflect, block, map_smul, smul_smul, map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  have mid : P (J ψ - (2*(r : ℂ)) • Q.symm (J (U ψ))) = (1-2*(r : ℂ)^2) • ψ := by
    rw [map_sub, map_smul, embed, inverse_block, smul_smul, sub_smul, one_smul]
    rw [show (2*(r : ℂ))*(r : ℂ) = 2*(r : ℂ)^2 by ring]
  rw [first, reflect]
  change -Q (J ψ - (2*(r : ℂ)) • Q.symm (J (U ψ)) -
    (2 : ℂ) • J (P (J ψ - (2*(r : ℂ)) • Q.symm (J (U ψ))))) = _
  rw [mid]
  simp only [map_sub, map_smul, smul_smul, Q.apply_symm_apply]
  module

/-- Radial error controls the norm of the full output, including leakage
outside the logical sector. The constant need not be sharp for synthesis. -/
theorem amplify_scaled_error (J : H →ₗᵢ[ℂ] K) (Q : K ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (block : ∀ x, ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J x)) = (r : ℂ) • U x)
    (ψ : H) :
    ‖-Q (reflect J (Q.symm (reflect J (Q (J ψ))))) - J (U ψ)‖ ≤ 8*|r-1/2| *‖ψ‖ := by
  rw [amplify_scaled J Q U r block]
  have factor :
      (1-4*(r : ℂ)^2) • Q (J ψ) + (2*(r : ℂ)) • J (U ψ) - J (U ψ) =
        (1-2*(r : ℂ)) • ((1+2*(r : ℂ)) • Q (J ψ) - J (U ψ)) := by
    module
  have a : ‖(1-2*(r : ℂ))‖ = 2*|r-1/2| := by
    rw [show (1-2*(r : ℂ)) = ((1-2*r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, show (1-2*r : ℝ) = -2*(r-1/2) by ring, abs_mul]
    norm_num
  have b : ‖(1+2*(r : ℂ))‖ ≤ 3 := by
    rw [show (1+2*(r : ℂ)) = ((1+2*r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  rw [factor, norm_smul, a, show 8*|r-1/2| *‖ψ‖ = (2*|r-1/2|)*(4*‖ψ‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖(1+2*(r : ℂ)) • Q (J ψ)‖ + ‖J (U ψ)‖ := norm_sub_le _ _
    _ = ‖(1+2*(r : ℂ))‖ * ‖ψ‖ + ‖ψ‖ := by
      rw [norm_smul, Q.norm_map, J.norm_map, J.norm_map, U.norm_map]
    _ ≤ 3*‖ψ‖ + ‖ψ‖ := add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg _)) le_rfl
    _ = _ := by ring

/-- Add the logical unitary approximation to the radial error without
discarding ancillary leakage. -/
theorem amplify_scaled_approx (J : H →ₗᵢ[ℂ] K) (Q : K ≃ₗᵢ[ℂ] K)
    (U V : H ≃ₗᵢ[ℂ] H) (r δ : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (block : ∀ x, ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J x)) = (r : ℂ) • U x)
    (near : ∀ ψ, ‖U ψ - V ψ‖ ≤ δ*‖ψ‖) (ψ : H) :
    ‖-Q (reflect J (Q.symm (reflect J (Q (J ψ))))) - J (V ψ)‖ ≤
      (8*|r-1/2|+δ)*‖ψ‖ := by
  let a := -Q (reflect J (Q.symm (reflect J (Q (J ψ)))))
  change ‖a-J (V ψ)‖ ≤ _
  rw [show a-J (V ψ) = (a-J (U ψ)) + J (U ψ-V ψ) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [J.norm_map, add_mul]
  exact add_le_add (amplify_scaled_error J Q U r r0 r1 block ψ) (near ψ)

end
end DepthReduction.Exact.ObliviousAA

namespace DepthReduction.Exact.Vasconcelos

open ObliviousAA
open scoped ComplexConjugate

noncomputable section

/-- The entries of the Vasconcelos block in computational-basis order. -/
def diagonalCoefficient (z : ℂ) (x : Fin 1 → Bool) : ℂ :=
  if x 0 then z else conj z

/-- The diagonal target specified by one unit complex number. -/
def diagonalRotation (u : ℂ) (hu : ‖u‖ = 1) :
    RegisterKet (Fin 1) ≃ₗᵢ[ℂ] RegisterKet (Fin 1) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x =>
    let v := diagonalCoefficient u x
    have hv : ‖v‖ = 1 := by
      simp only [v, diagonalCoefficient]
      split <;> simp [hu]
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ ℂ v (by
        intro h
        simp [h] at hv)
      norm_map' a := by change ‖v * a‖ = _; rw [norm_mul, hv, one_mul] }

theorem diagonalRotation_apply (u : ℂ) (hu : ‖u‖ = 1) (ψ : RegisterKet (Fin 1))
    (x : Fin 1 → Bool) : diagonalRotation u hu ψ x = diagonalCoefficient u x * ψ x := rfl

/-- The isometry error of the two conjugate diagonal rotations is
exactly the scalar error times the input norm. -/
theorem diagonalRotation_distance (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ψ : RegisterKet (Fin 1)) :
    ‖diagonalRotation u hu ψ - diagonalRotation v hv ψ‖ = ‖u-v‖*‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have coord (x : Fin 1 → Bool) :
      ‖(diagonalRotation u hu ψ - diagonalRotation v hv ψ) x‖ = ‖u-v‖*‖ψ x‖ := by
    change ‖diagonalRotation u hu ψ x - diagonalRotation v hv ψ x‖ = _
    rw [diagonalRotation_apply, diagonalRotation_apply, ←sub_mul, norm_mul]
    cases h : x 0 <;> simp [diagonalCoefficient, h, ← map_sub]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coord, mul_pow]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Lemma 5's full-space guarantee with a convenient explicit constant.
The radial and angular errors are both bounded by the distance of the
actual scalar to half of the ideal phase. -/
theorem amplify_diagonal_approx (J : RegisterKet (Fin 1) →ₗᵢ[ℂ] K)
    (Q : K ≃ₗᵢ[ℂ] K) (z u : ℂ) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : δ ≤ 1/8)
    (near : ‖z-(2⁻¹ : ℂ)*u‖ ≤ δ)
    (block : ∀ (ψ : RegisterKet (Fin 1)) x,
      (ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J ψ))) x =
        diagonalCoefficient z x * ψ x)
    (ψ : RegisterKet (Fin 1)) :
    ‖-Q (reflect J (Q.symm (reflect J (Q (J ψ))))) - J (diagonalRotation u hu ψ)‖ ≤
      14*δ*‖ψ‖ := by
  let r := ‖z‖
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans near
  have half : ‖(2⁻¹ : ℂ)*u‖ = 1/2 := by rw [norm_mul, hu, mul_one, norm_inv, Complex.norm_ofNat]; norm_num
  have radial : |r-1/2| ≤ δ := by
    unfold r
    rw [←half]
    exact (abs_norm_sub_norm_le _ _).trans near
  obtain ⟨lower,upper⟩ := abs_le.mp radial
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by linarith
  have rc : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
  have rne : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  let w := z/(r : ℂ)
  have hw : ‖w‖ = 1 := by rw [show ‖w‖ = ‖z / (r : ℂ)‖ from rfl, norm_div, rc, div_self r0.ne']
  have angular : ‖w-u‖ ≤ 6*δ := by
    have mid : ‖((2⁻¹ : ℂ)-(r : ℂ))*u‖ = |r-1/2| := by
      have er : (2⁻¹ : ℂ)-(r : ℂ) = ((-(r-1/2) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, hu, mul_one, er, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have bound : ‖z-(r : ℂ)*u‖ ≤ 2*δ := by
      rw [show z-(r : ℂ)*u = (z-(2⁻¹ : ℂ)*u) + ((2⁻¹ : ℂ)-(r : ℂ))*u by ring]
      have h := (norm_add_le (z-(2⁻¹ : ℂ)*u) (((2⁻¹ : ℂ)-(r : ℂ))*u)).trans
        (add_le_add near (mid ▸ radial))
      linarith
    rw [show w-u = (z-(r : ℂ)*u)/(r : ℂ) by dsimp [w]; field_simp, norm_div, rc]
    apply (div_le_iff₀ r0).mpr
    have rthird : (1/3 : ℝ) ≤ r := by linarith
    nlinarith [mul_nonneg δ0 (sub_nonneg.mpr rthird)]
  have scaled (v : RegisterKet (Fin 1)) :
      ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J v)) =
        (r : ℂ) • diagonalRotation w hw v := by
    apply WithLp.ofLp_injective 2
    funext x
    change ContinuousLinearMap.adjoint J.toContinuousLinearMap (Q (J v)) x =
      (r : ℂ) * diagonalRotation w hw v x
    rw [block, diagonalRotation_apply, ←mul_assoc]
    congr 1
    have wz : (r : ℂ)*w = z := by dsimp [w]; field_simp
    cases e : x 0
    · simpa only [diagonalCoefficient, e, Bool.false_eq_true, ite_false, map_mul,
        Complex.conj_ofReal] using (congrArg (starRingEnd ℂ) wz).symm
    · simpa only [diagonalCoefficient, e, ite_true] using wz.symm
  have estimate := amplify_scaled_approx J Q (diagonalRotation w hw) (diagonalRotation u hu)
    r (6*δ) r0.le r1 scaled (fun v => by
      rw [diagonalRotation_distance]
      exact mul_le_mul_of_nonneg_right angular (norm_nonneg _)) ψ
  exact estimate.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end DepthReduction.Exact.Vasconcelos
