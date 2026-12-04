module

public import DepthReduction.Manuscript.ApproxCompilation
public import DepthReduction.Spectator

/-! # Operator-norm estimates with entangled spectator registers -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit BigOperators
open Exact.ObliviousAA (RegisterKet)

noncomputable section

variable {S L W V : Type} [Fintype S] [Fintype L] [Fintype W] [Fintype V]
  [DecidableEq S] [DecidableEq L] [DecidableEq W] [DecidableEq V]

def rightSlice (ψ : RegisterKet (S ⊕ W)) (s : S → Bool) : RegisterKet W :=
  WithLp.toLp 2 (fun w => ψ (Sum.elim s w))

/-- The norm on the ambient register is the sum of squared slice norms.
The input can be entangled across the two registers. -/
theorem norm_sq_slices (ψ : RegisterKet (S ⊕ W)) :
    ‖ψ‖^2 = ∑ s : S → Bool, ‖rightSlice ψ s‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  let e := Equiv.sumArrowEquivProdArrow S W Bool
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Extend a linear operator by the identity on the left spectator. -/
def rightLift (T : RegisterKet L →L[ℂ] RegisterKet W) :
    RegisterKet (S ⊕ L) →L[ℂ] RegisterKet (S ⊕ W) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ψ => WithLp.toLp 2
      (fun x => T (rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr))
    map_add' := by
      intro x y
      ext w
      exact congrFun (congrArg (fun z : RegisterKet W => z.ofLp)
        (map_add T (rightSlice x (w ∘ Sum.inl)) (rightSlice y (w ∘ Sum.inl)))) (w ∘ Sum.inr)
    map_smul' := by
      intro z x
      ext w
      exact congrFun (congrArg (fun t : RegisterKet W => t.ofLp)
        (map_smul T z (rightSlice x (w ∘ Sum.inl)))) (w ∘ Sum.inr) }

theorem rightLift_slice (T : RegisterKet L →L[ℂ] RegisterKet W)
    (ψ : RegisterKet (S ⊕ L)) (s : S → Bool) :
    rightSlice (rightLift T ψ) s = T (rightSlice ψ s) := by
  ext x
  rfl

theorem norm_rightLift_le (T : RegisterKet L →L[ℂ] RegisterKet W) :
    ‖rightLift (S := S) T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_slices, mul_pow, norm_sq_slices x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [rightLift_slice, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (T.le_opNorm _)

theorem rightLift_comp (a : RegisterKet L →L[ℂ] RegisterKet W)
    (b : RegisterKet W →L[ℂ] RegisterKet V) :
    rightLift (S := S) (b.comp a) = (rightLift b).comp (rightLift a) := by
  ext ψ v
  change b (a (rightSlice ψ (v ∘ Sum.inl))) (v ∘ Sum.inr) =
    b (rightSlice (rightLift a ψ) (v ∘ Sum.inl)) (v ∘ Sum.inr)
  rw [rightLift_slice]

theorem rightLift_sub (a b : RegisterKet L →L[ℂ] RegisterKet W) :
    rightLift (S := S) (a-b) = rightLift a-rightLift b := by
  ext ψ v
  rfl

theorem rightLift_smul (z : ℂ) (a : RegisterKet L →L[ℂ] RegisterKet W) :
    rightLift (S := S) (z • a) = z • rightLift a := by
  ext ψ v
  rfl

def rightLiftIsometry (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) :
    RegisterKet (S ⊕ L) →ₗᵢ[ℂ] RegisterKet (S ⊕ W) where
  toLinearMap := (rightLift J.toContinuousLinearMap).toLinearMap
  norm_map' x := by
    change ‖rightLift J.toContinuousLinearMap x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_slices,norm_sq_slices x]
    simp only [rightLift_slice,LinearIsometry.coe_toContinuousLinearMap,J.norm_map]

theorem native_rightLift (p : Program W) :
    (nativeIsometry (parallel ([] : Program S) p)).toContinuousLinearMap =
      rightLift (nativeIsometry p).toContinuousLinearMap := by
  ext ψ x
  simp only [LinearIsometry.coe_toContinuousLinearMap, nativeIsometry_apply]
  have lift := congrFun (congrArg (fun y : RegisterKet W => y.ofLp)
    (rightLift_slice (nativeIsometry p).toContinuousLinearMap ψ (x ∘ Sum.inl))) (x ∘ Sum.inr)
  have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  have lift' : (rightLift (nativeIsometry p).toContinuousLinearMap ψ).ofLp x =
      (nativeIsometry p (rightSlice ψ (x ∘ Sum.inl))).ofLp (x ∘ Sum.inr) := by
    simpa only [rightSlice, eta, LinearIsometry.coe_toContinuousLinearMap] using lift
  rw [lift', nativeIsometry_apply]
  have ex := congrFun (Spectator.parallel_right_slice p ψ.ofLp (x ∘ Sum.inl)) (x ∘ Sum.inr)
  change run (parallel ([] : Program S) p) ψ.ofLp (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) = _ at ex
  rw [eta] at ex
  exact ex

/-- An approximate gate module can act on its part of an arbitrary
entangled input with no dimension factor in the error. -/
theorem ApproxOn.with_spectator
    {J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W} {p : Program W}
    {U : RegisterKet L →L[ℂ] RegisterKet L} {ε : ℝ} (h : ApproxOn J p U ε) :
    ApproxOn (rightLiftIsometry (S := S) J) (parallel ([] : Program S) p) (rightLift U) ε := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,?_⟩
  rw [native_rightLift]
  change ‖(rightLift (nativeIsometry p).toContinuousLinearMap).comp (rightLift J.toContinuousLinearMap)
    - z • (rightLift J.toContinuousLinearMap).comp (rightLift U)‖ ≤ ε
  rw [← rightLift_comp,← rightLift_comp,← rightLift_smul,← rightLift_sub]
  exact (norm_rightLift_le _).trans h

end
end DepthReduction.Manuscript
