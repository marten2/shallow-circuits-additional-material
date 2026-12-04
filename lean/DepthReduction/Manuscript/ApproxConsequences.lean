module

public import DepthReduction.Exact.ObliviousAA
public import DepthReduction.NativeNorm

/-! # Operator-norm clean approximation

The norm measures the difference on the entire output register, including
ancillary leakage. The input is the zero-ancilla subspace. -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit
open Exact.ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)

noncomputable section

variable {W L A : Type*} [Fintype W] [Fintype L] [Fintype A]
  [DecidableEq W] [DecidableEq L] [DecidableEq A]

/-- Native circuit action as a linear isometry for the Euclidean ket norm. -/
def nativeIsometry (p : Program W) : RegisterKet W →ₗᵢ[ℂ] RegisterKet W where
  toLinearMap :=
    let e := WithLp.linearEquiv 2 ℂ (Ket W)
    e.symm.toLinearMap.comp ((linearRun p).comp e.toLinearMap)
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm]
    change mass (linearRun p ψ.ofLp) = mass ψ.ofLp
    rw [linearRun_apply, mass_run]

/-- Native circuit isometry uses the existing amplitude semantics. -/
theorem nativeIsometry_apply (p : Program W) (ψ : RegisterKet W) (x : W → Bool) :
    nativeIsometry p ψ x = run p ψ.ofLp x :=
  congrFun (linearRun_apply p ψ.ofLp) x

/-- A single global phase and a uniform isometry error bound, with the
target output extended by zero in every ancilla. -/
def CleanApprox (c : Program (L ⊕ A)) (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ) : Prop :=
  let J := (cleanEmbedding L A).toContinuousLinearMap
  ∃ phase : ℂ, ‖phase‖ = 1 ∧
    ‖(nativeIsometry c).toContinuousLinearMap.comp J - phase • J.comp U‖ ≤ ε

/-- Pointwise consequences of the operator-norm bound, with the same
phase for every input. -/
theorem CleanApprox.pointwise {c : Program (L ⊕ A)} {U : RegisterKet L →L[ℂ] RegisterKet L}
    {ε : ℝ} (h : CleanApprox c U ε) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ ψ : RegisterKet L,
      ‖nativeIsometry c (cleanEmbedding L A ψ) - phase • cleanEmbedding L A (U ψ)‖ ≤ ε * ‖ψ‖ := by
  obtain ⟨phase, hphase, hε⟩ := h
  refine ⟨phase, hphase, fun ψ => ?_⟩
  let J := (cleanEmbedding L A).toContinuousLinearMap
  let diff := (nativeIsometry c).toContinuousLinearMap.comp J - phase • J.comp U
  exact (diff.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

/-- Zero error recovers the native exact-clean convention, including its
input-independent global phase. -/
theorem cleanApprox_zero_iff (c : Program (L ⊕ A)) (U : RegisterKet L →L[ℂ] RegisterKet L) :
    CleanApprox c U 0 ↔ Clean c (fun ψ => (U (WithLp.toLp 2 ψ)).ofLp) := by
  let J := (cleanEmbedding L A).toContinuousLinearMap
  have embed (ψ : RegisterKet L) : (cleanEmbedding L A ψ).ofLp = cleanInput ψ.ofLp :=
    funext (cleanEmbedding_apply ψ)
  constructor
  · intro h
    obtain ⟨phase, hphase, happ⟩ := h.pointwise
    refine ⟨phase, hphase, fun ψ => ?_⟩
    have hzero := norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using happ (WithLp.toLp 2 ψ))
      (norm_nonneg _))
    have e := sub_eq_zero.mp hzero
    funext x
    have hx := congrArg (fun v : RegisterKet (L ⊕ A) => v x) e
    simpa only [nativeIsometry_apply, embed, cleanEmbedding_apply, PiLp.smul_apply, Pi.smul_apply] using hx
  · rintro ⟨phase, hphase, h⟩
    refine ⟨phase, hphase, ?_⟩
    have e : (nativeIsometry c).toContinuousLinearMap.comp J = phase • J.comp U := by
      ext ψ x
      simpa only [J, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        smul_apply, nativeIsometry_apply, embed, cleanEmbedding_apply, PiLp.smul_apply, Pi.smul_apply]
        using congrFun (h ψ.ofLp) x
    rw [e, sub_self, norm_zero]

/-- Replacing an approximate program by an exact clean implementation
preserves its full-register error bound. The newly allocated workspace
is zero in both the input and the target. -/
theorem CleanApprox.after_exact {B : Type*} [Fintype B] [DecidableEq B]
    {p : Program (L ⊕ A)} {q : Program ((L ⊕ A) ⊕ B)}
    {U : RegisterKet L →L[ℂ] RegisterKet L} {ε : ℝ}
    (approx : CleanApprox p U ε) (implementation : Clean q (run p)) :
    let J := cleanEmbedding L A
    let K := cleanEmbedding (L ⊕ A) B
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ ψ : RegisterKet L,
      ‖nativeIsometry q (K (J ψ)) - phase • K (J (U ψ))‖ ≤ ε * ‖ψ‖ := by
  let J := cleanEmbedding L A
  let K := cleanEmbedding (L ⊕ A) B
  obtain ⟨a, ha, happ⟩ := approx.pointwise
  obtain ⟨b, hb, hq⟩ := implementation
  have compile (φ : RegisterKet (L ⊕ A)) :
      nativeIsometry q (K φ) = b • K (nativeIsometry p φ) := by
    have embed : (K φ).ofLp = cleanInput φ.ofLp := funext (cleanEmbedding_apply φ)
    ext x
    simpa only [nativeIsometry_apply, embed, PiLp.smul_apply, K, cleanEmbedding_apply,
      Pi.smul_apply] using congrFun (hq φ.ofLp) x
  refine ⟨b * a, by rw [norm_mul, hb, ha, one_mul], fun ψ => ?_⟩
  change ‖nativeIsometry q (K (J ψ)) - (b * a) • K (J (U ψ))‖ ≤ ε * ‖ψ‖
  rw [compile, ← smul_smul, ← smul_sub, ← map_smul, ← map_sub, norm_smul,
    K.norm_map, hb, one_mul]
  exact happ ψ

/-- A uniform pointwise estimate gives the operator norm bound, with
one phase shared by the entire input space. -/
theorem cleanApprox_of_pointwise {c : Program (L ⊕ A)} {U : RegisterKet L →L[ℂ] RegisterKet L}
    {ε : ℝ} (nonneg : 0 ≤ ε) (z : ℂ) (unit : ‖z‖ = 1)
    (action : ∀ ψ : RegisterKet L,
      ‖nativeIsometry c (cleanEmbedding L A ψ) - z • cleanEmbedding L A (U ψ)‖ ≤ ε * ‖ψ‖) :
    CleanApprox c U ε := by
  refine ⟨z,unit,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ nonneg
  intro ψ
  exact action ψ

/-- Error can be re-budgeted upward without changing the circuit. -/
theorem CleanApprox.mono {p : Program (L ⊕ A)} {U : RegisterKet L →L[ℂ] RegisterKet L}
    {ε δ : ℝ} (approx : CleanApprox p U ε) (h : ε ≤ δ) : CleanApprox p U δ := by
  obtain ⟨z,n,e⟩ := approx
  exact ⟨z,n,e.trans h⟩

end
end DepthReduction.Manuscript
