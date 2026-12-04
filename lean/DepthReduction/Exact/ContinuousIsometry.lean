module

public import DepthReduction.Exact.ContinuousPlacement
public import DepthReduction.NativeNorm
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Unitarity of native and continuous phase circuits -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit ObliviousAA

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem phase_coefficient_norm (b : Bool) (θ : ℝ) :
    ‖(if b then Complex.exp (Complex.I * θ) else (1 : ℂ))‖ = 1 := by
  cases b <;> simp [Complex.norm_exp_I_mul_ofReal]

private theorem gate_mass (g : CGate W) (hg : g.NativePhase) (ψ : Ket W) :
    mass (g.act ψ) = mass ψ := by
  cases g with
  | native g => exact mass_sweep [g] ψ
  | phase q θ =>
    unfold mass
    apply Finset.sum_congr rfl
    intro x _
    simp only [CGate.act,← Complex.sq_norm,norm_mul,phase_coefficient_norm,one_mul]
  | «local» | mcx | cnz => exact False.elim hg

private theorem csweep_mass (gs : List (CGate W)) (ok : ∀ g ∈ gs, g.NativePhase)
    (ψ : Ket W) : mass (csweep gs ψ) = mass ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change mass (csweep gs (g.act ψ)) = _
    rw [ih (fun g hg => ok g (List.mem_cons_of_mem _ hg)),gate_mass g (ok _ List.mem_cons_self)]

theorem crun_mass (p : CProgram W) (ok : NativePhase p) (ψ : Ket W) :
    mass (crun p ψ) = mass ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change mass (crun p (csweep l.gates ψ)) = _
    rw [ih (fun l hl => ok l (List.mem_cons_of_mem _ hl)),csweep_mass _ (ok l List.mem_cons_self)]

/-- The gatewise Euclidean norm proof gives a linear isometry on the
entire ambient register, including arbitrary joint states. -/
def continuousIsometry (p : CProgram W) (ok : NativePhase p) :
    RegisterKet W →ₗᵢ[ℂ] RegisterKet W where
  toLinearMap :=
    let e := WithLp.linearEquiv 2 ℂ (Ket W)
    e.symm.toLinearMap.comp ((crunLinear p).comp e.toLinearMap)
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq,Complex.sq_norm]
    change mass (crunLinear p ψ.ofLp) = mass ψ.ofLp
    rw [crunLinear_apply,crun_mass p ok]

/-- On a finite register, an ambient isometry is surjective. -/
def continuousUnitary (p : CProgram W) (ok : NativePhase p) :
    RegisterKet W ≃ₗᵢ[ℂ] RegisterKet W :=
  LinearIsometryEquiv.ofSurjective (continuousIsometry p ok)
    (LinearMap.injective_iff_surjective.mp (continuousIsometry p ok).injective)

theorem continuousUnitary_apply (p : CProgram W) (ok : NativePhase p) (ψ : RegisterKet W) :
    (continuousUnitary p ok ψ).ofLp = crun p ψ.ofLp := crunLinear_apply _ _

end
end DepthReduction.Exact
