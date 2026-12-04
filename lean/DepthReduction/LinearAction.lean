module

public import DepthReduction.Parallel

/-! # Linearity of native gate and program execution on amplitudes -/

@[expose] public section

namespace DepthReduction.Circuit
variable {W : Type*} [DecidableEq W]

noncomputable def Gate.linear (g : Gate W) : Ket W →ₗ[ℂ] Ket W where
  toFun := g.act
  map_add' := by
    intro ψ φ; funext x; cases g <;> simp only [Gate.act,Slots.H,Pi.add_apply] <;> ring
  map_smul' := by
    intro c ψ; funext x; cases g <;> simp only [Gate.act,Slots.H,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

noncomputable def linearSweep : List (Gate W) → Ket W →ₗ[ℂ] Ket W
  | [] => LinearMap.id
  | g::gs => (linearSweep gs).comp g.linear

noncomputable def linearRun : Program W → Ket W →ₗ[ℂ] Ket W
  | [] => LinearMap.id
  | l::p => (linearRun p).comp (linearSweep l.gates)

theorem linearSweep_apply (gs : List (Gate W)) (ψ : Ket W) : linearSweep gs ψ = sweep gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.act ψ)

theorem linearRun_apply (p : Program W) (ψ : Ket W) : linearRun p ψ = run p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    change linearRun p (linearSweep l.gates ψ) = _
    rw [linearSweep_apply, ih, run_cons]

end DepthReduction.Circuit
