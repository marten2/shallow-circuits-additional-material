module

public import DepthReduction.Exact.CompilerCompression
public import DepthReduction.Exact.CompilerWidth
public import DepthReduction.Exact.ZeroReflection

/-! # Zero-work reflection at the shared depth cap -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit LocalParallel Manuscript
open AbsoluteCollapse (PolynomialWidth)
open Paper.Composition (Register)

noncomputable section

/-- Compress the physical zero-work reflection on the entire original logical
and work register. Only the new compiler ancillas are required to start clean. -/
theorem zeroReflection_at_compiler_depth (C : DepthCompiler) :
    ∃ B E : ℕ, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A],
      ∃ (R : Register) (p : Program ((L ⊕ A) ⊕ R.Wire)),
        depth p ≤ C.hStar ∧ Clean p (zeroReflection (L := L) (A := A)) ∧
        Fintype.card ((L ⊕ A) ⊕ R.Wire) ≤ B*(Fintype.card (L ⊕ A)+4)^E := by
  obtain ⟨B,E,H⟩ := zeroReflection_native
  let D := 70*Manuscript.depthBound+256
  let M (n : ℕ) := n+B*(n+5)^E
  have poly : PolynomialWidth M := by
    let i := PolynomialWidth.identity
    let c := PolynomialWidth.constant
    exact i.add ((c B).mul ((i.add (c 5)).pow E))
  obtain ⟨B',E',bound⟩ := (native_spread_width_polynomial C D).comp poly
  refine ⟨B',E',fun {L A} _ _ _ _ => ?_⟩
  let n := Fintype.card (L ⊕ A)
  obtain ⟨W,q,d,w,act⟩ := H (L := L) (A := A)
  have size : Fintype.card ((L ⊕ A) ⊕ W.Wire) ≤ M n := by
    exact w.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by simp [n,Fintype.card_sum]) _)) _)
  obtain ⟨R,p,clean,depth',width⟩ := CompilerCompression.native C W q _ (M n) D size d act
  exact ⟨R,p,depth',clean,width.trans (bound n)⟩

theorem attenuation_coefficient (p : ℝ) (hp : (1/2 : ℝ) ≤ p) :
    ∃ (t : ℝ) (z : ℂ), ‖z‖ = 1 ∧ Attenuation.coefficient t = z*((1/(2*p) : ℝ) : ℂ) := by
  let v : ℝ := 1/(2*p)
  have hlo : -1 ≤ v := by
    have nonneg : 0 ≤ v := by dsimp [v]; positivity
    linarith
  have hhi : v ≤ 1 :=
    (div_le_one (by linarith : 0 < 2*p)).mpr (by linarith)
  let θ := Real.arccos v
  let z := (θ : ℂ)*Complex.I
  have hz : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp]; simp [z]
  have cos : (Real.cos θ : ℂ) = (Complex.exp z+Complex.exp (-z))/2 := by
    rw [Complex.ofReal_cos,Complex.cos]
    simp [z,neg_mul]
  have cancel : Complex.exp z*Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have coeff : Attenuation.coefficient (2*θ) = Complex.exp z*(v : ℂ) := by
    rw [← Real.cos_arccos hlo hhi]
    change Attenuation.coefficient (2*θ) = Complex.exp z*(Real.cos θ : ℂ)
    unfold Attenuation.coefficient
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,
      show (2 : ℂ)*(θ : ℂ)*Complex.I = z+z by dsimp [z]; ring,Complex.exp_add,cos]
    linear_combination -cancel/2
  exact ⟨2*θ,Complex.exp z,hz,coeff⟩

/-- A single sandwich makes the attenuation with one common phase.
That phase can be absorbed into the isometry of a half-block before
amplification, so the two conjugate sandwiches are unnecessary there. -/
theorem attenuation_three_clocks {L : Type} [Fintype L] [DecidableEq L]
    (p : ℝ) (hp : (1/2 : ℝ) ≤ p) :
    ∃ (q : CProgram (L ⊕ Fin 1)) (z : ℂ), SeparatedClocks q ∧ cdepth q = 3 ∧ ‖z‖ = 1 ∧
      ∀ ψ, FreshBlocks.block (crun q) ψ = (z*((1/(2*p) : ℝ) : ℂ)) • ψ := by
  obtain ⟨t,z,hz,coeff⟩ := attenuation_coefficient p hp
  refine ⟨Attenuation.onWork t,z,Attenuation.onWork_separated _,rfl,hz,fun ψ => ?_⟩
  rw [Attenuation.onWork_block,coeff]

end
end DepthReduction.Exact
