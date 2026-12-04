module

public import DepthReduction.Exact.CatalyticQFTMasked
public import DepthReduction.Exact.CatalyticQFTMaskSemantics
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

noncomputable section

open scoped Matrix

/-- Scalar contraction after the independent additive and unit masks. -/
def maskScalar {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    (P : R → R → ℝ) : ℝ :=
  (∑ z : R, maskedWeight P z) / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))

def maskFourier {N : ℕ} [NeZero N] (scale : ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun v x => maskedCharacter scale x v

/-- Entrywise forward contraction. The phase unmasking occurs after the
accepted sample weights have been summed. -/
def maskForward {N : ℕ} [NeZero N] (P : ZMod N → ZMod N → ℝ) (scale : ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  fun v x =>
    (∑ t : ZMod N, (↑(maskedWeight (K := ℝ) P (x+t)) : ℂ) *
      (ZMod.stdAddChar (-(t*v)) * maskedCharacter scale (x+t) v)) /
      ((Fintype.card (ZMod N) : ℂ)*(Fintype.card (ZMod N)ˣ : ℂ))

/-- Entrywise adjoint contraction, with reversed row and column and
conjugation of the unmasking phase and Fourier output. -/
def maskAdjoint {N : ℕ} [NeZero N] (P : ZMod N → ZMod N → ℝ) (scale : ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  fun x v =>
    (∑ t : ZMod N, (↑(maskedWeight (K := ℝ) P (x+t)) : ℂ) *
      star (ZMod.stdAddChar (-(t*v)) * maskedCharacter scale (x+t) v)) /
      ((Fintype.card (ZMod N) : ℂ)*(Fintype.card (ZMod N)ˣ : ℂ))

theorem maskForward_scalar {N : ℕ} [NeZero N] (P : ZMod N → ZMod N → ℝ) (scale : ℂ) :
    maskForward P scale = (maskScalar P : ℂ) • maskFourier scale := by
  ext v x
  simp only [maskForward,maskFourier,Matrix.smul_apply,smul_eq_mul,maskedCharacter_unmask,
    ← Finset.sum_mul,maskScalar,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum]
  have h := congrArg Complex.ofReal (maskedWeight_translate P x)
  push_cast at h
  rw [h]
  exact mul_div_right_comm _ _ _

theorem maskAdjoint_scalar {N : ℕ} [NeZero N] (P : ZMod N → ZMod N → ℝ) (scale : ℂ) :
    maskAdjoint P scale = (maskScalar P : ℂ) • (maskFourier scale)ᴴ := by
  ext x v
  simp only [maskAdjoint,maskFourier,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    maskedCharacter_unmask,← Finset.sum_mul,maskScalar,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_sum]
  have h := congrArg Complex.ofReal (maskedWeight_translate P x)
  push_cast at h
  rw [h]
  exact mul_div_right_comm _ _ _

/-- The two contraction identities share the actual certified dyadic
coefficient for the concrete coherent estimator. -/
theorem concrete_mask_blocks_dyadic (k s : ℕ) (scale : ℂ) :
    let n := 4*2^k
    let B := 4*((k+2)*(2*s))+2*(k+2)-1
    let P := fourierEstimatorWeight k s
    ∃ a : ℤ,
      maskForward (N := n) P scale = ((a : ℂ)/(2 : ℂ)^B) • maskFourier scale ∧
      maskAdjoint (N := n) P scale = ((a : ℂ)/(2 : ℂ)^B) • (maskFourier scale)ᴴ := by
  dsimp only
  obtain ⟨a,h⟩ := concrete_masked_weight_dyadic k s
  change maskScalar (fourierEstimatorWeight k s) = (a : ℝ) / (2 : ℝ)^_ at h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  exact ⟨a,by rw [maskForward_scalar,hc],by rw [maskAdjoint_scalar,hc]⟩

end

end DepthReduction.Exact.CatalyticQFT
