module

public import DepthReduction.Exact.CatalyticQFT
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

noncomputable section

/-- A Fourier character with an explicit overall normalization. -/
def maskedCharacter {N : ℕ} [NeZero N] (scale : ℂ) (z v : ZMod N) : ℂ :=
  scale * ZMod.stdAddChar (z*v)

/-- Subtraction from the output Fourier word reads its label by
kickback. The word argument is pulled back by addition. -/
theorem maskedCharacter_subtract {N : ℕ} [NeZero N] (scale : ℂ)
    (a z v y : ZMod N) :
    maskedCharacter scale z (v+a*y) =
      ZMod.stdAddChar ((a*z)*y) * maskedCharacter scale z v := by
  simp only [maskedCharacter,mul_add,AddChar.map_add_eq_mul]
  rw [show z*(a*y) = (a*z)*y by ring]
  ring

/-- The inverse translation acts with the conjugate-direction phase. -/
theorem maskedCharacter_subtract_inverse {N : ℕ} [NeZero N] (scale : ℂ)
    (a z v y : ZMod N) :
    maskedCharacter scale z (v-a*y) =
      ZMod.stdAddChar (-((a*z)*y)) * maskedCharacter scale z v := by
  simp only [sub_eq_add_neg,maskedCharacter,mul_add,AddChar.map_add_eq_mul]
  rw [show z*(-(a*y)) = -((a*z)*y) by ring]
  ring

theorem maskedCharacter_unmask {N : ℕ} [NeZero N] (scale : ℂ)
    (x t v : ZMod N) :
    ZMod.stdAddChar (-(t*v)) * maskedCharacter scale (x+t) v =
      maskedCharacter scale x v := by
  change _ * (scale * _) = _
  rw [show (x+t)*v = x*v+t*v by ring,AddChar.map_add_eq_mul]
  rw [show ZMod.stdAddChar (-(t*v)) * (scale * (ZMod.stdAddChar (x*v) *
      ZMod.stdAddChar (t*v))) =
    scale * ZMod.stdAddChar (x*v) * (ZMod.stdAddChar (-(t*v)) *
      ZMod.stdAddChar (t*v)) by ring]
  rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,mul_one]
  rfl

/-- On the accepted odd branch, the decoded quotient matches the
masked label exactly when the two estimates obey the product relation. -/
theorem masked_quotient_accept {R : Type} [CommRing R] (b : Rˣ) (z c : R) :
    c * ((b⁻¹ : Rˣ) : R) = z ↔ c = (b : R)*z := by
  constructor
  · intro h
    rw [← h]
    calc
      c = ((b : R)*((b⁻¹ : Rˣ) : R))*c := by simp
      _ = _ := by ring
  · rintro rfl
    calc
      (b : R)*z*((b⁻¹ : Rˣ) : R) = ((b : R)*((b⁻¹ : Rˣ) : R))*z := by ring
      _ = z := by simp

/-- Sum over the decoded second word after the quotient check. -/
theorem masked_accepted_weights {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    [DecidableEq R] (P : R → R → ℝ) (z : R) :
    (∑ a : Rˣ, ∑ b : Rˣ, ∑ c : R,
      if c*((b⁻¹ : Rˣ) : R) = z then P (a : R) (b : R)*P ((a : R)*z) c else 0) =
      maskedWeight P z := by
  simp only [masked_quotient_accept,Finset.sum_ite_eq',Finset.mem_univ,ite_true,maskedWeight]

end

end DepthReduction.Exact.CatalyticQFT
