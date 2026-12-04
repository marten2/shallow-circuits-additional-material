module

public import DepthReduction.Efficient.CatalystContraction
public import DepthReduction.Efficient.CodedSupport

/-! # Sign and frame contraction for the coded resource

Both the physical nonempty-mask shift and the Choi-controlled reflection
preserve the code support. The half-period of the residue phase supplies
the monomial sign on that support.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open Catalyst SiteCompiler Circuit SignResource Encoding Seed.Native
open Slots (phase scale)
open scoped Classical
noncomputable section

/-- The coded site's unreflected coefficient on physical one-hot tuples.
The scalar accommodates the normalization of the chosen seed register. -/
def codedAmplitude (k : ℕ) (normalization : ℂ) : SiteAmplitude k := fun q =>
  if physicalCode (k+1) q then normalization * totalPhase (k+1) (∑ m, q m) else 0

private theorem emptyWeight (bits : List Bool) (b : Bool) :
    weight bits b (emptyMask bits.length) = if b then -1 else 0 := by
  induction bits with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem liveWeight (b : Bool) (bs : List Bool) :
    (∑ m : Rows bs.length, weight (b::bs) false m.val) =
      if (b::bs).all id then (2 : ℤ)^bs.length else 0 := by
  let bits := b :: bs
  have none (m : {m : BitMask bits.length // ¬ maskPositions bits.length m ≠ []}) :
      weight bits false m.val = 0 := by
    have key : m.val = emptyMask bits.length := by
      apply mask_injective bits.length
      rw [positions_empty]
      exact not_ne_iff.mp m.property
    rw [key,emptyWeight]; rfl
  have sum := Fintype.sum_subtype_add_sum_subtype (fun m : BitMask bits.length =>
    maskPositions bits.length m ≠ []) (weight bits false)
  simp only [none,Finset.sum_const_zero, add_zero] at sum
  change (∑ m : LiveMask bits.length, weight bits false m.val) =
    if bits.all id then (2 : ℤ)^bs.length else 0
  rw [sum,sum_weight]
  exact signed_shifts b bs

theorem siteShift_total (b : Bool) (bs : List Bool) (q : SiteTuple bs.length) :
    (∑ m, siteShift (b::bs).get q m) =
      (∑ m, q m) + (if (b::bs).all id then ((2^bs.length : ℕ) : Position bs.length) else 0) := by
  rw [siteShift_registerStep b bs]
  simp only [registerStep_eq,Finset.sum_add_distrib,← Int.cast_sum,liveWeight]
  split <;> simp

/-- The coded coefficient is an eigenvector on the actual physical register
layout. Zero coefficients off the support satisfy the same law. -/
theorem codedAmplitude_shift (k : ℕ) (normalization : ℂ)
    (lo : 3 ≤ k+1) : ShiftEigen (codedAmplitude k normalization) := by
  intro b bs arity q
  subst k
  change codedAmplitude bs.length normalization (siteShift (b::bs).get q) =
    phase ((b::bs).all id) * codedAmplitude bs.length normalization q
  have support : physicalCode (bs.length+1) (siteShift (b::bs).get q) ↔
      physicalCode (bs.length+1) q := by
    rw [siteShift_registerStep b bs q]
    exact physicalCode_registerStep (b::bs) q
  simp only [codedAmplitude,support,siteShift_total]
  by_cases h : physicalCode (bs.length+1) q
  · simp only [h,ite_true]
    cases (b::bs).all id
    · simp [phase]
    · simp only [ite_true,phase]
      have halfPeriod := totalPhase_half (bs.length+1) lo (∑ m, q m)
      simp only [Nat.add_sub_cancel] at halfPeriod
      rw [halfPeriod]
      ring
  · simp [h]

/-- On a physical tuple the code support can be checked before applying
the Choi-controlled reflection. -/
theorem coded_siteState_one_hot (k : ℕ) (normalization : ℂ)
    (x : Word (k+1)) (q : SiteTuple k) :
    siteState (codedAmplitude k normalization) (physicalWord k x q) =
      if physicalCode (k+1) q then
        scale^(k+1) * normalization * totalPhase (k+1) (∑ m, siteReflect x q m)
      else 0 := by
  rw [siteState_one_hot]
  unfold codedAmplitude
  have support : physicalCode (k+1) (siteReflect x q) ↔ physicalCode (k+1) q :=
    physicalCode_site_reflect k x q
  simp only [support]
  split <;> simp [mul_assoc]


/-- At arity three every tuple is allowed, and the phase order is one. -/
theorem codedAmplitude_three (normalization : ℂ) (q : SiteTuple 2) :
    codedAmplitude 2 normalization q =
      normalization * eighthRoot ^ (∑ m, q m).val := by
  have support : physicalCode 3 q := by
    refine ⟨oriented_empty 3 q,?_⟩
    intro j hj
    exact (Nat.not_lt_zero _ hj).elim
  have top : (∑ m, q m).val < 8 := ZMod.val_lt _
  simp only [codedAmplitude,support,ite_true,totalPhase,exponent]
  have lp : lowPlanes 3 = 0 := by decide
  have qb : quotientBits 3 = 3 := by decide
  have o : lookupOrder 3 = 1 := by decide
  rw [lp,qb,o]
  simp [Nat.mod_eq_of_lt top]

theorem fullPhase_three_shift (normalization : ℂ) :
    ShiftEigen (fun q : SiteTuple 2 => normalization * eighthRoot ^ (∑ m, q m).val) := by
  have eq : codedAmplitude 2 normalization =
      fun q : SiteTuple 2 => normalization * eighthRoot ^ (∑ m, q m).val :=
    funext (codedAmplitude_three normalization)
  rw [← eq]
  exact codedAmplitude_shift 2 normalization (by decide)

end
end DepthReduction.Efficient.Factory
