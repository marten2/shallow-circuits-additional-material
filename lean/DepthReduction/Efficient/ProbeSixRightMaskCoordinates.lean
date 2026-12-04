module

public import DepthReduction.Efficient.ProbeSixRightMaskPartition
public import DepthReduction.Efficient.ProbeSixRightRoute

/-! # Each receiving mask has exactly its Bell positions and its own detector ports -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Pairing Pairing.Preparation ProbeProgram.Links
open RightReadout (Swap)
open SiteReadout.Right (bitsMask bitsMask_id maskId maskId_bits)
open scoped Classical

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (c : A → Bool) (ls rs : List (OldSite A))

abbrev MaskCoordinates (m : ReceivingMask rs) :=
  Fin (2^(rs.get m.1).axes.length) ⊕ ((Swap m.2.val × GroupIndex c ls rs m.1 m.2) × Ports)

def maskFiberPort (m : ReceivingMask rs) :
    MaskCoordinates c ls rs m → RightMaskFiber c ls rs (some m)
  | .inl q => ⟨.inl ⟨m.1,.inr ⟨bitsMask rs m.1 m.2,q⟩⟩, by
      rcases m with ⟨i,m⟩
      rw [rightMaskOwner, maskId_bits]⟩
  | .inr ((e,g),p) => ⟨.inr (groupJob c ls rs m.1 m.2 (groupIndex rs m.1 m.2 e) g,p),rfl⟩

theorem mask_fiber_port_bijective (m : ReceivingMask rs) : Function.Bijective (maskFiberPort c ls rs m) := by
  rcases m with ⟨i,m⟩
  constructor
  · rintro (p|⟨⟨e,g⟩,p⟩) (q|⟨⟨f,h⟩,q⟩) he
    · have same := Sum.inl.inj (congrArg Subtype.val he)
      have b : (Sum.inr ⟨bitsMask rs i m,p⟩ : SiteReadout.SignPorts (rs.get i).axes.length) =
          .inr ⟨bitsMask rs i m,q⟩ := eq_of_heq (Sigma.mk.inj_iff.mp same).2
      exact congrArg Sum.inl (congrArg Prod.snd (Sum.inr.inj b))
    · have same := congrArg Subtype.val he
      cases same
    · have same := congrArg Subtype.val he
      cases same
    · have same := Sum.inr.inj (congrArg Subtype.val he)
      have job := (jobsByMask c ls rs).injective
        (show jobsByMask c ls rs ⟨i,m,(e,g)⟩ =
          jobsByMask c ls rs ⟨i,m,(f,h)⟩ from congrArg Prod.fst same)
      have mJob : (⟨m,(e,g)⟩ : (m : Masks (rs.get i)) × Swap m.val × GroupIndex c ls rs i m) =
          ⟨m,(f,h)⟩ := eq_of_heq (Sigma.mk.inj_iff.mp job).2
      have pair : (e,g) = (f,h) := eq_of_heq (Sigma.mk.inj_iff.mp mJob).2
      have port : p = q := congrArg (fun z : Jobs c ls rs × Ports => z.2) same
      exact congrArg Sum.inr (Prod.ext pair port)
  · rintro ⟨⟨j,d|⟨n,q⟩⟩|⟨j,p⟩,hh⟩
    · cases hh
    · have same : (⟨j,maskId (rs.get j) n⟩ : ReceivingMask rs) = ⟨i,m⟩ := Option.some.inj hh
      have ji : j = i := congrArg Sigma.fst same
      subst j
      have sameMask : maskId (rs.get i) n = m := eq_of_heq (Sigma.mk.inj_iff.mp same).2
      have flip : bitsMask rs i m = n := by rw [← sameMask, bitsMask_id]
      refine ⟨.inl q,Subtype.ext ?_⟩
      change (.inl ⟨i,.inr ⟨bitsMask rs i m,q⟩⟩ : RightFourier c ls rs) = .inl ⟨i,.inr ⟨n,q⟩⟩
      rw [flip]
    · obtain ⟨⟨a,n,e,g⟩,rfl⟩ := (jobsByMask c ls rs).surjective j
      have same : (⟨a,n⟩ : ReceivingMask rs) = ⟨i,m⟩ := Option.some.inj hh
      have ai : a = i := congrArg Sigma.fst same
      subst a
      have nm : n = m := eq_of_heq (Sigma.mk.inj_iff.mp same).2
      subst n
      exact ⟨.inr ((e,g),p),rfl⟩

/-- The concrete coordinates of a mask fiber, including the six outputs of
all the jobs driven by the same occupied one-hot word. -/
def maskFiberLayout (m : ReceivingMask rs) :
    MaskCoordinates c ls rs m ≃ RightMaskFiber c ls rs (some m) :=
  Equiv.ofBijective (maskFiberPort c ls rs m) (mask_fiber_port_bijective c ls rs m)

abbrev RightExitCoordinates := (i : Fin rs.length) × Fin (rs.get i).axes.length

/-- The mask-free right fiber consists of the exits of the receiving sites. -/
def rightExitFiberLayout : RightExitCoordinates rs ≃ RightMaskFiber c ls rs none where
  toFun p := ⟨.inl ⟨p.1,.inl p.2⟩,rfl⟩
  invFun
    | ⟨.inl ⟨i,.inl p⟩,_⟩ => ⟨i,p⟩
    | ⟨.inl ⟨_,.inr _⟩,bad⟩ => nomatch bad
    | ⟨.inr _,bad⟩ => nomatch bad
  left_inv := by intro p; rfl
  right_inv := by
    rintro ⟨⟨i,p|p⟩|p,h⟩
    · rfl
    · cases h
    · cases h

end
end DepthReduction.Efficient.ProbeSix
