module

public import DepthReduction.Efficient.ProbeSixRightMaskCoordinates

/-! # Canonical coordinates of the independent readout components -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Pairing Pairing.Preparation CubicPreparation SiteReadout

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (c : A → Bool) (ls rs : List (OldSite A))
variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

/-- The typed standard port indices for each raw readout component. -/
def ComponentPorts : RawReadoutOwner ls rs → Type
  | .inl i => Left.Ports c ls rs i
  | .inr (.inl none) => RightExitCoordinates rs
  | .inr (.inl (some m)) => MaskCoordinates c ls rs m
  | .inr (.inr _) => SixFourierOther c ls rs unique

noncomputable instance (k : RawReadoutOwner ls rs) : Fintype (ComponentPorts c ls rs unique k) := by
  rcases k with i|((_|m)|u)
  · change Fintype (Left.Ports c ls rs i)
    infer_instance
  · change Fintype (RightExitCoordinates rs)
    infer_instance
  · change Fintype (MaskCoordinates c ls rs m)
    infer_instance
  · change Fintype (SixFourierOther c ls rs unique)
    infer_instance

def leftComponent (i : Fin ls.length) (p : Left.Ports c ls rs i) :
    RawReadoutFiber c ls rs unique (.inl i) :=
  ⟨sixLeftRaw c ls rs unique i p, raw_readout_owner_left c ls rs unique ⟨i,p⟩⟩

def rightComponent (k : Option (ReceivingMask rs)) (p : RightMaskFiber c ls rs k) :
    RawReadoutFiber c ls rs unique (.inr (.inl k)) :=
  ⟨rightFourierPorts c ls rs (right_unique ls rs unique) p.val, by
    rw [raw_readout_owner_right, p.property]⟩

def spareComponent (p : SixFourierOther c ls rs unique) :
    RawReadoutFiber c ls rs unique (.inr (.inr ())) :=
  ⟨p.val,raw_readout_owner_spare c ls rs unique p⟩

/-- The canonical port families identify exactly the corresponding fiber
of the actual physical raw assignment. -/
def componentLayout (k : RawReadoutOwner ls rs) :
    ComponentPorts c ls rs unique k ≃ RawReadoutFiber c ls rs unique k := by
  rcases k with i|(k|⟨⟩)
  · apply Equiv.ofBijective (leftComponent c ls rs unique i)
    constructor
    · intro p q eq
      have ports : sixLeftEmbedding c ls rs unique ⟨i,p⟩ = sixLeftEmbedding c ls rs unique ⟨i,q⟩ :=
        congrArg (fun a : RawReadoutFiber c ls rs unique (.inl i) => a.val) eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((sixLeftEmbedding c ls rs unique).injective ports)).2
    · rintro ⟨q,owner⟩
      let e := sixFourierLayout c ls rs unique
      generalize inv : e.symm q = a
      have same := e.apply_symm_apply q
      rw [inv] at same
      unfold rawReadoutOwner at owner
      change (sixFourierLayout c ls rs unique).symm q = a at inv
      rw [inv] at owner
      rcases a with (⟨j,p⟩|p)|p
      · have ji : j = i := Sum.inl.inj owner
        subst j
        exact ⟨p,Subtype.ext same⟩
      · cases owner
      · cases owner
  · have right :
        RightMaskFiber c ls rs k ≃ RawReadoutFiber c ls rs unique (.inr (.inl k)) := by
      apply Equiv.ofBijective (rightComponent c ls rs unique k)
      constructor
      · intro p q eq
        exact Subtype.ext ((rightFourierPorts c ls rs (right_unique ls rs unique)).injective
          (congrArg Subtype.val eq))
      · rintro ⟨q,owner⟩
        let e := sixFourierLayout c ls rs unique
        generalize inv : e.symm q = a
        have same := e.apply_symm_apply q
        rw [inv] at same
        unfold rawReadoutOwner at owner
        change (sixFourierLayout c ls rs unique).symm q = a at inv
        rw [inv] at owner
        rcases a with (p|p)|p
        · cases owner
        · exact ⟨⟨p,Sum.inl.inj (Sum.inr.inj owner)⟩,Subtype.ext same⟩
        · have bad := Sum.inr.inj owner
          cases bad
    cases k with
    | none => exact (rightExitFiberLayout c ls rs).trans right
    | some m => exact (maskFiberLayout c ls rs m).trans right
  · apply Equiv.ofBijective (spareComponent c ls rs unique)
    constructor
    · intro p q eq
      exact Subtype.ext (congrArg (fun a : RawReadoutFiber c ls rs unique (.inr (.inr ())) => a.val) eq)
    · rintro ⟨q,owner⟩
      let e := sixFourierLayout c ls rs unique
      generalize inv : e.symm q = a
      have same := e.apply_symm_apply q
      rw [inv] at same
      unfold rawReadoutOwner at owner
      change (sixFourierLayout c ls rs unique).symm q = a at inv
      rw [inv] at owner
      rcases a with (p|p)|p
      · cases owner
      · have bad := Sum.inr.inj owner
        cases bad
      · exact ⟨p,Subtype.ext same⟩

@[simp] theorem component_layout_left (i : Fin ls.length) (p : Left.Ports c ls rs i) :
    (componentLayout c ls rs unique (.inl i) p).val = sixLeftRaw c ls rs unique i p := rfl

@[simp] theorem component_layout_exit (p : RightExitCoordinates rs) :
    (componentLayout c ls rs unique (.inr (.inl none)) p).val =
      rightFourierPorts c ls rs (right_unique ls rs unique) (.inl ⟨p.1,.inl p.2⟩) := rfl

@[simp] theorem component_layout_mask (m : ReceivingMask rs) (p : MaskCoordinates c ls rs m) :
    (componentLayout c ls rs unique (.inr (.inl (some m))) p).val =
      rightFourierPorts c ls rs (right_unique ls rs unique) (maskFiberPort c ls rs m p).val := rfl

@[simp] theorem component_layout_spare (p : SixFourierOther c ls rs unique) :
    (componentLayout c ls rs unique (.inr (.inr ())) p).val = p.val := rfl


end
end DepthReduction.Efficient.ProbeSix
