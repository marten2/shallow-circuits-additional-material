module

public import DepthReduction.Efficient.ProbeSixFourierPartition

/-! # The receiving mask owns both its Bell positions and detector ports -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Pairing Pairing.Preparation ProbeProgram.Links

noncomputable section

variable {A : Type} [DecidableEq A] (c : A → Bool) (ls rs : List (OldSite A))

abbrev ReceivingMask := (i : Fin rs.length) × Masks (rs.get i)

/-- A right exit has no mask owner. Each Bell position and six-port job
is owned by the same mask that supplies its input bits. -/
def rightMaskOwner : RightFourier c ls rs → Option (ReceivingMask rs)
  | .inl ⟨_,.inl _⟩ => none
  | .inl ⟨i,.inr ⟨m,_⟩⟩ => some ⟨i,SiteReadout.Right.maskId (rs.get i) m⟩
  | .inr (j,_) => some ⟨j.1,j.2.1⟩

abbrev RightMaskFiber (k : Option (ReceivingMask rs)) :=
  {p : RightFourier c ls rs // rightMaskOwner c ls rs p = k}

def rightMaskLayout : ((k : Option (ReceivingMask rs)) × RightMaskFiber c ls rs k) ≃ RightFourier c ls rs where
  toFun p := p.2.val
  invFun p := ⟨rightMaskOwner c ls rs p,⟨p,rfl⟩⟩
  left_inv := by
    rintro ⟨k,p,h⟩
    subst k
    rfl
  right_inv := by intro p; rfl

variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

abbrev RawReadoutOwner :=
  Fin ls.length ⊕ (Option (ReceivingMask rs) ⊕ Unit)

/-- The forward route acts independently on each left site, each joint
right mask and detector family, the right exits, and the spare ports. -/
def rawReadoutOwner (q : CubicPreparation.SixRaw c ls rs) : RawReadoutOwner ls rs :=
  match (sixFourierLayout c ls rs unique).symm q with
  | .inl (.inl p) => .inl p.1
  | .inl (.inr p) => .inr (.inl (rightMaskOwner c ls rs p))
  | .inr _ => .inr (.inr ())

abbrev RawReadoutFiber (k : RawReadoutOwner ls rs) :=
  {q : CubicPreparation.SixRaw c ls rs // rawReadoutOwner c ls rs unique q = k}

def rawReadoutLayout : ((k : RawReadoutOwner ls rs) × RawReadoutFiber c ls rs unique k) ≃
    CubicPreparation.SixRaw c ls rs where
  toFun p := p.2.val
  invFun p := ⟨rawReadoutOwner c ls rs unique p, ⟨p,rfl⟩⟩
  left_inv := by
    rintro ⟨k,p,h⟩
    subst k
    rfl
  right_inv := by intro p; rfl

@[simp] theorem raw_readout_owner_left (p : LeftFourier c ls rs) :
    rawReadoutOwner c ls rs unique (sixLeftEmbedding c ls rs unique p) = .inl p.1 := by
  unfold rawReadoutOwner
  rw [show sixLeftEmbedding c ls rs unique p = sixFourierLayout c ls rs unique (.inl (.inl p)) from rfl,
    Equiv.symm_apply_apply]

@[simp] theorem raw_readout_owner_right (p : RightFourier c ls rs) :
    rawReadoutOwner c ls rs unique (rightFourierPorts c ls rs (right_unique ls rs unique) p) =
      .inr (.inl (rightMaskOwner c ls rs p)) := by
  unfold rawReadoutOwner
  rw [show rightFourierPorts c ls rs (right_unique ls rs unique) p =
    sixFourierLayout c ls rs unique (.inl (.inr p)) from rfl, Equiv.symm_apply_apply]

@[simp] theorem raw_readout_owner_spare (p : SixFourierOther c ls rs unique) :
    rawReadoutOwner c ls rs unique p.val = .inr (.inr ()) := by
  unfold rawReadoutOwner
  rw [show p.val = sixFourierLayout c ls rs unique (.inr p) from rfl, Equiv.symm_apply_apply]


end
end DepthReduction.Efficient.ProbeSix
