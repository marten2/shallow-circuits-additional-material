module

public import DepthReduction.Efficient.ProbeSixConcreteInput
public import DepthReduction.Efficient.ProbeSixReadoutEntry

/-! # Sum the normalized components of a recorded raw block -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Bank Circuit Circuit.NativeBank Paper.Composition Pairing Pairing.RoundLayout
open Pairing.Preparation Pairing.Preparation.SiteReadout Pairing.Preparation.SlotSupport
open CubicPreparation PhysicalGraphProduct
open ProbeProgram.Links
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))
variable (unique : ((ls ++ rs).map OldSite.id).Nodup)

def readoutLayout : ((k : RawReadoutOwner ls rs) × ComponentPorts cut ls rs unique k) ≃
    SixRaw cut ls rs :=
  (Equiv.sigmaCongrRight (componentLayout cut ls rs unique)).trans (rawReadoutLayout cut ls rs unique)

def componentWords : (SixRaw cut ls rs → Bool) ≃
    ((k : RawReadoutOwner ls rs) → ComponentPorts cut ls rs unique k → Bool) :=
  ((readoutLayout cut ls rs unique).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun (k : RawReadoutOwner ls rs) (_ : ComponentPorts cut ls rs unique k) => Bool))

theorem component_words_apply (x : SixRaw cut ls rs → Bool) (k : RawReadoutOwner ls rs)
    (p : ComponentPorts cut ls rs unique k) :
    componentWords cut ls rs unique x k p = x (readoutLayout cut ls rs unique ⟨k,p⟩) := rfl

/-- The finite sum of independent component products equals the product
of the normalized component sums. -/
theorem sum_components
    (f g : (k : RawReadoutOwner ls rs) → Ket (ComponentPorts cut ls rs unique k)) :
    (∑ x : SixRaw cut ls rs → Bool,
      (∏ k, f k (componentWords cut ls rs unique x k)) *
        ∏ k, g k (componentWords cut ls rs unique x k)) =
      ∏ k, ∑ w : ComponentPorts cut ls rs unique k → Bool, f k w * g k w := by
  let term (k : RawReadoutOwner ls rs) (w : ComponentPorts cut ls rs unique k → Bool) :=
    f k w * g k w
  simp_rw [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum term, ← (componentWords cut ls rs unique).sum_comp]

section Block

variable (s : RoundState) (b : PairIndex s.chain.banks)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "C" => innerCut P D b
local notation "L" => leftSites P b
local notation "R" => rightSites P b
local notation "U" => bothUnique P D b

abbrev Owner := RawReadoutOwner L R
abbrev PortsAt (k : Owner s b) := ComponentPorts C L R U k

def sampleExit (t : SignTuples P) : RightExitCoordinates R → Bool :=
  fun q => (localTuple P t ⟨b,.inr q.1⟩).1 q.2

def sampleMask (t : SignTuples P) (m : ReceivingMask R) :
    ZMod (2^((R).get m.1).axes.length) :=
  (localTuple P t ⟨b,.inr m.1⟩).2 (Right.bitsMask R m.1 m.2)

def maskWords (m : ReceivingMask R) :
    (MaskCoordinates C L R m → Bool) ≃ MaskRouteField C L R m.1 m.2 where
  toFun w := (w ∘ Sum.inl, fun e g p => w (.inr ((e,g),p)))
  invFun u
    | .inl q => u.1 q
    | .inr ((e,g),p) => u.2 e g p
  left_inv w := by
    funext p
    rcases p with q|⟨⟨e,g⟩,p⟩ <;> rfl
  right_inv u := by
    apply Prod.ext
    · rfl
    · rfl

/-- Local forward matrices on the physical raw coordinates. In each
mask, its Bell positions and all its loaded detector ports stay together. -/
def componentForward (t : SignTuples P) : (k : Owner s b) → Ket (PortsAt s b k)
  | .inl i =>
      let q : Placement.NumberedLeft P := ⟨b,i⟩
      CutKernel.entries (Finset.univ.filter (fun p => oneHotBellMask P D (Placement.leftPort P D q p)))
        (Placement.placedSampleWord P D t ∘ Placement.leftPort P D q)
  | .inr (.inl none) => basis (sampleExit s b t)
  | .inr (.inl (some m)) => fun w =>
      maskRouteInput C L R m.1 m.2 (sampleMask s b t m) (maskWords s b m w).1 (maskWords s b m w).2
  | .inr (.inr ()) => basis fun _ => false

abbrev componentRead (record : Wire → Bool) := componentReadout C L R U record


private theorem sum_mul_basis {W : Type} [Fintype W] (f : Ket W) (x : W → Bool) :
    (∑ w, f w * basis x w) = f x := by
  classical
  simp only [basis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def componentContraction (t : SignTuples P) (record : Wire → Bool) (k : Owner s b) : ℂ :=
  ∑ w : PortsAt s b k → Bool, componentRead s b record k w * componentForward s b t k w

private theorem left_sum (t : SignTuples P) (record : Wire → Bool) (j : Fin (L).length) :
    componentContraction s b t record (.inl j) =
      let u := localTuple P t ⟨b,.inl j⟩
      Left.measuredColumn C L R U j record record u.1 u.2 := by
  unfold componentContraction
  simp only [componentRead, componentReadout, componentForward]
  let a : Placement.NumberedLeft P := ⟨b,j⟩
  let f (w : Placement.LeftLocal P D a → Bool) := row C L R record record (.inl j) w *
    CutKernel.entries (Finset.univ.filter (fun p => oneHotBellMask P D (Placement.leftPort P D a p)))
      (Placement.placedSampleWord P D t ∘ Placement.leftPort P D a) w
  refine Eq.trans (b := ∑ w : Placement.LeftLocal P D a → Bool, f w) ?_ ?_
  · apply Finset.sum_congr (by ext; simp)
    intro w _
    dsimp only [f,a]
    apply congrArg (row C L R record record (.inl j) w * ·)
    unfold CutKernel.entries
    apply Finset.prod_congr (by ext; simp)
    intro q _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · exact placed_left_route_column P D t a record record

private theorem exit_sum (t : SignTuples P) (record : Wire → Bool) :
    componentContraction s b t record (.inr (.inl none)) =
      ∏ i : Fin (R).length,
        coefficient (localTuple P t ⟨b,.inr i⟩).1 (record ∘ (right C L ((R).get i)).exit) := by
  unfold componentContraction
  simp only [componentForward, sum_mul_basis, componentRead, componentReadout, coefficient]
  let f (q : RightExitCoordinates R) := Slots.scale * Slots.phase
    (sampleExit s b t q && record ((right C L ((R).get q.1)).exit q.2))
  refine Eq.trans (b := ∏ q : RightExitCoordinates R, f q) ?_ ?_
  · apply Finset.prod_congr (by ext; simp)
    intro q _
    rfl
  · exact Fintype.prod_sigma f

private theorem mask_sum (t : SignTuples P) (record : Wire → Bool) (m : ReceivingMask R) :
    componentContraction s b t record (.inr (.inl (some m))) =
      maskBranch C L R m.1 m.2 record (sampleMask s b t m) := by
  unfold componentContraction
  let e : (PortsAt s b (.inr (.inl (some m))) → Bool) ≃ MaskRouteField C L R m.1 m.2 :=
    maskWords s b m
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h := mask_route_contraction C L R m.1 m.2 record (sampleMask s b t m)
  dsimp only at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  obtain ⟨i,m⟩ := m
  simp only [e, componentRead, componentReadout, componentForward, mul_assoc]
  rfl

def spareScale : ℂ :=
  Slots.scale ^ Fintype.card (SixFourierOther C L R U)

private theorem spare_sum (t : SignTuples P) (record : Wire → Bool) :
    componentContraction s b t record (.inr (.inr ())) = spareScale s b := by
  unfold componentContraction
  simp only [componentForward, sum_mul_basis, componentRead, componentReadout, coefficient,
    Bool.false_and, show Slots.phase false = 1 from rfl, mul_one, Finset.prod_const,
    Finset.card_univ, spareScale]
  apply congrArg (Slots.scale ^ ·)
  exact Fintype.card_congr (Equiv.refl (SixFourierOther C L R U))

/-- Every left site and receiving site supplies its normalized occupied
matrix. The spare raw ports supply a scalar depending only on the pair. -/
theorem component_sums (t : SignTuples P) (record : Wire → Bool) :
    (∏ k : Owner s b, componentContraction s b t record k) =
      spareScale s b * BlockAgreement.blockSiteProduct s record record record t b := by
  classical
  let f := componentContraction s b t record
  have splitLeft := Fintype.prod_sum_type f
  have splitRight := Fintype.prod_sum_type (fun k : Option (ReceivingMask R) ⊕ Unit => f (.inr k))
  have splitMasks := Fintype.prod_option (fun k : Option (ReceivingMask R) => f (.inr (.inl k)))
  have splitSpare := Fintype.prod_unique (fun k : Unit => f (.inr (.inr k)))
  change (∏ k : Owner s b, f k) = _
  rw [splitLeft, splitRight, splitMasks, splitSpare]
  let l (i : Fin (L).length) :=
    let u := localTuple P t ⟨b,.inl i⟩
    Left.measuredColumn C L R U i record record u.1 u.2
  let e (i : Fin (R).length) :=
    coefficient (localTuple P t ⟨b,.inr i⟩).1 (record ∘ (right C L ((R).get i)).exit)
  let g (m : ReceivingMask R) := maskBranch C L R m.1 m.2 record (sampleMask s b t m)
  have left : (∏ i : Fin (L).length, f (.inl i)) = ∏ i, l i :=
    Finset.prod_congr rfl (fun i _ => left_sum s b t record i)
  have masks : (∏ m : ReceivingMask R, f (.inr (.inl (some m)))) = ∏ m, g m :=
    Finset.prod_congr rfl (fun m _ => mask_sum s b t record m)
  have exits : f (.inr (.inl none)) = ∏ i, e i := exit_sum s b t record
  have spare : f (.inr (.inr (default : Unit))) = spareScale s b := spare_sum s b t record
  rw [left,masks,exits,spare,Fintype.prod_sigma]
  have sites : BlockAgreement.blockSiteProduct s record record record t b =
      (∏ i, l i) * ∏ i : Fin (R).length, e i * ∏ m : Masks ((R).get i), g ⟨i,m⟩ :=
    BlockAgreement.block_site_product_eq s record record record t b
  rw [sites,Finset.prod_mul_distrib]
  ac_rfl

def ForwardFactors (t : SignTuples P) : Prop :=
  ∀ x : SixRoundRaw P D b → Bool, concretePrepared s t b x =
    ∏ k : Owner s b, componentForward s b t k (componentWords C L R U x k)

/-- Apply the canonical recorded readout to the pointwise forward
factorization and sum over the exact typed raw coordinates. -/
theorem recorded_action (r : ResourceWord s) (t : SignTuples P)
    (good : ConcreteOffsets.SupportedRecord s r) (route : ForwardFactors s b t) :
    BlockAgreement.recordedBlock s r b (concretePrepared s t b) =
      spareScale s b * BlockAgreement.blockSiteProduct s (ConcreteOffsets.recordBits s r)
        (ConcreteOffsets.recordBits s r) (ConcreteOffsets.recordBits s r) t b := by
  refine (recorded_components_product s r good b _).trans ?_
  let record := ConcreteOffsets.recordBits s r
  have identity (x : SixRaw C L R → Bool) (k : Owner s b) :
      componentWord C L R U x k = componentWords C L R U x k := rfl
  have sum_eq :
      (∑ x : SixRoundRaw P D b → Bool, concretePrepared s t b x *
        (∏ k : Owner s b, componentRead s b record k (componentWord C L R U x k))) =
      ∑ x : SixRoundRaw P D b → Bool,
        (∏ k : Owner s b, componentRead s b record k (componentWords C L R U x k)) *
        ∏ k : Owner s b, componentForward s b t k (componentWords C L R U x k) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [route x,mul_comm]
    simp only [identity]
  change (∑ x : SixRoundRaw P D b → Bool, concretePrepared s t b x *
    (∏ k : Owner s b, componentRead s b record k (componentWord C L R U x k))) = _
  rw [sum_eq, sum_components]
  exact component_sums s b t record

end Block
end
end DepthReduction.Efficient.ProbeSix.RecordedAction
