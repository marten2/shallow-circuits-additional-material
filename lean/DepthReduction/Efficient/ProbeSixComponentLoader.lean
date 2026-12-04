module

public import DepthReduction.Efficient.ProbeSixRecordedAction
public import DepthReduction.Efficient.ProbeSixMaskRouteKernel

/-! # The actual Bell loaders factor over the canonical mask owners -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Bank Circuit NativeBank Paper.Composition Pairing Pairing.RoundLayout
open CubicPreparation ProbeProgram.Links
open Circuit.OwnerKernels (factors restrict extend member Kernel)
open RightReadout (Swap)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

variable (s : RoundState) (b : PairIndex s.chain.banks)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "C" => innerCut P D b
local notation "L" => leftSites P b
local notation "R" => rightSites P b
local notation "U" => bothUnique P D b

abbrev maskLoaderGroup (m : ReceivingMask R) (e : Swap m.2.val) : Placement.RoundGroup P :=
  Placement.rightMaskGroup P ⟨b,m.1,m.2⟩ e

/-- Every active loader acts on the two Bell endpoints and the eigenbit
copies owned by a single receiving mask. -/
def componentLoaderEntries : (k : Owner s b) → Kernel (PortsAt s b k)
  | .inr (.inl (some m)), x, y =>
      ∏ e : Swap m.2.val,
        run (Placement.localLoader P D (maskLoaderGroup s b m e))
          (basis (x ∘ Placement.maskLoadCoordinate P D b m e))
          (y ∘ Placement.maskLoadCoordinate P D b m e)
  | _, _, _ => 1

/-- Loader spectators supply independent basis deltas on their actual
coordinates. The predicate is shared with the placed physical loader. -/
def componentLoaderIdle (k : Owner s b) (x y : PortsAt s b k → Bool) : ℂ :=
  ∏ q : PortsAt s b k,
    if Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨k,q⟩⟩ ∈ Set.range
      (FamilyPreparation.embedding (Placement.LoadArea P D) (Placement.loaderEmbedding P D)
        (Placement.groups P) (Placement.groups_nodup P))
    then 1 else if y q = x q then 1 else 0

def componentLoader (k : Owner s b) (x y : PortsAt s b k → Bool) : ℂ :=
  componentLoaderEntries s b k x y * componentLoaderIdle s b k x y

theorem component_loader_mask (m : ReceivingMask R) (x y : Placement.PlacedMaskCoordinates P D b m → Bool) :
    componentLoader s b (.inr (.inl (some m))) x y =
      (∏ e : Swap m.2.val,
        run (Placement.localLoader P D (maskLoaderGroup s b m e))
          (basis (x ∘ Placement.maskLoadCoordinate P D b m e))
          (y ∘ Placement.maskLoadCoordinate P D b m e)) *
      componentLoaderIdle s b (.inr (.inl (some m))) x y := rfl

private theorem groups_by_mask (f : Placement.RoundGroup P → ℂ) :
    (∏ g ∈ Finset.univ.filter (fun g : Placement.RoundGroup P => g.1 = b), f g) =
      ∏ m : ReceivingMask R, ∏ sw : Swaps ((R).get m.1) m.2, f ⟨b,m.1,m.2,sw⟩ := by
  rw [Finset.prod_filter, Fintype.prod_sigma, Finset.prod_eq_single b]
  · simp only [ite_true]
    rw [Fintype.prod_sigma, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    exact Fintype.prod_sigma (fun p : (m : Masks ((R).get i)) × Swaps ((R).get i) m => f ⟨b,i,p⟩)
  · intro c _ different
    simp only [ite_eq_right different, Finset.prod_const_one]
  · simp

private theorem generic_members (x y : SixRoundRaw P D b → Bool) :
    let f (g : Placement.RoundGroup P) := member (Placement.LoadArea P D)
      (Placement.loaderEmbedding P D) (Placement.localLoader P D) g
      (extend (Placement.RawFiber P D) (Placement.rawFiberLayout P D) (some b) x)
      (extend (Placement.RawFiber P D) (Placement.rawFiberLayout P D) (some b) y)
    (∏ g ∈ Finset.univ.filter (fun g : Placement.RoundGroup P => g.1 = b), f g) =
      ∏ k : Owner s b, componentLoaderEntries s b k
        (restrict (PortsAt s b) (readoutLayout C L R U) k x)
        (restrict (PortsAt s b) (readoutLayout C L R U) k y) := by
  intro f
  let R₁ (k : Owner s b) := componentLoaderEntries s b k
    (restrict (PortsAt s b) (readoutLayout C L R U) k x)
    (restrict (PortsAt s b) (readoutLayout C L R U) k y)
  have only_masks : (∏ k : Owner s b, R₁ k) = ∏ m : ReceivingMask R, R₁ (.inr (.inl (some m))) := by
    rw [Fintype.prod_sum_type R₁,
      Fintype.prod_sum_type (fun k : Option (ReceivingMask R) ⊕ Unit => R₁ (.inr k)),
      Fintype.prod_option (fun k : Option (ReceivingMask R) => R₁ (.inr (.inl k))),
      Fintype.prod_unique (fun k : Unit => R₁ (.inr (.inr k)))]
    have left (i : Fin (L).length) : R₁ (.inl i) = 1 := rfl
    have exits : R₁ (.inr (.inl none)) = 1 := rfl
    have spare : R₁ (.inr (.inr ())) = 1 := rfl
    simp only [left, exits, spare, Finset.prod_const_one, one_mul, mul_one]
  change _ = ∏ k, R₁ k
  rw [only_masks, groups_by_mask s b f]
  apply Finset.prod_congr rfl
  intro m _
  let swaps := Preparation.SiteReadout.Right.swapEquiv R m.1 m.2
  rw [← swaps.prod_comp (fun sw : Swaps ((R).get m.1) m.2 => f ⟨b,m.1,m.2,sw⟩)]
  apply Finset.prod_congr rfl
  intro e _
  let g := maskLoaderGroup s b m e
  let k : Owner s b := .inr (.inl (some m))
  let reg := Placement.RawFiber P D
  let layout := Placement.rawFiberLayout P D
  have inputs (v : SixRoundRaw P D b → Bool) :
      (fun p : Placement.LoadArea P D g => extend reg layout (some b) v (Placement.loadPort P D g p)) =
        restrict (PortsAt s b) (readoutLayout C L R U) k v ∘ Placement.maskLoadCoordinate P D b m e := by
    funext p
    change extend reg layout (some b) v (Placement.loadPort P D g p) =
      v (Placement.rawMaskCoordinate P D b m (Placement.maskLoadCoordinate P D b m e p))
    exact Placement.load_raw_entry_at P D g p _
      (Placement.raw_mask_loader_address P D b m e p) v
  change run (Placement.localLoader P D g)
    (basis (fun p => extend reg layout (some b) x (Placement.loadPort P D g p)))
    (fun p => extend reg layout (some b) y (Placement.loadPort P D g p)) = _
  rw [inputs x, inputs y]

/-- On the actual prepared register, the numbered loaders multiply over
the same canonical components as the physical readout. -/
theorem component_loader_factor :
    factors (PortsAt s b) (readoutLayout C L R U) (Placement.loadRawKernel P D (some b))
      (componentLoader s b) := by
  classical
  intro x y
  rw [Placement.load_raw_kernel_product, generic_members s b x y]
  let f (q : SixRoundRaw P D b) : ℂ :=
    if Placement.routeRawAddress P D ⟨b,q⟩ ∈ Set.range
      (FamilyPreparation.embedding (Placement.LoadArea P D) (Placement.loaderEmbedding P D)
        (Placement.groups P) (Placement.groups_nodup P))
    then 1 else if y q = x q then 1 else 0
  change _ * (∏ q, f q) = _
  rw [← (readoutLayout C L R U).prod_comp f, Fintype.prod_sigma]
  simp only [componentLoader, Finset.prod_mul_distrib]
  rfl

theorem loader_address_on_mask (g : Placement.RoundGroup P) (p : Placement.LoadArea P D g) :
    ∃ m : ReceivingMask (rightSites P g.1), ∃ q : Placement.PlacedMaskCoordinates P D g.1 m,
      Placement.loadPort P D g p = Placement.routeRawAddress P D
        ⟨g.1,Placement.rawMaskCoordinate P D g.1 m q⟩ := by
  obtain ⟨c,i,m,sw⟩ := g
  obtain ⟨e,rfl⟩ := (Preparation.SiteReadout.Right.swapEquiv (rightSites P c) i m).surjective sw
  exact ⟨⟨i,m⟩, Placement.maskLoadCoordinate P D c ⟨i,m⟩ e p,
    (Placement.raw_mask_loader_address P D c ⟨i,m⟩ e p).symm⟩

theorem component_off_loader (k : Owner s b)
    (away : ∀ m : ReceivingMask R, k ≠ .inr (.inl (some m))) (p : PortsAt s b k) :
    Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨k,p⟩⟩ ∉ Set.range
      (FamilyPreparation.embedding (Placement.LoadArea P D) (Placement.loaderEmbedding P D)
        (Placement.groups P) (Placement.groups_nodup P)) := by
  rintro ⟨j,eq⟩
  let w := FamilyPreparation.index (Placement.LoadArea P D) (Placement.groups P) j
  obtain ⟨g,q,hw⟩ := loader_address_on_mask s w.1 w.2
  change Placement.loadPort P D w.1 w.2 =
    Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨k,p⟩⟩ at eq
  have same := (Placement.routeRawAddress P D).injective (eq.symm.trans hw)
  have owner : b = w.1.1 := congrArg Sigma.fst same
  subst b
  let c := innerCut P D w.1.1
  let ls := leftSites P w.1.1
  let rs := rightSites P w.1.1
  let unique := bothUnique P D w.1.1
  have raw : readoutLayout c ls rs unique ⟨k,p⟩ = Placement.rawMaskCoordinate P D w.1.1 g q :=
    eq_of_heq (Sigma.mk.inj_iff.mp same).2
  have components := congrArg (rawReadoutOwner c ls rs unique) raw
  change rawReadoutOwner c ls rs unique (componentLayout c ls rs unique k p).val =
    rawReadoutOwner c ls rs unique (componentLayout c ls rs unique (.inr (.inl (some g))) q).val at components
  rw [(componentLayout c ls rs unique k p).property,
    (componentLayout c ls rs unique (.inr (.inl (some g))) q).property] at components
  exact away g components

/-- The physical Bell loader is the identity in every component with no
receiving mask, including the exits and the legacy spare coordinates. -/
theorem component_loader_off_mask (k : Owner s b)
    (away : ∀ m : ReceivingMask R, k ≠ .inr (.inl (some m))) (x y : PortsAt s b k → Bool) :
    componentLoader s b k x y = basis x y := by
  have entries : componentLoaderEntries s b k x y = 1 := by
    rcases k with i|((_|m)|u)
    · rfl
    · rfl
    · exact (away m rfl).elim
    · cases u; rfl
  unfold componentLoader componentLoaderIdle
  rw [entries,one_mul]
  simp only [component_off_loader s b k away, ite_false]
  simp [basis,Finset.prod_ite_zero,funext_iff]


end
end DepthReduction.Efficient.ProbeSix.RecordedAction
