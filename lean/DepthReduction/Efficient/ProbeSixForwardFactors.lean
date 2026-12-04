module

public import DepthReduction.Efficient.ProbeSixRecordedAction

/-! # Combine the certified left route with the right-hand components -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Bank Circuit NativeBank Paper.Composition Pairing Pairing.RoundLayout
open Pairing.Preparation Pairing.Preparation.SiteReadout
open CubicPreparation PhysicalGraphProduct
open Circuit.OwnerKernels (factors convolve restrict)
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Read the sampled occupied Choi word on the exact numbered raw ports. -/
def routedSampleRaw {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)
    (t : SignTuples ps) (b : PairIndex ps) : SixRoundRaw ps cut b → Bool :=
  fun q => Placement.placedSampleWord ps cut t (Placement.routeRawAddress ps cut ⟨b,q⟩)

variable (s : RoundState) (b : PairIndex s.chain.banks)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "C" => innerCut P D b
local notation "L" => leftSites P b
local notation "R" => rightSites P b
local notation "U" => bothUnique P D b

/-- Reindex any coordinate product from the full raw block to the
canonical left, exit, mask and spare port families. -/
theorem product_component_ports {M : Type} [CommMonoid M] (f : SixRoundRaw P D b → M) :
    (∏ q, f q) = ∏ k : Owner s b, ∏ p : PortsAt s b k, f (readoutLayout C L R U ⟨k,p⟩) := by
  rw [← (readoutLayout C L R U).prod_comp f, Fintype.prod_sigma]

def componentCut (sel : Finset (Placement.Physical P D)) (k : Owner s b) : Finset (PortsAt s b k) :=
  Finset.univ.filter fun q => Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨k,q⟩⟩ ∈ sel

theorem zero_cut_entries {W : Type} [Fintype W] [DecidableEq W] :
    (CutKernel.entries (∅ : Finset W) : OwnerKernels.Kernel W) = fun x y => basis x y := by
  classical
  funext x y
  simp [CutKernel.entries,basis,Finset.prod_ite_zero,funext_iff]

theorem component_entries_factor (sel : Finset (Placement.Physical P D)) :
    factors (PortsAt s b) (readoutLayout C L R U) (Placement.rawEntries P D sel (some b))
      (fun k => CutKernel.entries (componentCut s b sel k)) := by
  intro x y
  let f (q : SixRoundRaw P D b) := if Placement.routeRawAddress P D ⟨b,q⟩ ∈ sel then
    Slots.scale * Slots.phase (x q && y q) else if y q = x q then 1 else 0
  unfold Placement.rawEntries CutKernel.entries
  have selected (q : SixRoundRaw P D b) :
      q ∈ Placement.rawCut P D sel (some b) ↔ Placement.routeRawAddress P D ⟨b,q⟩ ∈ sel := by
    simp only [Placement.rawCut,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  simp only [selected]
  change (∏ q, f q) = _
  rw [product_component_ports s b f]
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro p _
  simp only [f,componentCut,Finset.mem_filter,Finset.mem_univ,true_and,restrict]

set_option maxHeartbeats 1600000 in
/-- Once the loader has been assigned to the canonical components, both
physical Hadamard clocks apply independently within each component. -/
theorem exact_raw_component_column (loader : (k : Owner s b) → OwnerKernels.Kernel (PortsAt s b k))
    (split : factors (PortsAt s b) (readoutLayout C L R U) (Placement.loadRawKernel P D (some b)) loader)
    (x y : SixRoundRaw P D b → Bool) :
    Placement.exactRawKernel P D (some b) x y = ∏ k : Owner s b,
      convolve (convolve (loader k) (CutKernel.entries (componentCut s b (Placement.warmupMask P D) k)))
        (CutKernel.entries (componentCut s b (Placement.oddBellCut P D) k))
        (componentWords C L R U x k) (componentWords C L R U y k) := by
  classical
  let F := PortsAt s b
  let W := Placement.RawFiber P D (some b)
  let e : ((k : Owner s b) × F k) ≃ W := readoutLayout C L R U
  let load : OwnerKernels.Kernel W := Placement.loadRawKernel P D (some b)
  let warm : OwnerKernels.Kernel W := Placement.rawEntries P D (Placement.warmupMask P D) (some b)
  let odd : OwnerKernels.Kernel W := Placement.rawEntries P D (Placement.oddBellCut P D) (some b)
  let warmAt (k : Owner s b) : OwnerKernels.Kernel (F k) :=
    CutKernel.entries (componentCut s b (Placement.warmupMask P D) k)
  let oddAt (k : Owner s b) : OwnerKernels.Kernel (F k) :=
    CutKernel.entries (componentCut s b (Placement.oddBellCut P D) k)
  have middle := OwnerKernels.compose (B := W) F e (k := load) (l := warm) (f := loader) (g := warmAt)
    split (component_entries_factor s b (Placement.warmupMask P D))
  exact OwnerKernels.compose (B := W) F e (k := convolve load warm) (l := odd) (g := oddAt)
    middle (component_entries_factor s b (Placement.oddBellCut P D)) x y

private theorem left_component_location (i : Fin (L).length) (p : Left.Ports C L R i) :
    Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨.inl i,p⟩⟩ =
      Placement.leftPort P D ⟨b,i⟩ p := by
  change Placement.routeRawAddress P D ⟨b,sixLeftRaw C L R U i p⟩ = _
  exact (Placement.fromPhysical P D).injective (Sum.inl.inj (six_left_numbered_address P D ⟨b,i⟩ p))

private theorem left_component_warmup (i : Fin (L).length) :
    componentCut s b (Placement.warmupMask P D) (.inl i) = ∅ := by
  ext p
  simp only [componentCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
  change ¬ Placement.routeRawAddress P D ⟨b,readoutLayout C L R U ⟨.inl i,p⟩⟩ ∈ _
  rw [left_component_location s b i p]
  intro hit
  obtain ⟨j,q,_,eq⟩ := Placement.warmup_mask_aux P D hit
  rw [Placement.embed_port] at eq
  have named := congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  change paperName C L R p.val = Placement.name P D j q at named
  obtain ⟨v,rfl⟩ := (leftLayout C L R U i).surjective p
  change paperName C L R (signPorts C L R (.inl i) v).val = _ at named
  rw [signPorts_name] at named
  cases v <;> cases named

private theorem left_component_odd (i : Fin (L).length) :
    componentCut s b (Placement.oddBellCut P D) (.inl i) =
      Finset.univ.filter (fun p : Left.Ports C L R i => oneHotBellMask P D (Placement.leftPort P D ⟨b,i⟩ p)) := by
  ext p
  simp only [componentCut,Placement.oddBellCut,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [left_component_location s b i p]

/-- The uncoupled left component is exactly the odd-endpoint Bell input
matrix on the sampled Choi word. -/
theorem component_forward_left (t : SignTuples P) (i : Fin (L).length) (w : Left.Ports C L R i → Bool) :
    convolve (convolve (fun x y => basis x y)
      (CutKernel.entries (componentCut s b (Placement.warmupMask P D) (.inl i))))
      (CutKernel.entries (componentCut s b (Placement.oddBellCut P D) (.inl i)))
      (componentWords C L R U (routedSampleRaw P D t b) (.inl i)) w = componentForward s b t (.inl i) w := by
  classical
  rw [left_component_warmup,zero_cut_entries,OwnerKernels.convolve_id,OwnerKernels.convolve_id,left_component_odd]
  have sample : componentWords C L R U (routedSampleRaw P D t b) (.inl i) =
      Placement.placedSampleWord P D t ∘ Placement.leftPort P D ⟨b,i⟩ := by
    funext p
    change Placement.placedSampleWord P D t (Placement.routeRawAddress P D
      ⟨b,readoutLayout C L R U ⟨.inl i,p⟩⟩) = _
    rw [left_component_location s b i p]
    rfl
  rw [sample]
  rfl

theorem concrete_prepared_raw (t : SignTuples P) : concretePrepared s t b =
    Placement.exactRawKernel P D (some b) (routedSampleRaw P D t b) := by
  unfold concretePrepared
  apply congrArg (Placement.exactRawKernel P D (some b))
  funext q
  exact Placement.lifted_sample_at_physical P D t (Placement.routeRawAddress P D ⟨b,q⟩)

theorem forward_factors_of_loader (t : SignTuples P)
    (loader : (k : Owner s b) → OwnerKernels.Kernel (PortsAt s b k))
    (split : factors (PortsAt s b) (readoutLayout C L R U) (Placement.loadRawKernel P D (some b)) loader)
    (local_entry : ∀ k (w : PortsAt s b k → Bool),
      convolve (convolve (loader k) (CutKernel.entries (componentCut s b (Placement.warmupMask P D) k)))
        (CutKernel.entries (componentCut s b (Placement.oddBellCut P D) k))
        (componentWords C L R U (routedSampleRaw P D t b) k) w = componentForward s b t k w) :
    ForwardFactors s b t := by
  intro y
  rw [concrete_prepared_raw, exact_raw_component_column s b loader split]
  exact Finset.prod_congr rfl (fun k _ => local_entry k (componentWords C L R U y k))

end
end DepthReduction.Efficient.ProbeSix.RecordedAction
