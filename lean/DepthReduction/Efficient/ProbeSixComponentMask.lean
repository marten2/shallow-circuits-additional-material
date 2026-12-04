module

public import DepthReduction.Efficient.ProbeSixComponentLoader
public import DepthReduction.Efficient.ProbeSixForwardFactors

/-! # The canonical mask component is its actual prepared Bell column -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Bank Circuit NativeBank Paper.Composition Pairing Pairing.RoundLayout
open CubicPreparation ProbeProgram.Links
open Circuit.OwnerKernels (Kernel convolve)
open RightReadout (Swap)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

variable (s : RoundState) (b : PairIndex s.chain.banks)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "C" => innerCut P D b
local notation "L" => leftSites P b
local notation "R" => rightSites P b
local notation "U" => bothUnique P D b

theorem component_mask_loader_eq (m : ReceivingMask R) :
    componentLoader s b (.inr (.inl (some m))) = Placement.placedMaskLoadKernel P D b m := by
  funext x y
  rw [component_loader_mask]
  unfold Placement.placedMaskLoadKernel componentLoaderIdle
  let f := ∏ e : Swap m.2.val,
    run (Placement.localLoader P D (maskLoaderGroup s b m e))
      (basis (x ∘ Placement.maskLoadCoordinate P D b m e))
      (y ∘ Placement.maskLoadCoordinate P D b m e)
  change f * _ = f * _
  apply congrArg (f * ·)
  apply Finset.prod_congr rfl
  intro p _
  have used : Placement.routeRawAddress P D
      ⟨b,readoutLayout C L R U ⟨.inr (.inl (some m)),p⟩⟩ ∈ Set.range
      (FamilyPreparation.embedding (Placement.LoadArea P D) (Placement.loaderEmbedding P D)
        (Placement.groups P) (Placement.groups_nodup P)) ↔ Placement.maskLoadUsed P D b m p :=
    Placement.mask_component_loader_range P D b m p
  simp only [used]

theorem component_mask_warm_cut (m : ReceivingMask R) :
    componentCut s b (Placement.warmupMask P D) (.inr (.inl (some m))) = maskWarmCut C L R m := by
  ext p
  have same : p ∈ componentCut s b (Placement.warmupMask P D) (.inr (.inl (some m))) ↔
      Placement.rawMaskCoordinate P D b m p ∈ Placement.rawCut P D (Placement.warmupMask P D) (some b) := by
    simp only [componentCut,Placement.rawCut,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  exact same.trans (Placement.mask_warm_cut_mem P D b m p)

theorem component_mask_odd_cut (m : ReceivingMask R) :
    componentCut s b (Placement.oddBellCut P D) (.inr (.inl (some m))) = maskOddCut C L R m := by
  ext p
  have same : p ∈ componentCut s b (Placement.oddBellCut P D) (.inr (.inl (some m))) ↔
      Placement.rawMaskCoordinate P D b m p ∈ Placement.rawCut P D (Placement.oddBellCut P D) (some b) := by
    simp only [componentCut,Placement.rawCut,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  exact same.trans (Placement.mask_odd_cut_mem P D b m p)

/-- The three actual forward operations on a mask produce the occupied
mask ket in the coordinates used by the normalized cubic readout. -/
theorem component_mask_forward (t : SignTuples P) (m : ReceivingMask R)
    (z : Placement.PlacedMaskCoordinates P D b m → Bool) :
    let k : Owner s b := .inr (.inl (some m))
    convolve (convolve (componentLoader s b k)
        (CutKernel.entries (componentCut s b (Placement.warmupMask P D) k)))
      (CutKernel.entries (componentCut s b (Placement.oddBellCut P D) k))
      (componentWords C L R U (routedSampleRaw P D t b) k) z =
        componentForward s b t k z := by
  dsimp only
  have sample : componentWords C L R U (routedSampleRaw P D t b) (.inr (.inl (some m))) =
      Placement.placedMaskInput P D b t m := by
    funext p
    exact component_words_apply C L R U _ _ p
  have occupied : Placement.tupleMaskInput P t ⟨b,m.1,m.2⟩ = sampleMask s b t m := by
    unfold Placement.tupleMaskInput Placement.numberedTuple Placement.maskBlockSite sampleMask localTuple dataTuple
    rfl
  have result : maskRouteInput C L R m.1 m.2 (Placement.tupleMaskInput P t ⟨b,m.1,m.2⟩)
        (z ∘ Sum.inl) (maskJobWord C L R m z) =
      componentForward s b t (.inr (.inl (some m))) z := by
    change _ = maskRouteInput C L R m.1 m.2 (sampleMask s b t m)
      (maskWords s b m z).1 (maskWords s b m z).2
    exact congrArg (fun q => maskRouteInput C L R m.1 m.2 q
      (maskWords s b m z).1 (maskWords s b m z).2) occupied
  rw [component_mask_loader_eq, component_mask_warm_cut, component_mask_odd_cut, sample]
  have finite : (instFintypeComponentPorts C L R U (.inr (.inl (some m))) :
        Fintype (Placement.PlacedMaskCoordinates P D b m)) =
      inferInstanceAs (Fintype (Placement.PlacedMaskCoordinates P D b m)) := Subsingleton.elim _ _
  have decEq : ((fun a c : PortsAt s b (.inr (.inl (some m))) => Classical.propDecidable (a = c)) :
        DecidableEq (Placement.PlacedMaskCoordinates P D b m)) =
      inferInstanceAs (DecidableEq (Placement.PlacedMaskCoordinates P D b m)) := Subsingleton.elim _ _
  rw [finite, decEq]
  exact (Placement.placed_mask_route_kernel P D b t m z).trans result

end
end DepthReduction.Efficient.ProbeSix.RecordedAction
