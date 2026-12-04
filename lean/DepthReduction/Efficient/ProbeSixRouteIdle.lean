module

public import DepthReduction.Efficient.ProbeSixForwardFactors
public import DepthReduction.Efficient.ProbeSixComponentLoader
public import DepthReduction.Efficient.ProbeSixRouteExits
public import DepthReduction.Efficient.ProbeSixSparePorts

/-! # Idle coordinate factors of the occupied physical route -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.RecordedAction

open Circuit NativeBank Pairing RoundLayout CubicPreparation Paper.Composition Placement
open Circuit.OwnerKernels (Kernel convolve)
open ProbeProgram.Links
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable (s : RoundState) (b : PairIndex s.chain.banks)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut
local notation "C" => innerCut P D b
local notation "L" => leftSites P b
local notation "R" => rightSites P b
local notation "U" => bothUnique P D b

private theorem exit_address (q : RightExitCoordinates R) :
    readoutLayout C L R U ⟨.inr (.inl none),q⟩ = rightExitRaw P D b q := by
  change (componentLayout C L R U (.inr (.inl none)) q).val = _
  rw [component_layout_exit]
  rfl

private theorem spare_address (q : SixFourierOther C L R U) :
    readoutLayout C L R U ⟨.inr (.inr ()),q⟩ = q.val := by
  change (componentLayout C L R U (.inr (.inr ())) q).val = _
  exact component_layout_spare C L R U q

/-- The receiving exits are outside both physical initial Hadamard clocks. -/
theorem exit_component_cuts :
    componentCut s b (warmupMask P D) (.inr (.inl none)) = ∅ ∧
      componentCut s b (oddBellCut P D) (.inr (.inl none)) = ∅ := by
  constructor <;> ext q
  all_goals
    simp only [componentCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rw [exit_address s b q]
  · exact right_exit_no_warmup P D b q
  · exact right_exit_no_odd_cut P D b q

/-- The legacy spare coordinates are also outside both initial H clocks. -/
theorem spare_component_cuts :
    componentCut s b (warmupMask P D) (.inr (.inr ())) = ∅ ∧
      componentCut s b (oddBellCut P D) (.inr (.inr ())) = ∅ := by
  constructor <;> ext q
  all_goals
    simp only [componentCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rw [spare_address s b q]
  · obtain ⟨j,rail,key⟩ := six_spare_port C L R U q
    exact (spare_mask_absent P D b q.val key).1
  · obtain ⟨j,rail,key⟩ := six_spare_port C L R U q
    exact (spare_mask_absent P D b q.val key).2

/-- After restricting the physical sample to the receiving exits, it is
the same word as the occurrence matrix's left input to each receiving row. -/
theorem exit_component_sample (t : SignTuples P) :
    componentWords C L R U (routedSampleRaw P D t b) (.inr (.inl none)) = sampleExit s b t := by
  funext q
  rw [component_words_apply, exit_address s b q]
  exact right_exit_sample_raw P D t b q

/-- The actual reflected sample vanishes at every legacy spare exit. -/
theorem spare_component_sample (t : SignTuples P) :
    componentWords C L R U (routedSampleRaw P D t b) (.inr (.inr ())) = fun _ => false := by
  funext q
  rw [component_words_apply,spare_address s b q]
  obtain ⟨j,rail,key⟩ := six_spare_port C L R U q
  exact placed_sample_probe_exit_zero P D t (sixRoundNamed P D ⟨b,.inl q.val⟩) key

/-- The complete routed exit coefficient is the precise sampled basis
entry, including the native loader and both initial H clocks. -/
theorem exit_component_route (t : SignTuples P)
    (w : PortsAt s b (.inr (.inl none)) → Bool) :
    convolve (convolve (componentLoader s b (.inr (.inl none)))
        (CutKernel.entries (componentCut s b (warmupMask P D) (.inr (.inl none)))))
        (CutKernel.entries (componentCut s b (oddBellCut P D) (.inr (.inl none))))
        (componentWords C L R U (routedSampleRaw P D t b) (.inr (.inl none))) w =
      componentForward s b t (.inr (.inl none)) w := by
  obtain ⟨warm,hot⟩ := exit_component_cuts s b
  have idle : componentLoader s b (.inr (.inl none)) = fun x y => basis x y :=
    funext fun x => funext fun y => component_loader_off_mask s b _ (by intro m eq; cases eq) x y
  rw [idle,warm,hot,zero_cut_entries,OwnerKernels.convolve_id,OwnerKernels.convolve_id,exit_component_sample s b t]
  rfl

/-- The complete physical route coefficient on the spare component is the
vacuum basis entry. -/
theorem spare_component_route (t : SignTuples P)
    (w : PortsAt s b (.inr (.inr ())) → Bool) :
    convolve (convolve (componentLoader s b (.inr (.inr ())))
        (CutKernel.entries (componentCut s b (warmupMask P D) (.inr (.inr ())))))
        (CutKernel.entries (componentCut s b (oddBellCut P D) (.inr (.inr ()))))
        (componentWords C L R U (routedSampleRaw P D t b) (.inr (.inr ()))) w =
      componentForward s b t (.inr (.inr ())) w := by
  obtain ⟨warm,hot⟩ := spare_component_cuts s b
  have idle : componentLoader s b (.inr (.inr ())) = fun x y => basis x y :=
    funext fun x => funext fun y => component_loader_off_mask s b _ (by intro m eq; cases eq) x y
  rw [idle,warm,hot,zero_cut_entries,OwnerKernels.convolve_id,OwnerKernels.convolve_id,spare_component_sample s b t]
  rfl

end

end DepthReduction.Efficient.ProbeSix.RecordedAction
