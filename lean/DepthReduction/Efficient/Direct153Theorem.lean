module

public import DepthReduction.Efficient.ProbeSixForwardExact
public import DepthReduction.Efficient.ProbeSixRoutedAction
public import DepthReduction.Efficient.SourceSelection
public import DepthReduction.Implements

/-! # Clean native depth reduction to 153 layers -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Paper.Composition

/-- The actual forward route and its physical readout give all normalized
pairing block matrices, including the scalar from the spare readouts. -/
theorem recorded_block_factors (s : RoundState) : RecordedBlockFactors s := by
  intro r good _
  exact ⟨RecordedAction.spareScale s, fun t b =>
    RecordedAction.recorded_action s b r t good (RecordedAction.forward_factors s b t)⟩

/-- Every reachable numbered round has an exact coherent record. -/
theorem numbered_contractions (seed : ActiveChain) : NumberedBasisContractions seed :=
  numbered_of_recorded_blocks fun s _ _ _ _ => recorded_block_factors s

end DepthReduction.Efficient.ProbeSix

namespace DepthReduction.Efficient

open Circuit ProbeSix

/-- Use the original circuit whenever its depth fits the same width bound. -/
theorem keep_shorter_source {n layers width : ℕ} (p : Program (Fin n))
    (h : Paper.implementsWithin p layers width) :
    Paper.implementsWithin p (min p.length layers) width := by
  obtain ⟨a, out, exactAction, depthBound, wireBound⟩ := h
  by_cases short : p.length ≤ layers
  · let directSource := SourceSelection.direct p
    refine ⟨directSource.scratch, directSource.program, directSource.clean, ?_, ?_⟩
    · rw [min_eq_left short]
      change depth (parallel p ([] : Program Empty)) ≤ p.length
      simpa [depth] using (parallel_depth p ([] : Program Empty)).le
    · change Fintype.card (Fin n ⊕ Empty) ≤ width
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Nat.add_zero]
      calc
        n ≤ Fintype.card (Fin n ⊕ a.Wire) := by
          rw [Fintype.card_sum, Fintype.card_fin]
          exact Nat.le_add_right ..
        _ ≤ width := wireBound
  · refine ⟨a, out, exactAction, ?_, wireBound⟩
    rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge short))]
    exact depthBound

/-- Ordinary and bounded-spread sources admit an exact clean native
implementation of depth at most 153, with width bounded by the native seed. -/
theorem direct_153_main :
    (∀ (n : ℕ) (p : Program (Fin n)),
      Paper.implementsWithin p (min p.length 153) (sourceWidth (OrdinaryFlag.program p))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 153) (sourceWidth s.stage.numbered)) :=
  ⟨fun _ p => keep_shorter_source p (ordinary_153_and_width p (numbered_contractions _)),
    fun _ _ s => keep_shorter_source s.flatten (spread_153_and_width s (numbered_contractions _))⟩

end DepthReduction.Efficient
