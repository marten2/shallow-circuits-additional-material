module

public import DepthReduction.Efficient.ProbeSixShortFinish

/-! # Clean native depth reduction to 147 layers -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Paper Paper.Composition Paper.Restoration

noncomputable section

set_option synthInstance.maxSize 4096

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- One more round on a three-bank chain exposes a cubic midpoint.
Its smaller terminal tape saves six live layers. -/
theorem encoded_147_and_width (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 147 ∧ Fintype.card (L ⊕ a.Wire) ≤ sourceWidth147 q := by
  obtain ⟨last, ⟨full⟩, arity, small, center, width⟩ :=
    encoded_short_rounds label p q encoded cliff factory
  obtain ⟨a, out, correct, depth, wires⟩ :=
    compile_finished_rounds_147 label p last full arity small center
  exact ⟨a, out, correct, depth, wires.trans width⟩

end
end DepthReduction.Efficient.ProbeSix

namespace DepthReduction.Efficient

open Circuit ProbeSix

/-- Exact clean reduction for ordinary and bounded-spread sources with
the eleven-clock terminal schedule and an explicit source width bound. -/
theorem direct_147_main :
    (∀ (n : ℕ) (p : Program (Fin n)),
      Paper.implementsWithin p (min p.length 147) (sourceWidth147 (OrdinaryFlag.program p))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 147) (sourceWidth147 s.stage.numbered)) :=
  ⟨fun _ p => keep_shorter_source p (encoded_147_and_width OrdinaryFlag.label p (OrdinaryFlag.program p)
      (Paper.Composition.OrdinaryFlagPass.pass p) (Paper.Composition.OrdinaryFlagPass.cliffords p)
      (SeedFactorySplit.ordinary p)),
    fun _ _ s => keep_shorter_source s.flatten (encoded_147_and_width OrdinaryFlag.label s.flatten
      s.stage.numbered s.stage.toPass s.stage.pass_cliffords (SeedFactorySplit.spread s))⟩

end DepthReduction.Efficient
