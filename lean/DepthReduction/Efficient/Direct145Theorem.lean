module

public import DepthReduction.Efficient.Direct147Theorem

/-! # Clean native depth reduction to 145 layers -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Paper Paper.Composition Paper.Restoration

noncomputable section

set_option synthInstance.maxSize 4096

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- The pairing factories take 35 layers at each end. The terminal catalyst
factories and the two Choi preparations fit inside those same intervals. -/
theorem encoded_145_and_width (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 145 ∧ Fintype.card (L ⊕ a.Wire) ≤ sourceWidth147 q := by
  obtain ⟨last, ⟨full⟩, arity, shortArity, small, center, width⟩ :=
    encoded_short_rounds_with_arity label p q encoded cliff factory
  obtain ⟨_, had, count⟩ := finished_step_properties last arity small
  obtain ⟨a, out, correct, dep, wires⟩ := Turn.certified_terminal_factories_145
    label p last.old last.steps full.chain full.cliffords (full.factory.weaken le_rfl) shortArity had count center
  exact ⟨a, out, correct, dep, wires.trans width⟩

end
end DepthReduction.Efficient.ProbeSix

namespace DepthReduction.Efficient

open Circuit ProbeSix

/-- Exact clean depth reduction for both source models, retaining the
total-wire bound of the 147-layer construction. -/
theorem direct_145_main :
    (∀ (n : ℕ) (p : Program (Fin n)),
      Paper.implementsWithin p (min p.length 145) (sourceWidth147 (OrdinaryFlag.program p))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 145) (sourceWidth147 s.stage.numbered)) :=
  ⟨fun _ p => keep_shorter_source p (encoded_145_and_width OrdinaryFlag.label p (OrdinaryFlag.program p)
      (Paper.Composition.OrdinaryFlagPass.pass p) (Paper.Composition.OrdinaryFlagPass.cliffords p)
      (SeedFactorySplit.ordinary p)),
    fun _ _ s => keep_shorter_source s.flatten (encoded_145_and_width OrdinaryFlag.label s.flatten
      s.stage.numbered s.stage.toPass s.stage.pass_cliffords (SeedFactorySplit.spread s))⟩

end DepthReduction.Efficient
