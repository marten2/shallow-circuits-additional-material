module

public import DepthReduction.Efficient.ProbeSixIterations
public import DepthReduction.Efficient.ProbeSixPhysicalWiring
public import DepthReduction.Efficient.SeedFactorySplit
public import DepthReduction.PositiveSites
public import DepthReduction.Efficient.TerminalFactoryRealization

/-! # Carry the actual source into the optimized three-bank construction -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Circuit Paper Paper.Composition Paper.Restoration
open Circuit.TerminalChain (execute conjugatedBanks)

noncomputable section

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

open Circuit.ExtractionClifford in
/-- The remaining coefficient equality uses the concrete factory, data
extraction, banks, and terminal readout on the same physical register. -/
def NumberedBasisContractions (seed : ActiveChain) : Prop :=
  ∀ s : RoundState, RoundOf seed s.chain → BellWellFormed s.chain → ArityTen s →
    3 < s.chain.banks.length →
    ∃ record : Ket (ResourceRegister s (physicalExtra s)).Wire,
      ∀ (x : s.old.Wire → Bool) r,
        slice (run (physicalTerminalRead s) (execute (physicalSteps s)
          (run (physicalEnter s) (tensor (NativeBank.basis x) (physicalResource s))))) r =
        word (physicalAxes s) r (record r • conjugatedBanks [] s.steps (NativeBank.basis x))

theorem physical_contractions_of_numbered {seed : ActiveChain} (seedWellFormed : BellWellFormed seed)
    (numbered : NumberedBasisContractions seed) : PhysicalContractions seed := by
  intro s reachable arity long
  obtain ⟨record, branches⟩ := numbered s reachable (reachable.bell_well_formed seedWellFormed) arity long
  have localArity (v : OccurrenceGraph.Site s.chain.banks) :
      (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
    arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
  exact ⟨physicalExtra s, ⟨PhysicalRound.ofPhysicalBasisBranches s localArity record branches⟩⟩

/-- Each seed starts with cut-local, positive-arity sign monomials. -/
theorem seeded_well_formed (q : Program (Fin k)) :
    BellWellFormed (Seed.Native.Spatial.chain q) :=
  ⟨Seed.emit_local _, Seed.emit_nonempty _ _ _⟩

/-- The ordinary and spread source encodings share the same native seed
and use the arity-ten physical pairing rounds. -/
theorem seeded_rounds (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (physical : PhysicalContractions (Seed.Native.Spatial.chain q)) :
    ∃ last : RoundState, Nonempty (PreparedChain (flagged label p) last.model) ∧
      ArityTen last ∧ last.chain.banks.length ≤ 3 := by
  obtain ⟨record, correct⟩ := Seed.Native.Spatial.native_contracts q
  let initial : PreparedChain (flagged label p) (Seed.Native.Spatial.source q) :=
    ⟨Chain.first encoded, cliff, factory⟩
  let start := Seed.Native.Spatial.roundState q
  have arity : ArityTen start := by
    intro b hb
    exact Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) b hb) (by decide)
  exact finish_rounds start
    (initial.snoc (Seed.Native.Spatial.pass q record correct)
      (Seed.Native.Spatial.pass_cliffords q record correct) (SeedFactorySplit.spatial q record correct))
    RoundOf.first arity physical

theorem finished_step_properties (last : RoundState) (arity : ArityTen last)
    (small : last.chain.banks.length ≤ 3) :
    (∀ st ∈ last.steps, Bank.degreeLE st.bank 10) ∧
    (∀ st ∈ last.steps, st.HadamardOnly) ∧ last.steps.length ≤ 3 := by
  have aritySteps : ∀ st ∈ last.steps, Bank.degreeLE st.bank 10 := by
    intro st hs t ht
    change st ∈ last.chain.steps.map (retain last.spectators) at hs
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
    obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using (last.chain.steps_by_arity 10 arity orig horig term hterm)
  have hadamards : ∀ st ∈ last.steps, st.HadamardOnly := by
    intro st hs
    change st ∈ last.chain.steps.map (retain last.spectators) at hs
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
    exact retain_hadamard last.spectators orig (last.chain.steps_hadamard orig horig)
  have count : last.steps.length ≤ 3 := by
    change (last.chain.steps.map (retain last.spectators)).length ≤ 3
    rwa [List.length_map, last.chain.steps_length]
  exact ⟨aritySteps, hadamards, count⟩

theorem compile_finished_rounds (label : L → Flags F) (p : Program L) (last : RoundState)
    (full : PreparedChain (flagged label p) last.model) (arity : ArityTen last)
    (small : last.chain.banks.length ≤ 3) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 153 ∧
      Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth
        (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
          (last.steps.map fun st => st.bank.length).sum) := by
  obtain ⟨aritySteps, hadamards, count⟩ := finished_step_properties last arity small
  exact Turn.certified_terminal_factories label p
    last.old last.steps full.chain full.cliffords (full.factory.weaken (by decide)) aritySteps hadamards count

theorem compile_finished_rounds_147 (label : L → Flags F) (p : Program L) (last : RoundState)
    (full : PreparedChain (flagged label p) last.model) (arity : ArityTen last)
    (small : last.chain.banks.length ≤ 3)
    (center : last.steps.length ≤ 2 ∨
      ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 147 ∧
      Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth
        (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
          (last.steps.map fun st => st.bank.length).sum) := by
  obtain ⟨aritySteps, hadamards, count⟩ := finished_step_properties last arity small
  exact Turn.certified_terminal_factories_short label p
    last.old last.steps full.chain full.cliffords (full.factory.weaken (by decide)) aritySteps hadamards count center

/-- The direct depth bound follows from the one-round contraction on each
reachable six-qubit resource. All factory and terminal clocks are counted. -/
theorem encoded_153_of_physical (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (physical : PhysicalContractions (Seed.Native.Spatial.chain q)) :
    ∃ (last : RoundState) (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 153 ∧
      Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth
        (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
          (last.steps.map fun st => st.bank.length).sum) := by
  obtain ⟨last, ⟨full⟩, arity, small⟩ := seeded_rounds label p q encoded cliff factory physical
  obtain ⟨a, out, exact, dep, wid⟩ := compile_finished_rounds label p last full arity small
  exact ⟨last, a, out, exact, dep, wid⟩

theorem ordinary_153_of_physical (p : Program (Fin n))
    (physical : PhysicalContractions (Seed.Native.Spatial.chain (OrdinaryFlag.program p))) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run p) ∧ depth out ≤ 153 := by
  obtain ⟨_, a, out, exact, dep, _⟩ := encoded_153_of_physical OrdinaryFlag.label p
    (OrdinaryFlag.program p) (OrdinaryFlagPass.pass p) (OrdinaryFlagPass.cliffords p)
    (SeedFactorySplit.ordinary p) physical
  exact ⟨a, out, exact, dep⟩

theorem spread_153_of_physical (s : Seed.Native.Spread.Source n b)
    (physical : PhysicalContractions (Seed.Native.Spatial.chain s.stage.numbered)) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run s.flatten) ∧ depth out ≤ 153 := by
  obtain ⟨_, a, out, exact, dep, _⟩ := encoded_153_of_physical OrdinaryFlag.label s.flatten
    s.stage.numbered s.stage.toPass s.stage.pass_cliffords (SeedFactorySplit.spread s) physical
  exact ⟨a, out, exact, dep⟩

theorem ordinary_153_of_numbered (p : Program (Fin n))
    (numbered : NumberedBasisContractions (Seed.Native.Spatial.chain (OrdinaryFlag.program p))) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run p) ∧ depth out ≤ 153 :=
  ordinary_153_of_physical p (physical_contractions_of_numbered (seeded_well_formed _) numbered)

theorem spread_153_of_numbered (s : Seed.Native.Spread.Source n b)
    (numbered : NumberedBasisContractions (Seed.Native.Spatial.chain s.stage.numbered)) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run s.flatten) ∧ depth out ≤ 153 :=
  spread_153_of_physical s (physical_contractions_of_numbered (seeded_well_formed _) numbered)

end
end DepthReduction.Efficient.ProbeSix
