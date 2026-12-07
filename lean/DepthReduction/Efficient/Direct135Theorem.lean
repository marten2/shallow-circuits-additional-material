module

public import DepthReduction.Efficient.Direct141Theorem
public import DepthReduction.Efficient.ProbeSixEightFinish
public import DepthReduction.Efficient.TerminalFoldedClocksEight
public import DepthReduction.Implements

/-! # Clean native depth reduction to 135 layers

Combines Track A's zero-width relay Cuts 1, 2, and 3 (`InterleavedRestoration141`)
with Track B's eight-clock folded terminal schedule (`ProbeSixEightFinish` and
`TerminalFoldedClocksEight`):
`35 + (10 + 55) + 35 = 135` layers at the exact same width `sourceWidth147`. -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit NativeBank Paper Paper.Composition Paper.Restoration Pivots
open DepthReduction.Efficient.Relay.EntrancePrefill

noncomputable section

set_option synthInstance.maxSize 8192

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Eight-clock terminal factory instantiation of Cuts 1, 2, and 3
(`budget = 35`, `n = 8`, `choiDepth = 26`): `35 + 65 + 35 = 135` layers. -/
theorem certified_terminal_factories_135 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 35 true)
    (pairingClocks : EntranceClocks 35 pairing.prepare)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (head : ss.length ≤ 2 ∨ ∀ st, ss.head? = some st → Bank.degreeLE st.bank 3) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 135 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_141_with 35 8 26 fusedChoiSchedule (by decide) label p r ss s cliff
    pairing pairingClocks hall small
    (fun turn => by
      obtain ⟨U, t, timing, width, exactTurn⟩ :=
        folded_factory_stage_eight_timing turn ss arity hall small head
      exact ⟨U, t, timing.1.trans (by decide),
        EntranceClocks.of_depth_lt (by decide) (by have := timing.1; omega),
        (Nat.succ_le_succ timing.2).trans (by decide), width, exactTurn⟩)

end
end DepthReduction.Efficient.Turn

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper Paper.Composition Paper.Restoration
open Pairing.RoundLayout (BlockSite atSite occurrence_old occurrenceOf)
open DepthReduction.Efficient.Relay.EntrancePrefill

noncomputable section

set_option synthInstance.maxSize 4096

private theorem budget_pos_135 (c : ActiveChain) : 0 < degreeBudget c :=
  Nat.mul_pos (by unfold envelopeBase; omega) (Nat.succ_pos _)

private theorem steps_count_135 (s : RoundState) : s.steps.length = s.chain.banks.length := by
  change (s.chain.steps.map (retain s.spectators)).length = _
  rw [List.length_map, s.chain.steps_length]

/-- The empty-bank prepend pass has an empty factory preparation circuit,
so it satisfies `EntranceClocks B` at every budget `B ≥ 1`. -/
theorem padPass_factory_entrance_clocks (s : RoundState) (B : ℕ) (hB : 1 ≤ B) :
    EntranceClocks B (padPass_factory s B).prepare :=
  EntranceClocks.nil hB

set_option backward.isDefEq.respectTransparency false in
private theorem factory_eq_mpr_prepare_135 {W : Type} [Fintype W] [DecidableEq W] {s₁ s₂ : Ket W}
    {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (id (congrArg (fun s => FactorySplit s b i) h)) f).prepare = f.prepare := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem splitFactory_entrance_clocks_135 {s : RoundState} {extra : Paper.Composition.Register}
    (a : PhysicalRound s extra) {B : ℕ} (ha : EntranceClocks B a.factory.prepare) :
    EntranceClocks B a.splitFactory.prepare := by
  have hEq : a.splitFactory.prepare = a.factory.prepare := by
    dsimp only [PhysicalRound.splitFactory, id]
    rw [factory_eq_mpr_prepare_135, factory_eq_mpr_prepare_135]
    · exact a.factory.prepared
    · exact run_append a.factory.prepare a.factory.finish.program _
  rw [hEq]
  exact ha

private theorem padded_numbered_round_141 (s : RoundState) (valid : BellWellFormed s.chain)
    (arity : ArityTen s) :
    ∃ r : PhysicalRound s (physicalExtra s), EntranceClocks 35 r.splitFactory.prepare := by
  classical
  have localArity (v : OccurrenceGraph.Site s.chain.banks) :
      (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
    arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
  have positive (q : BlockSite s.chain.banks) : 0 < (atSite s.chain.banks q).axes.length := by
    rw [← occurrence_old s.chain.banks q]
    exact valid.positive (occurrenceOf s.chain.banks q)
  choose record branches using measured_factorization s positive valid.1
    (routed_factors_of_recorded_blocks s (recorded_block_factors s))
  let round := PhysicalRound.ofPhysicalBasisBranches s localArity record
    (fun x r => branches r (NativeBank.basis x))
  have hPrep : EntranceClocks 35 round.factory.prepare := by
    change EntranceClocks 35
      ((CubicPreparation.directFactoryPrefix s.chain.banks s.chain.cut).map
        (Layer.rename (physicalFactoryLayout s).toEmbedding))
    exact (entrance_clocks_directFactoryPrefix s.chain.banks s.chain.cut localArity).rename
      (physicalFactoryLayout s).toEmbedding
  exact ⟨round, splitFactory_entrance_clocks_135 round hPrep⟩

/-- After reaching three banks, prepend an empty bank and run one pairing round,
retaining `EntranceClocks 35` on the accumulated factory preparation circuit and
exposing a cubic head bank on three-bank terminal chains. -/
theorem finish_numbered_eight_rounds_with_141 {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain141 x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (d : ℕ) (boundDegree : 8 ≤ d)
    (shortDegree : ∀ t : RoundState, RoundOf seed t.chain → ArityTen t → t.chain.banks.length ≤ 2 →
      ∀ st ∈ t.steps, Bank.degreeLE st.bank d) :
    ∃ last : RoundState, Nonempty (PreparedChain141 x last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank d) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.head? = some st → Bank.degreeLE st.bank 3) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain) ^ (2 * (4 ^ (passCount s.chain.banks.length + 1) - 1)) := by
  obtain ⟨last, ⟨chain⟩, reached, bound, stop, degree, mass⟩ :=
    finish_numbered_rounds_with_bounds_141 s initial reachable arity valid (numbered_contractions seed)
  by_cases two : last.chain.banks.length ≤ 2
  · have exponent : 2 * (4 ^ passCount s.chain.banks.length - 1) ≤
        2 * (4 ^ (passCount s.chain.banks.length + 1) - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ _)) _)
    refine ⟨last, ⟨chain⟩, bound, shortDegree last reached bound two, stop,
      Or.inl ((steps_count_135 last).le.trans two), mass.trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (budget_pos_135 s.chain) exponent)
  · have three : last.chain.banks.length = 3 := by omega
    let p := padRound last
    have pValid : BellWellFormed p.chain := padChain_well_formed (reached.bell_well_formed valid)
    have pArity : ArityTen p := padRound_arity bound
    obtain ⟨round, roundClocks⟩ := padded_numbered_round_141 p pValid pArity
    let t := nextRound p (physicalExtra p)
    have next_count : t.chain.banks.length ≤ 3 := by
      change (Placement.nextChain p.chain.banks p.chain.cut).banks.length ≤ 3
      have hlen : p.chain.banks.length = 4 := by
        change ([] :: last.chain.banks).length = 4
        simp [three]
      simpa only [Placement.next_count, hlen] using (show pairCount 4 ≤ 3 by decide)
    have pBudget : degreeBudget p.chain = degreeBudget last.chain := by
      unfold degreeBudget
      exact congrArg (envelopeBase * ·) (padChain_incidence last.chain)
    have size : layoutMass t ≤ layoutMass last * (degreeBudget last.chain) ^ 6 := by
      have hstep : layoutMass t ≤ layoutMass p * (degreeBudget p.chain) ^ 6 :=
        layout_mass_step p t rfl pArity (direct_next_width p _ (physicalFactoryLayout p) pArity)
      simpa only [p, padRound_layoutMass, pBudget] using hstep
    let chainPadded := chain.snoc (padPass last) (padPass_cliffords last) (padPass_factory last 35)
      (padPass_factory_entrance_clocks last 35 (by decide))
    refine ⟨t, ⟨chainPadded.snoc round.pass round.pass_cliffords round.splitFactory roundClocks⟩,
      Placement.next_degree p.chain.banks p.chain.cut,
      (fun st h => Bank.degree_mono (physical_padded_three_degree_eight p last.chain.banks rfl three st h)
        boundDegree),
      next_count,
      Or.inr (physical_padded_three_head_cubic p last.chain.banks rfl three),
      size.trans ?_⟩
    refine (Nat.mul_le_mul mass (Nat.pow_le_pow_left degree _)).trans_eq ?_
    rw [← pow_mul, Nat.mul_assoc, ← pow_add, pow_succ 4]
    congr 2
    have one : 1 ≤ 4 ^ passCount s.chain.banks.length := Nat.one_le_pow _ _ (by decide)
    omega

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Connect the exact seeded chain to the eight-clock terminal compiler while
preserving `EntranceClocks 35` for Cut 1 at the same width `sourceWidth147 q`. -/
theorem encoded_eight_rounds_141 (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (factoryClocks : EntranceClocks 35 factory.prepare) :
    ∃ last : RoundState, Nonempty (PreparedChain141 (flagged label p) last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank 8) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.head? = some st → Bank.degreeLE st.bank 3) ∧
      Turn.twelveClockWidth (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
        (last.steps.map fun st => st.bank.length).sum) ≤ sourceWidth147 q := by
  obtain ⟨record, correct⟩ := Seed.Native.Spatial.native_contracts q
  let start : PreparedChain141 (flagged label p) (Seed.Native.Spatial.source q) :=
    ⟨⟨Chain.first encoded, cliff, factory⟩, factoryClocks⟩
  let seed := Seed.Native.Spatial.roundState q
  have seedDegree : ∀ b ∈ seed.chain.banks, Bank.degreeLE b 8 := by
    intro b hb
    exact Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) b hb) (by decide)
  have arity : ArityTen seed := fun b hb => Bank.degree_mono (seedDegree b hb) (by decide)
  obtain ⟨last, full, arityLast, shortArity, small, head, mass⟩ :=
    finish_numbered_eight_rounds_with_141 seed
      (start.snoc (Seed.Native.Spatial.pass q record correct)
        (Seed.Native.Spatial.pass_cliffords q record correct)
        (SeedFactorySplit.spatial q record correct)
        (entrance_clocks_seed_spatial q record correct))
      RoundOf.first arity (seeded_well_formed q) 8 le_rfl
      (fun t reach _ short => physical_degree_of_chain t 8 (reach.small_degree_eight seedDegree short))
  have capped : layoutMass last ≤ layoutMass seed *
      (degreeBudget seed.chain) ^ (32 * (seed.chain.banks.length + 1) ^ 2) := by
    apply mass.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (budget_pos_135 _)
    have h := passCount_square seed.chain.banks.length
    rw [pow_succ 4]
    omega
  exact ⟨last, full, arityLast, shortArity, small, head, terminal_width_from_mass last capped⟩

/-- Combined Track A + Track B clean native compilation to 135 layers at
`sourceWidth147`. -/
theorem encoded_135_and_width (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (factoryClocks : EntranceClocks 35 factory.prepare) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 135 ∧ Fintype.card (L ⊕ a.Wire) ≤ sourceWidth147 q := by
  obtain ⟨last, ⟨full⟩, arity, shortArity, small, head, width⟩ :=
    encoded_eight_rounds_141 label p q encoded cliff factory factoryClocks
  obtain ⟨_, had, count⟩ := finished_step_properties last arity small
  obtain ⟨a, out, correct, dep, wires⟩ := Turn.certified_terminal_factories_135
    label p last.old last.steps full.chain full.cliffords full.factory full.prep_clocks
    shortArity had count head
  exact ⟨a, out, correct, dep, wires.trans width⟩

end
end DepthReduction.Efficient.ProbeSix

namespace DepthReduction.Efficient

open Circuit ProbeSix
open DepthReduction.Efficient.Relay.EntrancePrefill

/-- Exact clean depth reduction to 135 layers for both source models, retaining
the total-wire bound `sourceWidth147`. -/
theorem direct_135_main :
    (∀ (n : ℕ) (p : Program (Fin n)),
      Paper.implementsWithin p (min p.length 135) (sourceWidth147 (OrdinaryFlag.program p))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 135) (sourceWidth147 s.stage.numbered)) :=
  ⟨fun _ p => keep_shorter_source p (encoded_135_and_width OrdinaryFlag.label p (OrdinaryFlag.program p)
      (Paper.Composition.OrdinaryFlagPass.pass p) (Paper.Composition.OrdinaryFlagPass.cliffords p)
      (SeedFactorySplit.ordinary p) (entrance_clocks_seed_ordinary p)),
    fun _ _ s => keep_shorter_source s.flatten (encoded_135_and_width OrdinaryFlag.label s.flatten
      s.stage.numbered s.stage.toPass s.stage.pass_cliffords
      (SeedFactorySplit.spread s) (entrance_clocks_seed_spread s))⟩

end DepthReduction.Efficient
