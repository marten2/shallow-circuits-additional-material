module

public import DepthReduction.Efficient.InterleavedRestoration141
public import DepthReduction.Efficient.Direct144Theorem
public import DepthReduction.Implements

/-! # Clean native depth reduction to 141 layers

Applies Cuts 1, 2, and 3 (all zero extra width) to lower the clean native
depth bound from 144 to 141 layers while retaining `sourceWidth147`. -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper Paper.Composition Paper.Restoration
open Pairing.RoundLayout (BlockSite atSite occurrence_old occurrenceOf)
open DepthReduction.Efficient.Relay.EntrancePrefill

noncomputable section

set_option synthInstance.maxSize 4096

private theorem budget_pos_141 (c : ActiveChain) : 0 < degreeBudget c :=
  Nat.mul_pos (by unfold envelopeBase; omega) (Nat.succ_pos _)

private theorem steps_count_141 (s : RoundState) : s.steps.length = s.chain.banks.length := by
  change (s.chain.steps.map (retain s.spectators)).length = _
  rw [List.length_map, s.chain.steps_length]

set_option backward.isDefEq.respectTransparency false in
private theorem factory_eq_mpr_prepare {W : Type} [Fintype W] [DecidableEq W] {s₁ s₂ : Ket W}
    {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (id (congrArg (fun s => FactorySplit s b i) h)) f).prepare = f.prepare := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency false in
theorem appendPass_entrance_clocks {x y z : Active} {budget : ℕ} {interleave : Bool}
    (u : Paper.Composition.Pass x y) (v : Paper.Composition.Pass y z)
    (p : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) budget interleave)
    (q : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) budget interleave)
    {B : ℕ} (hp : EntranceClocks B p.prepare) (hq : EntranceClocks B q.prepare) :
    EntranceClocks B (FactorySplit.appendPass u v p q).prepare := by
  have hEq : (FactorySplit.appendPass u v p q).prepare = Circuit.parallel p.prepare q.prepare := by
    dsimp only [FactorySplit.appendPass, id]
    rw [factory_eq_mpr_prepare, factory_eq_mpr_prepare]
    · rfl
    · exact parallel_run ..
    · change Circuit.run (Circuit.parallel u.prep v.prep)
          (Relay.vacuum (u.resource.Wire ⊕ v.resource.Wire)) = _
      congr 1
      rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← NativeBank.tensor_basis]
      congr 1; funext w; cases w <;> rfl
  rw [hEq]
  exact hp.parallel hq

set_option backward.isDefEq.respectTransparency false in
private theorem splitFactory_entrance_clocks {s : RoundState} {extra : Paper.Composition.Register}
    (a : PhysicalRound s extra) {B : ℕ} (ha : EntranceClocks B a.factory.prepare) :
    EntranceClocks B a.splitFactory.prepare := by
  have hEq : a.splitFactory.prepare = a.factory.prepare := by
    dsimp only [PhysicalRound.splitFactory, id]
    rw [factory_eq_mpr_prepare, factory_eq_mpr_prepare]
    · exact a.factory.prepared
    · exact run_append a.factory.prepare a.factory.finish.program _
  rw [hEq]
  exact ha

private theorem physicalFactory_entrance_clocks (s : RoundState)
    (localArity : ∀ v : OccurrenceGraph.Site s.chain.banks,
      (OccurrenceGraph.term s.chain.banks v).length ≤ 10) :
    EntranceClocks 35 (physicalFactory s localArity).prepare := by
  change EntranceClocks 35
    ((CubicPreparation.directFactoryPrefix s.chain.banks s.chain.cut).map
      (Layer.rename (physicalFactoryLayout s).toEmbedding))
  exact (entrance_clocks_directFactoryPrefix s.chain.banks s.chain.cut localArity).rename
    (physicalFactoryLayout s).toEmbedding

/-- A prepared chain carrying the Cut-1 entrance-clock property on its folded
factory preparation circuit. -/
structure PreparedChain141 (x y : Active) extends PreparedChain x y where
  prep_clocks : EntranceClocks 35 factory.prepare

def PreparedChain141.snoc {x y z : Active} (s : PreparedChain141 x y)
    (p : Paper.Composition.Pass y z) (cliff : p.cliffords)
    (factory : FactorySplit (run p.prep (Relay.vacuum p.resource.Wire)) 35 true)
    (clocks : EntranceClocks 35 factory.prepare) : PreparedChain141 x z where
  toPreparedChain := s.toPreparedChain.snoc p cliff factory
  prep_clocks := appendPass_entrance_clocks s.chain.fold p s.factory factory s.prep_clocks clocks

/-- Follow the numbered factory allocation while preserving `EntranceClocks 35`
on the accumulated factory preparation circuit. -/
theorem finish_numbered_rounds_with_bounds_141 {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain141 x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (numbered : NumberedBasisContractions seed) :
    ∃ last : RoundState, Nonempty (PreparedChain141 x last.model) ∧ RoundOf seed last.chain ∧
      ArityTen last ∧ last.chain.banks.length ≤ 3 ∧
      degreeBudget last.chain ≤ (degreeBudget s.chain) ^ (4 ^ passCount s.chain.banks.length) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain) ^ (2 * (4 ^ passCount s.chain.banks.length - 1)) := by
  by_cases small : s.chain.banks.length ≤ 3
  · exact ⟨s, ⟨initial⟩, reachable, arity, small, by simp [passCount, small], by simp [passCount, small]⟩
  · have long := Nat.lt_of_not_ge small
    obtain ⟨record, branches⟩ := numbered s reachable (reachable.bell_well_formed valid) arity long
    have localArity (v : OccurrenceGraph.Site s.chain.banks) :
        (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
      arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
    let round := PhysicalRound.ofPhysicalBasisBranches s localArity record branches
    have roundClocks : EntranceClocks 35 round.splitFactory.prepare :=
      splitFactory_entrance_clocks round (physicalFactory_entrance_clocks s localArity)
    let t := nextRound s (physicalExtra s)
    obtain ⟨last, chain, lastReachable, bound, stop, lastDegree, mass⟩ :=
      finish_numbered_rounds_with_bounds_141 t
        (initial.snoc round.pass round.pass_cliffords round.splitFactory roundClocks)
        (RoundOf.next reachable) (Placement.next_degree s.chain.banks s.chain.cut) valid numbered
    have deg : degreeBudget t.chain ≤ (degreeBudget s.chain) ^ 4 := degree_budget_step s.chain arity
    have size : layoutMass t ≤ layoutMass s * (degreeBudget s.chain) ^ 6 :=
      layout_mass_step s t rfl arity (direct_next_width s _ (physicalFactoryLayout s) arity)
    have count : passCount s.chain.banks.length = passCount t.chain.banks.length + 1 := by
      have step := pass_count_step long
      change passCount s.chain.banks.length =
        passCount (Placement.nextChain s.chain.banks s.chain.cut).banks.length + 1
      rw [Placement.next_count]
      exact step
    refine ⟨last, chain, lastReachable, bound, stop, lastDegree.trans ?_, mass.trans ?_⟩
    · exact (Nat.pow_le_pow_left deg _).trans_eq (by rw [← pow_mul, count, pow_succ'])
    · refine (Nat.mul_le_mul size (Nat.pow_le_pow_left deg _)).trans_eq ?_
      rw [← pow_mul, Nat.mul_assoc, ← pow_add, count, pow_succ 4]
      congr 2
      have one : 1 ≤ 4 ^ passCount t.chain.banks.length := Nat.one_le_pow _ _ (by decide)
      omega
termination_by s.chain.banks.length
decreasing_by
  change (Placement.nextChain s.chain.banks s.chain.cut).banks.length < s.chain.banks.length
  rw [Placement.next_count]
  unfold pairCount
  omega

private theorem short_numbered_round_141 (s : RoundState) (valid : BellWellFormed s.chain)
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
  exact ⟨round, splitFactory_entrance_clocks round (physicalFactory_entrance_clocks s localArity)⟩

private theorem finish_numbered_short_rounds_with_141 {x : Active} {seed : ActiveChain}
    (s : RoundState) (initial : PreparedChain141 x s.model) (reachable : RoundOf seed s.chain)
    (arity : ArityTen s) (valid : BellWellFormed seed) (d : ℕ) (boundDegree : 8 ≤ d)
    (shortDegree : ∀ t : RoundState, RoundOf seed t.chain → ArityTen t → t.chain.banks.length ≤ 2 →
      ∀ st ∈ t.steps, Bank.degreeLE st.bank d) :
    ∃ last : RoundState, Nonempty (PreparedChain141 x last.model) ∧ RoundOf seed last.chain ∧
      ArityTen last ∧ (∀ st ∈ last.steps, Bank.degreeLE st.bank d) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain) ^ (2 * (4 ^ (passCount s.chain.banks.length + 1) - 1)) := by
  obtain ⟨last, ⟨chain⟩, reached, bound, stop, degree, mass⟩ :=
    finish_numbered_rounds_with_bounds_141 s initial reachable arity valid (numbered_contractions seed)
  by_cases two : last.chain.banks.length ≤ 2
  · have exponent : 2 * (4 ^ passCount s.chain.banks.length - 1) ≤
        2 * (4 ^ (passCount s.chain.banks.length + 1) - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ _)) _)
    refine ⟨last, ⟨chain⟩, reached, bound, shortDegree last reached bound two, stop,
      Or.inl ((steps_count_141 last).le.trans two), mass.trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (budget_pos_141 s.chain) exponent)
  · have three : last.chain.banks.length = 3 := by omega
    have odd : last.chain.banks.length % 2 = 1 := by omega
    obtain ⟨round, roundClocks⟩ := short_numbered_round_141 last (reached.bell_well_formed valid) bound
    let t := nextRound last (physicalExtra last)
    have next_count : t.chain.banks.length ≤ 3 := by
      change (Placement.nextChain last.chain.banks last.chain.cut).banks.length ≤ 3
      simpa only [Placement.next_count, three] using (show pairCount 3 ≤ 3 by decide)
    have size : layoutMass t ≤ layoutMass last * (degreeBudget last.chain) ^ 6 :=
      layout_mass_step last t rfl bound (direct_next_width last _ (physicalFactoryLayout last) bound)
    refine ⟨t, ⟨chain.snoc round.pass round.pass_cliffords round.splitFactory roundClocks⟩,
      RoundOf.next reached, Placement.next_degree last.chain.banks last.chain.cut,
      (fun st h => Bank.degree_mono (physical_next_three_degree_eight last three st h) boundDegree),
      next_count, Or.inr (odd_next_physical_last_degree last odd), size.trans ?_⟩
    refine (Nat.mul_le_mul mass (Nat.pow_le_pow_left degree _)).trans_eq ?_
    rw [← pow_mul, Nat.mul_assoc, ← pow_add, pow_succ 4]
    congr 2
    have one : 1 ≤ 4 ^ passCount s.chain.banks.length := Nat.one_le_pow _ _ (by decide)
    omega

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

theorem encoded_short_rounds_with_arity_141 (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (factoryClocks : EntranceClocks 35 factory.prepare) :
    ∃ last : RoundState, Nonempty (PreparedChain141 (flagged label p) last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank 8) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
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
  obtain ⟨last, full, _, arityLast, shortArity, small, low, mass⟩ :=
    finish_numbered_short_rounds_with_141 seed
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
    apply Nat.pow_le_pow_right (budget_pos_141 _)
    have h := passCount_square seed.chain.banks.length
    rw [pow_succ 4]
    omega
  exact ⟨last, full, arityLast, shortArity, small, low, terminal_width_from_mass last capped⟩

/-- Cuts 1, 2, and 3 absorb three relay boundary layers into factory preparation
and the middle pivot body, lowering clean native depth from 144 to 141 layers
at the exact same width `sourceWidth147`. -/
theorem encoded_141_and_width (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (factoryClocks : EntranceClocks 35 factory.prepare) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 141 ∧ Fintype.card (L ⊕ a.Wire) ≤ sourceWidth147 q := by
  obtain ⟨last, ⟨full⟩, arity, shortArity, small, center, width⟩ :=
    encoded_short_rounds_with_arity_141 label p q encoded cliff factory factoryClocks
  obtain ⟨_, had, count⟩ := finished_step_properties last arity small
  obtain ⟨a, out, correct, dep, wires⟩ := Turn.certified_terminal_factories_141
    label p last.old last.steps full.chain full.cliffords full.factory full.prep_clocks
    shortArity had count center
  exact ⟨a, out, correct, dep, wires.trans width⟩

end
end DepthReduction.Efficient.ProbeSix

namespace DepthReduction.Efficient

open Circuit ProbeSix
open DepthReduction.Efficient.Relay.EntrancePrefill

/-- Exact clean depth reduction to 141 layers for both source models, retaining
the total-wire bound `sourceWidth147` of the 144/147-layer constructions. -/
theorem direct_141_main :
    (∀ (n : ℕ) (p : Program (Fin n)),
      Paper.implementsWithin p (min p.length 141) (sourceWidth147 (OrdinaryFlag.program p))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 141) (sourceWidth147 s.stage.numbered)) :=
  ⟨fun _ p => keep_shorter_source p (encoded_141_and_width OrdinaryFlag.label p (OrdinaryFlag.program p)
      (Paper.Composition.OrdinaryFlagPass.pass p) (Paper.Composition.OrdinaryFlagPass.cliffords p)
      (SeedFactorySplit.ordinary p) (entrance_clocks_seed_ordinary p)),
    fun _ _ s => keep_shorter_source s.flatten (encoded_141_and_width OrdinaryFlag.label s.flatten
      s.stage.numbered s.stage.toPass s.stage.pass_cliffords
      (SeedFactorySplit.spread s) (entrance_clocks_seed_spread s))⟩

end DepthReduction.Efficient
