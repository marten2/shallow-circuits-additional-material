module

public import DepthReduction.Efficient.Direct153Theorem
public import DepthReduction.Efficient.ProbeSixTerminalShape

/-! # A low-degree terminal bank with at most one additional pairing round -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper.Composition Paper.Restoration
open Pairing.RoundLayout (BlockSite atSite occurrence_old occurrenceOf)

noncomputable section
set_option synthInstance.maxSize 4096

private theorem budget_pos (c : ActiveChain) : 0 < degreeBudget c :=
  Nat.mul_pos (by unfold envelopeBase; omega) (Nat.succ_pos _)

private theorem steps_count (s : RoundState) : s.steps.length = s.chain.banks.length := by
  change (s.chain.steps.map (retain s.spectators)).length = _
  rw [List.length_map, s.chain.steps_length]

private theorem short_numbered_round (s : RoundState) (valid : BellWellFormed s.chain)
    (arity : ArityTen s) : Nonempty (PhysicalRound s (physicalExtra s)) := by
  classical
  have localArity (v : OccurrenceGraph.Site s.chain.banks) :
      (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
    arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
  have positive (q : BlockSite s.chain.banks) : 0 < (atSite s.chain.banks q).axes.length := by
    rw [← occurrence_old s.chain.banks q]
    exact valid.positive (occurrenceOf s.chain.banks q)
  choose record branches using measured_factorization s positive valid.1
    (routed_factors_of_recorded_blocks s (recorded_block_factors s))
  exact ⟨PhysicalRound.ofPhysicalBasisBranches s localArity record
    (fun x r => branches r (NativeBank.basis x))⟩

/-- After reaching three banks, pair the two earlier banks and leave the
last one unmatched. Its new terminal write has degree at most four. -/
private theorem finish_numbered_short_rounds_with {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (d : ℕ) (boundDegree : 8 ≤ d)
    (shortDegree : ∀ t : RoundState, RoundOf seed t.chain → ArityTen t → t.chain.banks.length ≤ 2 →
      ∀ st ∈ t.steps, Bank.degreeLE st.bank d) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧ RoundOf seed last.chain ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank d) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain)^(2*(4^(passCount s.chain.banks.length+1)-1)) := by
  obtain ⟨last,⟨chain⟩,reached,bound,stop,degree,mass⟩ :=
    finish_numbered_rounds_with_bounds s initial reachable arity valid (numbered_contractions seed)
  by_cases two : last.chain.banks.length ≤ 2
  · have exponent : 2*(4^passCount s.chain.banks.length-1) ≤
        2*(4^(passCount s.chain.banks.length+1)-1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ _)) _)
    refine ⟨last,⟨chain⟩,reached,bound,shortDegree last reached bound two,stop,Or.inl ((steps_count last).le.trans two),mass.trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (budget_pos s.chain) exponent)
  · have three : last.chain.banks.length = 3 := by omega
    have odd : last.chain.banks.length % 2 = 1 := by omega
    obtain ⟨round⟩ := short_numbered_round last (reached.bell_well_formed valid) bound
    let t := nextRound last (physicalExtra last)
    have next_count : t.chain.banks.length ≤ 3 := by
      change (Placement.nextChain last.chain.banks last.chain.cut).banks.length ≤ 3
      simpa only [Placement.next_count, three] using (show pairCount 3 ≤ 3 by decide)
    have size : layoutMass t ≤ layoutMass last * (degreeBudget last.chain)^6 :=
      layout_mass_step last t rfl bound (direct_next_width last _ (physicalFactoryLayout last) bound)
    refine ⟨t,⟨chain.snoc round.pass round.pass_cliffords round.splitFactory⟩,
      RoundOf.next reached,Placement.next_degree last.chain.banks last.chain.cut,
      (fun st h => Bank.degree_mono (physical_next_three_degree_eight last three st h) boundDegree),next_count,
      Or.inr (odd_next_physical_last_degree last odd),size.trans ?_⟩
    refine (Nat.mul_le_mul mass (Nat.pow_le_pow_left degree _)).trans_eq ?_
    rw [← pow_mul, Nat.mul_assoc, ← pow_add, pow_succ 4]
    congr 2
    have one : 1 ≤ 4^passCount s.chain.banks.length := Nat.one_le_pow _ _ (by decide)
    omega

/-- Follow the numbered rounds and expose the low-degree folded midpoint. -/
theorem finish_numbered_short_rounds {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧ RoundOf seed last.chain ∧ ArityTen last ∧
      last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain)^(2*(4^(passCount s.chain.banks.length+1)-1)) := by
  obtain ⟨last,chain,reached,degree,_,count,low,width⟩ :=
    finish_numbered_short_rounds_with s initial reachable arity valid 10 (by decide)
      (fun t _ ht _ => physical_degree_of_chain t 10 ht)
  exact ⟨last,chain,reached,degree,count,low,width⟩

/-- Total-wire envelope from the native source seed, including the extra round. -/
def sourceWidth147 (q : Program (Fin k)) : ℕ :=
  let seed := Seed.Native.Spatial.roundState q
  let bound := layoutMass seed * (degreeBudget seed.chain)^(32*(seed.chain.banks.length+1)^2)
  Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1)*bound)

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Connect the exact seeded chain to the low-degree terminal compiler,
with the compiler's total-wire allowance already charged to the source. -/
theorem encoded_short_rounds_with_arity (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true) :
    ∃ last : RoundState, Nonempty (PreparedChain (flagged label p) last.model) ∧ ArityTen last ∧
      (∀ st ∈ last.steps, Bank.degreeLE st.bank 8) ∧ last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
      Turn.twelveClockWidth (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
        (last.steps.map fun st => st.bank.length).sum) ≤ sourceWidth147 q := by
  obtain ⟨record, correct⟩ := Seed.Native.Spatial.native_contracts q
  let start : PreparedChain (flagged label p) (Seed.Native.Spatial.source q) :=
    ⟨Chain.first encoded, cliff, factory⟩
  let seed := Seed.Native.Spatial.roundState q
  have seedDegree : ∀ b ∈ seed.chain.banks, Bank.degreeLE b 8 := by
    intro b hb
    exact Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) b hb) (by decide)
  have arity : ArityTen seed := fun b hb => Bank.degree_mono (seedDegree b hb) (by decide)
  obtain ⟨last,full,_,arityLast,shortArity,small,low,mass⟩ := finish_numbered_short_rounds_with seed
    (start.snoc (Seed.Native.Spatial.pass q record correct)
      (Seed.Native.Spatial.pass_cliffords q record correct) (SeedFactorySplit.spatial q record correct))
    RoundOf.first arity (seeded_well_formed q) 8 le_rfl
    (fun t reach _ short => physical_degree_of_chain t 8 (reach.small_degree_eight seedDegree short))
  have capped : layoutMass last ≤ layoutMass seed *
      (degreeBudget seed.chain)^(32*(seed.chain.banks.length+1)^2) := by
    apply mass.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (budget_pos _)
    have h := passCount_square seed.chain.banks.length
    rw [pow_succ 4]
    omega
  exact ⟨last,full,arityLast,shortArity,small,low,terminal_width_from_mass last capped⟩

/-- Retain the original short-round interface for callers that do not use the tighter arity. -/
theorem encoded_short_rounds (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true) :
    ∃ last : RoundState, Nonempty (PreparedChain (flagged label p) last.model) ∧ ArityTen last ∧
      last.chain.banks.length ≤ 3 ∧
      (last.steps.length ≤ 2 ∨ ∀ st, last.steps.getLast? = some st → Bank.degreeLE st.bank 4) ∧
      Turn.twelveClockWidth (Fintype.card last.old.Wire + Pivots.foldedFactoryWidthFactor *
        (last.steps.map fun st => st.bank.length).sum) ≤ sourceWidth147 q := by
  obtain ⟨last,full,arity,_,small,low,width⟩ := encoded_short_rounds_with_arity label p q encoded cliff factory
  exact ⟨last,full,arity,small,low,width⟩

end
end DepthReduction.Efficient.ProbeSix
