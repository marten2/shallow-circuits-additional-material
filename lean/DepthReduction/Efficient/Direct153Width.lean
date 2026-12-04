module

public import DepthReduction.Efficient.Direct153
public import DepthReduction.Efficient.ProbeSixWidthEnvelope

/-! # Width for the concrete 153-layer compiler -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Paper.Composition Paper.Restoration

noncomputable section
set_option synthInstance.maxSize 4096

private theorem budget_pos (c : ActiveChain) : 0 < degreeBudget c :=
  Nat.mul_pos (by unfold envelopeBase; omega) (Nat.succ_pos _)

/-- Follow the numbered factory allocation, retaining reachability and
the incidence bound for further physical rounds. -/
theorem finish_numbered_rounds_with_bounds {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (numbered : NumberedBasisContractions seed) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧ RoundOf seed last.chain ∧ ArityTen last ∧
      last.chain.banks.length ≤ 3 ∧
      degreeBudget last.chain ≤ (degreeBudget s.chain)^(4^passCount s.chain.banks.length) ∧
      layoutMass last ≤
        layoutMass s * (degreeBudget s.chain)^(2*(4^passCount s.chain.banks.length-1)) := by
  by_cases small : s.chain.banks.length ≤ 3
  · exact ⟨s,⟨initial⟩,reachable,arity,small,by simp [passCount,small],by simp [passCount,small]⟩
  · have long := Nat.lt_of_not_ge small
    obtain ⟨record, branches⟩ := numbered s reachable (reachable.bell_well_formed valid) arity long
    have localArity (v : OccurrenceGraph.Site s.chain.banks) :
        (OccurrenceGraph.term s.chain.banks v).length ≤ 10 :=
      arity _ (List.get_mem _ v.1) _ (List.get_mem _ v.2)
    let round := PhysicalRound.ofPhysicalBasisBranches s localArity record branches
    let t := nextRound s (physicalExtra s)
    obtain ⟨last,chain,lastReachable,bound,stop,lastDegree,mass⟩ := finish_numbered_rounds_with_bounds t
      (initial.snoc round.pass round.pass_cliffords round.splitFactory)
      (RoundOf.next reachable) (Placement.next_degree s.chain.banks s.chain.cut) valid numbered
    have deg : degreeBudget t.chain ≤ (degreeBudget s.chain)^4 := degree_budget_step s.chain arity
    have size : layoutMass t ≤ layoutMass s * (degreeBudget s.chain)^6 :=
      layout_mass_step s t rfl arity (direct_next_width s _ (physicalFactoryLayout s) arity)
    have count : passCount s.chain.banks.length = passCount t.chain.banks.length + 1 := by
      have step := pass_count_step long
      change passCount s.chain.banks.length =
        passCount (Placement.nextChain s.chain.banks s.chain.cut).banks.length + 1
      rw [Placement.next_count]
      exact step
    refine ⟨last,chain,lastReachable,bound,stop,lastDegree.trans ?_,mass.trans ?_⟩
    · exact (Nat.pow_le_pow_left deg _).trans_eq (by rw [← pow_mul, count, pow_succ'])
    · refine (Nat.mul_le_mul size (Nat.pow_le_pow_left deg _)).trans_eq ?_
      rw [← pow_mul, Nat.mul_assoc, ← pow_add, count, pow_succ 4]
      congr 2
      have one : 1 ≤ 4^passCount t.chain.banks.length := Nat.one_le_pow _ _ (by decide)
      omega
termination_by s.chain.banks.length
decreasing_by
  change (Placement.nextChain s.chain.banks s.chain.cut).banks.length < s.chain.banks.length
  rw [Placement.next_count]
  unfold pairCount
  omega

/-- The numbered factory allocation and associated width at the three-bank stop. -/
theorem finish_numbered_rounds {x : Active} {seed : ActiveChain} (s : RoundState)
    (initial : PreparedChain x s.model) (reachable : RoundOf seed s.chain) (arity : ArityTen s)
    (valid : BellWellFormed seed) (numbered : NumberedBasisContractions seed) :
    ∃ last : RoundState, Nonempty (PreparedChain x last.model) ∧ ArityTen last ∧
      last.chain.banks.length ≤ 3 ∧ layoutMass last ≤
        layoutMass s * (degreeBudget s.chain)^(2*(4^passCount s.chain.banks.length-1)) := by
  obtain ⟨last,chain,_,bound,stop,_,mass⟩ :=
    finish_numbered_rounds_with_bounds s initial reachable arity valid numbered
  exact ⟨last,chain,bound,stop,mass⟩

private theorem width_mono : Monotone Turn.twelveClockWidth := by
  intro a b h
  unfold Turn.twelveClockWidth
  dsimp only
  gcongr

private theorem steps_sites (s : RoundState) :
    (s.steps.map fun st => st.bank.length).sum = s.chain.sites := by
  simpa only [RoundState.steps, List.map_map, Function.comp_def, retain, List.length_map]
    using s.chain.steps_sites

private theorem terminal_budget (old sites factor : ℕ) :
    old + factor * sites ≤ (factor+1) * (old+sites) := by
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simpa only [Nat.one_mul] using Nat.mul_le_mul_right old (Nat.succ_pos factor)
  · exact Nat.mul_le_mul_right sites (Nat.le_succ factor)

/-- The terminal compiler's register budget follows from the final layout mass. -/
theorem terminal_width_from_mass (s : RoundState) {bound : ℕ} (mass : layoutMass s ≤ bound) :
    Turn.twelveClockWidth (Fintype.card s.old.Wire + Pivots.foldedFactoryWidthFactor *
      (s.steps.map fun st => st.bank.length).sum) ≤
      Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1)*bound) := by
  apply width_mono
  rw [steps_sites]
  exact (terminal_budget (Fintype.card s.old.Wire) s.chain.sites
    Pivots.foldedFactoryWidthFactor).trans (Nat.mul_le_mul_left _ mass)

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Width as a function of the actual native seed rather than the final
register chosen by the proof. -/
def sourceWidth (q : Program (Fin k)) : ℕ :=
  let seed := Seed.Native.Spatial.roundState q
  let bound := layoutMass seed * (degreeBudget seed.chain)^(8*(seed.chain.banks.length+1)^2)
  Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1)*bound)

theorem source_width_formula (q : Program (Fin k)) :
    sourceWidth q = Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1) *
      ((15*k*q.length+3*k + (Seed.Native.Spatial.chain q).sites) *
        (degreeBudget (Seed.Native.Spatial.chain q))^(8*(q.length+2)^2))) := by
  have count : Fintype.card (Seed.Native.Spatial.roundState q).old.Wire = 15*k*q.length+3*k :=
    (Fintype.card_congr (Seed.Native.Spatial.split q)).trans (Seed.Native.Spatial.register_width _ _)
  have banks : (Seed.Native.Spatial.chain q).banks.length = q.length+1 := by
    change (Seed.emit 0 (fun _ => []) (q.map Seed.ofPhysical)).length = _
    rw [Seed.emit_length, List.length_map]
  unfold sourceWidth layoutMass
  change Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1) *
    ((Fintype.card (Seed.Native.Spatial.roundState q).old.Wire + (Seed.Native.Spatial.chain q).sites) *
      (degreeBudget (Seed.Native.Spatial.chain q))^(8*((Seed.Native.Spatial.chain q).banks.length+1)^2))) = _
  rw [count,banks]

/-- The exact numbered contraction gives a clean depth-153 circuit and
an explicit width envelope measured from the native source seed. -/
theorem encoded_153_and_width (label : L → Flags F) (p : Program L) (q : Program (Fin k))
    (encoded : Paper.Composition.Pass (flagged label p) (Seed.Native.Spatial.source q))
    (cliff : encoded.cliffords)
    (factory : FactorySplit (run encoded.prep (Relay.vacuum encoded.resource.Wire)) 35 true)
    (numbered : NumberedBasisContractions (Seed.Native.Spatial.chain q)) :
    let seed := Seed.Native.Spatial.roundState q
    let bound := layoutMass seed * (degreeBudget seed.chain)^(8*(seed.chain.banks.length+1)^2)
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out (run p) ∧ depth out ≤ 153 ∧
      Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth ((Pivots.foldedFactoryWidthFactor+1)*bound) := by
  intro seed bound
  obtain ⟨record, correct⟩ := Seed.Native.Spatial.native_contracts q
  let start : PreparedChain (flagged label p) (Seed.Native.Spatial.source q) :=
    ⟨Chain.first encoded, cliff, factory⟩
  have arity : ArityTen seed := by
    intro b hb
    exact Bank.degree_mono (Seed.emit_degree 0 (fun _ => []) _ (by simp [Bank.degreeLE]) b hb) (by decide)
  obtain ⟨last,⟨full⟩,arityLast,small,mass⟩ := finish_numbered_rounds seed
    (start.snoc (Seed.Native.Spatial.pass q record correct)
      (Seed.Native.Spatial.pass_cliffords q record correct) (SeedFactorySplit.spatial q record correct))
    RoundOf.first arity (seeded_well_formed q) numbered
  have capped : layoutMass last ≤ bound := by
    apply mass.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (budget_pos _)
    have h := passCount_square seed.chain.banks.length
    omega
  obtain ⟨a, out, exact, dep, width⟩ := compile_finished_rounds label p last full arityLast small
  exact ⟨a,out,exact,dep,width.trans (terminal_width_from_mass last capped)⟩

theorem ordinary_153_and_width (p : Program (Fin n))
    (numbered : NumberedBasisContractions (Seed.Native.Spatial.chain (OrdinaryFlag.program p))) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run p) ∧ depth out ≤ 153 ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ sourceWidth (OrdinaryFlag.program p) :=
  encoded_153_and_width OrdinaryFlag.label p (OrdinaryFlag.program p) (OrdinaryFlagPass.pass p)
    (OrdinaryFlagPass.cliffords p) (SeedFactorySplit.ordinary p) numbered

theorem spread_153_and_width (s : Seed.Native.Spread.Source n b)
    (numbered : NumberedBasisContractions (Seed.Native.Spatial.chain s.stage.numbered)) :
    ∃ (a : Paper.Composition.Register) (out : Program (Fin n ⊕ a.Wire)), Clean out (run s.flatten) ∧ depth out ≤ 153 ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ sourceWidth s.stage.numbered :=
  encoded_153_and_width OrdinaryFlag.label s.flatten s.stage.numbered s.stage.toPass
    s.stage.pass_cliffords (SeedFactorySplit.spread s) numbered

end
end DepthReduction.Efficient.ProbeSix
