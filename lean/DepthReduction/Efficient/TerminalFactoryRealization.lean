module

public import DepthReduction.Efficient.FactoryTurnSchedule
public import DepthReduction.Efficient.TerminalFoldedClocks

/-! # Realize the terminal part of the 153-layer restoration -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit NativeBank Paper Paper.Composition Paper.Restoration Pivots

noncomputable section

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

private theorem scalar_tensor {A B : Type} (z : ℂ) (ψ : Ket A) (ρ : Ket B) :
    tensor (z • ψ) ρ = z • tensor ψ ρ := by
  funext x
  exact mul_assoc ..

private theorem certified_terminal_factories_with (budget n : ℕ) (interleave : Bool) (limit : n ≤ 10) (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) budget interleave)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (stage : ∀ turn : SignedPauli r.Wire,
      ∃ (U : Ket r.Wire → Ket r.Wire) (t : FactoryStage r.Wire n U),
        depth t.prep ≤ budget ∧ depth t.suffix + (if interleave then 1 else 0) ≤ budget ∧
        Fintype.card t.Work ≤ foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum ∧
        ∀ ψ, turn.scalar • U ψ = Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
          (ss.map TerminalChain.Step.bank)) ψ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + max (n+2+5*(n+1)) 5) +
        max (if interleave then 8 else 5) budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum) := by
  apply certified_clock_turn_at budget n interleave limit label p r ss s cliff hall small
    (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum)
  intro turn
  obtain ⟨U,terminal,prepDepth,suffixDepth,width,exactTurn⟩ := stage turn
  let b : Register := ⟨terminal.Work,terminal.finite,terminal.eq⟩
  let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
  let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
  let cleanup := if interleave then idle :: terminal.suffix else terminal.suffix
  let factory : FactorySplit terminal.ready budget interleave := {
    prepare := terminal.prep
    finish := finish
    startCleanup := startCleanup
    cleanup := cleanup
    prep_depth := prepDepth
    cleanup_depth := by
      cases interleave <;> simpa [cleanup, depth] using suffixDepth
    cleanup_clocks h := by
      simpa [cleanup, h] using Factory.Schedule.TreeClock.ExitClocks.frontIdle terminal.suffix
    prepared := by
      simp only [finish, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      exact terminal.prepared
    restored := by
      simp only [startCleanup, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
      have done := terminal.clear
      by_cases h : interleave = true
      · simpa [cleanup, h, run_cons, idle, Relay.vacuum] using done
      · simpa [cleanup, h, Relay.vacuum] using done }
  refine ⟨b, terminal.ready, pairing.parallel factory, terminal.clocks, turn.scalar⁻¹, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left width _
  · rw [norm_inv, turn.unit, inv_one]
  · intro ψ
    have nz : turn.scalar ≠ 0 := by
      intro bad
      simpa [bad] using turn.unit
    rw [terminal.exact_action, ← exactTurn ψ, scalar_tensor, smul_smul, inv_mul_cancel₀ nz, one_smul]

/-- Realize the original terminal tape with ten T clocks and the two
pairing factory clocks. -/
theorem certified_terminal_factories (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)))
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 10) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 153 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_with 36 10 false (by decide) label p r ss s cliff pairing hall small
    (fun turn => by
      obtain ⟨U, t, width, exactTurn⟩ := folded_factory_stage turn ss arity hall small
      exact ⟨U, t, t.prep_depth, t.suffix_depth, width, exactTurn⟩)

/-- A cubic midpoint shortens the terminal tape by one T clock and
saves six layers in the pivot middle. -/
theorem certified_terminal_factories_short (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)))
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 10) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (last : ss.length ≤ 2 ∨ ∀ st, ss.getLast? = some st → Bank.degreeLE st.bank 4) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 147 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_with 36 9 false (by decide) label p r ss s cliff pairing hall small
    (fun turn => by
      obtain ⟨U, t, width, exactTurn⟩ := folded_factory_stage_short turn ss arity hall small last
      exact ⟨U, t, t.prep_depth, t.suffix_depth, width, exactTurn⟩)

/-- The terminal factories for arity-eight banks fit in the 35-layer pairing intervals. -/
theorem certified_terminal_factories_145 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 35)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (last : ss.length ≤ 2 ∨ ∀ st, ss.getLast? = some st → Bank.degreeLE st.bank 4) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 145 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_with 35 9 false (by decide) label p r ss s cliff pairing hall small
    (fun turn => by
      obtain ⟨U, t, timing, width, exactTurn⟩ :=
        folded_factory_stage_short_timing turn ss arity hall small last
      exact ⟨U, t, timing.1.trans (by decide), timing.2.trans (by decide), width, exactTurn⟩)

/-- Share the final relay retirement with the first three factory cleanup clocks. -/
theorem certified_terminal_factories_144 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 35 true)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (last : ss.length ≤ 2 ∨ ∀ st, ss.getLast? = some st → Bank.degreeLE st.bank 4) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 144 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor*(ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_with 35 9 true (by decide) label p r ss s cliff pairing hall small
    (fun turn => by
      obtain ⟨U, t, timing, width, exactTurn⟩ :=
        folded_factory_stage_short_timing turn ss arity hall small last
      exact ⟨U, t, timing.1.trans (by decide), (Nat.succ_le_succ timing.2).trans (by decide), width, exactTurn⟩)

end
end DepthReduction.Efficient.Turn
