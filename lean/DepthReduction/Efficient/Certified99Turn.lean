module

public import DepthReduction.Efficient.InterleavedRestorationAnyChoi
public import DepthReduction.Efficient.TerminalFactory23

/-! # Certified 99-layer terminal turn and 23-layer `CliffordStep` chain bundle

Wires `TerminalFactory23.folded_clifford_stage_six_23` /
`folded_clifford_pair_stage_six_23` (`n = 6` terminal T clocks, `budget = 23`,
with both `ExitClocks` and `EntranceClocks 23`) into
`InterleavedRestorationAnyChoi.certified_clifford_clock_turn_fast`
(`fastChoi7Schedule : ChoiSchedulePhase 7`, Cuts 1, 2, and 3):

`23 + (10 + (6 + 2 + 5 * 7)) + 23 = 23 + 53 + 23 = 99` layers.

Also exports `PreparedCliffordChain23` and `PreparedCliffordChain23.appendPass`
so pairing rounds at budget 23 compose in one line. -/

@[expose] public section

namespace DepthReduction.Efficient.CliffordTurn

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open Pivots (FactoryStage NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)
open Relay.EntrancePrefill (EntranceClocks)
open TerminalBellBank (terminal23WidthFactor)
open Turn (twelveClockWidth)

noncomputable section

set_option synthInstance.maxSize 8192

private theorem scalar_tensor_99 {A B : Type} (z : ℂ) (ψ : Ket A) (ρ : Ket B) :
    tensor (z • ψ) ρ = z • tensor ψ ρ := by
  funext x
  exact mul_assoc ..

set_option backward.isDefEq.respectTransparency false in
private theorem factory_eq_mpr_prepare_99 {W : Type} [Fintype W] [DecidableEq W]
    {s₁ s₂ : Ket W} {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (id (congrArg (fun s => FactorySplit s b i) h)) f).prepare = f.prepare := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composing two passes via `FactorySplit.appendPass` preserves `EntranceClocks`
at any clock budget `B`. -/
theorem appendPass_entrance_clocks_any {x y z : Active} {budget : ℕ} {interleave : Bool}
    (u : Paper.Composition.Pass x y) (v : Paper.Composition.Pass y z)
    (p : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) budget interleave)
    (q : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) budget interleave)
    {B : ℕ} (hp : EntranceClocks B p.prepare) (hq : EntranceClocks B q.prepare) :
    EntranceClocks B (FactorySplit.appendPass u v p q).prepare := by
  have hEq : (FactorySplit.appendPass u v p q).prepare = Circuit.parallel p.prepare q.prepare := by
    dsimp only [FactorySplit.appendPass, id]
    rw [factory_eq_mpr_prepare_99, factory_eq_mpr_prepare_99]
    · rfl
    · exact parallel_run ..
    · change Circuit.run (Circuit.parallel u.prep v.prep)
          (Relay.vacuum (u.resource.Wire ⊕ v.resource.Wire)) = _
      congr 1
      rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← NativeBank.tensor_basis]
      congr 1; funext w; cases w <;> rfl
  rw [hEq]
  exact hp.parallel hq

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- A folded chain from `flagged label p` to `CliffordChain.banks r ss` whose
factory preparation and cleanup fit in budget 23 with `ExitClocks` and
`EntranceClocks 23`. -/
structure PreparedCliffordChain23 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire)) where
  s : Chain (flagged label p) (CliffordChain.banks r ss)
  cliff : s.cliffords
  factory : FactorySplit
    (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 23 true
  ent : EntranceClocks 23 factory.prepare

/-- Extend a `PreparedCliffordChain23` by one budget-23 pass preserving
`EntranceClocks 23`. -/
def PreparedCliffordChain23.appendPass {label : L → Flags F} {p : Program L}
    {r r' : Register} {ss : List (CliffordStep r.Wire)} {ss' : List (CliffordStep r'.Wire)}
    (c : PreparedCliffordChain23 label p r ss)
    (step : Paper.Composition.Pass (CliffordChain.banks r ss) (CliffordChain.banks r' ss'))
    (stepCliff : step.cliffords)
    (stepFactory : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true)
    (stepEnt : EntranceClocks 23 stepFactory.prepare) :
    PreparedCliffordChain23 label p r' ss' where
  s := c.s.snoc step
  cliff := ⟨c.cliff, stepCliff⟩
  factory := FactorySplit.appendPass c.s.fold step c.factory stepFactory
  ent := appendPass_entrance_clocks_any c.s.fold step c.factory stepFactory c.ent stepEnt

/-- **Certified 99-layer terminal turn** for any `CliffordStep` chain of length `≤ 2`
with outer bank degree `≤ 8` and last bank degree `≤ 9`:
`23 (prep/Choi7) + 53 (Cut 2 + 6-clock middle + Cut 3) + 23 (cleanup) = 99` layers. -/
theorem certified_terminal_99 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 23 true)
    (pairingEnt : EntranceClocks 23 pairing.prepare)
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, Bank.degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) :
    ∃ (a : Register) (out : Program (L ⊕ a.Wire)),
      Clean out (Circuit.run p) ∧
      depth out ≤ 99 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        twelveClockWidth (Fintype.card r.Wire +
          terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum) := by
  have h := certified_clifford_clock_turn_fast 23 6 (by decide) label p r ss s cliff
    (Fintype.card r.Wire +
      terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum)
    (fun turn => by
      obtain ⟨U, terminal, time, ex, en, width, exactTurn⟩ :=
        folded_clifford_stage_six_23 turn ss small allDeg outerDeg
      let b : Register := ⟨terminal.Work, terminal.finite, terminal.eq⟩
      let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
      let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
      let factory : FactorySplit terminal.ready 23 true := {
        prepare := terminal.prep
        finish := finish
        startCleanup := startCleanup
        cleanup := terminal.suffix
        prep_depth := time.1
        cleanup_depth := time.2
        cleanup_clocks _ := ex
        prepared := by
          simp only [finish, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
          exact terminal.prepared
        restored := by
          simp only [startCleanup, NamedClocks.pad_exact, NamedClocks.ofClifford_program]
          exact terminal.clear }
      refine ⟨b, terminal.ready, pairing.parallel factory, pairingEnt.parallel en,
        terminal.clocks, turn.scalar⁻¹, ?_, ?_, ?_⟩
      · rw [Fintype.card_sum]
        dsimp only [Pivots.terminal23WidthFactor] at width
        exact Nat.add_le_add_left width (Fintype.card r.Wire)
      · rw [norm_inv, turn.unit, inv_one]
      · intro ψ
        have nz : turn.scalar ≠ 0 := by intro bad; simpa [bad] using turn.unit
        rw [terminal.exact_action, ← exactTurn ψ, scalar_tensor_99, smul_smul,
          inv_mul_cancel₀ nz, one_smul])
  obtain ⟨a, out, clean, dep, wid⟩ := h
  exact ⟨a, out, clean, dep.trans (by decide), wid⟩

/-- Bundle-taking wrapper of `certified_terminal_99` for `PreparedCliffordChain23`. -/
theorem certified_terminal_99_of_bundle {label : L → Flags F} {p : Program L}
    {r : Register} {ss : List (CliffordStep r.Wire)}
    (c : PreparedCliffordChain23 label p r ss)
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, Bank.degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, Bank.degreeLE st.bank 8) :
    ∃ (a : Register) (out : Program (L ⊕ a.Wire)),
      Clean out (Circuit.run p) ∧
      depth out ≤ 99 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        twelveClockWidth (Fintype.card r.Wire +
          terminal23WidthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum) :=
  certified_terminal_99 label p r ss c.s c.cliff c.factory c.ent small allDeg outerDeg

/-- Concrete two-bank specialization `[st0, st1]` of `certified_terminal_99`
(e.g. `deg st0 ≤ 8`, `deg st1 ≤ 9`). -/
theorem certified_terminal_99_pair {label : L → Flags F} {p : Program L}
    {r : Register} {st0 st1 : CliffordStep r.Wire}
    (c : PreparedCliffordChain23 label p r [st0, st1])
    (h0 : Bank.degreeLE st0.bank 8) (h1 : Bank.degreeLE st1.bank 9) :
    ∃ (a : Register) (out : Program (L ⊕ a.Wire)),
      Clean out (Circuit.run p) ∧
      depth out ≤ 99 ∧
      Fintype.card (L ⊕ a.Wire) ≤
        twelveClockWidth (Fintype.card r.Wire +
          terminal23WidthFactor * (2 + 2 ^ 9) * (st0.bank.length + st1.bank.length)) := by
  have allDeg : ∀ st ∈ [st0, st1], Bank.degreeLE st.bank 9 := by
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact Bank.degree_mono h0 (by decide)
    · exact h1
  have outerDeg : ∀ st ∈ [st0, st1].dropLast, Bank.degreeLE st.bank 8 := by
    intro st hst
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hst
    exact hst ▸ h0
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    certified_terminal_99_of_bundle c le_rfl allDeg outerDeg

end
end DepthReduction.Efficient.CliffordTurn
