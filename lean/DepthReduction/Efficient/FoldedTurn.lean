module

public import DepthReduction.Efficient.CliffordTurn
public import DepthReduction.Efficient.TurnClockSequence

/-! # The five-bank middle of a folded flagged pass chain -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Circuit.Spectator Paper Paper.Composition Restoration TerminalChain

variable {L F R W : Type}

def jointFlagMask : ((L ⊕ Flags F) ⊕ R) → Bool
  | .inl (.inr _) => true
  | _ => false

def flagMask (e : ((L ⊕ Flags F) ⊕ R) ≃ W) : W → Bool := jointFlagMask ∘ e.symm

variable [DecidableEq L] [DecidableEq F] [DecidableEq R] [DecidableEq W]
variable [Fintype L] [Fintype F] [Fintype R]

noncomputable def jointToggle : Program ((L ⊕ Flags F) ⊕ R) :=
  parallel (parallel ([] : Program L) toggleFlags) []

/-- The flag program implements only the flag X mask, including on states
entangled with the data or resource registers. -/
theorem joint_toggle_action (φ : Ket ((L ⊕ Flags F) ⊕ R)) :
    Circuit.run jointToggle φ = pauli jointFlagMask (fun _ => 1) φ := by
  funext x
  let a := (x ∘ Sum.inl) ∘ Sum.inl
  let b := (x ∘ Sum.inl) ∘ Sum.inr
  let r := x ∘ Sum.inr
  have outerWord : Sum.elim (x ∘ Sum.inl) r = x := by funext i; cases i <;> rfl
  have innerWord : Sum.elim a b = x ∘ Sum.inl := by funext i; cases i <;> rfl
  have outer := congrFun (parallel_slice (parallel ([] : Program L) toggleFlags) φ r) (x ∘ Sum.inl)
  change Circuit.run jointToggle φ (Sum.elim (x ∘ Sum.inl) r) = _ at outer
  rw [outerWord] at outer
  rw [outer]
  have inner := congrFun (parallel_right_slice toggleFlags (slice φ r) a) b
  change Circuit.run (parallel [] toggleFlags) (slice φ r) (Sum.elim a b) = _ at inner
  rw [innerWord] at inner
  rw [inner, toggleFlags_action]
  change φ (Sum.elim (Sum.elim a (fun j => !b j)) r) =
    1 * φ (fun j => xor (x j) (jointFlagMask j))
  rw [one_mul]
  apply congrArg φ
  funext j
  rcases j with (j | j) | j <;> simp [jointFlagMask, a, b, r]

noncomputable def namedToggle (e : ((L ⊕ Flags F) ⊕ R) ≃ W) : Program W :=
  jointToggle.map (Layer.rename e.toEmbedding)

theorem named_toggle_action (e : ((L ⊕ Flags F) ⊕ R) ≃ W) (φ : Ket W) :
    Circuit.run (namedToggle e) φ = pauli (flagMask e) (fun _ => 1) φ := by
  have ren : relabel e (relabel e.symm φ) = φ := by
    funext x
    change φ ((x ∘ e) ∘ e.symm) = φ x
    exact congrArg φ (by funext i; simp [Function.comp_def])
  conv_lhs => rw [← ren, namedToggle, rename_run, joint_toggle_action]
  funext x
  simp only [relabel, pauli, one_mul]
  apply congrArg φ
  funext i
  simp [flagMask]

omit [Fintype L] [Fintype R] in
theorem named_toggle_sector (e : ((L ⊕ Flags F) ⊕ R) ≃ W) (b : Bool) (ψ : Ket L) (η : Ket R) :
    Circuit.run (namedToggle e) (relabel e (tensor (tensor ψ (NativeBank.basis fun _ => b)) η)) =
      relabel e (tensor (tensor ψ (NativeBank.basis fun _ => !b)) η) := by
  rw [namedToggle, rename_run, jointToggle, parallel_run, parallel_run, run_nil, toggleFlags_uniform]
  rfl

noncomputable def passPrefix {x y : Active} (s : Pass x y) (φ : Ket x.Wire) : Ket y.Wire :=
  Circuit.run s.before (relabel s.layout (tensor φ (Circuit.run s.prep (NativeBank.basis fun _ => false))))

variable (label : L → Flags F) (p : Program L)

/-- This schedule replaces the actual middle of the folded physical
pass, from after its prefix to before that prefix is undone. -/
theorem folded_terminal_fusion (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (h : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3) :
    ∃ turn : SignedPauli r.Wire,
      let plan := schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank)
      (∀ φ, Turn.run plan φ =
        executeUndo ss (Circuit.run (Inverse.program s.fold.after)
          (Circuit.run (namedToggle s.fold.layout) (Circuit.run s.fold.after (execute ss φ))))) ∧
      (plan.filter Turn.Step.isBank).length ≤ 5 := by
  obtain ⟨turn, last⟩ := last_turn_clifford ss s.fold.after
    (s.fold_cliffords cliff).2.general h (flagMask s.fold.layout)
  refine ⟨turn, fun φ => ?_, terminal_count ss turn.mask turn.weight small⟩
  rw [terminal_fused ss _ turn.mask turn.weight last, throughSuffix]
  exact congrArg (fun χ => executeUndo ss (Circuit.run (Inverse.program s.fold.after) χ))
    (named_toggle_action s.fold.layout (Circuit.run s.fold.after (execute ss φ))).symm

set_option backward.isDefEq.respectTransparency false in
/-- On a prepared one-sector input the fused schedule gives exactly a
prepared zero-sector input. The original pass prefix can then be undone
and the zero-sector data Clifford applied on the exterior. -/
theorem folded_turn_sectors (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (h : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3) :
    ∃ turn : SignedPauli r.Wire,
      let plan := schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank)
      (plan.filter Turn.Step.isBank).length ≤ 5 ∧
      ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
        Turn.run plan (passPrefix s.fold (tensor ψ (NativeBank.basis fun _ => true))) =
          passPrefix s.fold (tensor φ (NativeBank.basis fun _ => false)) := by
  obtain ⟨turn, exactTurn, count⟩ := folded_terminal_fusion label p r ss s cliff h small
  refine ⟨turn, count, fun ψ φ same => ?_⟩
  have sector (b : Bool) (χ : Ket L) :
      Circuit.run s.fold.after (execute ss (passPrefix s.fold (tensor χ (NativeBank.basis fun _ => b)))) =
        relabel s.fold.layout (tensor (tensor (Circuit.run (p.map (FlagEncoding.selected (fun _ => b))) χ)
          (NativeBank.basis fun _ => b)) s.fold.transcript) := by
    have act := s.fold.correct (tensor χ (NativeBank.basis fun _ => b))
    change _ = relabel s.fold.layout (tensor
      (FlagEncoding.action label p (tensor χ (NativeBank.basis fun _ => b))) s.fold.transcript) at act
    rw [FlagEncoding.action_sector] at act
    exact act
  have sourceOne : p.map (FlagEncoding.selected (fun _ => true)) = p := by
    simp only [show FlagEncoding.selected (A := L) (fun _ => true) = id from
      funext FlagEncoding.all_one, List.map_id_fun, id_eq]
  have one := sector true ψ
  rw [sourceOne] at one
  have zero := sector false φ
  change _ = relabel s.fold.layout (tensor (tensor (Circuit.run (cliffordPart p) φ)
    (NativeBank.basis fun _ => false)) s.fold.transcript) at zero
  rw [same] at zero
  rw [exactTurn, one]
  have flip := named_toggle_sector s.fold.layout true (Circuit.run p ψ) s.fold.transcript
  simp only [Bool.not_true] at flip
  rw [flip, ← zero, Inverse.cancel, executeUndo_cancel ss h]

/-- Place the verified terminal replacements on a shared physical register
and hand the exact flagged turn to the native clock compiler. -/
theorem folded_turn_ten {A : Type} [DecidableEq A] (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (h : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3) (present : Ket r.Wire → Ket A)
    (placed : ∀ turn : SignedPauli r.Wire,
      ∀ st ∈ schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank),
        StageRealization present st) :
    ∃ (c : Pivots.NamedClocks A 10) (scalar : ℂ), ‖scalar‖ = 1 ∧
      ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
        Circuit.run c.program (present (passPrefix s.fold (tensor ψ (NativeBank.basis fun _ => true)))) =
          scalar • present (passPrefix s.fold (tensor φ (NativeBank.basis fun _ => false))) := by
  obtain ⟨turn, count, sector⟩ := folded_turn_sectors label p r ss s cliff h small
  let plan := schedule (terminalCut ss) turn.mask turn.weight true 0 (ss.map TerminalChain.Step.bank)
  obtain ⟨c, scalar, unit, action⟩ := compile_ten present plan (placed turn) count
  exact ⟨c, scalar, unit, fun ψ φ same => (action _).trans (congrArg (fun χ => scalar • present χ)
    (sector ψ φ same))⟩

end DepthReduction.Efficient.Turn
