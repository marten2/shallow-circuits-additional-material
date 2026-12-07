module

public import DepthReduction.Efficient.TerminalFoldedClocks
public import DepthReduction.Efficient.TerminalFactoryRealization

/-! # Eight-clock folded terminal chains with a cubic outer bank -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots

open Circuit Bank NativeBank GeneralClifford Turn

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem run_scalar (p : Program A) (z : ℂ) (ψ : Ket A) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

omit [Fintype A] [DecidableEq A] in
private theorem bank_scalar (p : Bank.Poly A) (z : ℂ) (ψ : Ket A) :
    NativeBank.action p (z • ψ) = z • NativeBank.action p ψ := by
  funext x
  simp only [NativeBank.action, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype A] in
private theorem hadamard_clifford (s : TerminalChain.Step A) (h : s.HadamardOnly) :
    IsClifford [s.boundary] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w, rfl⟩ := h g hg
  intro bad
  cases bad

omit [Fintype A] in
private theorem hadamard_reverse_clifford (s : TerminalChain.Step A) (h : s.HadamardOnly) :
    IsClifford [Inverse.reversed s.boundary] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨w, rfl⟩ := h g (List.mem_reverse.mp hg)
  intro bad
  cases bad

private def foldedClocks (center : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * m + center

omit [Fintype A] in
private theorem append_within {m n budget : ℕ} {U V : Ket A → Ket A}
    (s : FactoryStage A m U) (t : FactoryStage A n V)
    (hs : s.Within budget) (ht : t.Within budget) : (s.append t).Within budget := by
  unfold FactoryStage.Within
  change depth (parallel s.prep t.prep) ≤ budget ∧ depth (parallel s.suffix t.suffix) ≤ budget
  rw [parallel_depth, parallel_depth]
  exact ⟨max_le hs.1 ht.1, max_le hs.2 ht.2⟩

omit [Fintype A] in
private theorem clifford_within (p : Program A) (hp : IsClifford p) (budget : ℕ) :
    (FactoryStage.ofClifford p hp).Within budget := ⟨Nat.zero_le _, Nat.zero_le _⟩

omit [Fintype A] in
private theorem cast_within {m n budget : ℕ} {V : Ket A → Ket A} (t : FactoryStage A m V)
    (eq : m = n) (h : t.Within budget) :
    (show FactoryStage A n V from eq ▸ t).Within budget := by
  subst n
  exact h

private theorem folded_stages (p : SignedPauli A) (centerClocks : ℕ) (ss : List (TerminalChain.Step A))
    (degree : ∀ st ∈ ss, Bank.degreeLE st.bank 10) (had : ∀ st ∈ ss, st.HadamardOnly)
    (budget : ℕ) (outer : ∀ st (h : st ∈ ss), (terminalBankStage st.bank (degree st h)).Within budget)
    (center : ∀ st, ss.getLast? = some st →
      ∃ s : FactoryStage A centerClocks (NativeBank.action (midpoint p.mask st.bank)),
        s.Within budget ∧ Fintype.card s.Work ≤ foldedFactoryWidthFactor * st.bank.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A (foldedClocks centerClocks ss.length) U),
      s.Within budget ∧
      Fintype.card s.Work ≤ foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run ((nativePlan p ss).map NativeStep.model) ψ := by
  induction ss with
  | nil =>
    refine ⟨Circuit.run p.program, FactoryStage.ofClifford p.program p.program_clifford,
      clifford_within _ _ _, ?_, ?_⟩
    · rw [FactoryStage.ofClifford_width]; exact Nat.zero_le _
    intro ψ
    exact p.program_action ψ
  | cons st ss ih =>
    have hd := degree st (by simp)
    have hh := had st (by simp)
    cases ss with
    | nil =>
      let m := midpoint p.mask st.bank
      obtain ⟨b, time, width⟩ := center st rfl
      let z := FactoryStage.ofClifford p.program p.program_clifford
      refine ⟨_, z.append b, append_within z b (clifford_within _ _ _) time, ?_, ?_⟩
      · rw [FactoryStage.append_width z b, FactoryStage.ofClifford_width, Nat.zero_add]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using width
      intro ψ
      change p.scalar • NativeBank.action m (Circuit.run p.program ψ) =
        NativeBank.action m (pauli p.mask p.weight ψ)
      rw [← bank_scalar, p.program_action]
    | cons next ss =>
      obtain ⟨U, s, innerTime, winner, exactInner⟩ := ih (fun t ht => degree t (List.mem_cons_of_mem _ ht))
        (fun t ht => had t (List.mem_cons_of_mem _ ht))
        (fun t ht => outer t (List.mem_cons_of_mem _ ht))
        (fun t ht => center t (List.getLast?_cons_cons.trans ht))
      let b := terminalBankStage st.bank hd
      let f := FactoryStage.ofClifford [st.boundary] (hadamard_clifford st hh)
      let r := FactoryStage.ofClifford [Inverse.reversed st.boundary] (hadamard_reverse_clifford st hh)
      let chain := ((((b.append f).append s).append r).append b)
      have clockEq : 2 + 0 + foldedClocks centerClocks (next :: ss).length + 0 + 2 =
          foldedClocks centerClocks (st :: next :: ss).length := by
        simp only [List.length_cons, foldedClocks]
        omega
      refine ⟨_, clockEq ▸ chain, ?_, ?_, ?_⟩
      · have edge := outer st (by simp)
        have front := append_within b f edge (clifford_within [st.boundary] (hadamard_clifford st hh) budget)
        have middle := append_within (b.append f) s front innerTime
        have back := append_within ((b.append f).append s) r middle
          (clifford_within [Inverse.reversed st.boundary] (hadamard_reverse_clifford st hh) budget)
        have t := append_within (((b.append f).append s).append r) b back edge
        exact cast_within chain clockEq t
      · rw [FactoryStage.cast_width]
        simp only [chain, FactoryStage.append_width, Nat.add_zero]
        have edge : Fintype.card b.Work + Fintype.card b.Work ≤ foldedFactoryWidthFactor * st.bank.length := by
          have hb := TerminalBellBank.stage_work_width st.bank hd
          have factor : TerminalBellBank.stageWidthFactor * 2 ≤ foldedFactoryWidthFactor := by
            unfold foldedFactoryWidthFactor
            exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          calc
            _ ≤ TerminalBellBank.stageWidthFactor * st.bank.length +
                TerminalBellBank.stageWidthFactor * st.bank.length := Nat.add_le_add hb hb
            _ = (TerminalBellBank.stageWidthFactor * 2) * st.bank.length := by rw [Nat.mul_two, Nat.add_mul]
            _ ≤ _ := Nat.mul_le_mul_right _ factor
        change (Fintype.card b.Work + Fintype.card s.Work) + Fintype.card b.Work ≤ _
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at winner ⊢
        omega
      intro ψ
      simp only [nativePlan, List.map_append, List.map_cons, List.map_nil, Turn.run,
        List.foldl_append, List.foldl_cons, List.foldl_nil, NativeStep.model, Step.act]
      change p.scalar • NativeBank.action st.bank (Circuit.run [Inverse.reversed st.boundary]
          (U (Circuit.run [st.boundary] (NativeBank.action st.bank ψ)))) = _
      rw [← bank_scalar, ← run_scalar, exactInner]
      rfl

private theorem paired_midpoint (p : SignedPauli A) (st : TerminalChain.Step A)
    (degree : Bank.degreeLE st.bank 10) (budget : ℕ)
    (time : ∀ arity, (terminalBankStage (midpoint p.mask st.bank) arity).Within budget) :
    ∃ s : FactoryStage A 2 (NativeBank.action (midpoint p.mask st.bank)),
      s.Within budget ∧ Fintype.card s.Work ≤ foldedFactoryWidthFactor * st.bank.length := by
  let m := midpoint p.mask st.bank
  have hm : Bank.degreeLE m 10 := fun t ht => (midpoint_degree p.mask st.bank degree t ht).trans (by decide)
  refine ⟨terminalBankStage m hm, time hm, ?_⟩
  change Fintype.card (TerminalBellBank.StageWork m) ≤ _
  rw [foldedFactoryWidthFactor, Nat.mul_assoc]
  apply (TerminalBellBank.stage_work_width m hm).trans
  apply Nat.mul_le_mul_left
  exact (midpoint_length p.mask st.bank 10 degree).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

private theorem cubic_outer_width (p : Bank.Poly A) (h : Bank.degreeLE p 3) :
    Fintype.card (cubicBankStage p h).Work + Fintype.card (cubicBankStage p h).Work ≤
      foldedFactoryWidthFactor * p.length := by
  have hb := cubic_bank_stage_width p h
  have unit : 2 ≤ TerminalBellBank.factoryWidthUnit := Nat.le_add_right ..
  have scale : 784 * 2 ≤ foldedFactoryWidthFactor := by
    unfold foldedFactoryWidthFactor TerminalBellBank.stageWidthFactor
    exact (show 784 * 2 ≤ (22 * 2) * (2 + 2 ^ 10) by decide).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ unit))
  calc
    _ ≤ 784 * p.length + 784 * p.length := Nat.add_le_add hb hb
    _ = (784 * 2) * p.length := by rw [Nat.mul_two, Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ scale

/-- Arity-eight terminal banks with either at most two banks or a cubic head
bank run on eight T clocks with at most 32 layers at each independent
catalyst endpoint. On three banks `[st, mid, last]`, the cubic head runs on
one T clock on each side around the six-clock inner fold of `[mid, last]`. -/
theorem folded_factory_stage_eight_timing (p : SignedPauli A) (ss : List (TerminalChain.Step A))
    (degree : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (had : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (head : ss.length ≤ 2 ∨ ∀ st, ss.head? = some st → Bank.degreeLE st.bank 3) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 8 U),
      s.Within 32 ∧
      Fintype.card s.Work ≤ foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (schedule (terminalCut ss) p.mask p.weight true 0
        (ss.map TerminalChain.Step.bank)) ψ := by
  have deg10 : ∀ st ∈ ss, Bank.degreeLE st.bank 10 :=
    fun st h => Bank.degree_mono (degree st h) (by decide)
  by_cases shorter : ss.length ≤ 2
  · have count : foldedClocks 2 ss.length ≤ 8 := by
      cases ss <;> simp [foldedClocks] at shorter ⊢
      omega
    obtain ⟨U, s, time, width, exactTurn⟩ := folded_stages p 2 ss deg10 had 32
      (fun st h => terminal_bank_timing_eight st.bank _ (degree st h))
      (fun st last => paired_midpoint p st (deg10 st (List.mem_of_getLast? last)) 32
        (fun hm => terminal_bank_timing_eight _ hm
          (Bank.degree_mono (midpoint_degree p.mask st.bank (degree st (List.mem_of_getLast? last)))
            (by decide))))
    refine ⟨U, s.pad count, time, ?_, ?_⟩
    · rwa [FactoryStage.pad_width]
    · intro ψ
      rw [← native_plan_model p ss]
      exact exactTurn ψ
  · obtain ⟨st, mid, last, rfl⟩ : ∃ st mid last, ss = [st, mid, last] := by
      rcases ss with _ | ⟨st, _ | ⟨mid, _ | ⟨last, _ | _⟩⟩⟩
      · simp at shorter
      · simp at shorter
      · simp at shorter
      · exact ⟨st, mid, last, rfl⟩
      · simp at small; omega
    have hcubic : Bank.degreeLE st.bank 3 := by
      rcases head with hlen | hhead
      · exact (shorter hlen).elim
      · exact hhead st rfl
    have hh : st.HadamardOnly := had st (by simp)
    let inner := [mid, last]
    have innerDeg8 : ∀ t ∈ inner, Bank.degreeLE t.bank 8 :=
      fun t ht => degree t (List.mem_cons_of_mem _ ht)
    have innerDeg10 : ∀ t ∈ inner, Bank.degreeLE t.bank 10 :=
      fun t ht => Bank.degree_mono (innerDeg8 t ht) (by decide)
    have innerHad : ∀ t ∈ inner, t.HadamardOnly :=
      fun t ht => had t (List.mem_cons_of_mem _ ht)
    obtain ⟨U, s, innerTime, innerWidth, exactInner⟩ := folded_stages p 2 inner innerDeg10 innerHad 32
      (fun t h => terminal_bank_timing_eight t.bank _ (innerDeg8 t h))
      (fun t hlast => paired_midpoint p t (innerDeg10 t (List.mem_of_getLast? hlast)) 32
        (fun hm => terminal_bank_timing_eight _ hm
          (Bank.degree_mono (midpoint_degree p.mask t.bank (innerDeg8 t (List.mem_of_getLast? hlast)))
            (by decide))))
    let b := cubicBankStage st.bank hcubic
    let f := FactoryStage.ofClifford [st.boundary] (hadamard_clifford st hh)
    let r := FactoryStage.ofClifford [Inverse.reversed st.boundary] (hadamard_reverse_clifford st hh)
    let chain := ((((b.append f).append s).append r).append b)
    have clockEq : 1 + 0 + foldedClocks 2 inner.length + 0 + 1 = 8 := by
      simp [inner, foldedClocks]
    refine ⟨_, clockEq ▸ chain, ?_, ?_, ?_⟩
    · have edge : b.Within 32 := ⟨Nat.zero_le _, Nat.zero_le _⟩
      have front := append_within b f edge (clifford_within _ _ 32)
      have middle := append_within (b.append f) s front innerTime
      have back := append_within ((b.append f).append s) r middle (clifford_within _ _ 32)
      have full := append_within (((b.append f).append s).append r) b back edge
      exact cast_within chain clockEq full
    · rw [FactoryStage.cast_width chain clockEq]
      simp only [chain, FactoryStage.append_width, Nat.add_zero]
      have edge : Fintype.card b.Work + Fintype.card b.Work ≤ foldedFactoryWidthFactor * st.bank.length :=
        cubic_outer_width st.bank hcubic
      change (Fintype.card b.Work + Fintype.card s.Work) + Fintype.card b.Work ≤ _
      simp only [inner, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.mul_add] at innerWidth ⊢
      omega
    · intro ψ
      rw [← native_plan_model p [st, mid, last]]
      rw [show nativePlan p [st, mid, last] =
        [.bank st.bank, .boundary [st.boundary]] ++ nativePlan p inner ++
          [.boundary [Inverse.reversed st.boundary], .bank st.bank] from rfl]
      simp only [List.map_append, List.map_cons, List.map_nil, Turn.run,
        List.foldl_append, List.foldl_cons, List.foldl_nil, NativeStep.model, Step.act]
      change p.scalar • NativeBank.action st.bank (Circuit.run [Inverse.reversed st.boundary]
          (U (Circuit.run [st.boundary] (NativeBank.action st.bank ψ)))) = _
      rw [← bank_scalar, ← run_scalar, exactInner]
      rfl

end
end DepthReduction.Efficient.Pivots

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

/-- Realize the eight-clock terminal schedule for arity-eight banks with a cubic
head bank (or at most two banks), parameterized by the factory budget and
exit-clock interleaving flag. -/
theorem certified_terminal_factories_eight (budget : ℕ) (interleave : Bool)
    (prepFit : 32 ≤ budget) (suffixFit : 32 + (if interleave then 1 else 0) ≤ budget)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) budget interleave)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (head : ss.length ≤ 2 ∨ ∀ st, ss.head? = some st → Bank.degreeLE st.bank 3) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + 55) +
        max (if interleave then 8 else 5) budget ∧
      Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) := by
  apply certified_clock_turn_at budget 8 interleave (by decide) label p r ss s cliff hall small
    (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum)
  intro turn
  obtain ⟨U, terminal, timing, width, exactTurn⟩ :=
    folded_factory_stage_eight_timing turn ss arity hall small head
  let b : Register := ⟨terminal.Work, terminal.finite, terminal.eq⟩
  let finish := (NamedClocks.ofClifford terminal.activate terminal.activate_clifford).pad (by decide : 0 ≤ 1)
  let startCleanup := (NamedClocks.ofClifford terminal.deactivate terminal.deactivate_clifford).pad (by decide : 0 ≤ 1)
  let cleanup := if interleave then idle :: terminal.suffix else terminal.suffix
  have prepDepth : depth terminal.prep ≤ budget := timing.1.trans prepFit
  have suffixDepth : depth terminal.suffix + (if interleave then 1 else 0) ≤ budget :=
    (Nat.add_le_add_right timing.2 _).trans suffixFit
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

/-- Eight terminal T clocks reduce the middle pivot from 61 to 55 layers,
lowering the total clean depth from 144 to 138 at the same width. -/
theorem certified_terminal_factories_138 (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (pairing : FactorySplit (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) 35 true)
    (arity : ∀ st ∈ ss, Bank.degreeLE st.bank 8) (hall : ∀ st ∈ ss, st.HadamardOnly)
    (small : ss.length ≤ 3)
    (head : ss.length ≤ 2 ∨ ∀ st, ss.head? = some st → Bank.degreeLE st.bank 3) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 138 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth
        (Fintype.card r.Wire + foldedFactoryWidthFactor * (ss.map fun st => st.bank.length).sum) :=
  certified_terminal_factories_eight 35 true (by decide) (by decide) label p r ss s cliff
    pairing arity hall small head

end
end DepthReduction.Efficient.Turn
