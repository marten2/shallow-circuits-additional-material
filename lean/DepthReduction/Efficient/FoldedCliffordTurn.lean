module

public import DepthReduction.Efficient.CliffordChain
public import DepthReduction.Efficient.FoldedTurn
public import DepthReduction.Efficient.TerminalFoldedClocks
public import DepthReduction.Efficient.FactoryTurnSchedule

/-! # Folded terminal turn and six-clock stage for Clifford-separated bank chains

Generalizes `TerminalTurn`, `CliffordTurn`, `FoldedTurn`, and `TerminalFoldedClocks`
from single-layer Hadamard boundaries to arbitrary `IsClifford` boundary programs
(`CliffordStep`), providing:
- `CliffordTurn.folded_turn_sectors` (exact sector turn at 0 boundary T clocks),
- `CliffordTurn.quadraticBankStage` and `CliffordTurn.quadratic_midpoint` (0 T clocks
  for degree-≤-2 banks / degree-≤-3 midpoints via Clifford `NativeBank.compile`),
- `CliffordTurn.folded_clifford_stage_six` (6 terminal T clocks on `ss.length ≤ 2`
  with outer degree ≤ 8 and last degree ≤ 9, parameterized over any arity-8 bank realizer),
- `CliffordTurn.folded_clifford_stage_eight_quadratic` (8 terminal T clocks on
  `ss.length ≤ 3` with a cubic last bank via `quadratic_midpoint`),
- `CliffordTurn.certified_clifford_clock_turn_at` (lifting a realized `CliffordStep`
  tape into `InterleavedRestoration` / `FactoryTurnSchedule`).
-/

@[expose] public section

namespace DepthReduction.Efficient.CliffordTurn

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open GeneralClifford (IsClifford)
open Pivots (FactoryStage NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)

noncomputable section

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Schedule

variable {W : Type} [DecidableEq W]

/-- Forward and inverse action of a Clifford boundary step. -/
def cliffordBoundary (st : CliffordStep W) : Turn.Boundary W :=
  ⟨Circuit.run st.boundary, Circuit.run (Inverse.program st.boundary)⟩

/-- Boundary oracle for a list of Clifford-separated bank steps. -/
def cliffordCut : List (CliffordStep W) → ℕ → Turn.Boundary W
  | [], _ => ⟨id, id⟩
  | st :: _, 0 => cliffordBoundary st
  | _ :: ss, j + 1 => cliffordCut ss j

/-- Pull the turn through the last Clifford boundary so the two innermost
sign banks coincide. -/
def LastTurn (middle inner : Ket W → Ket W) : List (CliffordStep W) → Prop
  | [] => ∀ ψ, middle ψ = inner ψ
  | [st] => ∀ ψ, Circuit.run (Inverse.program st.boundary)
      (middle (Circuit.run st.boundary ψ)) = inner ψ
  | _ :: next :: ss => LastTurn middle inner (next :: ss)

private theorem clifford_unfused (cut : ℕ → Turn.Boundary W) (j : ℕ)
    (ss : List (CliffordStep W)) (middle : Ket W → Ket W)
    (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (hcuts : ∀ i, cut (j + i) = cliffordCut ss i)
    (last : LastTurn middle (Turn.pauli mask weight) ss) (ψ : Ket W) :
    Turn.run (Turn.schedule cut mask weight false j (ss.map CliffordStep.bank)) ψ =
      CliffordChain.executeUndo ss (middle (CliffordChain.execute ss ψ)) := by
  induction ss generalizing j ψ with
  | nil => exact (last ψ).symm
  | cons st ss ih =>
    cases ss with
    | nil =>
      change NativeBank.action st.bank (Turn.pauli mask weight (NativeBank.action st.bank ψ)) =
        NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary)
          (middle (Circuit.run st.boundary (NativeBank.action st.bank ψ))))
      rw [last (NativeBank.action st.bank ψ)]
    | cons next ss =>
      have head : cut j = cliffordBoundary st := by
        simpa only [Nat.add_zero, cliffordCut] using hcuts 0
      have tail (i : ℕ) : cut (j + 1 + i) = cliffordCut (next :: ss) i := by
        rw [show j + 1 + i = j + (i + 1) by omega]
        exact hcuts (i + 1)
      have smaller := ih (j + 1) tail last
        (Circuit.run st.boundary (NativeBank.action st.bank ψ))
      simp only [List.map_cons, Turn.schedule, Turn.run, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [head]
      change NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary) (Turn.run
        (Turn.schedule cut mask weight false (j + 1) ((next :: ss).map CliffordStep.bank))
        (Circuit.run st.boundary (NativeBank.action st.bank ψ)))) = _
      rw [smaller]
      rfl

/-- The fused schedule equals the exact forward-chain / turn / reverse-chain
operator for arbitrary Clifford boundaries. -/
theorem clifford_fused (ss : List (CliffordStep W)) (middle : Ket W → Ket W)
    (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (last : LastTurn middle (Turn.pauli mask weight) ss) (ψ : Ket W) :
    Turn.run (Turn.schedule (cliffordCut ss) mask weight true 0 (ss.map CliffordStep.bank)) ψ =
      CliffordChain.executeUndo ss (middle (CliffordChain.execute ss ψ)) := by
  rw [Turn.fuse_exact]
  exact clifford_unfused (cliffordCut ss) 0 ss middle mask weight (by simp) last ψ

variable [Fintype W]

/-- The pass suffix and the last outgoing Clifford boundary transport the flag X
mask to a signed Pauli immediately before the final sign bank. -/
theorem last_turn_clifford (ss : List (CliffordStep W)) (after : Program W)
    (hc : IsClifford after) (xMask : W → Bool) :
    ∃ p : Turn.SignedPauli W,
      LastTurn (Turn.throughSuffix after xMask) (Turn.pauli p.mask p.weight) ss := by
  induction ss with
  | nil =>
    exact Turn.conjugate_x after (Inverse.program after) (Turn.inverse_clifford after hc)
      (Inverse.cancel after) xMask
  | cons st ss ih =>
    cases ss with
    | nil =>
      let rev := Inverse.program after ++ Inverse.program st.boundary
      have inverse : IsClifford rev :=
        CubicStage.clifford_append (Turn.inverse_clifford after hc) st.boundary_inverse_clifford
      have cancel (φ : Ket W) : Circuit.run rev (Circuit.run (st.boundary ++ after) φ) = φ := by
        dsimp only [rev]
        rw [run_append, run_append, Inverse.cancel, Inverse.cancel]
      obtain ⟨p, exactAction⟩ := Turn.conjugate_x (st.boundary ++ after) rev inverse cancel xMask
      refine ⟨p, fun ψ => ?_⟩
      simpa only [rev, run_append, Turn.throughSuffix] using exactAction ψ
    | cons next ss => exact ih

end Schedule

section Sectors

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

/-- Replace the forward–turn–reverse middle of a folded pass ending in a
`CliffordStep` chain by the fused schedule with arbitrary Clifford boundaries. -/
theorem folded_clifford_fusion (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords) :
    ∃ turn : Turn.SignedPauli r.Wire,
      let plan := Turn.schedule (cliffordCut ss) turn.mask turn.weight true 0
        (ss.map CliffordStep.bank)
      ∀ φ, Turn.run plan φ =
        CliffordChain.executeUndo ss (Circuit.run (Inverse.program s.fold.after)
          (Circuit.run (Turn.namedToggle s.fold.layout)
            (Circuit.run s.fold.after (CliffordChain.execute ss φ)))) := by
  obtain ⟨turn, last⟩ := last_turn_clifford ss s.fold.after
    (s.fold_cliffords cliff).2.general (Turn.flagMask s.fold.layout)
  refine ⟨turn, fun φ => ?_⟩
  rw [clifford_fused ss _ turn.mask turn.weight last, Turn.throughSuffix]
  exact congrArg (fun χ => CliffordChain.executeUndo ss (Circuit.run (Inverse.program s.fold.after) χ))
    (Turn.named_toggle_action s.fold.layout (Circuit.run s.fold.after (CliffordChain.execute ss φ))).symm

set_option backward.isDefEq.respectTransparency false in
/-- On a prepared one-sector input, the fused `CliffordStep` schedule produces
exactly a prepared zero-sector input, generalizing `Turn.folded_turn_sectors` to
arbitrary multi-layer Clifford boundaries at zero boundary T clocks. -/
theorem folded_turn_sectors (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords) :
    ∃ turn : Turn.SignedPauli r.Wire,
      let plan := Turn.schedule (cliffordCut ss) turn.mask turn.weight true 0
        (ss.map CliffordStep.bank)
      ∀ ψ φ : Ket L, Circuit.run (cliffordPart p) φ = Circuit.run p ψ →
        Turn.run plan (Turn.passPrefix s.fold (tensor ψ (NativeBank.basis fun _ => true))) =
          Turn.passPrefix s.fold (tensor φ (NativeBank.basis fun _ => false)) := by
  obtain ⟨turn, exactTurn⟩ := folded_clifford_fusion label p r ss s cliff
  refine ⟨turn, fun ψ φ same => ?_⟩
  have sector (b : Bool) (χ : Ket L) :
      Circuit.run s.fold.after (CliffordChain.execute ss
          (Turn.passPrefix s.fold (tensor χ (NativeBank.basis fun _ => b)))) =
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
  have flip := Turn.named_toggle_sector s.fold.layout true (Circuit.run p ψ) s.fold.transcript
  simp only [Bool.not_true] at flip
  rw [flip, ← zero, Inverse.cancel, CliffordChain.executeUndo_cancel ss]

end Sectors

section Stages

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

private theorem serial_clifford {B : Type*} [DecidableEq B] (gs : List (Gate B))
    (h : ∀ g ∈ gs, ∀ i, g ≠ .T i) : IsClifford (serial gs) := by
  intro l hl g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  have e : g = f := List.mem_singleton.mp hg
  subst g
  exact h f hf

private theorem local_quadratic_clifford {B : Type*} (t : List B) (ht : t.length ≤ 2) :
    IsClifford (NativeBank.localProgram t) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · change IsClifford (serial (xGate () ++ zGate () ++ xGate ()))
    apply serial_clifford
    simp [xGate, zGate]
  · change IsClifford (serial (zGate ()))
    apply serial_clifford
    simp [zGate]
  · change IsClifford (czLayers
      (.inl (.inl ()) : (Unit ⊕ Unit) ⊕ Unit) (.inl (.inr ())) (by simp))
    apply serial_clifford
    simp
  · simp only [List.length_cons] at ht
    omega

private theorem private_quadratic_clifford {B : Type*} (p : Poly B) (h : degreeLE p 2) :
    IsClifford (NativeBank.privateProgram p) := by
  induction p with
  | nil => simp [NativeBank.privateProgram, IsClifford]
  | cons t p ih =>
    exact CubicStage.clifford_parallel _ _ (local_quadratic_clifford t (h t (by simp)))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

/-- Every degree-≤-2 sign bank compiles to a pure Clifford circuit on clean ancillas. -/
theorem quadratic_bank_clifford (p : Poly A) (h : degreeLE p 2) :
    IsClifford (NativeBank.compile p) := by
  have nil : IsClifford ([] : Program A) := by simp [IsClifford]
  unfold NativeBank.compile
  apply CubicStage.clifford_append
    (CubicStage.clifford_append _ (CubicStage.clifford_parallel _ _ nil (private_quadratic_clifford p h)))
  all_goals exact CubicStage.scatter_clifford _

/-- Compile any degree-≤-2 sign bank as a zero-T-clock Clifford stage on clean scratch. -/
def quadraticBankStage (p : Poly A) (h : degreeLE p 2) :
    FactoryStage A 0 (NativeBank.action p) where
  Work := NativeBank.Work p
  finite := inferInstance
  eq := inferInstance
  prep := []
  activate := []
  deactivate := []
  suffix := []
  clocks := NamedClocks.ofClifford (NativeBank.compile p) (quadratic_bank_clifford p h)
  ready := basis fun _ => false
  prep_depth := Nat.zero_le _
  suffix_depth := Nat.zero_le _
  activate_clifford := by simp [IsClifford]
  deactivate_clifford := by simp [IsClifford]
  prepared := rfl
  exact_action ψ := by
    rw [NamedClocks.ofClifford_program, ← clean_tensor, ← clean_tensor]
    exact NativeBank.compile_exact p ψ
  clear := rfl

theorem quadratic_bank_stage_width (p : Poly A) (h : degreeLE p 2) :
    Fintype.card (quadraticBankStage p h).Work ≤ 5 * p.length := by
  have heq : @Fintype.card (quadraticBankStage p h).Work (quadraticBankStage p h).finite =
      Fintype.card (NativeBank.Work p) :=
    Fintype.card_congr (Equiv.refl _)
  calc
    Fintype.card (quadraticBankStage p h).Work = Fintype.card (NativeBank.Work p) := heq
    _ ≤ (2 * 2 + 1) * p.length := by
      simpa only [Nat.mul_comm p.length] using NativeBank.work_width p 2 h
    _ = 5 * p.length := by rfl

/-- A cubic terminal bank has a quadratic midpoint, so its fused center stage
runs in zero T clocks (pure Clifford) at any outer factory budget. -/
theorem quadratic_midpoint (p : Turn.SignedPauli A) (st : CliffordStep A)
    (degree : degreeLE st.bank 3) (budget : ℕ) :
    ∃ s : FactoryStage A 0 (NativeBank.action (midpoint p.mask st.bank)),
      s.Within budget ∧ Fintype.card s.Work ≤ 40 * st.bank.length := by
  let m := midpoint p.mask st.bank
  have hm : degreeLE m 2 := midpoint_degree p.mask st.bank degree
  refine ⟨quadraticBankStage m hm, ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
  calc
    Fintype.card (quadraticBankStage m hm).Work ≤ 5 * m.length := quadratic_bank_stage_width m hm
    _ ≤ 5 * (2 ^ 3 * st.bank.length) := Nat.mul_le_mul_left 5 (Turn.midpoint_length p.mask st.bank 3 degree)
    _ = 40 * st.bank.length := by ring

/-- The same zero-T-clock midpoint bound expressed against `foldedFactoryWidthFactor`. -/
theorem quadratic_midpoint_folded (p : Turn.SignedPauli A) (st : CliffordStep A)
    (degree : degreeLE st.bank 3) (budget : ℕ) :
    ∃ s : FactoryStage A 0 (NativeBank.action (midpoint p.mask st.bank)),
      s.Within budget ∧ Fintype.card s.Work ≤ Pivots.foldedFactoryWidthFactor * st.bank.length := by
  obtain ⟨s, time, width⟩ := quadratic_midpoint p st degree budget
  refine ⟨s, time, width.trans (Nat.mul_le_mul_right _ ?_)⟩
  have unit : 2 ≤ TerminalBellBank.factoryWidthUnit := Nat.le_add_right ..
  unfold Pivots.foldedFactoryWidthFactor TerminalBellBank.stageWidthFactor
  exact (show 40 ≤ (22 * 2) * (2 + 2 ^ 10) by decide).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ unit))

def foldedClocks (outerClocks centerClocks : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * outerClocks * m + centerClocks

/-- General folded-turn stage builder for an arbitrary `CliffordStep` list:
every boundary Clifford runs at 0 T clocks, every non-final bank uses `outerClocks`
T clocks on each side, and the final bank's fused midpoint uses `centerClocks` T clocks. -/
theorem folded_clifford_stages (p : Turn.SignedPauli A) (outerClocks centerClocks : ℕ)
    (ss : List (CliffordStep A)) (budget totalWidthFactor : ℕ)
    (outer : ∀ st ∈ ss.dropLast,
      ∃ s : FactoryStage A outerClocks (NativeBank.action st.bank),
        s.Within budget ∧ Fintype.card s.Work + Fintype.card s.Work ≤ totalWidthFactor * st.bank.length)
    (center : ∀ st, ss.getLast? = some st →
      ∃ s : FactoryStage A centerClocks (NativeBank.action (midpoint p.mask st.bank)),
        s.Within budget ∧ Fintype.card s.Work ≤ totalWidthFactor * st.bank.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A (foldedClocks outerClocks centerClocks ss.length) U),
      s.Within budget ∧
      Fintype.card s.Work ≤ totalWidthFactor * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut ss) p.mask p.weight true 0
        (ss.map CliffordStep.bank)) ψ := by
  induction ss with
  | nil =>
    refine ⟨Circuit.run p.program, FactoryStage.ofClifford p.program p.program_clifford,
      clifford_within _ _ _, ?_, ?_⟩
    · rw [FactoryStage.ofClifford_width]; exact Nat.zero_le _
    · intro ψ
      exact p.program_action ψ
  | cons st ss ih =>
    cases ss with
    | nil =>
      let m := midpoint p.mask st.bank
      obtain ⟨b, time, width⟩ := center st rfl
      let z := FactoryStage.ofClifford p.program p.program_clifford
      refine ⟨_, z.append b, append_within z b (clifford_within _ _ _) time, ?_, ?_⟩
      · rw [FactoryStage.append_width z b, FactoryStage.ofClifford_width, Nat.zero_add]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using width
      · intro ψ
        change p.scalar • NativeBank.action m (Circuit.run p.program ψ) =
          NativeBank.action m (Turn.pauli p.mask p.weight ψ)
        rw [← bank_scalar, p.program_action]
    | cons next ss =>
      obtain ⟨U, s, innerTime, innerWidth, exactInner⟩ := ih
        (fun t ht => outer t (by
          change t ∈ st :: (next :: ss).dropLast
          exact List.mem_cons_of_mem st ht))
        (fun t ht => center t (List.getLast?_cons_cons.trans ht))
      obtain ⟨b, edgeTime, edgeWidth⟩ := outer st (by simp)
      let f := FactoryStage.ofClifford st.boundary st.boundary_clifford
      let r := FactoryStage.ofClifford (Inverse.program st.boundary) st.boundary_inverse_clifford
      let chain := ((((b.append f).append s).append r).append b)
      have clockEq : outerClocks + 0 + foldedClocks outerClocks centerClocks (next :: ss).length +
          0 + outerClocks =
          foldedClocks outerClocks centerClocks (st :: next :: ss).length := by
        simp only [List.length_cons, foldedClocks]
        ring
      refine ⟨_, clockEq ▸ chain, ?_, ?_, ?_⟩
      · have front := append_within b f edgeTime (clifford_within _ _ budget)
        have middle := append_within (b.append f) s front innerTime
        have back := append_within ((b.append f).append s) r middle (clifford_within _ _ budget)
        have full := append_within (((b.append f).append s).append r) b back edgeTime
        exact cast_within chain clockEq full
      · rw [FactoryStage.cast_width chain clockEq]
        simp only [chain, FactoryStage.append_width, Nat.add_zero]
        change (Fintype.card b.Work + Fintype.card s.Work) + Fintype.card b.Work ≤ _
        simp only [List.map_cons, List.sum_cons, Nat.mul_add] at innerWidth ⊢
        omega
      · intro ψ
        have hsched : ∀ (c1 c2 : ℕ → Turn.Boundary A) (j1 j2 : ℕ) (ps : List (Poly A)),
            (∀ i, c1 (j1 + i) = c2 (j2 + i)) →
            Turn.schedule c1 p.mask p.weight true j1 ps =
              Turn.schedule c2 p.mask p.weight true j2 ps := by
          intro c1 c2 j1 j2 ps
          induction ps generalizing j1 j2 with
          | nil => intro _; rfl
          | cons q qs ihs =>
            cases qs with
            | nil => intro _; rfl
            | cons r rs =>
              intro hEq
              simp only [Turn.schedule]
              rw [show c1 j1 = c2 j2 from by simpa using hEq 0,
                ihs (j1 + 1) (j2 + 1) (fun i => by
                  simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hEq (i + 1))]
        have hshift :
            Turn.schedule (cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) =
            Turn.schedule (cliffordCut (next :: ss)) p.mask p.weight true 0
              ((next :: ss).map CliffordStep.bank) :=
          hsched _ _ 1 0 _ (fun i => by
            rw [Nat.zero_add, Nat.add_comm]
            rfl)
        change p.scalar • NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary)
          (U (Circuit.run st.boundary (NativeBank.action st.bank ψ)))) =
          Turn.run ([Turn.Step.bank st.bank, Turn.Step.other (cliffordCut (st :: next :: ss) 0).forward] ++
            Turn.schedule (cliffordCut (st :: next :: ss)) p.mask p.weight true 1
              ((next :: ss).map CliffordStep.bank) ++
            [Turn.Step.other (cliffordCut (st :: next :: ss) 0).backward, Turn.Step.bank st.bank]) ψ
        rw [hshift]
        simp only [Turn.run, List.foldl_append, List.foldl_cons, List.foldl_nil,
          cliffordCut, cliffordBoundary]
        rw [← bank_scalar, ← run_scalar, exactInner]
        rfl

/-- Compile a `CliffordStep` chain of length at most two on **six T clocks**
(`2 + 2 + 2`), parameterized over any arity-8 bank realizer at budget `budget`
and width factor `widthFactor`. The outer bank has degree ≤ 8 and the final
bank has degree ≤ 9 (so its fused midpoint has degree ≤ 8). -/
theorem folded_clifford_stage_six (p : Turn.SignedPauli A) (ss : List (CliffordStep A))
    (small : ss.length ≤ 2)
    (allDeg : ∀ st ∈ ss, degreeLE st.bank 9)
    (outerDeg : ∀ st ∈ ss.dropLast, degreeLE st.bank 8)
    (budget widthFactor : ℕ)
    (realizeBank : ∀ (q : Poly A), degreeLE q 8 →
      ∃ s : FactoryStage A 2 (NativeBank.action q),
        s.Within budget ∧ Fintype.card s.Work ≤ widthFactor * q.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 6 U),
      s.Within budget ∧
      Fintype.card s.Work ≤ widthFactor * (2 + 2 ^ 9) * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut ss) p.mask p.weight true 0
        (ss.map CliffordStep.bank)) ψ := by
  have count : foldedClocks 2 2 ss.length ≤ 6 := by
    cases ss <;> simp [foldedClocks] at small ⊢
    omega
  obtain ⟨U, s, time, width, exactTurn⟩ := folded_clifford_stages p 2 2 ss budget
    (widthFactor * (2 + 2 ^ 9))
    (fun st hst => by
      obtain ⟨b, hbTime, hbWidth⟩ := realizeBank st.bank (outerDeg st hst)
      refine ⟨b, hbTime, ?_⟩
      calc
        Fintype.card b.Work + Fintype.card b.Work
            ≤ widthFactor * st.bank.length + widthFactor * st.bank.length :=
          Nat.add_le_add hbWidth hbWidth
        _ = (widthFactor * 2) * st.bank.length := by ring
        _ ≤ (widthFactor * (2 + 2 ^ 9)) * st.bank.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (fun st hlast => by
      have hdeg9 : degreeLE st.bank 9 := allDeg st (List.mem_of_getLast? hlast)
      let m := midpoint p.mask st.bank
      have hm8 : degreeLE m 8 := midpoint_degree p.mask st.bank hdeg9
      obtain ⟨b, hbTime, hbWidth⟩ := realizeBank m hm8
      refine ⟨b, hbTime, ?_⟩
      calc
        Fintype.card b.Work ≤ widthFactor * m.length := hbWidth
        _ ≤ widthFactor * (2 ^ 9 * st.bank.length) :=
          Nat.mul_le_mul_left _ (Turn.midpoint_length p.mask st.bank 9 hdeg9)
        _ = (widthFactor * 2 ^ 9) * st.bank.length := by ring
        _ ≤ (widthFactor * (2 + 2 ^ 9)) * st.bank.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
  refine ⟨U, s.pad count, time, ?_, exactTurn⟩
  rwa [FactoryStage.pad_width]

/-- Convenience specialization of `folded_clifford_stage_six` to a concrete
two-bank chain `[st0, st1]` with `degreeLE st0.bank 8` and `degreeLE st1.bank 9`. -/
theorem folded_clifford_pair_stage_six (p : Turn.SignedPauli A) (st0 st1 : CliffordStep A)
    (h0 : degreeLE st0.bank 8) (h1 : degreeLE st1.bank 9)
    (budget widthFactor : ℕ)
    (realizeBank : ∀ (q : Poly A), degreeLE q 8 →
      ∃ s : FactoryStage A 2 (NativeBank.action q),
        s.Within budget ∧ Fintype.card s.Work ≤ widthFactor * q.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 6 U),
      s.Within budget ∧
      Fintype.card s.Work ≤ widthFactor * (2 + 2 ^ 9) * (st0.bank.length + st1.bank.length) ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut [st0, st1]) p.mask p.weight true 0
        [st0.bank, st1.bank]) ψ := by
  have allDeg : ∀ st ∈ [st0, st1], degreeLE st.bank 9 := by
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact degree_mono h0 (by decide)
    · exact h1
  have outerDeg : ∀ st ∈ [st0, st1].dropLast, degreeLE st.bank 8 := by
    intro st hst
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hst
    exact hst ▸ h0
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    folded_clifford_stage_six p [st0, st1] le_rfl allDeg outerDeg budget widthFactor realizeBank

/-- Three-bank `CliffordStep` chain with a cubic final bank runs on **eight T clocks**
(`4 + 4 + 0`) via `quadratic_midpoint`, parameterized over any arity-8 outer bank realizer. -/
theorem folded_clifford_stage_eight_quadratic (p : Turn.SignedPauli A) (ss : List (CliffordStep A))
    (small : ss.length ≤ 3)
    (outerDeg : ∀ st ∈ ss.dropLast, degreeLE st.bank 8)
    (lastCubic : ∀ st, ss.getLast? = some st → degreeLE st.bank 3)
    (budget widthFactor : ℕ) (hfactor : 20 ≤ widthFactor)
    (realizeBank : ∀ (q : Poly A), degreeLE q 8 →
      ∃ s : FactoryStage A 2 (NativeBank.action q),
        s.Within budget ∧ Fintype.card s.Work ≤ widthFactor * q.length) :
    ∃ (U : Ket A → Ket A) (s : FactoryStage A 8 U),
      s.Within budget ∧
      Fintype.card s.Work ≤ (2 * widthFactor) * (ss.map fun st => st.bank.length).sum ∧
      ∀ ψ, p.scalar • U ψ = Turn.run (Turn.schedule (cliffordCut ss) p.mask p.weight true 0
        (ss.map CliffordStep.bank)) ψ := by
  have count : foldedClocks 2 0 ss.length ≤ 8 := by
    cases ss <;> simp [foldedClocks] at small ⊢
    omega
  obtain ⟨U, s, time, width, exactTurn⟩ := folded_clifford_stages p 2 0 ss budget (2 * widthFactor)
    (fun st hst => by
      obtain ⟨b, hbTime, hbWidth⟩ := realizeBank st.bank (outerDeg st hst)
      refine ⟨b, hbTime, ?_⟩
      calc
        Fintype.card b.Work + Fintype.card b.Work
            ≤ widthFactor * st.bank.length + widthFactor * st.bank.length :=
          Nat.add_le_add hbWidth hbWidth
        _ = (2 * widthFactor) * st.bank.length := by ring)
    (fun st hlast => by
      obtain ⟨b, hbTime, hbWidth⟩ := quadratic_midpoint p st (lastCubic st hlast) budget
      refine ⟨b, hbTime, hbWidth.trans (Nat.mul_le_mul_right _ (by omega))⟩)
  refine ⟨U, s.pad count, time, ?_, exactTurn⟩
  rwa [FactoryStage.pad_width]

end Stages

section Certified

set_option backward.isDefEq.respectTransparency false

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

private theorem run_scale {W : Type} [DecidableEq W]
    (p : Program W) (z : ℂ) (ψ : Ket W) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

/-- Compile a folded pass ending in a `CliffordStep` chain with realized
factories and `n ≤ 10` terminal T clocks, mirroring `Turn.certified_clock_turn_at`. -/
theorem certified_clifford_clock_turn_at (budget n : ℕ) (interleave : Bool) (limit : n ≤ 10)
    (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (CliffordStep r.Wire))
    (s : Chain (flagged label p) (CliffordChain.banks r ss)) (cliff : s.cliffords)
    (size : ℕ)
    (realize : ∀ turn : Turn.SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (_factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ)
          budget interleave)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (Turn.schedule (cliffordCut ss) turn.mask turn.weight true 0
              (ss.map CliffordStep.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + max (n + 2 + 5 * (n + 1)) 5) +
        max (if interleave then 8 else 5) budget ∧
      Fintype.card (L ⊕ a.Wire) ≤ Turn.twelveClockWidth size := by
  obtain ⟨turn, sectors⟩ := folded_turn_sectors label p r ss s cliff
  obtain ⟨b, ρ, factory, tape, z, width, zunit, exactTape⟩ := realize turn
  let u := s.fold
  let dataFlags := L ⊕ Flags F
  let resources := u.resource.Wire ⊕ b.Wire
  let E : dataFlags ⊕ resources ≃ r.Wire ⊕ b.Wire :=
    combinedLayout u.layout (Equiv.refl (r.Wire ⊕ b.Wire))
  let e := (Equiv.sumAssoc L (Flags F) resources).symm.trans E
  let pre := parallel (toggleFlags (F := F)) factory.prepare
  let post := parallel ([] : Program (Flags F)) factory.cleanup
  let start := ((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel factory.finish).rename E.toEmbedding
  let stop := ((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel factory.startCleanup).rename E.toEmbedding
  let enter := parallel u.before ([] : Program b.Wire)
  let exit := parallel (Inverse.program u.before) ([] : Program b.Wire)
  let data := (parallel (cliffordPart p) ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map
    (Layer.rename e.toEmbedding)
  have enterClifford : IsClifford enter :=
    CubicStage.clifford_parallel _ _ (s.fold_cliffords cliff).1.general (by simp [IsClifford])
  have exitClifford : IsClifford exit :=
    CubicStage.clifford_parallel _ _ (Turn.inverse_clifford u.before (s.fold_cliffords cliff).1.general)
      (by simp [IsClifford])
  have dataClifford : IsClifford data :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (zero_clifford p) (by simp [IsClifford]))
  let clocks : NamedClocks (r.Wire ⊕ b.Wire) ((1 + n) + 1) :=
    ((((start.append (.ofClifford enter enterClifford)).append tape).append
      (.ofClifford exit exitClifford)).append stop).append (.ofClifford data dataClifford)
  let prepared := tensor (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) ρ
  let residual := Circuit.run factory.startCleanup.program prepared
  let vacuum := tensor (Relay.vacuum (Flags F)) residual
  have init : depth pre ≤ max 6 budget := by
    change depth (parallel (toggleFlags (F := F)) factory.prepare) ≤ max 6 budget
    rw [parallel_depth, show depth (toggleFlags (F := F)) = 6 from rfl]
    exact max_le (Nat.le_max_left ..) (factory.prep_depth.trans (Nat.le_max_right ..))
  have clearDepth : depth post ≤ budget := by
    change depth (parallel ([] : Program (Flags F)) factory.cleanup) ≤ budget
    rw [parallel_depth]
    exact max_le (Nat.zero_le _) factory.cleanup_depth
  have clear : Circuit.run post vacuum = Relay.vacuum (Flags F ⊕ resources) := by
    change Circuit.run (parallel ([] : Program (Flags F)) factory.cleanup)
      (tensor (Relay.vacuum (Flags F)) residual) = _
    rw [parallel_run, run_nil, show Circuit.run factory.cleanup residual = Relay.vacuum resources
      from factory.restored, vacuum_sum (Flags F) resources]
  have factor (ψ : Ket L) (v : Bool) (η : Ket resources) :
      relabel e (tensor ψ (tensor (basis fun _ : Flags F => v) η)) =
        relabel E (tensor (tensor ψ (basis fun _ : Flags F => v)) η) := by
    funext w
    exact (mul_assoc ..).symm
  have supplied (ψ : Ket L) (v : Bool) :
      relabel E (tensor (tensor ψ (basis fun _ : Flags F => v)) prepared) =
        tensor (Turn.preparedRegister label p u (tensor ψ (basis fun _ => v))) ρ := by
    rw [show E = combinedLayout u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) from rfl]
    exact combined_tensor u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) _ _ _
  have ready : Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)) =
      tensor (basis fun _ : Flags F => true) (Circuit.run factory.prepare (Relay.vacuum resources)) := by
    change Circuit.run (parallel (toggleFlags (F := F)) factory.prepare)
      (Relay.vacuum (Flags F ⊕ resources)) = _
    rw [vacuum_sum, parallel_run, show Relay.vacuum (Flags F) = basis _ from rfl, toggleFlags_uniform]
    rfl
  have resourceAction (χ : Ket dataFlags) (η : Ket resources) (c : NamedClocks resources 1) :
      Circuit.run (((NamedClocks.idleClocks (L ⊕ Flags F) 1).parallel c).rename E.toEmbedding).program
        (relabel E (tensor χ η)) = relabel E (tensor χ (Circuit.run c.program η)) := by
    rw [NamedClocks.rename_exact, NamedClocks.parallel_idle_exact]
  have exactAction (ψ : Ket L) :
      z⁻¹ • Circuit.run clocks.program
          (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources))))) =
        relabel e (tensor (Circuit.run p ψ) vacuum) := by
    have surj : Function.Surjective (linearRun (cliffordPart p)) :=
      LinearMap.injective_iff_surjective.mp ((show Function.LeftInverse
        (linearRun (Inverse.program (cliffordPart p))) (linearRun (cliffordPart p)) from fun ψ => by
          simp only [linearRun_apply, Inverse.cancel]).injective)
    obtain ⟨φ, same⟩ := surj (Circuit.run p ψ)
    rw [linearRun_apply] at same
    have entered :
        Circuit.run enter (Circuit.run start.program
          (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources)))))) =
        tensor (Turn.passPrefix u (tensor ψ (basis fun _ => true))) ρ := by
      rw [ready, factor, show start = _ from rfl, resourceAction, factory.prepared, supplied]
      change Circuit.run (parallel u.before ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil]
      rfl
    have turned := exactTape (Turn.passPrefix u (tensor ψ (basis fun _ => true)))
    rw [sectors ψ φ same] at turned
    have exited :
        Circuit.run exit (Circuit.run tape.program
          (tensor (Turn.passPrefix u (tensor ψ (basis fun _ => true))) ρ)) =
          z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared) := by
      rw [turned, run_scale, supplied]
      change z • Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil, Turn.passPrefix, Inverse.cancel]
      rfl
    have finished :
        Circuit.run data (Circuit.run stop.program
          (z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared))) =
        z • relabel e (tensor (Circuit.run p ψ) vacuum) := by
      rw [run_scale, run_scale, show stop = _ from rfl, resourceAction, ← factor]
      change z • Circuit.run ((parallel (cliffordPart p)
        ([] : Program (Flags F ⊕ (u.resource.Wire ⊕ b.Wire)))).map (Layer.rename e.toEmbedding))
        (relabel e (tensor φ vacuum)) = _
      rw [rename_run, parallel_run, run_nil, same]
    have nz : z ≠ 0 := by
      intro h
      simp [h] at zunit
    simp only [clocks, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append]
    rw [entered, exited, finished, smul_smul, inv_mul_cancel₀ nz, one_smul]
  have unit : ‖z⁻¹‖ = 1 := by rw [norm_inv, zunit, inv_one]
  have count : 1 + n + 1 = n + 2 := by omega
  have gap : 1 + n = n + 1 := Nat.add_comm _ _
  have compiled :
      ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
        depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + max (n + 2 + 5 * (n + 1)) 5) +
          max (if interleave then 8 else 5) budget ∧
        Fintype.card (L ⊕ a.Wire) ≤ 200 * clocks.liveCount ^ 2 + 47 * clocks.liveCount := by
    by_cases useExit : interleave = true
    · have safe : ExitClocks post := ExitClocks.nil.parallel (factory.cleanup_clocks useExit)
      obtain ⟨a, q, clean, dep, wid⟩ := clocks.compile_with_factories_exit_clocks e pre post safe vacuum clear
        (Circuit.run p) z⁻¹ unit exactAction
      rw [count, gap] at dep
      simp only [useExit]
      exact ⟨a, q, clean, dep.trans
        (Nat.add_le_add (Nat.add_le_add_right (max_le_max init le_rfl) _)
          (max_le_max le_rfl clearDepth)), wid⟩
    · obtain ⟨a, q, clean, dep, wid⟩ := clocks.compile_with_factories_exact_depth e pre post vacuum clear
        (Circuit.run p) z⁻¹ unit exactAction
      refine ⟨a, q, clean, ?_, wid⟩
      rw [dep, count, gap]
      simp only [useExit]
      exact Nat.add_le_add (Nat.add_le_add_right (max_le_max init le_rfl) _) (max_le_max le_rfl clearDepth)
  obtain ⟨a, q, clean, bound, wid⟩ := compiled
  refine ⟨a, q, clean, bound, wid.trans ?_⟩
  have capacity : 1 + n + 1 ≤ 12 := by omega
  have live : clocks.liveCount ≤ size + 12 * size + (12 * size) ^ 2 :=
    clocks.liveCount_le_for_clocks.trans (by gcongr)
  unfold Turn.twelveClockWidth
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left live 2))
    (Nat.mul_le_mul_left _ live)

end Certified

end
end DepthReduction.Efficient.CliffordTurn
