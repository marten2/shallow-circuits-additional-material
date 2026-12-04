module

public import DepthReduction.Efficient.InterleavedRestoration
public import DepthReduction.Efficient.NamedClockOperations

/-! # The twelve-clock schedule of a folded flagged pass -/

@[expose] public section
namespace DepthReduction.Efficient

open Circuit NativeBank Paper.Composition
open Pivots (NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)

noncomputable section

variable {R S : Type} [DecidableEq R] [DecidableEq S]

/-- The factory, with one middle clock next to the bounded prefix and
one inverse middle clock next to the bounded cleanup. -/
structure FactorySplit [Fintype R] (resource : Ket R) (budget : ℕ := 36) (interleave : Bool := false) where
  prepare : Program R
  finish : NamedClocks R 1
  startCleanup : NamedClocks R 1
  cleanup : Program R
  prep_depth : depth prepare ≤ budget
  cleanup_depth : depth cleanup ≤ budget
  cleanup_clocks : interleave = true → ExitClocks cleanup
  prepared : Circuit.run finish.program (Circuit.run prepare (Relay.vacuum R)) = resource
  restored : Circuit.run cleanup (Circuit.run startCleanup.program resource) = Relay.vacuum R

theorem vacuum_sum (R S : Type) [Fintype R] [Fintype S] :
    Relay.vacuum (R ⊕ S) = tensor (Relay.vacuum R) (Relay.vacuum S) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

def FactorySplit.weaken [Fintype R] {ρ : Ket R} {smaller larger : ℕ} {interleave : Bool}
    (factory : FactorySplit ρ smaller interleave) (bound : smaller ≤ larger) : FactorySplit ρ larger where
  prepare := factory.prepare
  finish := factory.finish
  startCleanup := factory.startCleanup
  cleanup := factory.cleanup
  prep_depth := factory.prep_depth.trans bound
  cleanup_depth := factory.cleanup_depth.trans bound
  cleanup_clocks := by simp
  prepared := factory.prepared
  restored := factory.restored

def FactorySplit.parallel [Fintype R] [Fintype S] {ρ : Ket R} {σ : Ket S} {budget : ℕ} {interleave : Bool}
    (p : FactorySplit ρ budget interleave) (q : FactorySplit σ budget interleave) :
    FactorySplit (tensor ρ σ) budget interleave where
  prepare := Circuit.parallel p.prepare q.prepare
  finish := p.finish.parallel q.finish
  startCleanup := p.startCleanup.parallel q.startCleanup
  cleanup := Circuit.parallel p.cleanup q.cleanup
  prep_depth := (parallel_depth _ _).trans_le (max_le p.prep_depth q.prep_depth)
  cleanup_depth := (parallel_depth _ _).trans_le (max_le p.cleanup_depth q.cleanup_depth)
  cleanup_clocks h := (p.cleanup_clocks h).parallel (q.cleanup_clocks h)
  prepared := by
    rw [vacuum_sum R S, parallel_run, NamedClocks.parallel_exact, p.prepared, q.prepared]
  restored := by
    rw [NamedClocks.parallel_exact, parallel_run, p.restored, q.restored, vacuum_sum R S]

/-- Folding consecutive passes aligns their independent factory clocks. -/
def FactorySplit.appendPass {x y z : Active} {budget : ℕ} {interleave : Bool} (u : Paper.Composition.Pass x y)
    (v : Paper.Composition.Pass y z)
    (p : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) budget interleave)
    (q : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) budget interleave) :
    FactorySplit (Circuit.run (u.append v).prep (Relay.vacuum (u.append v).resource.Wire)) budget interleave := by
  change FactorySplit (Circuit.run (Circuit.parallel u.prep v.prep)
    (Relay.vacuum (u.resource.Wire ⊕ v.resource.Wire))) budget interleave
  rw [vacuum_sum, parallel_run]
  exact p.parallel q

private theorem run_scale {W : Type} [DecidableEq W]
    (p : Program W) (z : ℂ) (ψ : Ket W) :
    Circuit.run p (z • ψ) = z • Circuit.run p ψ := by
  rw [← linearRun_apply, map_smul, linearRun_apply]

namespace Turn

open Paper Paper.Restoration
open GeneralClifford (IsClifford)

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

def twelveClockWidth (size : ℕ) : ℕ :=
  let live := size + 12*size + (12*size)^2
  200*live^2 + 47*live

/-- Compile a folded pass with realized factories and a bounded number of
terminal T clocks. Catalyst allocation can depend on the extracted flag Pauli. -/
theorem certified_clock_turn_at (budget n : ℕ) (interleave : Bool) (limit : n ≤ 10) (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (size : ℕ)
    (realize : ∀ turn : SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (_factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ) budget interleave)
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
              (ss.map TerminalChain.Step.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + max (n+2+5*(n+1)) 5) +
        max (if interleave then 8 else 5) budget ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size := by
  obtain ⟨turn, _, sectors⟩ := folded_turn_sectors label p r ss s cliff hall small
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
    CubicStage.clifford_parallel _ _ (inverse_clifford u.before (s.fold_cliffords cliff).1.general)
      (by simp [IsClifford])
  have dataClifford : IsClifford data :=
    CubicStage.map_clifford _ (CubicStage.clifford_parallel _ _ (zero_clifford p) (by simp [IsClifford]))
  let clocks : NamedClocks (r.Wire ⊕ b.Wire) ((1+n)+1) :=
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
        tensor (preparedRegister label p u (tensor ψ (basis fun _ => v))) ρ := by
    rw [show E = combinedLayout u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) from rfl]
    exact (combined_tensor u.layout (Equiv.refl (r.Wire ⊕ b.Wire)) _ _ _)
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
      z⁻¹ • Circuit.run clocks.program (relabel e (tensor ψ (Circuit.run pre (Relay.vacuum (Flags F ⊕ resources))))) =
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
        tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ := by
      rw [ready, factor, show start = _ from rfl, resourceAction, factory.prepared, supplied]
      change Circuit.run (parallel u.before ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil]
      rfl
    have turned := exactTape (passPrefix u (tensor ψ (basis fun _ => true)))
    rw [sectors ψ φ same] at turned
    have exited :
        Circuit.run exit (Circuit.run tape.program (tensor (passPrefix u (tensor ψ (basis fun _ => true))) ρ)) =
          z • relabel E (tensor (tensor φ (basis fun _ : Flags F => false)) prepared) := by
      rw [turned, run_scale, supplied]
      change z • Circuit.run (parallel (Inverse.program u.before) ([] : Program b.Wire)) _ = _
      rw [parallel_run, run_nil, passPrefix, Inverse.cancel]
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
  have count : 1+n+1 = n+2 := by omega
  have gap : 1+n = n+1 := Nat.add_comm _ _
  have compiled :
      ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
        depth q ≤ max (max 6 budget) 26 + ((if interleave then 13 else 14) + max (n+2+5*(n+1)) 5) +
          max (if interleave then 8 else 5) budget ∧
        Fintype.card (L ⊕ a.Wire) ≤ 200*clocks.liveCount^2+47*clocks.liveCount := by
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
      refine ⟨a,q,clean,?_,wid⟩
      rw [dep, count, gap]
      simp only [useExit]
      exact Nat.add_le_add (Nat.add_le_add_right (max_le_max init le_rfl) _) (max_le_max le_rfl clearDepth)
  obtain ⟨a, q, clean, bound, wid⟩ := compiled
  refine ⟨a, q, clean, bound, wid.trans ?_⟩
  have capacity : 1+n+1 ≤ 12 := by omega
  have live : clocks.liveCount ≤ size + 12*size + (12*size)^2 :=
    clocks.liveCount_le_for_clocks.trans (by gcongr)
  unfold twelveClockWidth
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left live 2)) (Nat.mul_le_mul_left _ live)

/-- The original common 36-layer factory budget. -/
theorem certified_clock_turn (n : ℕ) (limit : n ≤ 10) (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (size : ℕ)
    (realize : ∀ turn : SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (_factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ))
        (tape : NamedClocks (r.Wire ⊕ b.Wire) n) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
              (ss.map TerminalChain.Step.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 36 + 14 + max (n+2+5*(n+1)) 5 + 36 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size := by
  obtain ⟨a, q, clean, dep, wid⟩ :=
    certified_clock_turn_at 36 n false limit label p r ss s cliff hall small size realize
  simp only [Bool.false_eq_true, ite_false] at dep
  exact ⟨a, q, clean, dep.trans (by omega), wid⟩

/-- Compile a folded pass with realized factories and terminal banks in
153 layers. Catalyst allocation can depend on the extracted flag Pauli. -/
theorem certified_twelve_clock_turn (label : L → Flags F) (p : Program L)
    (r : Register) (ss : List (TerminalChain.Step r.Wire))
    (s : Chain (flagged label p) (banks r ss)) (cliff : s.cliffords)
    (hall : ∀ st ∈ ss, st.HadamardOnly) (small : ss.length ≤ 3)
    (size : ℕ)
    (realize : ∀ turn : SignedPauli r.Wire,
      ∃ (b : Register) (ρ : Ket b.Wire)
        (_factory : FactorySplit (tensor (Circuit.run s.fold.prep (Relay.vacuum s.fold.resource.Wire)) ρ))
        (tape : NamedClocks (r.Wire ⊕ b.Wire) 10) (z : ℂ),
        Fintype.card (r.Wire ⊕ b.Wire) ≤ size ∧ ‖z‖ = 1 ∧ ∀ ψ,
          Circuit.run tape.program (tensor ψ ρ) = z • tensor
            (Turn.run (schedule (terminalCut ss) turn.mask turn.weight true 0
              (ss.map TerminalChain.Step.bank)) ψ) ρ) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q (Circuit.run p) ∧
      depth q ≤ 153 ∧ Fintype.card (L ⊕ a.Wire) ≤ twelveClockWidth size :=
  certified_clock_turn 10 (by decide) label p r ss s cliff hall small size realize

end Turn
end
end DepthReduction.Efficient
