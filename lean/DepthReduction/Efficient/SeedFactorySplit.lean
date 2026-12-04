module

public import DepthReduction.Efficient.FactoryTurnSchedule
public import DepthReduction.OrdinaryFlagPass
public import DepthReduction.SpreadReduction

/-! # Fit the source encoders into the shared factory intervals -/

@[expose] public section

namespace DepthReduction.Efficient.SeedFactorySplit

open Circuit NativeBank
open Paper.Composition
open Pivots (NamedClocks)
open Factory.Schedule.TreeClock (ExitClocks)

noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The bounded source factory already fits alongside the wider phase factories.
Its designated clocks are idle. -/
def bounded {budget : ℕ} (p u : Program R) (hp : depth p ≤ budget) (hu : depth (idle :: u) ≤ budget)
    (cancel : run u (run p (Relay.vacuum R)) = Relay.vacuum R) :
    FactorySplit (run p (Relay.vacuum R)) budget true where
  prepare := p
  finish := NamedClocks.idleClocks R 1
  startCleanup := NamedClocks.idleClocks R 1
  cleanup := idle :: u
  prep_depth := hp
  cleanup_depth := hu
  cleanup_clocks _ := ExitClocks.frontIdle _
  prepared := NamedClocks.idleClocks_exact _ _
  restored := by
    rw [NamedClocks.idleClocks_exact, run_cons, show idle.gates = [] from rfl, sweep_nil, cancel]

/-- Clifford source preparation can run in the first exterior and reverse
in the last exterior. The source needs no non-Clifford factory clocks. -/
def clifford {budget : ℕ} (p : Program R) (h : GeneralClifford.IsClifford p) :
    FactorySplit (run p (Relay.vacuum R)) budget true where
  prepare := []
  finish := (NamedClocks.idleClocks R 1).append (NamedClocks.ofClifford p h)
  startCleanup := (NamedClocks.ofClifford (Inverse.program p) (Pivots.inverse_clifford p h)).append
    (NamedClocks.idleClocks R 1)
  cleanup := []
  prep_depth := Nat.zero_le _
  cleanup_depth := Nat.zero_le _
  cleanup_clocks _ := ExitClocks.nil
  prepared := by
    rw [run_nil, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact]
  restored := by
    rw [run_nil, NamedClocks.append_program, NamedClocks.ofClifford_program, run_append,
      NamedClocks.idleClocks_exact, Inverse.cancel]

def ordinary (p : Program (Fin n)) :
    FactorySplit (run (OrdinaryFlagPass.pass p).prep
      (Relay.vacuum (OrdinaryFlagPass.pass p).resource.Wire)) 35 true :=
  bounded _ (OrdinaryFlagPass.pass p).unprep (Nat.zero_le _) (show 1 ≤ 35 by decide) (OrdinaryFlagPass.pass p).restores

def spatial (p : Program (Fin n)) (record : Ket (Seed.Native.Spatial.Fresh n p.length))
    (contract : Seed.Native.Spatial.Contracts p record) :
    FactorySplit (run (Seed.Native.Spatial.pass p record contract).prep
      (Relay.vacuum (Seed.Native.Spatial.pass p record contract).resource.Wire)) 35 true := by
  let s := Seed.Native.Spatial.pass p record contract
  have hp := Seed.Native.Spatial.pass_depth p record contract
  have hu : depth s.unprep ≤ 28 := by
    change depth (Inverse.program s.prep) ≤ 28
    rw [Inverse.depth_program]
    exact Nat.mul_le_mul_left 4 hp
  exact bounded _ _ (hp.trans (by decide)) ((Nat.succ_le_succ hu).trans (by decide)) s.restores

section SourceClifford

open CubicStage (clifford_append clifford_parallel map_clifford scatter_clifford write_clifford)
open GeneralClifford (IsClifford)

private theorem nil_clifford {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

private theorem shared_clifford {L A B : Type} [DecidableEq L] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] {p : Program (L ⊕ A)} {q : Program (L ⊕ B)}
    (hp : IsClifford p) (hq : IsClifford q) : IsClifford (onSharedData p q) := by
  apply clifford_append
  · exact map_clifford _ (clifford_parallel _ _ hp nil_clifford)
  · exact map_clifford _ (map_clifford _ (clifford_parallel _ _ hq nil_clifford))

private theorem swap_clifford {W : Type} [DecidableEq W] [Fintype W] :
    IsClifford (Reversible.swapRegisters (A := W)) := by
  let l := Scatter.layer (some : W → Option W)
  change IsClifford ([l] ++ [l.rename (Equiv.sumComm W W).toEmbedding] ++ [l])
  exact clifford_append (clifford_append (scatter_clifford _)
    (map_clifford _ (scatter_clifford _))) (scatter_clifford _)

private theorem linear_clifford {W : Type} [DecidableEq W] [Fintype W] (F : LinearNetwork.Map W) :
    IsClifford (LinearNetwork.compile F) := by
  unfold LinearNetwork.compile Reversible.compile Reversible.pairProgram
  apply map_clifford
  apply shared_clifford _ (write_clifford _ (LinearNetwork.rows_degree _))
  exact clifford_append (write_clifford _ (LinearNetwork.rows_degree _))
    (clifford_parallel _ _ swap_clifford nil_clifford)

private theorem phase_s_clifford {W B : Type} [DecidableEq W] [Fintype W] [DecidableEq B] [Fintype B]
    (ps : B → Bank.Poly W) (h : ∀ i, Bank.degreeLE (ps i) 1) :
    IsClifford (PhaseLayer.compile ps (fun _ => .S)) := by
  have phase : IsClifford [PhaseLayer.layer (A := W) (fun _ : B => .S)] := by
    intro l hl g hg i
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
    simp [PhaseLayer.gate]
  unfold PhaseLayer.compile PhaseLayer.core
  apply map_clifford
  exact clifford_append (clifford_append (write_clifford ps h)
    (clifford_parallel _ _ phase nil_clifford)) (write_clifford ps h)

private theorem exterior_clifford {W : Type} [DecidableEq W] [Fintype W] (p : Program W) :
    IsClifford (ExteriorClifford.compile p) := by
  unfold ExteriorClifford.compile
  apply shared_clifford (linear_clifford _)
  exact phase_s_clifford _ (ExteriorClifford.table_degree _)

private theorem hadamard_clifford (m : Fin n → Bool) :
    IsClifford [CliffordFactor.hadamardLayer m] := by
  intro l hl g hg i
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
  simp

private theorem pauli_clifford (a b : Fin n → Bool) : IsClifford (NativePauli.program a b) := by
  have gates (k : NativePauli.Kind) (x : Fin n → Bool) :
      ∀ g ∈ (NativePauli.gates k x).gates, ∀ i, g ≠ .T i := by
    intro g hg i
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    cases k <;> simp [NativePauli.Kind.gate]
  intro l hl
  simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gates _ _

private theorem factor_clifford (F : CliffordFactor.Factors n) : IsClifford F.compile := by
  unfold CliffordFactor.Factors.compile ExteriorClifford.sandwich
  apply clifford_append (clifford_parallel _ _ (hadamard_clifford _) nil_clifford)
  apply shared_clifford _ (exterior_clifford _)
  exact clifford_append (exterior_clifford _)
    (clifford_parallel _ _ (hadamard_clifford _) nil_clifford)

theorem compileW_clifford {W : Type} [DecidableEq W] [Fintype W]
    (p : Program W) (h : IsClifford p) : IsClifford (GeneralClifford.compileW p h) := by
  unfold GeneralClifford.compileW GeneralClifford.compile
  apply map_clifford
  exact clifford_append (clifford_parallel _ _ (pauli_clifford _ _) nil_clifford) (factor_clifford _)

open Seed.Native.Spread in
private theorem flagged_clifford_prepare (p : Program (Fin n)) (h : IsClifford p) :
    IsClifford (flaggedClifford p h).prepare := by
  exact clifford_parallel _ _ (compileW_clifford _ _) nil_clifford

theorem spread_preparation_clifford (s : Seed.Native.Spread.Source n b) :
    IsClifford s.stage.toPass.prep := by
  have stage : IsClifford s.stage.prepare := by
    induction s with
    | finish p h _ => exact flagged_clifford_prepare p h
    | step p h _ _ _ rest ih =>
      exact clifford_parallel _ _
        (clifford_parallel _ _ (flagged_clifford_prepare p h) nil_clifford) ih
  exact clifford_parallel _ _ stage nil_clifford

def spread (s : Seed.Native.Spread.Source n b) :
    FactorySplit (run s.stage.toPass.prep (Relay.vacuum s.stage.toPass.resource.Wire)) 35 true :=
  clifford _ (spread_preparation_clifford s)

end SourceClifford

end
end DepthReduction.Efficient.SeedFactorySplit
