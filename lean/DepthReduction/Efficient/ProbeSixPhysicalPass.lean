module

public import DepthReduction.Efficient.ProbeSixRoundLayout
public import DepthReduction.Efficient.FactoryTurnSchedule

/-! # A physical pass for the emitted six-qubit rewrite -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Circuit NativeBank Paper.Composition TerminalChain

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

abbrev ResourceRegister (s : RoundState) (extra : Paper.Composition.Register) :=
  (Placement.roundRegister s.chain.banks s.chain.cut).sum extra

/-- Advance the optimized banks and retain the rest of the actual layout. -/
def nextRound (s : RoundState) (extra : Paper.Composition.Register) : RoundState := by
  classical
  let spectators := Placement.RoundSpectators s.chain.banks s.chain.cut s.old.Wire extra.Wire
  exact ⟨Placement.nextChain s.chain.banks s.chain.cut,
    ⟨spectators, inferInstanceAs (Fintype (Placement.RoundSpectators s.chain.banks s.chain.cut
      s.old.Wire extra.Wire)), Classical.decEq _⟩⟩

def roundLayout (s : RoundState) (extra : Paper.Composition.Register) :
    (nextRound s extra).old.Wire ≃ (s.old.sum (ResourceRegister s extra)).Wire :=
  Placement.splitRound s.chain.banks s.chain.cut s.old.Wire extra.Wire

def namedSteps (s : RoundState) (extra : Paper.Composition.Register) :
    List (Step (s.old.sum (ResourceRegister s extra)).Wire) :=
  (nextRound s extra).steps.map (renameStep (roundLayout s extra))

theorem named_steps_action (s : RoundState) (extra : Paper.Composition.Register)
    (ψ : Ket (nextRound s extra).old.Wire) :
    execute (namedSteps s extra) (relabel (roundLayout s extra) ψ) =
      relabel (roundLayout s extra) (execute (nextRound s extra).steps ψ) :=
  rename_execute ..

/-- The exact contraction needed of one physical rewrite. The emitted
banks, their Hadamards and their generated layout are fixed by the pass. -/
structure PhysicalRound (s : RoundState) (extra : Paper.Composition.Register) where
  resourceState : Ket (ResourceRegister s extra).Wire
  factory : FactorySplit resourceState 35 true
  enter : Program (s.old.sum (ResourceRegister s extra)).Wire
  leave : Program (s.old.sum (ResourceRegister s extra)).Wire
  enterClifford : CliffordProgram enter
  leaveClifford : CliffordProgram leave
  records : Ket (ResourceRegister s extra).Wire
  contract : ∀ ψ, run leave (execute (namedSteps s extra) (run enter (tensor ψ resourceState))) =
    tensor (execute s.steps ψ) records

private theorem relabel_roundtrip {U V : Type} (e : U ≃ V) (ψ : Ket U) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext w
  apply congrArg ψ
  funext v
  simp [Function.comp_def]

variable {s : RoundState} {extra : Paper.Composition.Register}

/-- Convert the exact contraction to the pass used by folded restoration. -/
def PhysicalRound.pass (a : PhysicalRound s extra) :
    Paper.Composition.Pass s.model (nextRound s extra).model where
  resource := ResourceRegister s extra
  layout := (roundLayout s extra).symm
  prep := a.factory.prepare ++ a.factory.finish.program
  before := a.enter.map (Layer.rename (roundLayout s extra).symm.toEmbedding)
  after := a.leave.map (Layer.rename (roundLayout s extra).symm.toEmbedding)
  transcript := a.records
  correct := by
    intro ψ
    let e := roundLayout s extra
    have transported (φ : Ket (s.old.sum (ResourceRegister s extra)).Wire) :
        execute (nextRound s extra).steps (relabel e.symm φ) =
          relabel e.symm (execute (namedSteps s extra) φ) := by
      have h := named_steps_action s extra (relabel e.symm φ)
      change execute (namedSteps s extra) (relabel e (relabel e.symm φ)) = _ at h
      rw [show relabel e (relabel e.symm φ) = φ from relabel_roundtrip e.symm φ] at h
      have eq := congrArg (relabel e.symm) h
      rw [relabel_roundtrip e] at eq
      exact eq.symm
    change run (a.leave.map (Layer.rename e.symm.toEmbedding))
      (execute (nextRound s extra).steps
        (run (a.enter.map (Layer.rename e.symm.toEmbedding))
          (relabel e.symm (tensor ψ (run (a.factory.prepare ++ a.factory.finish.program)
            (Relay.vacuum (ResourceRegister s extra).Wire)))))) =
      relabel e.symm (tensor (execute s.steps ψ) a.records)
    rw [run_append, a.factory.prepared, rename_run, transported, rename_run, a.contract]
  unprep := a.factory.startCleanup.program ++ a.factory.cleanup
  restores := by
    change run (a.factory.startCleanup.program ++ a.factory.cleanup)
      (run (a.factory.prepare ++ a.factory.finish.program) (Relay.vacuum (ResourceRegister s extra).Wire)) = _
    rw [run_append, run_append, a.factory.prepared]
    exact a.factory.restored

theorem PhysicalRound.pass_cliffords (a : PhysicalRound s extra) : a.pass.cliffords :=
  ⟨a.enterClifford.rename _, a.leaveClifford.rename _⟩

def PhysicalRound.splitFactory (a : PhysicalRound s extra) :
    FactorySplit (run a.pass.prep (Relay.vacuum a.pass.resource.Wire)) 35 true := by
  change FactorySplit (run (a.factory.prepare ++ a.factory.finish.program) (Relay.vacuum (ResourceRegister s extra).Wire)) 35 true
  rw [run_append, a.factory.prepared]
  exact a.factory

end
end DepthReduction.Efficient.ProbeSix
