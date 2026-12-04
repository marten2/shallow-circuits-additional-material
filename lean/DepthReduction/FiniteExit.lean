module

public import DepthReduction.FiniteEntrance
public import DepthReduction.HiddenCuts
public import DepthReduction.RoundWriteClocks
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Output Clifford on the finite physical pairing register

The terminal Hadamards decode the written controls. The inverse frame then
uses the concrete terminal addresses in reverse occurrence order. The old
data's accumulated basis changes follow the inverse frame.
-/

@[expose] public section

namespace DepthReduction.Circuit.TerminalChain
open NativeBank

variable {W : Type} [DecidableEq W] [Fintype W]

private theorem forward_inverse (p : Program W) (ψ : Ket W) :
    run p (run (Inverse.program p) ψ) = ψ := by
  classical
  have inj : Function.Injective (linearRun p) := by
    intro x y eq
    simp only [linearRun_apply] at eq
    exact (Inverse.cancel p x).symm.trans ((congrArg (run (Inverse.program p)) eq).trans (Inverse.cancel p y))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj ψ
  rw [linearRun_apply] at hx
  rw [← hx,Inverse.cancel]

/-- Apply each old sign in its accumulated input basis, retaining the old
register without its trailing basis change. -/
noncomputable def conjugatedBanks (basisChange : Program W) : List (Step W) → Ket W → Ket W
  | [], ψ => ψ
  | st::ss, ψ => conjugatedBanks (basisChange ++ [st.boundary]) ss
    (run (Inverse.program basisChange) (NativeBank.action st.bank (run basisChange ψ)))

theorem restore_basis (ss : List (Step W)) (basisChange : Program W) (ψ : Ket W) :
    run (basisChange ++ ss.map Step.boundary) (conjugatedBanks basisChange ss ψ) =
      execute ss (run basisChange ψ) := by
  induction ss generalizing basisChange ψ with
  | nil => simp [conjugatedBanks,execute]
  | cons st ss ih =>
    change run (basisChange ++ st.boundary :: ss.map Step.boundary)
      (conjugatedBanks (basisChange ++ [st.boundary]) ss _) = execute ss (action st (run basisChange ψ))
    rw [show basisChange ++ st.boundary :: ss.map Step.boundary =
        (basisChange ++ [st.boundary]) ++ ss.map Step.boundary by simp,ih,run_append,forward_inverse]
    rfl

end DepthReduction.Circuit.TerminalChain

namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.TerminalChain Pairing Pairing.RoundLayout Circuit.ExtractionClifford OccurrenceGraph

noncomputable section
variable (s : RoundState)

def terminalPort (a : RoundLayout.Axis s.chain.banks) : s.fresh.Wire :=
  .inl (axis s.chain.banks s.chain.cut a (w := .terminal (siteId s.chain.banks a.1) a.2) (by simp [axisNames]))

def terminalAxis (a : RoundLayout.Axis s.chain.banks) : ExtractionClifford.Axis s.old.Wire s.fresh.Wire where
  data := s.entranceData a
  port := s.terminalPort a
  x := RoundEntrance.basisAt s.chain.cut a.1.1.val (axisData s.chain.banks a)

def outputAxes : List (ExtractionClifford.Axis s.old.Wire s.fresh.Wire) :=
  (RoundEntrance.sites s.chain.banks).flatMap fun v =>
    (List.finRange (term s.chain.banks v).length).map fun i => s.terminalAxis ⟨v,i⟩

def terminalRead : Program (s.old.sum s.fresh).Wire :=
  parallel ([] : Program s.old.Wire) (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)

def endData : Program s.old.Wire := s.steps.map Step.boundary

def correction : Program (s.old.sum s.fresh).Wire :=
  interactions s.outputAxes.reverse ++ parallel s.endData ([] : Program s.fresh.Wire)

def scheduledExit : Program (s.old.sum s.fresh).Wire := s.terminalRead ++ s.correction

def exitCircuit : Program (s.old.sum s.fresh).Wire := [s.hiddenLayer] ++ s.scheduledExit

theorem endData_clifford : CliffordProgram s.endData := by
  intro l hl g hg
  obtain ⟨st,hst,rfl⟩ := List.mem_map.mp hl
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hst
  obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp hs
  simp only [retain,parallelLayer,idle,Layer.rename,List.map_nil,List.append_nil] at hg
  obtain ⟨gate,mem,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem terminalRead_clifford : CliffordProgram s.terminalRead := by
  intro l hl g hg
  change l ∈ parallel ([] : Program s.old.Wire) [boundary _] at hl
  obtain rfl : l = parallelLayer idle (boundary _) := List.mem_singleton.mp hl
  simp only [parallelLayer,idle,Layer.rename,List.map_nil,List.nil_append] at hg
  obtain ⟨gate,mem,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem correction_clifford : CliffordProgram s.correction := by
  apply CliffordProgram.append _ s.endData_clifford.pad
  have H : GeneralClifford.IsClifford (interactions s.outputAxes.reverse) := clifford _
  intro l hl g hg
  cases g with
  | T i => exact False.elim (H l hl (.T i) hg i rfl)
  | _ => rfl

theorem exitCircuit_clifford : CliffordProgram s.exitCircuit :=
  s.hiddenLayer_clifford.append (s.terminalRead_clifford.append s.correction_clifford)

/-- After the terminal Hadamards, use the frame word to remove all old
extraction errors and restore the old bank operator, with a common record. -/
theorem correct_slices (φ : Ket (s.old.sum s.fresh).Wire) (ψ : Ket s.old.Wire) (amp : Ket s.fresh.Wire)
    (branches : ∀ r, slice φ r = word s.outputAxes r
      (amp r • conjugatedBanks [] s.steps ψ)) :
    run s.correction φ = tensor (execute s.steps ψ) amp := by
  have branch (r : s.fresh.Wire → Bool) :
      slice (run s.correction φ) r = amp r • execute s.steps ψ := by
    rw [correction,run_append]
    change Spectator.slice (run _ _) r = _
    rw [Spectator.parallel_slice]
    change run s.endData (slice _ r) = _
    rw [restore _ _ _ branches,← linearRun_apply,map_smul,linearRun_apply]
    exact congrArg (amp r • ·) (restore_basis s.steps [] ψ)
  funext z
  have h := congrFun (branch (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  simpa only [slice,eq,Pi.smul_apply,smul_eq_mul,tensor,mul_comm (amp _)] using h

/-- Hidden Fourier transitions are hoisted immediately after the active
banks, before terminal readout, the inverse frame, and the ending data mask. -/
theorem exit_slices (input : Ket (s.old.sum s.fresh).Wire) (ψ : Ket s.old.Wire) (amp : Ket s.fresh.Wire)
    (branches : ∀ r, slice (run s.terminalRead (execute s.scheduledSteps input)) r =
      word s.outputAxes r (amp r • conjugatedBanks [] s.steps ψ)) :
    run s.exitCircuit (execute s.namedSteps input) = tensor (execute s.steps ψ) amp := by
  rw [exitCircuit,run_append,← hoist_named,scheduledExit,run_append]
  exact s.correct_slices _ ψ amp branches

end
end DepthReduction.Paper.Composition.RoundState
