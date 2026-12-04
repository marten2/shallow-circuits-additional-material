module

public import DepthReduction.HiddenCutLayer
public import DepthReduction.RoundComposition
public import DepthReduction.BankLocality

/-! # Hoisting scheduled Hadamards off the active bank support -/

@[expose] public section
namespace DepthReduction.Circuit.HiddenCuts
open TerminalChain NativeBank Spectator
open DepthReduction.Paper.Composition

variable {I : Type} [DecidableEq I] (v : Register)

/-- Execute each bank on active coordinates and schedule its missing H gates
on the finite spectator register. -/
noncomputable def scheduled (cut : ℕ → v.Wire → Bool) :
    ℕ → List (Step I) → List (Step (I ⊕ v.Wire))
  | _, [] => []
  | j, st::ss =>
    ⟨(retain v st).bank,parallelLayer st.boundary (boundary (cut j))⟩ :: scheduled cut (j+1) ss

omit [DecidableEq I] in
private theorem liftBank {p : Bank.Poly I} (ψ : Ket I) (η : Ket v.Wire) :
    NativeBank.action (p.map (List.map Sum.inl)) (tensor ψ η) = tensor (NativeBank.action p ψ) η := by
  funext x
  have h : Bank.eval (p.map (List.map Sum.inl)) x = Bank.eval p (x ∘ Sum.inl) := by
    induction p with
    | nil => rfl
    | cons t p ih =>
      change xor _ (Bank.eval (p.map (List.map Sum.inl)) x) = xor _ (Bank.eval p _)
      rw [ih]; simp [List.all_map]
  simp [NativeBank.action,tensor,h,mul_assoc]

theorem scheduled_product (cut : ℕ → v.Wire → Bool) (j : ℕ) (ss : List (Step I)) (ψ : Ket I) (η : Ket v.Wire) :
    execute (scheduled v cut j ss) (tensor ψ η) = tensor (execute ss ψ) (run (ticks cut j ss.length) η) := by
  induction ss generalizing j ψ η with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (run (parallel [st.boundary] [boundary (cut j)])
      (NativeBank.action _ (tensor ψ η))) = _
    rw [show NativeBank.action (retain v st).bank (tensor ψ η) = _ from liftBank v ψ η,
      parallel_run,ih]
    rfl

/-- The equality holds for every joint state of the active and spectator
registers, including states entangled across the split. -/
theorem hoist (cut : ℕ → v.Wire → Bool) (unique : ∀ w i j, cut i w → cut j w → i=j)
    (j : ℕ) (ss : List (Step I)) (ψ : Ket (I ⊕ v.Wire)) :
    execute (scheduled v cut j ss) ψ =
      run (parallel ([] : Program I) [collect cut unique j ss.length]) (execute (ss.map (retain v)) ψ) := by
  classical
  have split : ψ = ∑ b : v.Wire → Bool, tensor (slice ψ b) (basis b) := by
    funext x
    have recover : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
    simp [Finset.sum_apply,tensor,basis,slice,mul_ite,recover]
  rw [← executeLinear_apply,← executeLinear_apply,← linearRun_apply,split,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [executeLinear_apply,executeLinear_apply,linearRun_apply,scheduled_product,
    retained_action,parallel_run,run_nil,collect_exact]

end DepthReduction.Circuit.HiddenCuts

namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.HiddenCuts Circuit.TerminalChain Pairing.RoundLayout
noncomputable section

/-- Read the scheduled Fourier cut of a hidden physical wire. Retained data
and scratch keep their original basis throughout the active computation. -/
def cutAt (s : RoundState) (j : ℕ) (w : (s.old.sum s.fresh).Wire) : Bool :=
  match w with
  | .inr (.inl a) => Pairing.nextCut j a.val
  | _ => false

def hiddenCut (s : RoundState) (j : ℕ) (w : s.advance.spectators.Wire) : Bool := cutAt s j w.val

/-- The finite split preserves both the active and hidden cut predicates. -/
theorem cutAt_active (s : RoundState) (j : ℕ) (w : s.advance.chain.Register) :
    s.cutAt j (s.layout (.inl w)) = s.advance.chain.cut j w.val := rfl

theorem cutAt_spectator (s : RoundState) (j : ℕ) (w : s.advance.spectators.Wire) :
    s.cutAt j (s.layout (.inr w)) = s.hiddenCut j w := rfl

theorem hiddenCut_unique (s : RoundState) (w : s.advance.spectators.Wire) (i j : ℕ)
    (hi : hiddenCut s i w) (hj : hiddenCut s j w) : i = j := by
  obtain ⟨w,hw⟩ := w
  rcases w with old|named|work
  · cases hi
  · exact Pairing.nextCut_unique hi hj
  · cases hi

/-- All scheduled active and hidden cuts in the physical names of this round. -/
def scheduledSteps (s : RoundState) : List (Step (s.old.sum s.fresh).Wire) :=
  (scheduled s.advance.spectators (hiddenCut s) 1 s.advance.chain.steps).map (renameStep s.layout)

/-- Hoisted hidden Hadamards on their actual named wires. -/
def hiddenLayer (s : RoundState) : Layer (s.old.sum s.fresh).Wire :=
  (parallelLayer (idle : Layer s.advance.chain.Register)
    (collect (hiddenCut s) (hiddenCut_unique s) 1 s.advance.chain.steps.length)).rename s.layout.toEmbedding

theorem hiddenLayer_clifford (s : RoundState) : CliffordProgram [hiddenLayer s] := by
  apply CliffordProgram.rename (p := [parallelLayer (idle : Layer s.advance.chain.Register)
    (collect (hiddenCut s) (hiddenCut_unique s) 1 s.advance.chain.steps.length)]) _ s.layout.toEmbedding
  intro l hl g hg
  obtain rfl := List.mem_singleton.mp hl
  simp only [parallelLayer,idle,Layer.rename,List.map_nil,List.nil_append] at hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨w,rfl⟩ := only_H s.hiddenCut s.hiddenCut_unique 1 s.advance.chain.steps.length hu
  rfl

/-- Equality on arbitrary joint states. A single Clifford clock in the
output exterior supplies every transition on omitted readout wires. -/
theorem hoist_named (s : RoundState) (ψ : Ket (s.old.sum s.fresh).Wire) :
    execute s.scheduledSteps ψ = run [s.hiddenLayer] (execute s.namedSteps ψ) := by
  let φ := relabel s.layout.symm ψ
  have cancel : relabel s.layout φ = ψ := by
    funext y; apply congrArg ψ; funext i; simp [Function.comp_def]
  rw [←cancel]
  change execute ((_ : List (Step s.advance.old.Wire)).map (renameStep s.layout)) (relabel s.layout φ) = _
  rw [rename_execute,s.named_execute]
  let layer := parallelLayer (idle : Layer s.advance.chain.Register)
    (collect (hiddenCut s) (hiddenCut_unique s) 1 s.advance.chain.steps.length)
  change _ = run (([layer] : Program s.advance.old.Wire).map (Layer.rename s.layout.toEmbedding))
    (relabel s.layout (execute s.advance.steps φ))
  rw [rename_run]
  exact congrArg (relabel s.layout)
    (hoist s.advance.spectators (hiddenCut s) (hiddenCut_unique s) 1 s.advance.chain.steps φ)

/-- Insert the hidden clock into the output Clifford of a physical round
whose contraction was proved with every named readout present. -/
def Physical.ofScheduled (s : RoundState) (prepare : Program s.fresh.Wire)
    (enter leave : Program (s.old.sum s.fresh).Wire) (records : Ket s.fresh.Wire)
    (hEnter : CliffordProgram enter) (hLeave : CliffordProgram leave)
    (correct : ∀ ψ, run leave (execute s.scheduledSteps (run enter
      (tensor ψ (run prepare (NativeBank.basis fun _ => false))))) = tensor (execute s.steps ψ) records) :
    Physical s where
  prepare := prepare
  enter := enter
  leave := [s.hiddenLayer] ++ leave
  records := records
  contract ψ := by
    rw [run_append,← hoist_named]
    exact correct ψ
  enterClifford := hEnter
  leaveClifford := s.hiddenLayer_clifford.append hLeave

end
end DepthReduction.Paper.Composition.RoundState
