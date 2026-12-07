module

public import DepthReduction.PaperCompiled
public import DepthReduction.Efficient.CliffordTurn
public import DepthReduction.Efficient.CubicStage

/-! # Terminal bank chains separated by arbitrary Clifford programs

Generalizes `TerminalChain.Step` from single-layer `HadamardOnly` boundaries
to arbitrary multi-layer Clifford boundary programs `IsClifford boundary`.
-/

@[expose] public section

namespace DepthReduction.Efficient

open Bank Circuit Paper.Composition
open GeneralClifford (IsClifford)

/-- A sign bank followed by an arbitrary native Clifford boundary program. -/
structure CliffordStep (W : Type*) [DecidableEq W] where
  bank : Poly W
  boundary : Program W
  boundary_clifford : IsClifford boundary

namespace CliffordStep

variable {W : Type*} [DecidableEq W]

/-- Embed a single-layer Hadamard terminal step into a `CliffordStep`. -/
def ofTerminal (st : TerminalChain.Step W) (h : st.HadamardOnly) : CliffordStep W where
  bank := st.bank
  boundary := [st.boundary]
  boundary_clifford := by
    intro l hl g hg i bad
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨w, rfl⟩ := h g hg
    cases bad

theorem boundary_inverse_clifford (st : CliffordStep W) :
    IsClifford (Inverse.program st.boundary) :=
  Turn.inverse_clifford st.boundary st.boundary_clifford

end CliffordStep

namespace CliffordChain

variable {W I J : Type} [DecidableEq W] [DecidableEq I] [DecidableEq J]

noncomputable def action (st : CliffordStep W) (ψ : Ket W) : Ket W :=
  Circuit.run st.boundary (NativeBank.action st.bank ψ)

noncomputable def execute (steps : List (CliffordStep W)) (ψ : Ket W) : Ket W :=
  steps.foldl (fun v st => action st v) ψ

noncomputable def undoAction (st : CliffordStep W) (ψ : Ket W) : Ket W :=
  NativeBank.action st.bank (Circuit.run (Inverse.program st.boundary) ψ)

noncomputable def executeUndo : List (CliffordStep W) → Ket W → Ket W
  | [], ψ => ψ
  | st :: ss, ψ => undoAction st (executeUndo ss ψ)

theorem executeUndo_cancel (ss : List (CliffordStep W)) (ψ : Ket W) :
    executeUndo ss (execute ss ψ) = ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change undoAction st (executeUndo ss (execute ss (action st ψ))) = ψ
    rw [ih, undoAction, action, Inverse.cancel]
    funext x
    cases h : Bank.eval st.bank x <;> simp [NativeBank.action, h, Slots.phase]

noncomputable abbrev banks (r : Register) (ss : List (CliffordStep r.Wire)) : Active :=
  { r with op := execute ss }

def renameStep (e : I ≃ J) (st : CliffordStep I) : CliffordStep J where
  bank := st.bank.map (List.map e)
  boundary := st.boundary.map (Layer.rename e.toEmbedding)
  boundary_clifford := CubicStage.map_clifford e.toEmbedding st.boundary_clifford

omit [DecidableEq I] [DecidableEq J] in
private theorem rename_phase (e : I ≃ J) (p : Poly I) (x : J → Bool) :
    Bank.eval (p.map (List.map e)) x = Bank.eval p (x ∘ e) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (Bank.eval (p.map (List.map e)) x) = xor _ (Bank.eval p _)
    rw [ih]
    simp [List.all_map]

theorem rename_step_action (e : I ≃ J) (st : CliffordStep I) (ψ : Ket I) :
    action (renameStep e st) (relabel e ψ) = relabel e (action st ψ) := by
  have diagonal : NativeBank.action (renameStep e st).bank (relabel e ψ) =
      relabel e (NativeBank.action st.bank ψ) := by
    funext x
    simp [NativeBank.action, relabel, renameStep, rename_phase]
  rw [action, diagonal]
  exact rename_run e st.boundary _

theorem rename_execute (e : I ≃ J) (ss : List (CliffordStep I)) (ψ : Ket I) :
    execute (ss.map (renameStep e)) (relabel e ψ) = relabel e (execute ss ψ) := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (action (renameStep e st) (relabel e ψ)) = _
    rw [rename_step_action, ih]
    rfl

def retain (v : Register) (st : CliffordStep I) : CliffordStep (I ⊕ v.Wire) where
  bank := st.bank.map (List.map Sum.inl)
  boundary := Circuit.parallel st.boundary ([] : Program v.Wire)
  boundary_clifford :=
    CubicStage.clifford_parallel st.boundary [] st.boundary_clifford (by simp [IsClifford])

omit [DecidableEq I] in
private theorem retained_phase (v : Register) (p : Poly I) (x : I ⊕ v.Wire → Bool) :
    Bank.eval (p.map (List.map Sum.inl)) x = Bank.eval p (x ∘ Sum.inl) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change xor _ (Bank.eval (p.map (List.map Sum.inl)) x) = xor _ (Bank.eval p _)
    rw [ih]
    simp [List.all_map]

theorem retained_step (v : Register) (st : CliffordStep I) (ψ : Ket I) (η : Ket v.Wire) :
    action (retain v st) (tensor ψ η) = tensor (action st ψ) η := by
  have phase : NativeBank.action (retain v st).bank (tensor ψ η) =
      tensor (NativeBank.action st.bank ψ) η := by
    funext x
    simp only [retain, NativeBank.action, tensor, retained_phase, mul_assoc]
  rw [action, phase]
  change Circuit.run (Circuit.parallel st.boundary ([] : Program v.Wire)) _ = _
  rw [parallel_run, run_nil]
  rfl

theorem retained_action (v : Register) (ss : List (CliffordStep I)) (ψ : Ket I) (η : Ket v.Wire) :
    execute (ss.map (retain v)) (tensor ψ η) = tensor (execute ss ψ) η := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons st ss ih =>
    change execute _ (action (retain v st) (tensor ψ η)) = _
    rw [retained_step, ih]
    rfl

theorem ofTerminal_action (st : TerminalChain.Step W) (h : st.HadamardOnly) (ψ : Ket W) :
    action (CliffordStep.ofTerminal st h) ψ = TerminalChain.action st ψ := rfl

end CliffordChain
end DepthReduction.Efficient
