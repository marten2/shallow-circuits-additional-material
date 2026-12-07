module

public import DepthReduction.Uniform.TerminalSource
public import DepthReduction.Spectator

/-! # Routing generated scatter clocks through terminal chains

The replacement uses the numbered origin records for each bank. The
monomial evaluation and boundary Hadamards are the original native
clocks. Composition uses the original nested private-wire layout. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalRouting

open Circuit TerminalSource TerminalChain

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Generate the two scatter boundaries on numbered blocks. The
middle native monomial program is retained in the same numbering. -/
def numberedBank {n m : ℕ} (bank : Bank.Poly W)
    (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m) :
    Program (Fin n ⊕ Fin m) :=
  let e := Equiv.sumCongr logical work
  let fan := generatedLayer (fun j => (NativeBank.origin bank (work.symm j)).map logical)
  let inner := (parallel ([] : Program W) (NativeBank.privateProgram bank)).map
    (Layer.rename e.toEmbedding)
  [fan] ++ inner ++ [fan]

/-- Place the generated bank back on the terminal compiler's own
private-wire type. -/
def routedBank {n m : ℕ} (bank : Bank.Poly W)
    (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m) :
    Program (W ⊕ NativeBank.Work bank) :=
  (numberedBank bank logical work).map
    (Layer.rename (Equiv.sumCongr logical work).symm.toEmbedding)

private theorem relabel_cancel {D E : Type} (e : D ≃ E) (ψ : Ket D) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext i
  exact congrArg x (e.symm_apply_apply i)

theorem routedBank_action {n m : ℕ} (bank : Bank.Poly W)
    (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m)
    (ψ : Ket (W ⊕ NativeBank.Work bank)) :
    run (routedBank bank logical work) ψ = run (NativeBank.compile bank) ψ := by
  let e := Equiv.sumCongr logical work
  have forward := generatedBank_action bank logical work ψ
  change run (numberedBank bank logical work) (relabel e ψ) = _ at forward
  calc
    _ = run (routedBank bank logical work) (relabel e.symm (relabel e ψ)) :=
      congrArg (run (routedBank bank logical work)) (relabel_cancel e ψ).symm
    _ = relabel e.symm (run (numberedBank bank logical work) (relabel e ψ)) :=
      rename_run e.symm _ _
    _ = _ := by rw [forward, relabel_cancel]

theorem routedBank_depth {n m : ℕ} (bank : Bank.Poly W)
    (logical : W ≃ Fin n) (work : NativeBank.Work bank ≃ Fin m) :
    depth (routedBank bank logical work) = depth (NativeBank.compile bank) := by
  simp [routedBank, numberedBank, nativeBank_scatter_boundaries, depth]

/-- The generated bank followed by the original outgoing boundary. -/
def routedTick {n m : ℕ} (st : Step W)
    (logical : W ≃ Fin n) (work : NativeBank.Work st.bank ≃ Fin m) :
    Program (W ⊕ NativeBank.Work st.bank) :=
  routedBank st.bank logical work ++ parallel [st.boundary] []

theorem routedTick_action {n m : ℕ} (st : Step W)
    (logical : W ≃ Fin n) (work : NativeBank.Work st.bank ≃ Fin m)
    (ψ : Ket (W ⊕ NativeBank.Work st.bank)) :
    run (routedTick st logical work) ψ = run (TerminalChain.tick st) ψ := by
  simp only [routedTick, TerminalChain.tick, run_append, routedBank_action]

theorem routedTick_depth {n m : ℕ} (st : Step W)
    (logical : W ≃ Fin n) (work : NativeBank.Work st.bank ≃ Fin m) :
    depth (routedTick st logical work) = depth (TerminalChain.tick st) := by
  have append_depth (p q : Program (W ⊕ NativeBank.Work st.bank)) :
      depth (p++q) = depth p+depth q := List.length_append
  simp only [routedTick, TerminalChain.tick, append_depth, routedBank_depth]

section Shared

variable {D A B : Type} [Fintype A] [Fintype B] [DecidableEq D] [DecidableEq A] [DecidableEq B]

private theorem rename_action_eq {V X : Type} [DecidableEq V] [DecidableEq X] (e : V ≃ X)
    {p q : Program V} (same : ∀ ψ, run p ψ = run q ψ) (ψ : Ket X) :
    run (p.map (Layer.rename e.toEmbedding)) ψ =
      run (q.map (Layer.rename e.toEmbedding)) ψ := by
  have carry : relabel e (relabel e.symm ψ) = ψ := by
    simpa only [Equiv.symm_symm] using relabel_cancel e.symm ψ
  rw [← carry, rename_run, rename_run, same]

omit [Fintype A] in
private theorem appendWork_action_eq {p q : Program (D ⊕ A)}
    (same : ∀ ψ, run p ψ = run q ψ) (ψ : Ket (D ⊕ (A ⊕ B))) :
    run (appendWork p) ψ = run (appendWork q) ψ := by
  unfold appendWork
  apply rename_action_eq
  intro ξ
  funext x
  have slices :
      Spectator.slice (run (parallel p ([] : Program B)) ξ) (x ∘ Sum.inr) =
      Spectator.slice (run (parallel q ([] : Program B)) ξ) (x ∘ Sum.inr) := by
    rw [Spectator.parallel_slice, Spectator.parallel_slice, same]
  have split : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  simpa only [Spectator.slice, split] using congrFun slices (x ∘ Sum.inl)

private theorem onSharedData_action_eq {p p' : Program (D ⊕ A)} {q q' : Program (D ⊕ B)}
    (left : ∀ ψ, run p ψ = run p' ψ) (right : ∀ ψ, run q ψ = run q' ψ)
    (ψ : Ket (D ⊕ (A ⊕ B))) :
    run (onSharedData p q) ψ = run (onSharedData p' q') ψ := by
  simp only [onSharedData, run_append]
  rw [appendWork_action_eq left]
  exact rename_action_eq swapWork (appendWork_action_eq right) _

end Shared

/-- Use the caller's logical and private block numberings. At each
recursive step the compiler's own shared-data placement determines
which physical wires are private to the bank. -/
def routedCompile {n : ℕ} (logical : W ≃ Fin n)
    (work : ∀ bank : Bank.Poly W, NativeBank.Work bank ≃ Fin (Fintype.card (NativeBank.Work bank))) :
    (ss : List (Step W)) → Program (W ⊕ Aux ss)
  | [] => []
  | st :: ss => onSharedData (routedTick st logical (work st.bank)) (routedCompile logical work ss)

/-- The full recursive placement agrees on all ambient inputs,
including entangled logical and private registers. -/
theorem routedCompile_action {n : ℕ} (logical : W ≃ Fin n)
    (work : ∀ bank : Bank.Poly W, NativeBank.Work bank ≃ Fin (Fintype.card (NativeBank.Work bank)))
    (ss : List (Step W)) (ψ : Ket (W ⊕ Aux ss)) :
    run (routedCompile logical work ss) ψ = run (TerminalChain.compile ss) ψ := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    change run (onSharedData (routedTick st logical (work st.bank)) (routedCompile logical work ss)) ψ =
      run (onSharedData (TerminalChain.tick st) (TerminalChain.compile ss)) ψ
    exact onSharedData_action_eq (routedTick_action st logical (work st.bank)) ih ψ

theorem routedCompile_depth {n : ℕ} (logical : W ≃ Fin n)
    (work : ∀ bank : Bank.Poly W, NativeBank.Work bank ≃ Fin (Fintype.card (NativeBank.Work bank)))
    (ss : List (Step W)) :
    depth (routedCompile logical work ss) = depth (TerminalChain.compile ss) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    change depth (onSharedData (routedTick st logical (work st.bank)) (routedCompile logical work ss)) =
      depth (onSharedData (TerminalChain.tick st) (TerminalChain.compile ss))
    rw [onSharedData_depth, onSharedData_depth, routedTick_depth, ih]

/-- The routed terminal chain inherits the original clean semantics. -/
theorem routedCompile_clean {n : ℕ} (logical : W ≃ Fin n)
    (work : ∀ bank : Bank.Poly W, NativeBank.Work bank ≃ Fin (Fintype.card (NativeBank.Work bank)))
    (ss : List (Step W)) (ψ : Ket W) :
    run (routedCompile logical work ss) (cleanInput ψ) = cleanInput (execute ss ψ) :=
  (routedCompile_action logical work ss _).trans (TerminalChain.exact_action ss ψ)

end

end DepthReduction.Uniform.TerminalRouting
