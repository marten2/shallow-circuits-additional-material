module

public import DepthReduction.Reversible

/-! # Scheduling a live circuit with independent cleanup

Disjoint jobs may use arbitrary placements in the shared register. A
retired register is erased while the next job acts on the live register.
-/

@[expose] public section

namespace DepthReduction.Efficient.ScheduleGlues

open Circuit NativeBank

variable {A B W : Type*}

private theorem relabel_back (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext a
  simp [Function.comp_def]

variable [DecidableEq A] [DecidableEq B] [DecidableEq W]

/-- Run the two jobs in parallel at their current physical locations. -/
def overlap (e : W ≃ A ⊕ B) (p : Program A) (q : Program B) : Program W :=
  (parallel p q).map (Layer.rename e.symm.toEmbedding)

theorem overlap_depth (e : W ≃ A ⊕ B) (p : Program A) (q : Program B) :
    depth (overlap e p q) = max (depth p) (depth q) := by
  simpa only [overlap, depth, List.length_map] using parallel_depth p q

theorem overlap_exact (e : W ≃ A ⊕ B) (p : Program A) (q : Program B)
    (ψ : Ket A) (φ : Ket B) :
    run (overlap e p q) (relabel e.symm (tensor ψ φ)) =
      relabel e.symm (tensor (run p ψ) (run q φ)) := by
  rw [overlap, rename_run, parallel_run]

/-- The factorization may be stated in a new wire order after the prefix. -/
theorem after_factorized (e : W ≃ A ⊕ B) (prior : Program W)
    (p : Program A) (q : Program B) (input : Ket W) (ψ : Ket A) (φ : Ket B)
    (factor : relabel e (run prior input) = tensor ψ φ) :
    run (prior ++ overlap e p q) input =
      relabel e.symm (tensor (run p ψ) (run q φ)) := by
  have ready := congrArg (relabel e.symm) factor
  rw [relabel_back] at ready
  rw [run_append, ready, overlap_exact]

/-- When the next job is at least as long as cleanup, cleanup adds no clocks. -/
theorem hidden_cleanup_depth (e : W ≃ A ⊕ B) (p : Program A) (q : Program B)
    (h : depth q ≤ depth p) : depth (overlap e p q) = depth p := by
  rw [overlap_depth, max_eq_left h]

variable [Fintype B]

/-- A clean continuation admits the retired zero wires in the same layout. -/
theorem overlap_cleanup_exact (e : W ≃ A ⊕ B) (p : Program A) (q : Program B)
    (ψ : Ket A) (φ : Ket B) (clear : run q φ = basis (fun _ => false)) :
    run (overlap e p q) (relabel e.symm (tensor ψ φ)) =
      relabel e.symm (cleanInput (run p ψ)) := by
  rw [overlap_exact, clear, clean_tensor]

theorem after_cleanup (e : W ≃ A ⊕ B) (prior : Program W)
    (p : Program A) (q : Program B) (input : Ket W) (ψ : Ket A) (φ : Ket B)
    (factor : relabel e (run prior input) = tensor ψ φ)
    (clear : run q φ = basis (fun _ => false)) :
    run (prior ++ overlap e p q) input = relabel e.symm (cleanInput (run p ψ)) := by
  rw [after_factorized e prior p q input ψ φ factor, clear, clean_tensor]

section Preparation

open scoped Classical

omit [Fintype B] in
/-- Two zero-input resource preparations run in the same clock interval. -/
theorem both_prepared (e : W ≃ A ⊕ B) (p : Program A) (q : Program B) :
    run (overlap e p q) (basis (fun _ => false)) =
      relabel e.symm (tensor (run p (basis (fun _ => false))) (run q (basis (fun _ => false)))) := by
  rw [← overlap_exact]
  congr 1
  rw [← tensor_basis]
  funext x
  have h : x ∘ e.symm = (fun _ => false) ↔
      x = (fun _ => false) := by
    simp only [funext_iff, Function.comp_apply]
    constructor
    · intro hx w
      simpa only [Equiv.symm_apply_apply] using
        hx (e w)
    · intro hx w
      exact hx (e.symm w)
  simp [relabel, basis, h]

omit [Fintype B] in
theorem prepare_beside {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (e : W ≃ A ⊕ (X ⊕ Y)) (p : Program X) (q : Program Y) (ψ : Ket A) :
    run (overlap e [] (parallel p q)) (relabel e.symm (cleanInput ψ)) =
        relabel e.symm (tensor ψ (tensor (run p (basis (fun _ => false)))
          (run q (basis (fun _ => false))))) ∧
      depth (overlap e [] (parallel p q)) = max (depth p) (depth q) := by
  have zero : basis (fun _ : X ⊕ Y => false) =
      tensor (basis (fun _ => false)) (basis (fun _ => false)) := by
    rw [← tensor_basis]
    congr 1
    funext j
    cases j <;> rfl
  refine ⟨?_,?_⟩
  · rw [clean_tensor, overlap_exact, run_nil, zero, parallel_run]
  · rw [overlap_depth, parallel_depth]
    simp [depth]

end Preparation

section Swap

variable [Fintype A]

/-- A physical swap can occupy the live side of the same cleanup interval. -/
theorem swap_and_cleanup (e : W ≃ (A ⊕ A) ⊕ B) (q : Program B)
    (ψ : Ket (A ⊕ A)) (record : Ket B) (clear : run q record = basis (fun _ => false)) :
    run (overlap e Reversible.swapRegisters q) (relabel e.symm (tensor ψ record)) =
        relabel e.symm (cleanInput (ψ ∘ Reversible.swapWord)) ∧
      depth (overlap e Reversible.swapRegisters q) = max 3 (depth q) := by
  have swap : run Reversible.swapRegisters ψ = ψ ∘ Reversible.swapWord :=
    funext (Reversible.swap_action ψ)
  exact ⟨by rw [overlap_cleanup_exact _ _ _ _ _ clear, swap], overlap_depth _ _ _⟩

end Swap

section Total

variable {M N R S : Type*} [DecidableEq M] [DecidableEq N] [DecidableEq R] [DecidableEq S]

/-- Assemble the two relay intervals around the middle, keeping both cleanup
programs disjoint from the live jobs that follow their relays. -/
def schedule (first : W ≃ M ⊕ R) (last : W ≃ N ⊕ S)
    (prepare enter : Program W) (middle : Program M) (retireFirst : Program R)
    (leave : Program W) (finish : Program N) (retireLast : Program S) : Program W :=
  prepare ++ enter ++ overlap first middle retireFirst ++ leave ++ overlap last finish retireLast

theorem schedule_clocks (first : W ≃ M ⊕ R) (last : W ≃ N ⊕ S)
    (prepare enter : Program W) (middle : Program M) (retireFirst : Program R)
    (leave : Program W) (finish : Program N) (retireLast : Program S) :
    depth (schedule first last prepare enter middle retireFirst leave finish retireLast) =
      depth prepare + depth enter + max (depth middle) (depth retireFirst) + depth leave +
        max (depth finish) (depth retireLast) := by
  have h₁ := overlap_depth first middle retireFirst
  have h₂ := overlap_depth last finish retireLast
  simp only [schedule, depth, List.length_append] at *
  rw [h₁, h₂]

theorem schedule_depth (first : W ≃ M ⊕ R) (last : W ≃ N ⊕ S)
    (prepare enter : Program W) (middle : Program M) (retireFirst : Program R)
    (leave : Program W) (finish : Program N) (retireLast : Program S)
    (hp : depth prepare ≤ 36) (he : depth enter ≤ 7)
    (hm : depth middle ≤ 67) (hc : depth retireFirst ≤ 5)
    (hl : depth leave ≤ 7) (hf : depth finish ≤ 36) (hd : depth retireLast ≤ 5) :
    depth (schedule first last prepare enter middle retireFirst leave finish retireLast) ≤ 153 := by
  rw [schedule_clocks]
  omega

variable [Fintype R] [Fintype S]

theorem schedule_exact (first : W ≃ M ⊕ R) (last : W ≃ N ⊕ S)
    (prepare enter : Program W) (middle : Program M) (retireFirst : Program R)
    (leave : Program W) (finish : Program N) (retireLast : Program S)
    (input : Ket W) (ψ : Ket M) (r : Ket R) (φ : Ket N) (s : Ket S)
    (entry : relabel first (run enter (run prepare input)) = tensor ψ r)
    (exit : relabel last (run leave (relabel first.symm (cleanInput (run middle ψ)))) = tensor φ s)
    (firstClear : run retireFirst r = basis (fun _ => false))
    (lastClear : run retireLast s = basis (fun _ => false)) :
    run (schedule first last prepare enter middle retireFirst leave finish retireLast) input =
      relabel last.symm (cleanInput (run finish φ)) := by
  have firstExact := after_cleanup first (prepare ++ enter) middle retireFirst input ψ r
    (by simpa only [run_append] using entry) firstClear
  apply after_cleanup last _ _ _ _ φ s _ lastClear
  rw [run_append, firstExact, exit]

end Total

end DepthReduction.Efficient.ScheduleGlues
