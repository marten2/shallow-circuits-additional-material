module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalModel
public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalAction

/-! # Exact controlled swap from the native cubic phase bank and two link clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Manuscript.Pair Efficient ControlledSwap TerminalInput Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Controlled

variable {C D : Type} [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D]

/-- Every row before the final target is quadratic with exact degree two. -/
theorem controlledSwapRows_quadratic (controls : D → List C) (d : D)
    (t : List (C ⊕ D)) (ht : t ∈ ControlledSwap.rows controls d) : t.length = 2 := by
  simp only [ControlledSwap.rows,Bank.mul,Bank.lit,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_map,List.mem_map] at ht
  obtain ⟨a,_,rfl⟩ := ht
  rfl

/-- Precomposition of the two links and their middle write is the local
parity-controlled swap. This identity is independent of the write compiler. -/
theorem controlledSwap_word_sandwich (controls : D → List C) (x : ControlledSwap.Raw C D → Bool) :
    ControlledSwap.toggle (CoherentWrite.move (CoherentWrite.values (ControlledSwap.rows controls))
      CoherentWrite.controls (ControlledSwap.toggle x)) = ControlledSwap.moved controls x := by
  let y := CoherentWrite.move (CoherentWrite.values (ControlledSwap.rows controls))
    CoherentWrite.controls (ControlledSwap.toggle x)
  have right (j : D) : y (.inl (.inr j)) = xor (x (.inl (.inr j))) (x (.inr j)) := rfl
  have left (j : D) : y (.inr j) =
      xor (x (.inr j)) (xor (x (.inl (.inr j))) (x (.inr j)) && ControlledSwap.fire controls x j) := by
    simp [y, CoherentWrite.move, CoherentWrite.controls, CoherentWrite.values,
      ControlledSwap.rows_exact, ControlledSwap.toggle, ControlledSwap.fire, Function.comp_def]
  funext q
  rcases q with (c | j) | j
  · rfl
  · change xor (y (.inl (.inr j))) (y (.inr j)) =
      (if ControlledSwap.fire controls x j then x (.inr j) else x (.inl (.inr j)))
    rw [right, left]
    cases ControlledSwap.fire controls x j <;> cases x (.inl (.inr j)) <;> cases x (.inr j) <;> rfl
  · change y (.inr j) =
      (if ControlledSwap.fire controls x j then x (.inl (.inr j)) else x (.inr j))
    rw [left]
    cases ControlledSwap.fire controls x j <;> cases x (.inl (.inr j)) <;> cases x (.inr j) <;> rfl

private theorem placedWord_comp {A B : Type} (e : A ↪ B) (U V : (A → Bool) → (A → Bool))
    (x : B → Bool) :
    glue e (U (glue e (V (x ∘ e)) x ∘ e)) (glue e (V (x ∘ e)) x) =
      glue e (U (V (x ∘ e))) x := by
  have reads : glue e (V (x ∘ e)) x ∘ e = V (x ∘ e) := by
    funext a
    exact glue_e e _ _ a
  rw [reads]
  funext w
  by_cases on : w ∈ Set.range e
  · obtain ⟨a,rfl⟩ := on
    rw [glue_e,glue_e]
  · rw [glue_out _ _ _ _ on,glue_out _ _ _ _ on,glue_out _ _ _ _ on]

theorem placedControlledLinks_action {n : ℕ} (e : ControlledSwap.Raw C D ↪ Fin n)
    (ψ : Ket (Fin n)) :
    run (placeProg e [ControlledSwap.links]) ψ =
      fun x => ψ (glue e (ControlledSwap.toggle (x ∘ e)) x) := by
  funext x
  rw [placeProg_apply, ControlledSwap.links_action]

/-- The diagonal phase implementation, bracketed by the two actual
link operations, acts by the parity-controlled swap on arbitrary ambient
kets. The entire middle is specified by its emitted occurrence bank. -/
theorem controlledSwap_cubic_sandwich {n : ℕ} (controls : D → List C)
    (e : ControlledSwap.Raw C D ↪ Fin n)
    (p : Poly (Fin n))
    (perm : p.Perm (rename e
      (CoherentWrite.polynomial (ControlledSwap.rows controls) CoherentWrite.controls)))
    (link : Program (Fin n))
    (linkAction : ∀ φ, run link φ = run (placeProg e [ControlledSwap.links]) φ)
    (ψ : Ket (Fin n)) :
    let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
    let h := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
    run link (run [h] (NativeBank.action p (run [h] (run link ψ)))) =
      fun x => ψ (glue e (ControlledSwap.moved controls (x ∘ e)) x) := by
  dsimp only
  rw [linkAction ψ,
    numberedCoherentWrite_action (ControlledSwap.rows controls) e
      (controlledSwapRows_quadratic controls) p perm,
    linkAction, placedControlledLinks_action, placedControlledLinks_action]
  funext x
  rw [placedWord_comp]
  let middle := CoherentWrite.move (CoherentWrite.values (ControlledSwap.rows controls)) CoherentWrite.controls
  change ψ (glue e (ControlledSwap.toggle
    (glue e ((middle ∘ ControlledSwap.toggle) (x ∘ e)) x ∘ e))
      (glue e ((middle ∘ ControlledSwap.toggle) (x ∘ e)) x)) = _
  rw [placedWord_comp e ControlledSwap.toggle (middle ∘ ControlledSwap.toggle)]
  exact congrArg (fun z => ψ (glue e z x)) (controlledSwap_word_sandwich controls (x ∘ e))

/-- The controlled swap keeps a fresh zero slice clean across both links
and the native middle write, even when the input wires are entangled. -/
theorem cleanControlledSwap_sandwich {n : ℕ} {S : Type} [DecidableEq S] [Fintype S]
    (controls : D → List C) (e : ControlledSwap.Raw C D ↪ Fin n) (p : Poly (Fin n))
    (perm : p.Perm (rename e
      (CoherentWrite.polynomial (ControlledSwap.rows controls) CoherentWrite.controls)))
    (link : Program (Fin n))
    (linkAction : ∀ φ, run link φ = run (placeProg e [ControlledSwap.links]) φ)
    (write : Program (Fin n ⊕ S))
    (writeAction : ∀ φ : Ket (Fin n),
      let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
      let h := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
      run write (cleanInput φ) = cleanInput (run [h] (NativeBank.action p (run [h] φ))))
    (ψ : Ket (Fin n)) :
    run (parallel link [] ++ write ++ parallel link []) (cleanInput ψ) =
      cleanInput (fun x => ψ (glue e (ControlledSwap.moved controls (x ∘ e)) x)) := by
  rw [run_append,run_append,logical_action,writeAction,logical_action,
    controlledSwap_cubic_sandwich controls e p perm link linkAction]

end Controlled

end

end DepthReduction.Uniform.TerminalMergeReceiver
