module

public import DepthReduction.Spectator

/-! # Clean simulation with a physical reference register -/

@[expose] public section
namespace DepthReduction.Circuit
noncomputable section
variable {L A R : Type} [Fintype A] [Fintype R] [DecidableEq L] [DecidableEq A] [DecidableEq R]

/-- Prepare zero work alongside the logical half of a joint data/reference ket.
The simulated gates see the data and work as their first register. -/
def cleanJoint (ψ : Ket (L ⊕ R)) (w : (L ⊕ A) ⊕ R → Bool) : ℂ :=
  cleanInput (Spectator.slice ψ (w ∘ Sum.inr)) (w ∘ Sum.inl)

omit [Fintype R] [DecidableEq L] [DecidableEq A] [DecidableEq R] in
private theorem cleanJoint_slice (ψ : Ket (L ⊕ R)) (r : R → Bool) :
    Spectator.slice (cleanJoint (A := A) ψ) r = cleanInput (Spectator.slice ψ r) := by
  rfl

/-- Tensoring the native source and simulator circuits with an idle reference
preserves the single global phase, on every joint input amplitude function. -/
theorem Clean.parallel_reference {c : Program (L ⊕ A)} {p : Program L} (h : Clean c (run p)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (L ⊕ R),
      run (parallel c ([] : Program R)) (cleanJoint ψ) =
        z • cleanJoint (A := A) (run (parallel p ([] : Program R)) ψ) := by
  obtain ⟨z,norm,action⟩ := h
  refine ⟨z,norm,?_⟩
  intro ψ; funext w
  let a := w ∘ Sum.inl
  let r := w ∘ Sum.inr
  have recover : Sum.elim a r = w := by funext q; cases q <;> rfl
  have step := congrFun (Spectator.parallel_slice c (cleanJoint (A := A) ψ) r) a
  change run _ _ (Sum.elim a r) = run c (Spectator.slice _ r) a at step
  rw [recover,cleanJoint_slice,action] at step
  have src := Spectator.parallel_slice p ψ r
  change _ = z * cleanInput (Spectator.slice (run (parallel p ([] : Program R)) ψ) r) a
  rw [src]; exact step

end
end DepthReduction.Circuit
