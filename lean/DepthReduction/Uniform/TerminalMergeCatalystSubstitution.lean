module

public import DepthReduction.Uniform.TerminalMergeCanonicalKappa

/-! # Replace the chosen catalyst on its clean input with independent work -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Manuscript.Pair CatalystSplitting

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Exchange the two private workspace blocks while retaining the catalyst. -/
def swapCatalystWorkspace (L A B : Type) : (L ⊕ A) ⊕ B ≃ (L ⊕ B) ⊕ A :=
  (Equiv.sumAssoc L A B).trans ((Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A B)).trans (Equiv.sumAssoc L B A).symm)

private theorem swapCatalystWorkspace_clean {L A B : Type} [Fintype A] [Fintype B] (ψ : Ket L) :
    relabel (swapCatalystWorkspace L A B) (cleanInput (A := B) (cleanInput (A := A) ψ)) =
      cleanInput (A := A) (cleanInput (A := B) ψ) := by
  funext x
  change (if ∀ b : B, x (.inl (.inr b)) = false then
      (if ∀ a : A, x (.inr a) = false then ψ (fun l => x (.inl (.inl l))) else 0) else 0) =
    (if ∀ a : A, x (.inr a) = false then
      (if ∀ b : B, x (.inl (.inr b)) = false then ψ (fun l => x (.inl (.inl l))) else 0) else 0)
  split_ifs <;> rfl

/-- With both workspace blocks initially zero, running the original
preparation or the canonical template gives exactly the same enlarged ket.
The original and canonical blocks are both zero at the end. -/
theorem canonicalKappa_clean_substitution (k : ℕ) (chosen : KappaPrep (k+1)) :
    let L := Reg (k+1)
    let A := chosen.Anc
    let B := CanonicalKappaAnc k
    let input := cleanInput (A := A) (cleanInput (A := B) (NativeBank.basis fun _ : L => false))
    let canonical := parallel (canonicalKappaProgram k) ([] : Program A)
    let chosenPlaced := (parallel chosen.prog ([] : Program B)).map (Layer.rename (swapCatalystWorkspace L A B).toEmbedding)
    run canonical input = run chosenPlaced input ∧ run canonical input =
      cleanInput (A := A) (cleanInput (A := B) (kappa (k+1))) := by
  dsimp only
  rw [logical_action,canonicalKappaProgram_exact]
  refine ⟨?_,rfl⟩
  symm
  rw [← swapCatalystWorkspace_clean (A := chosen.Anc) (B := CanonicalKappaAnc k)
    (NativeBank.basis fun _ : Reg (k+1) => false),rename_run,logical_action,chosen.exact,swapCatalystWorkspace_clean]

end

end DepthReduction.Uniform.TerminalMergeReceiver
