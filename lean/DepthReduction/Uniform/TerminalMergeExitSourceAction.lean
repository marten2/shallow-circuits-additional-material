module

public import DepthReduction.Uniform.TerminalMergeRuntimeGraphPhaseAction
public import DepthReduction.Uniform.TerminalMergeExitCompile

/-! # Exact and clean action of the numbered exit blocks -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit ExitTransfer Manuscript

noncomputable section

/-- Duplicate wires, one incidence slot per ordered pair, and one phase
scratch wire per retained edge occurrence. -/
abbrev SourceWork (w m : ℕ) := Fin w ⊕ (Fin (w*w) ⊕ Fin m)

def sourceFrame (w m : ℕ) : Fin w ⊕ SourceWork w m ≃ Fin (LinearExitCircuit.width w+m) :=
  (Equiv.sumAssoc (Fin w) (Fin w) (Fin (w*w) ⊕ Fin m)).symm.trans <|
  (Equiv.sumAssoc (LinearExitCircuit.Data w) (Fin (w*w)) (Fin m)).symm.trans <|
  (Equiv.sumCongr (LinearExitCircuit.frame w) (Equiv.refl _)).trans finSumFinEquiv

theorem sourceFrame_data {w m : ℕ} (i : Fin w) :
    (sourceFrame w m (.inl i)).val = i.val := rfl

theorem sourceFrame_clean {w m : ℕ} (ψ : Ket (Fin w)) :
    relabel (sourceFrame w m) (cleanInput ψ) =
      relabel finSumFinEquiv (cleanInput (relabel (LinearExitCircuit.frame w)
        (cleanInput (cleanInput ψ)))) := by
  funext y
  let v := y ∘ (finSumFinEquiv : Fin (LinearExitCircuit.width w) ⊕ Fin m ≃ _)
  let f := LinearExitCircuit.frame w
  have work : (∀ i : SourceWork w m, y (sourceFrame w m (.inr i)) = false) ↔
      (∀ j : Fin w, v (.inl (f (.inl (.inr j)))) = false) ∧
      (∀ j : Fin (w*w), v (.inl (f (.inr j))) = false) ∧
      (∀ j : Fin m, v (.inr j) = false) := by
    constructor
    · exact fun h => ⟨fun j => h (.inl j), fun j => h (.inr (.inl j)), fun j => h (.inr (.inr j))⟩
    · rintro ⟨ha,hb,hc⟩ (i | i)
      · exact ha i
      · rcases i with i | i
        · exact hb i
        · exact hc i
  simp only [relabel,cleanInput,Function.comp_apply,work]
  by_cases ha : ∀ j : Fin w, v (.inl (f (.inl (.inr j)))) = false <;>
    by_cases hb : ∀ j : Fin (w*w), v (.inl (f (.inr j))) = false <;>
    by_cases hc : ∀ j : Fin m, v (.inr j) = false
  all_goals
    dsimp only [v,f,Function.comp_apply] at ha hb hc ⊢
    simp only [ha,hb,hc,implies_true,and_self,and_false,false_and,ite_true,ite_false] <;> rfl

private theorem prefix_action {w m : ℕ} (p : Program (Fin w))
    (h : w ≤ LinearExitCircuit.width w+m) (ψ : Ket (Fin w)) :
    run (p.map (Layer.rename (Fin.castLEEmb h))) (relabel (sourceFrame w m) (cleanInput ψ)) =
      relabel (sourceFrame w m) (cleanInput (run p ψ)) := by
  have eq : p.map (Layer.rename (Fin.castLEEmb h)) =
      (parallel p ([] : Program (SourceWork w m))).map (Layer.rename (sourceFrame w m).toEmbedding) := by
    rw [Pair.parallel_nil_eq,Pair.map_rename_rename]
    apply Pair.rename_congr
    intro i
    exact Fin.ext ((sourceFrame_data (m := m) i).symm)
  rw [eq,rename_run,logical_action]

private theorem linear_action {w m : ℕ} (F : LinearNetwork.Map (Fin w)) (ψ : Ket (Fin w)) :
    run ((LinearExitCircuit.program (LinearExitCircuit.coefficients F.symm) (LinearExitCircuit.coefficients F)).map
      (Layer.rename (Fin.castLEEmb (Nat.le_add_right (LinearExitCircuit.width w) m))))
      (relabel (sourceFrame w m) (cleanInput ψ)) =
      relabel (sourceFrame w m) (cleanInput (ψ ∘ LinearNetwork.backward F)) := by
  let p := LinearExitCircuit.program (LinearExitCircuit.coefficients F.symm) (LinearExitCircuit.coefficients F)
  have eq : p.map (Layer.rename (Fin.castLEEmb (Nat.le_add_right (LinearExitCircuit.width w) m))) =
      (parallel p ([] : Program (Fin m))).map (Layer.rename finSumFinEquiv.toEmbedding) := by
    rw [Pair.parallel_nil_eq,Pair.map_rename_rename]
    rfl
  change run (p.map _) _ = _
  rw [eq,sourceFrame_clean,sourceFrame_clean,rename_run,logical_action]
  exact congrArg (fun φ => relabel finSumFinEquiv (cleanInput φ)) (LinearExitCircuit.program_linear F ψ)

theorem sourceProgram_clean {w : ℕ} (pre : Program (Fin w)) (us : List (Axis (Fin w)))
    (es : List (Fin w × Fin w)) (sign : ∀ y, PreparationGraph.bit es y = (ExitTransfer.transfer us y).2)
    (room : w ≤ LinearExitCircuit.width w) (ψ : Ket (Fin w)) :
    let v := LinearExitCircuit.width w+es.length
    let wp : w ≤ v := room.trans (Nat.le_add_right ..)
    let wl : LinearExitCircuit.width w ≤ v := Nat.le_add_right ..
    let f := LinearExitCircuit.coefficients (linear us).symm
    let g := LinearExitCircuit.coefficients (linear us)
    let phase := RuntimeGraphPhase.placedProgram (first es) (second es) room
    let q := pre.map (Layer.rename (Fin.castLEEmb wp)) ++
      (LinearExitCircuit.program f g).map (Layer.rename (Fin.castLEEmb wl)) ++ phase
    run q (relabel (sourceFrame w es.length) (cleanInput ψ)) =
      relabel (sourceFrame w es.length) (cleanInput (run (pre++ExitTransfer.program us) ψ)) := by
  intro v wp wl f g phase q
  simp only [q,run_append]
  rw [prefix_action,linear_action (m := es.length),sourceFrame_clean,sourceFrame_clean]
  change run (RuntimeGraphPhase.placedProgram (first es) (second es) room) _ = _
  rw [RuntimeGraphPhase.placedProgram_linearFrame_clean]
  simp only [graphPhase_bit,sign,linear_backward,Function.comp_apply]
  congr 5
  funext y
  exact (ExitTransfer.run_transfer us (run pre ψ) y).symm

end
end DepthReduction.Uniform.ExitCompile
