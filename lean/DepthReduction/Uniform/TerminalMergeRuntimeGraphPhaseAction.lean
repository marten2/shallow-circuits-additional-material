module

public import DepthReduction.Uniform.TerminalMergeRuntimeGraphPhase
public import DepthReduction.Uniform.LinearExitCircuit
public import DepthReduction.Manuscript.PairProgramsAux

/-! # Exact phase on the shared linear-transfer workspace -/

@[expose] public section

namespace DepthReduction.Uniform.RuntimeGraphPhase

open Circuit Manuscript

noncomputable section

private abbrev Idle (n : ℕ) := Fin n ⊕ Fin (n*n)

private def wideFrame (n m : ℕ) : Fin (n+m) ⊕ Idle n ≃ Fin (LinearExitCircuit.width n+m) :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
  (Equiv.sumAssoc _ _ _).trans <|
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
  (Equiv.sumAssoc _ _ _).symm.trans <|
  (Equiv.sumCongr (Equiv.sumAssoc _ _ _).symm (Equiv.refl _)).trans <|
  (Equiv.sumCongr (LinearExitCircuit.frame n) (Equiv.refl _)).trans finSumFinEquiv

private theorem wideFrame_live {n m : ℕ} (i : Fin n ⊕ Fin m) :
    wideFrame n m (.inl (finSumFinEquiv i)) =
      finSumFinEquiv (i.map (fun d => LinearExitCircuit.frame n (.inl (.inl d))) id) := by
  cases i <;> simp [wideFrame]

private theorem wideFrame_place (n m : ℕ) (fits : n ≤ LinearExitCircuit.width n) :
    Function.Embedding.inl.trans (wideFrame n m).toEmbedding = placement fits := by
  ext i
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  rcases x with x | x
  · simp only [Function.Embedding.trans_apply,Function.Embedding.inl_apply,Equiv.coe_toEmbedding,wideFrame_live]
    change x.val = TerminalCompose.shiftAfter n (LinearExitCircuit.width n - n) x.val
    simp [TerminalCompose.shiftAfter,x.isLt]
  · simp only [Function.Embedding.trans_apply,Function.Embedding.inl_apply,Equiv.coe_toEmbedding,wideFrame_live]
    change LinearExitCircuit.width n + x.val = TerminalCompose.shiftAfter n (LinearExitCircuit.width n-n) (n+x.val)
    simp only [TerminalCompose.shiftAfter,show ¬ n+x.val<n by omega,ite_false]
    omega

private theorem wideFrame_clean {n m : ℕ} (ψ : Ket (Fin n)) :
    relabel (wideFrame n m) (cleanInput (relabel finSumFinEquiv (cleanInput ψ))) =
      relabel finSumFinEquiv (cleanInput (relabel (LinearExitCircuit.frame n) (cleanInput (cleanInput ψ)))) := by
  funext y
  let f := LinearExitCircuit.frame n
  let z := y ∘ (finSumFinEquiv : Fin (LinearExitCircuit.width n) ⊕ Fin m ≃ _)
  let a := fun i : Fin n => z (.inl (f (.inl (.inr i))))
  let b := fun i : Fin (n*n) => z (.inl (f (.inr i)))
  let c := fun i : Fin m => z (.inr i)
  let d := fun i : Fin n => z (.inl (f (.inl (.inl i))))
  simp only [relabel,cleanInput,Function.comp_apply,wideFrame_live]
  have dataWord : (((y ∘ ⇑(wideFrame n m)) ∘ Sum.inl) ∘ ⇑finSumFinEquiv) ∘ Sum.inl = d := by
    funext j
    exact congrArg y (wideFrame_live (m:=m) (Sum.inl j))
  rw [dataWord]
  have both : (∀ i : Idle n, y (wideFrame n m (.inr i)) = false) ↔
      (∀ i, a i = false) ∧ (∀ i, b i = false) :=
    ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,
      fun h i => Sum.rec h.1 h.2 i⟩
  simp only [both,Sum.map_inr,id_eq]
  dsimp only [f,a,b,c,d,z,Function.comp_apply]
  by_cases ha : ∀ i, a i = false <;> by_cases hb : ∀ i, b i = false <;> by_cases hc : ∀ i, c i = false
  all_goals
    dsimp only [a,b,c,z,f,Function.comp_apply] at ha hb hc
    simp only [ha,hb,hc,implies_true,and_self,and_false,false_and,ite_true,ite_false] <;> rfl

/-- The placed five-clock graph phase preserves the zeroed duplicate,
incidence bank, and graph scratch while acting on an arbitrary data ket. -/
theorem placedProgram_linearFrame_clean {n m : ℕ} (u v : Fin m → Fin n)
    (fits : n ≤ LinearExitCircuit.width n) (ψ : Ket (Fin n)) :
    run (placedProgram u v fits)
      (relabel finSumFinEquiv (cleanInput (relabel (LinearExitCircuit.frame n) (cleanInput (cleanInput ψ))))) =
    relabel finSumFinEquiv (cleanInput (relabel (LinearExitCircuit.frame n)
      (cleanInput (cleanInput (fun x => GraphPhase.phase u v x * ψ x))))) := by
  rw [← wideFrame_clean,← wideFrame_clean]
  have eq : placedProgram u v fits = (parallel (GraphPhaseEmit.program u v) ([] : Program (Idle n))).map
      (Layer.rename (wideFrame n m).toEmbedding) := by
    rw [Pair.parallel_nil_eq,Pair.map_rename_rename,wideFrame_place n m fits]
    rfl
  rw [eq,rename_run,logical_action,GraphPhaseEmit.program_clean]

end
end DepthReduction.Uniform.RuntimeGraphPhase
