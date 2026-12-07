module

public import DepthReduction.Manuscript.PairProgramsAux
public import DepthReduction.Manuscript.MergeKernels
public import DepthReduction.Spectator

/-! # Exact clean action in a larger logical register -/

@[expose] public section

namespace DepthReduction.Circuit

open Manuscript Manuscript.Pair

noncomputable section

private def outsideSlice {A B C : Type} (s : A ⊕ C ≃ B) (ξ : Ket B) (t : C → Bool) : Ket A :=
  Spectator.slice (relabel s.symm ξ) t

private theorem outsideSlice_run {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype C]
    (e : A ↪ B) (s : A ⊕ C ≃ B) (onLeft : ∀ a, s (.inl a) = e a) (p : Program A) (ξ : Ket B)
    (t : C → Bool) : outsideSlice s (run (p.map (Layer.rename e)) ξ) t = run p (outsideSlice s ξ t) := by
  have placement : (parallel p ([] : Program C)).map (Layer.rename s.toEmbedding) = p.map (Layer.rename e) := by
    rw [parallel_nil_eq,map_rename_rename]
    exact rename_congr _ _ onLeft p
  unfold outsideSlice
  rw [← placement,← Kernels.relabel_relabel_symm s ξ,rename_run,Kernels.relabel_symm_relabel,
    Spectator.parallel_slice,Kernels.relabel_symm_relabel]

private def cleanLayout {A B C : Type} (s : A ⊕ C ≃ B) (X : Type) : (A ⊕ X) ⊕ C ≃ B ⊕ X :=
  (Equiv.sumAssoc _ _ _).trans <| (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr s (Equiv.refl _))

private theorem outsideSlice_clean {A B C X : Type} [Fintype X] (s : A ⊕ C ≃ B) (ξ : Ket B) (t : C → Bool) :
    outsideSlice (cleanLayout s X) (cleanInput ξ) t = cleanInput (outsideSlice s ξ t) := by
  funext y
  let f := cleanLayout s X
  have dataWord : ((Sum.elim y t ∘ f.symm) ∘ Sum.inl) =
      Sum.elim (y ∘ Sum.inl) t ∘ s.symm := by
    funext j
    obtain ⟨i,rfl⟩ := s.surjective j
    cases i with
    | inl a =>
      change Sum.elim y t (f.symm (f (.inl (.inl a)))) = Sum.elim _ t (s.symm (s (.inl a)))
      rw [f.symm_apply_apply,s.symm_apply_apply]
      rfl
    | inr c =>
      change Sum.elim y t (f.symm (f (.inr c))) = Sum.elim _ t (s.symm (s (.inr c)))
      rw [f.symm_apply_apply,s.symm_apply_apply]
      rfl
  have workWord (i : X) : (Sum.elim y t ∘ f.symm) (.inr i) = y (.inr i) := by
    change Sum.elim y t (f.symm (f (.inl (.inr i)))) = _
    rw [f.symm_apply_apply]
    rfl
  change cleanInput ξ (Sum.elim y t ∘ f.symm) = cleanInput (outsideSlice s ξ t) y
  simp only [cleanInput,dataWord,workWord]
  rfl

/-- Add logical spectator wires while preserving the exact clean action on every entangled logical input. -/
theorem clean_renameRun {A B X : Type} [DecidableEq A] [DecidableEq B] [DecidableEq X] [Fintype B] [Fintype X]
    (e : A ↪ B) (q : Program (A ⊕ X)) (r : Program A)
    (action : ∀ ψ, run q (cleanInput ψ) = cleanInput (run r ψ)) (ξ : Ket B) :
    run (q.map (Layer.rename (e.sumMap (Function.Embedding.refl X)))) (cleanInput ξ) =
      cleanInput (run (r.map (Layer.rename e)) ξ) := by
  classical
  let s := placeEquiv e
  let f := cleanLayout s X
  have onLeft (a : A ⊕ X) : f (.inl a) = (e.sumMap (Function.Embedding.refl X)) a := by
    cases a with
    | inl a => exact congrArg Sum.inl (placeEquiv_inl e a)
    | inr i => rfl
  have slices (t : PlaceOut e → Bool) :
      outsideSlice f (run (q.map (Layer.rename (e.sumMap (Function.Embedding.refl X)))) (cleanInput ξ)) t =
      outsideSlice f (cleanInput (run (r.map (Layer.rename e)) ξ)) t := by
    rw [outsideSlice_run _ f onLeft,outsideSlice_clean,action,outsideSlice_clean,
      outsideSlice_run e s (placeEquiv_inl e)]
  funext y
  let z := y ∘ f
  have glue : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) ∘ f.symm = y := by
    funext j
    obtain ⟨i,rfl⟩ := f.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    cases i <;> rfl
  simpa only [outsideSlice,Spectator.slice,relabel,glue] using congrFun (slices (z ∘ Sum.inr)) (z ∘ Sum.inl)

end
end DepthReduction.Circuit
