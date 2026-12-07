module

public import DepthReduction.Uniform.TerminalMergePrepWritePrefixLayout
public import DepthReduction.Uniform.TerminalMergePrepWriteEmit

/-! # Exact coherent write on a prefix of the pass register -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalOrigins TerminalInput TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem writePrefixEmbedding_eq_cast {n N : ℕ} (fits : n ≤ N) :
    Function.Embedding.inl.trans (writePrefixLayout n N fits).toEmbedding = Fin.castLEEmb fits := by
  ext i
  rfl

/-- Cleaning a numbered local workspace and then the untouched tail is the same
linear embedding as cleaning the whole suffix at once. -/
theorem writePrefix_clean_nested {n a N : ℕ} (fits : n+a ≤ N) {W : Type} [Fintype W]
    (number : W ≃ Fin a) (ψ : Ket (Fin n)) :
    let localChart := (Equiv.sumCongr (Equiv.refl (Fin n)) number).trans finSumFinEquiv
    relabel (writePrefixLayout (n+a) N fits) (cleanInput (relabel localChart (cleanInput ψ))) =
      relabel (writePrefixLayout n N (by omega)) (cleanInput ψ) := by
  let L := (Equiv.sumCongr (Equiv.refl (Fin n)) number).trans finSumFinEquiv
  let B := writePrefixLayout (n+a) N fits
  let A := writePrefixLayout n N (by omega)
  funext z
  let outer := ∀ j : Fin (N-(n+a)), z (B (.inr j)) = false
  let inner := ∀ w : W, z (B (.inl (L (.inr w)))) = false
  let total := ∀ j : Fin (N-n), z (A (.inr j)) = false
  have split : total ↔ outer ∧ inner := by
    constructor
    · intro clean
      have all := (writePrefixClean_iff (n := n) (N := N) (by omega) z).mp clean
      constructor
      · intro j
        apply all
        change n ≤ n+a+j.val
        omega
      · intro w
        apply all
        change n ≤ n + (number w).val
        omega
    · rintro ⟨ho,hi⟩
      apply (writePrefixClean_iff (n := n) (N := N) (by omega) z).mpr
      intro q late
      by_cases last : n+a ≤ q.val
      · exact (writePrefixClean_iff fits z).mp ho q last
      · let j : Fin a := ⟨q.val-n,by omega⟩
        have loc : B (.inl (L (.inr (number.symm j)))) = q := by
          apply Fin.ext
          change n+(number (number.symm j)).val = q.val
          rw [Equiv.apply_symm_apply]
          change n+(q.val-n) = q.val
          omega
        exact loc ▸ hi (number.symm j)
  simp only [relabel,cleanInput,Function.comp_apply]
  by_cases ho : outer
  · rw [ite_eq_left ho]
    by_cases hi : inner
    · rw [ite_eq_left hi,ite_eq_left (split.mpr ⟨ho,hi⟩)]
      rfl
    · rw [ite_eq_right hi,ite_eq_right (fun ht => hi (split.mp ht).2)]
  · rw [ite_eq_right ho,ite_eq_right (fun ht => ho (split.mp ht).1)]

/-- Lift an exact local computation, including its workspace, through the
identity-prefix embedding to any larger clean allocation. -/
theorem writePrefix_lift_action {n a N : ℕ} (fits : n+a ≤ N) {W : Type} [Fintype W]
    (number : W ≃ Fin a) (P : Program (Fin (n+a))) (ψ φ : Ket (Fin n))
    (localAction : let L := (Equiv.sumCongr (Equiv.refl (Fin n)) number).trans finSumFinEquiv
      run P (relabel L (cleanInput ψ)) = relabel L (cleanInput φ)) :
    let B := writePrefixLayout (n+a) N fits
    let A := writePrefixLayout n N (by omega)
    let e := Function.Embedding.inl.trans B.toEmbedding
    run (P.map (Layer.rename e)) (relabel A (cleanInput ψ)) = relabel A (cleanInput φ) := by
  let B := writePrefixLayout (n+a) N fits
  let A := writePrefixLayout n N (by omega)
  let e := Function.Embedding.inl.trans B.toEmbedding
  have placed : P.map (Layer.rename e) =
      (parallel P ([] : Program (Fin (N-(n+a))))).map (Layer.rename B.toEmbedding) := by
    rw [Pair.parallel_nil_eq,Pair.map_rename_rename]
  change run (P.map (Layer.rename e)) (relabel A (cleanInput ψ)) = _
  rw [← writePrefix_clean_nested fits number ψ,placed,rename_run,logical_action,localAction]
  exact writePrefix_clean_nested fits number φ

/-- Use the decoded writer on its numbered prefix, leaving the remaining pass
wires idle. All writer slots and the full tail return to zero. -/
theorem prepWriteSandwich_ambient_action {n N : ℕ} (p : Poly (Fin n)) (targets : List ℕ)
    (within : ∀ i ∈ targets, i < n) (fits : n+(bankSlots p).length ≤ N) (ψ : Ket (Fin n)) :
    let m := n+(bankSlots p).length
    let B := writePrefixLayout m N fits
    let A := writePrefixLayout n N (by omega)
    let e := Function.Embedding.inl.trans B.toEmbedding
    let h := sortedBoundary (fun j : Fin m => decide (j.val ∈ targets))
    let small := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
    run (([h] ++ terminalBankProgram p ++ [h]).map (Layer.rename e)) (relabel A (cleanInput ψ)) =
      relabel A (cleanInput (run [small] (NativeBank.action p (run [small] ψ)))) := by
  exact writePrefix_lift_action fits (bankNumbering p) _ _ _ (prepWriteSandwich_action p targets within ψ)

/-- A reversible update on selected prefix wires commutes with the clean
embedding into the full pass layout, even on a superposed prefix. -/
theorem writePrefix_glue_pull {I : Type} [DecidableEq I] {n N : ℕ} (fits : n ≤ N)
    (e : I ↪ Fin n) (U : (I → Bool) → (I → Bool)) (ψ : Ket (Fin n)) :
    let A := writePrefixLayout n N fits
    let l := Function.Embedding.inl.trans A.toEmbedding
    let f := e.trans l
    relabel A (cleanInput (fun x => ψ (Pair.glue e (U (x ∘ e)) x))) =
      fun x => relabel A (cleanInput ψ) (Pair.glue f (U (x ∘ f)) x) := by
  let A := writePrefixLayout n N fits
  let l := Function.Embedding.inl.trans A.toEmbedding
  let f := e.trans l
  funext x
  let a := U (x ∘ f)
  let y := Pair.glue f a x
  have data : y ∘ l = Pair.glue e a (x ∘ l) := by
    funext j
    by_cases inside : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := inside
      change Pair.glue f a x (f i) = _
      rw [Pair.glue_e,Pair.glue_e]
    · have off : l j ∉ Set.range f := by
        rintro ⟨i,hi⟩
        exact inside ⟨i,l.injective hi⟩
      change Pair.glue f a x (l j) = _
      rw [Pair.glue_out _ _ _ _ off,Pair.glue_out _ _ _ _ inside]
      rfl
  have tail (j : Fin (N-n)) : y (A (.inr j)) = x (A (.inr j)) := by
    apply Pair.glue_out
    rintro ⟨i,hi⟩
    have := A.injective (show A (.inl (e i)) = A (.inr j) from hi)
    cases this
  have same : (∀ j : Fin (N-n), y (A (.inr j)) = false) ↔ ∀ j : Fin (N-n), x (A (.inr j)) = false := by
    simp only [tail]
  change cleanInput (fun v => ψ (Pair.glue e (U (v ∘ e)) v)) (x ∘ A) = cleanInput ψ (y ∘ A)
  simp only [cleanInput,Function.comp_apply]
  by_cases clean : ∀ j : Fin (N-n), x (A (.inr j)) = false
  · rw [ite_eq_left clean,ite_eq_left (same.mpr clean)]
    exact congrArg ψ data.symm
  · rw [ite_eq_right clean,ite_eq_right (fun h => clean (same.mp h))]


end

end DepthReduction.Uniform.TerminalMergeReceiver
