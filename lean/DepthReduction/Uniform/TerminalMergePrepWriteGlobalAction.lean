module

public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalModel
public import DepthReduction.Uniform.TerminalMergePrepCopyAction

/-! # Exact coherent-write action on arbitrary entangled prefix kets -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput HadamardFusion
  TerminalOrigins TerminalCompose

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem writeBoundary_placed {A B : Type} [DecidableEq A] [DecidableEq B] {n : ℕ}
    (e : A ⊕ B ↪ Fin n) (ts : List B) (nd : ts.Nodup) (targets : List ℕ)
    (covers : ∀ j : Fin n, j.val ∈ targets ↔ ∃ b ∈ ts, e (.inr b) = j) (v : Ket (Fin n)) :
    run [sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))] v =
      run (placeProg e [CoherentWrite.boundary ts nd]) v := by
  let small := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
  rw [placeProg_eq]
  change run [small] v = run [(CoherentWrite.boundary ts nd).rename e] v
  apply hadamard_layer_eq
  · intro g mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,rfl⟩
  · intro g mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (show q ∈ CoherentWrite.had (A := A) ts from hq)
    exact ⟨e (.inr b),rfl⟩
  · have wireH (ls : List (Fin n)) : wires (ls.map Gate.H) = ls := by
      induction ls <;> simp [wires]
    have left : small.gates =
        (((List.finRange n).filter fun j : Fin n => decide (j.val ∈ targets)).map Gate.H) := rfl
    have right : ((CoherentWrite.boundary ts nd).rename e).gates =
        (ts.map fun b => e (.inr b)).map Gate.H := by
      simp only [CoherentWrite.boundary,CoherentWrite.had,Layer.rename,List.map_map]
      rfl
    rw [left,right,wireH,wireH]
    ext j
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
    exact covers j

private theorem writePolynomial_filter {A B : Type} [DecidableEq A] [DecidableEq B]
    (ps : B → Poly A) (ts : List B) :
    CoherentWrite.polynomial ps (ts.filter fun b => !(ps b).isEmpty) =
      CoherentWrite.polynomial ps ts := by
  induction ts with
  | nil => rfl
  | cons b tail ih =>
    by_cases empty : ps b = []
    · simp [CoherentWrite.polynomial,Bank.sum,CoherentWrite.row,empty] at ih ⊢
      exact ih
    · have nonempty : (ps b).isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      simp only [List.filter_cons,nonempty,Bool.not_false,ite_true]
      simp only [CoherentWrite.polynomial,Bank.sum,List.map_cons,List.flatten_cons] at ih ⊢
      rw [ih]

private theorem writeTargets_covered {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B] {n : ℕ}
    (ps : B → Poly A) (e : A ⊕ B ↪ Fin n)
    (quadratic : ∀ b t, t ∈ ps b → t.length = 2)
    (p : Poly (Fin n)) (perm : p.Perm (rename e (CoherentWrite.polynomial ps CoherentWrite.controls)))
    (j : Fin n) :
    j.val ∈ (p.map (List.map Fin.val)).map (fun r => r[2]?.getD 0) ↔
      ∃ b ∈ (CoherentWrite.controls (B := B)).filter (fun b => !(ps b).isEmpty), e (.inr b) = j := by
  let read := fun r : List (Fin n) => (r.map Fin.val)[2]?.getD 0
  rw [List.map_map]
  change j.val ∈ p.map read ↔ _
  rw [(perm.map read).mem_iff]
  have third (b : B) (q : List A) (len : q.length = 2) :
      read (((q.map Sum.inl) ++ [(Sum.inr b : A ⊕ B)]).map e) = (e (.inr b)).val := by
    rcases q with _ | ⟨a,_ | ⟨a',_ | ⟨a'',tail⟩⟩⟩
    all_goals first | rfl | simp at len
  constructor
  · intro hm
    obtain ⟨v,hv,key⟩ := List.mem_map.mp hm
    obtain ⟨term,ht,rfl⟩ := List.mem_map.mp hv
    simp only [CoherentWrite.polynomial,Bank.sum,← List.flatMap_def,List.mem_flatMap] at ht
    obtain ⟨b,hb,inRow⟩ := ht
    obtain ⟨q,inBank,rfl⟩ := List.mem_map.mp inRow
    refine ⟨b,?_,Fin.ext ((third b q (quadratic b q inBank)).symm.trans key)⟩
    have nonempty : ps b ≠ [] := fun nil => by simpa only [nil,List.mem_nil_iff] using inBank
    simp [hb,nonempty]
  · rintro ⟨b,hb,rfl⟩
    have chosen := List.mem_filter.mp hb
    have nonempty : ps b ≠ [] := by simpa using chosen.2
    obtain ⟨q,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    let term := (q.map Sum.inl) ++ [(Sum.inr b : A ⊕ B)]
    have inBank : term ∈ CoherentWrite.polynomial ps CoherentWrite.controls := by
      simp only [CoherentWrite.polynomial,Bank.sum,← List.flatMap_def,List.mem_flatMap]
      exact ⟨b,chosen.1,List.mem_map.mpr ⟨q,mem,rfl⟩⟩
    exact List.mem_map.mpr ⟨term.map e,List.mem_map.mpr ⟨term,inBank,rfl⟩,
      third b q (quadratic b q mem)⟩

set_option maxHeartbeats 650000 in
/-- A phase bank with both target-H bookends acts as the original XOR
on the selected wires, with arbitrary entanglement across the prefix. -/
theorem numberedCoherentWrite_action {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    {n : ℕ} (ps : B → Poly A) (e : A ⊕ B ↪ Fin n)
    (quadratic : ∀ b t, t ∈ ps b → t.length = 2) (p : Poly (Fin n))
    (perm : p.Perm (rename e (CoherentWrite.polynomial ps CoherentWrite.controls)))
    (ψ : Ket (Fin n)) :
    let targets := (p.map (List.map Fin.val)).map (fun r => r[2]?.getD 0)
    let h := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
    run [h] (NativeBank.action p (run [h] ψ)) =
      fun x => ψ (glue e (CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls (x ∘ e)) x) := by
  let targets := (p.map (List.map Fin.val)).map (fun r => r[2]?.getD 0)
  let ts := (CoherentWrite.controls (B := B)).filter (fun b => !(ps b).isEmpty)
  let nd : ts.Nodup := (Finset.nodup_toList (Finset.univ : Finset B)).filter _
  let h := sortedBoundary (fun j : Fin n => decide (j.val ∈ targets))
  let first := CoherentWrite.boundary (A := A) ts nd
  let last := CoherentWrite.boundary (A := A) ts.reverse (List.nodup_reverse.mpr nd)
  have covers (j : Fin n) : j.val ∈ targets ↔ ∃ b ∈ ts, e (.inr b) = j :=
    writeTargets_covered ps e quadratic p perm j
  have coversRev (j : Fin n) : j.val ∈ targets ↔ ∃ b ∈ ts.reverse, e (.inr b) = j := by
    simpa only [List.mem_reverse] using covers j
  have glued_e (x : Fin n → Bool) (a : A ⊕ B → Bool) : glue e a x ∘ e = a := by
    funext w
    exact glue_e e a x w
  have glue_glue (x : Fin n → Bool) (a b : A ⊕ B → Bool) :
      glue e a (glue e b x) = glue e a x := by
    funext w
    by_cases inside : w ∈ Set.range e
    · obtain ⟨q,rfl⟩ := inside
      rw [glue_e,glue_e]
    · rw [glue_out _ _ _ _ inside,glue_out _ _ _ _ inside,glue_out _ _ _ _ inside]
  have firstAt (x : Fin n → Bool) (a : A ⊕ B → Bool) :
      run [h] ψ (glue e a x) = run [first] (fun b => ψ (glue e b x)) a := by
    rw [writeBoundary_placed e ts nd targets covers,placeProg_apply,glued_e]
    simp only [glue_glue,first]
  funext x
  change run [h] (NativeBank.action p (run [h] ψ)) x = _
  rw [writeBoundary_placed e ts.reverse (List.nodup_reverse.mpr nd) targets coversRev,placeProg_apply]
  have diagonal (a : A ⊕ B → Bool) :
      NativeBank.action p (run [h] ψ) (glue e a x) =
        CoherentWrite.signs (CoherentWrite.values ps) ts a * run [first] (fun b => ψ (glue e b x)) a := by
    rw [NativeBank.action,firstAt,eval_eq_of_perm perm,eval_rename,glued_e,
      ← writePolynomial_filter ps CoherentWrite.controls,CoherentWrite.eval_signs]
  rw [show (fun a => NativeBank.action p (run [h] ψ) (glue e a x)) = _ from funext diagonal]
  change sweep (CoherentWrite.had ts.reverse) (fun a =>
    CoherentWrite.signs (CoherentWrite.values ps) ts a *
      sweep (CoherentWrite.had ts) (fun b => ψ (glue e b x)) a) (x ∘ e) = _
  rw [CoherentWrite.conjugate _ ts nd]
  apply congrArg (fun y => ψ (glue e y x))
  funext a
  cases a with
  | inl a => rfl
  | inr b =>
    by_cases empty : ps b = []
    · simp [CoherentWrite.move,CoherentWrite.values,empty,eval]
    · simp [CoherentWrite.move,ts,CoherentWrite.controls,empty]

end

end DepthReduction.Uniform.TerminalMergeReceiver
