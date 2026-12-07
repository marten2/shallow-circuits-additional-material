module

public import DepthReduction.Uniform.TerminalMergeExteriorSwapOrder
public import DepthReduction.ExtractionClifford

/-! # Source site order for the inverse extraction interactions

The source scans pair/old-register slots. The manuscript scans old
registers only. Different outputs can be reordered because the frame
corrections commute on every record slice, even when they share controls.
Within an output, the reversed axis order is preserved.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.ExtractionClifford Manuscript Merge TerminalInput Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

section AxisOrder

variable {A R : Type} [DecidableEq A] [DecidableEq R]

private theorem axisAction_comm (u v : Axis A R) (ne : u.data ≠ v.data)
    (r : R → Bool) (ψ : Ket A) : u.action r (v.action r ψ) = v.action r (u.action r ψ) := by
  funext y
  cases hu : u.x <;> cases hv : v.x
  · simp only [Axis.action,hu,hv,Bool.false_eq_true,ite_false,mul_assoc]
    rw [mul_left_comm]
  · simp only [Axis.action,hu,hv,Bool.false_eq_true,ite_false,ite_true,ExtractionClifford.shifted,Function.update_of_ne ne]
  · simp only [Axis.action,hu,hv,Bool.false_eq_true,ite_false,ite_true,ExtractionClifford.shifted,Function.update_of_ne ne.symm]
  · simp only [Axis.action,hu,hv,ite_true,ExtractionClifford.shifted,Function.update_of_ne ne,Function.update_of_ne ne.symm]
    rw [Function.update_comm ne.symm]

private theorem axisAction_word_comm (u : Axis A R) (vs : List (Axis A R))
    (ne : ∀ v ∈ vs, u.data ≠ v.data) (r : R → Bool) (ψ : Ket A) :
    u.action r (word vs r ψ) = word vs r (u.action r ψ) := by
  induction vs generalizing ψ with
  | nil => rfl
  | cons v vs ih =>
    change u.action r (word vs r (v.action r ψ)) = word vs r (v.action r (u.action r ψ))
    rw [ih (fun q hq => ne q (List.mem_cons_of_mem _ hq)),axisAction_comm u v (ne v (List.mem_cons_self ..))]

private theorem words_comm (us vs : List (Axis A R))
    (ne : ∀ u ∈ us, ∀ v ∈ vs, u.data ≠ v.data) (r : R → Bool) (ψ : Ket A) :
    word us r (word vs r ψ) = word vs r (word us r ψ) := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    change word us r (u.action r (word vs r ψ)) = word vs r (word us r (u.action r ψ))
    rw [axisAction_word_comm u vs (ne u (List.mem_cons_self ..)),
      ih (fun q hq => ne q (List.mem_cons_of_mem _ hq))]

/-- Reordering complete axis blocks on different old outputs is exact,
even when the blocks use a common record control. -/
theorem interactions_comm_distinct (us vs : List (Axis A R))
    (ne : ∀ u ∈ us, ∀ v ∈ vs, u.data ≠ v.data) (ψ : Ket (A ⊕ R)) :
    run (interactions us ++ interactions vs) ψ =
      run (interactions vs ++ interactions us) ψ := by
  funext w
  let y := w ∘ Sum.inl
  let r := w ∘ Sum.inr
  have shape : w = Sum.elim y r := by
    funext j
    cases j <;> rfl
  rw [shape]
  change slice (run (interactions us ++ interactions vs) ψ) r y =
    slice (run (interactions vs ++ interactions us) ψ) r y
  rw [run_append,run_append,forward,forward,forward,forward]
  exact congrFun (words_comm us vs ne r (slice ψ r)).symm y

theorem interactions_flatMap {I : Type} (ls : List I) (axis : I → List (Axis A R)) :
    interactions (ls.flatMap axis) = ls.flatMap (fun i => interactions (axis i)) := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.flatMap_cons,interactions,List.flatMap_append,Circuit.serial,List.map_append] at ih ⊢
    rw [ih]

end AxisOrder

attribute [local instance] Merge.decRes

private def outputAxisBlock (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (a : c.Register) : List (Axis (c.Register ⊕ V) (Res c)) :=
  (outOwner c a).elim [] (fun o => (axesOf V a o.1 o.2).reverse)

private theorem axesOf_data {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]
    (a : c.Register) (J : Fin (nPairs c)) (b : ActiveY c J)
    (u : Axis (c.Register ⊕ V) (Res c)) (found : u ∈ axesOf V a J b) :
    u.data = .inl a := by
  unfold axesOf at found
  split at found
  all_goals
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff,or_false] at found
    first
      | rcases found with eq | ⟨r,hr,eq⟩ <;> subst u <;> rfl
      | rcases found with ⟨r,hr,eq⟩ | ⟨r,hr,eq⟩ <;> subst u <;> rfl
      | rcases found with ⟨r,hr,eq⟩ | eq <;> subst u <;> rfl

private theorem outputAxisBlock_data {c : ActiveChain} {V : Type} [Fintype V] [DecidableEq V]
    (a : c.Register) (u : Axis (c.Register ⊕ V) (Res c)) (found : u ∈ outputAxisBlock c V a) :
    u.data = .inl a := by
  unfold outputAxisBlock at found
  cases ho : outOwner c a with
  | none => simp [ho] at found
  | some o =>
    rw [ho,Option.elim_some,List.mem_reverse] at found
    exact axesOf_data a o.1 o.2 u found

/-- At each admitted source pair/old-register slot, emit the axes of its
output in the reverse manuscript order. -/
def extractionSiteAxes (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (j : Fin (nPairs c * (activeNames c).length)) : List (Axis (c.Register ⊕ V) (Res c)) :=
  let v := finProdFinEquiv.symm j
  let a := (activeDepthLayout c).symm v.2
  (outAt c v.1 a).elim [] (fun b => (axesOf V a v.1 b).reverse)

set_option maxHeartbeats 450000 in
private theorem extractionSiteAxes_key (c : ActiveChain) (hd : IsHD c) (V : Type) [Fintype V] [DecidableEq V]
    (j : Fin (nPairs c * (activeNames c).length)) :
    extractionSiteAxes c V j = (exteriorSwapKey j).elim [] (outputAxisBlock c V) := by
  let v := finProdFinEquiv.symm j
  let a := (activeDepthLayout c).symm v.2
  change (outAt c v.1 a).elim [] _ = ((outAt c v.1 a).map Subtype.val).elim [] _
  cases hit : outAt c v.1 a with
  | none => rfl
  | some b =>
    have val := outAt_spec hit
    have inside : inPair c v.1.val a.val = true := by simpa only [val] using b.property
    have owner := outOwner_eq hd inside (outAt_last hd hit (Nat.lt_succ_self _))
    have picked : (⟨a,inside⟩ : ActiveY c v.1) = b := Subtype.ext val.symm
    rw [picked] at owner
    simp only [Option.elim_some,Option.map_some,outputAxisBlock,val,owner]
    rfl

private theorem flatMap_filterMap_extract {I A G : Type} (ls : List I) (f : I → Option A)
    (stage : A → List G) :
    (ls.filterMap f).flatMap stage = ls.flatMap (fun j => (f j).elim [] stage) := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    cases hn : f j <;> simp only [List.filterMap_cons,hn,List.flatMap_cons,Option.elim_none,Option.elim_some,List.nil_append,ih]

private theorem filterOutputAxisBlocks (c : ActiveChain) (V : Type) [Fintype V] [DecidableEq V]
    (ls : List c.Register) :
    (ls.filter (fun a => (outRes c a).isSome)).flatMap (outputAxisBlock c V) =
    ls.flatMap (outputAxisBlock c V) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have tail : (ls.filter (fun a => (outOwner c a).isSome)).flatMap (outputAxisBlock c V) =
        ls.flatMap (outputAxisBlock c V) := by simpa [outRes] using ih
    cases own : outOwner c a <;> simp [outRes,own,outputAxisBlock,tail]

/-- The source rectangle preserves all typed occurrences; its per-datum
axis blocks follow the reversed manuscript order internally. -/
theorem extractionSiteAxes_perm (c : ActiveChain) (hd : IsHD c) (V : Type) [Fintype V] [DecidableEq V] :
    ((List.finRange _).flatMap (extractionSiteAxes c V)).Perm (mergeAxes c V).reverse := by
  let owners := (Finset.univ : Finset c.Register).toList
  have shape : (List.finRange _).flatMap (extractionSiteAxes c V) =
      ((List.finRange _).filterMap exteriorSwapKey).flatMap (outputAxisBlock c V) := by
    rw [flatMap_filterMap_extract]
    exact List.flatMap_congr (fun j _ => extractionSiteAxes_key c hd V j)
  have ordered : (mergeAxes c V).reverse = owners.reverse.flatMap (outputAxisBlock c V) := by
    unfold mergeAxes
    rw [List.reverse_flatMap]
    apply List.flatMap_congr
    intro a _
    unfold outputAxisBlock
    cases own : outOwner c a <;> simp [Function.comp_apply,own]
  rw [shape,ordered]
  have first := (exteriorSwapKeys_perm c hd).flatMap (f := outputAxisBlock c V) (g := outputAxisBlock c V)
    (fun _ _ => .refl _)
  rw [filterOutputAxisBlocks] at first
  exact first.trans ((List.reverse_perm owners).symm.flatMap (fun _ _ => .refl _))

/-- The order of reversed output blocks induced by the source rectangle
has exactly the action of the manuscript's full reverse list. -/
theorem extractionSiteAxes_action (c : ActiveChain) (hd : IsHD c) (V : Type) [Fintype V] [DecidableEq V]
    (ψ : Ket (Wl c V)) :
    run (interactions ((List.finRange _).flatMap (extractionSiteAxes c V))) ψ =
      run (interactions (mergeAxes c V).reverse) ψ := by
  have shape : (List.finRange _).flatMap (extractionSiteAxes c V) =
      ((List.finRange _).filterMap exteriorSwapKey).flatMap (outputAxisBlock c V) := by
    rw [flatMap_filterMap_extract]
    exact List.flatMap_congr (fun j _ => extractionSiteAxes_key c hd V j)
  rw [shape]
  let owners := (Finset.univ : Finset c.Register).toList
  have ordered : (mergeAxes c V).reverse = owners.reverse.flatMap (outputAxisBlock c V) := by
    unfold mergeAxes
    rw [List.reverse_flatMap]
    apply List.flatMap_congr
    intro a _
    unfold outputAxisBlock
    cases own : outOwner c a <;> simp [Function.comp_apply,own]
  rw [ordered,interactions_flatMap,interactions_flatMap]
  have keep : ∀ a b (φ : Ket (Wl c V)),
      run (interactions (outputAxisBlock c V a) ++ interactions (outputAxisBlock c V b)) φ =
      run (interactions (outputAxisBlock c V b) ++ interactions (outputAxisBlock c V a)) φ := by
    intro a b φ
    by_cases same : a = b
    · rw [same]
    apply interactions_comm_distinct
    intro u hu v hv
    rw [outputAxisBlock_data a u hu,outputAxisBlock_data b v hv]
    exact Sum.inl_injective.ne same
  have exact := exteriorRun_perm (fun a => interactions (outputAxisBlock c V a)) keep
    (exteriorSwapKeys_perm c hd) ψ
  have forwards := exteriorRun_perm (fun a => interactions (outputAxisBlock c V a)) keep
    (List.reverse_perm owners) ψ
  have filtered (ls : List c.Register) :
      (ls.filter (fun a => (outRes c a).isSome)).flatMap (fun a => interactions (outputAxisBlock c V a)) =
      ls.flatMap (fun a => interactions (outputAxisBlock c V a)) := by
    rw [← interactions_flatMap,← interactions_flatMap,filterOutputAxisBlocks]
  rw [filtered] at exact
  exact exact.trans forwards.symm

end
end DepthReduction.Uniform.TerminalMergeReceiver
