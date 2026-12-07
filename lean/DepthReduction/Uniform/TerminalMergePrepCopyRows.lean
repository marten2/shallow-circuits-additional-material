module

public import DepthReduction.Uniform.TerminalMergePrepTail
public import DepthReduction.Uniform.TerminalMergePrepRetireAction

/-! # Clockwise expansion of a placed parallel preparation family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

def copyClockGates {W : Type} [DecidableEq W] (p : Program W) (j : ℕ) : List (Gate W) :=
  ((p[j]?).getD idle).gates

theorem copyClockGates_rename {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A)
    (e : A ↪ B) (j : ℕ) :
    copyClockGates (p.map (Layer.rename e)) j = (copyClockGates p j).map (Gate.rename e) := by
  simp only [copyClockGates,List.getElem?_map]
  cases p[j]? <;> rfl

theorem copyClockGates_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (j : ℕ) :
    copyClockGates (parallel p q) j =
      (copyClockGates p j).map (Gate.rename Function.Embedding.inl) ++
      (copyClockGates q j).map (Gate.rename Function.Embedding.inr) := by
  induction p generalizing q j with
  | nil => rw [Pair.nil_parallel_eq,copyClockGates_rename]; rfl
  | cons a p ih =>
    cases q with
    | nil =>
      rw [Pair.parallel_nil_eq,copyClockGates_rename]
      exact (List.append_nil _).symm
    | cons b q =>
      cases j with
      | zero => rfl
      | succ j => exact ih q j

theorem copyClockGates_placedFamily {I B : Type} [DecidableEq B]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (place : (Σ i, W i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (W i)) (j : ℕ) :
    copyClockGates (FamilyPreparation.program W place is nd p) j =
      is.flatMap fun i => (copyClockGates (p i) j).map (Gate.rename (Pair.member W place i)) := by
  classical
  have key (js : List I) (e : FamilyPreparation.Bundle W js ↪ B)
      (addr : ∀ q, e q = place (FamilyPreparation.index W js q)) :
      (copyClockGates (FamilyPreparation.runTogether W p js) j).map (Gate.rename e) =
        js.flatMap fun i => (copyClockGates (p i) j).map (Gate.rename (Pair.member W place i)) := by
    induction js with
    | nil => rfl
    | cons i js ih =>
      rw [FamilyPreparation.runTogether,copyClockGates_parallel,List.map_append,List.map_map,List.map_map,
        List.flatMap_cons]
      simp only [Function.comp_def,Pair.gate_rename_rename]
      have eq : Function.Embedding.inl.trans e = Pair.member W place i := by
        ext w
        exact addr (.inl w)
      rw [eq,ih _ (fun q => addr (.inr q))]
  rw [FamilyPreparation.program,Pair.parallel_nil_eq,Pair.map_rename_rename,copyClockGates_rename]
  exact key _ _ (fun q => Pair.layout_inl W place is nd q)

theorem copySweep_perm {W : Type} [DecidableEq W] {xs ys : List (Gate W)}
    (perm : xs.Perm ys) (disj : xs.Pairwise (fun a b => Disjoint a.support b.support)) (ψ : Ket W) :
    sweep xs ψ = sweep ys ψ := by
  induction perm generalizing ψ with
  | nil => rfl
  | cons g _ ih => exact ih (List.pairwise_cons.mp disj).2 (g.act ψ)
  | swap a b _ =>
    simp only [sweep_cons]
    rw [ExtractionOrdering.gate_commute _ _ ((List.pairwise_cons.mp disj).1 _ List.mem_cons_self)]
  | trans p q ih jh =>
    exact (ih disj ψ).trans (jh ((p.pairwise_iff (fun d => d.symm)).mp disj) ψ)

end

end DepthReduction.Uniform.TerminalMergeReceiver
