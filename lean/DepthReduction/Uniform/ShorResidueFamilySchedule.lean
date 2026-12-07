module

public import DepthReduction.FamilyPreparation

/-! # Serial boundaries of parallel site programs with a common clock count -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit

set_option backward.isDefEq.respectTransparency false

private theorem parallel_append_sync {A B : Type} [DecidableEq A] [DecidableEq B]
    (p q : Program A) (r s : Program B) (h : depth p = depth r) :
    parallel (p++q) (r++s) = parallel p r ++ parallel q s := by
  induction p generalizing r with
  | nil =>
    have e : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r
    rfl
  | cons g p ih =>
    cases r with
    | nil => simp [depth] at h
    | cons h' r =>
      have equal : depth p = depth r := Nat.add_right_cancel h
      simp only [List.cons_append,parallel,ih r equal]

private theorem parallel_append_empty {A B : Type} [DecidableEq A] [DecidableEq B]
    (p q : Program A) :
    parallel (p++q) ([] : Program B) = parallel p [] ++ parallel q [] := by
  cases p <;> cases q <;> simp [parallel]

private theorem togetherDepth_of_common {I : Type} {W : I → Type} [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (d : ℕ) (ne : is ≠ [])
    (eq : ∀ i ∈ is, depth (p i) = d) : depth (FamilyPreparation.runTogether W p is) = d := by
  cases is with
  | nil => exact False.elim (ne rfl)
  | cons i is =>
    rw [FamilyPreparation.runTogether,parallel_depth,eq i (by simp)]
    exact max_eq_left (FamilyPreparation.runTogether_depth _ _ _ _ (fun j hj => (eq j (by simp [hj])).le))

/-- The different sites share the same phase boundary. This preserves
the exact gates and the lexical gate ordering at every clock. -/
theorem synchronizedFamily_append {I B : Type} {W : I → Type} [∀ i, DecidableEq (W i)] [DecidableEq B]
    (e : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup) (p q : (i : I) → Program (W i)) (d : ℕ)
    (eq : ∀ i ∈ is, depth (p i) = d) :
    FamilyPreparation.program W e is nd (fun i => p i++q i) =
      FamilyPreparation.program W e is nd p ++ FamilyPreparation.program W e is nd q := by
  have join : FamilyPreparation.runTogether W (fun i => p i++q i) is =
      FamilyPreparation.runTogether W p is ++ FamilyPreparation.runTogether W q is := by
    clear e nd
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [FamilyPreparation.runTogether,FamilyPreparation.runTogether,FamilyPreparation.runTogether,
        ih (fun j hj => eq j (by simp [hj]))]
      cases is with
      | nil => exact parallel_append_empty _ _
      | cons j js =>
        apply parallel_append_sync
        rw [eq i (by simp)]
        exact (togetherDepth_of_common p (j::js) d (by simp) (fun q' hq => eq q' (by simp [hq]))).symm
  rw [FamilyPreparation.program,FamilyPreparation.program,FamilyPreparation.program,join,
    parallel_append_empty,List.map_append]

end DepthReduction.Uniform.ShorResidueSource
