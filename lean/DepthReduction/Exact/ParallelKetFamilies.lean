module

public import DepthReduction.FamilyPreparation
public import DepthReduction.Spectator

/-! # Parallel operations on families correlated with a spectator word -/

@[expose] public section

namespace DepthReduction.Exact.ParallelKetFamilies

open Circuit NativeBank BigOperators

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, DecidableEq (V i)]

noncomputable def productKet (φ : (i : I) → Ket (V i)) : Ket (Sigma V) :=
  fun x => ∏ i, φ i (fun j => x ⟨i, j⟩)

variable [DecidableEq (Sigma V)]
noncomputable def family (p : (i : I) → Program (V i)) : Program (Sigma V) := by
  classical
  exact FamilyPreparation.program V (Function.Embedding.refl _) Finset.univ.toList
    (Finset.nodup_toList _) p

theorem depth_family (p : (i : I) → Program (V i)) (d : ℕ) (h : ∀ i, depth (p i) ≤ d) :
    depth (family p) ≤ d := by
  classical
  exact FamilyPreparation.program_depth _ _ _ _ _ _ (fun i _ => h i)

omit [Fintype I] [∀ i, DecidableEq (V i)] [DecidableEq (Sigma V)] in
private theorem index_surj (v : Σ i, V i) (is : List I) (h : v.1 ∈ is) :
    ∃ b, FamilyPreparation.index V is b = v := by
  rcases v with ⟨i, v⟩
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with eq | tail
    · subst j
      exact ⟨.inl v, rfl⟩
    · obtain ⟨b, hb⟩ := ih tail
      exact ⟨.inr b, hb⟩

omit [Fintype I] [∀ i, DecidableEq (V i)] [DecidableEq (Sigma V)] in
private theorem product_index (φ : (i : I) → Ket (V i)) (x : Sigma V → Bool) (is : List I) :
    FamilyPreparation.product V φ is (x ∘ FamilyPreparation.index V is) =
      (is.map (fun i => φ i (fun j => x ⟨i, j⟩))).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change φ i (fun j => x ⟨i, j⟩) *
      FamilyPreparation.product V φ is (x ∘ FamilyPreparation.index V is) = _
    rw [ih, List.map_cons, List.prod_cons]

/-- Apply all placed circuits to the product of their member kets. -/
theorem family_exact (p : (i : I) → Program (V i)) (φ : (i : I) → Ket (V i)) :
    run (family p) (productKet φ) = productKet (fun i => run (p i) (φ i)) := by
  classical
  let is : List I := Finset.univ.toList
  have nd : is.Nodup := Finset.nodup_toList _
  let pl : Sigma V ↪ Sigma V := Function.Embedding.refl _
  let e := FamilyPreparation.layout V pl is nd
  let U := FamilyPreparation.Unused V pl is nd
  have noWire (b : U) : False := by
    obtain ⟨q, hq⟩ := index_surj b.val is (by simp [is])
    exact b.property ⟨q, hq⟩
  have realize (η : (i : I) → Ket (V i)) :
      relabel e (tensor (FamilyPreparation.product V η is) (basis (fun _ : U => false))) =
        productKet η := by
    funext x
    have rest : (fun b : U => x (e (.inr b))) = (fun _ => false) :=
      funext fun b => (noWire b).elim
    change FamilyPreparation.product V η is (x ∘ FamilyPreparation.index V is) *
      basis (fun _ : U => false) (fun b => x (e (.inr b))) = _
    rw [rest, product_index]
    simp [basis, productKet, is]
  rw [← realize φ, ← realize (fun i => run (p i) (φ i))]
  apply FamilyPreparation.program_exact

/-- A spectator word can select an arbitrary correlated product input.
The proof is by slicing the full ket at that word. -/
theorem dependent_exact {L : Type} [DecidableEq L] [Fintype L]
    (p : (i : I) → Program (V i)) (φ : (L → Bool) → (i : I) → Ket (V i))
    (ψ : Ket L) :
    run (parallel ([] : Program L) (family p))
        (fun x => ψ (x ∘ Sum.inl) * productKet (φ (x ∘ Sum.inl)) (x ∘ Sum.inr)) =
      fun x => ψ (x ∘ Sum.inl) * productKet (fun i => run (p i) (φ (x ∘ Sum.inl) i)) (x ∘ Sum.inr) := by
  classical
  funext x
  let l := x ∘ Sum.inl
  let right := x ∘ Sum.inr
  let init : Ket (L ⊕ Sigma V) :=
    fun v => ψ (v ∘ Sum.inl) * productKet (φ (v ∘ Sum.inl)) (v ∘ Sum.inr)
  have coords : Sum.elim l right = x := by funext i; cases i <;> rfl
  have eq := congrFun (Spectator.parallel_right_slice (family p) init l) right
  change run (parallel ([] : Program L) (family p)) init (Sum.elim l right) =
    run (family p) (Spectator.rightSlice init l) right at eq
  have slice : Spectator.rightSlice init l = ψ l • productKet (φ l) := rfl
  rw [coords, slice, ← linearRun_apply (family p), map_smul, linearRun_apply, family_exact] at eq
  exact eq

end DepthReduction.Exact.ParallelKetFamilies
