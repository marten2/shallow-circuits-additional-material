module

public import DepthReduction.Efficient.FactoryOriented
public import DepthReduction.Efficient.CodeSeed
public import DepthReduction.Efficient.FactoryParityExpansion
public import DepthReduction.Efficient.FactoryPhaseRows

/-! # Weighted phase terms for the controlled codeword

Low planes expand their bounded coefficient polynomial on membership masks.
High planes use one linear literal per evaluated mask. All phases are
written on the very seed register used for the controlled one-hot output.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open CodeSeed Bank Circuit SiteCompiler

/-- A literal is either a seed bit or the parity giving a controlled plane
at a particular membership mask. -/
abbrev CodeLiteral (k : ℕ) := ControlledWire k ⊕ (Fin k × Finset (Fin k))

def atMask {A B : Type*} [DecidableEq A] (ts : List (PlaneTerm A B)) (s : Finset A) :
    Poly B :=
  (ts.filter fun t => decide (t.1 ⊆ s)).map fun t => [t.2]

private theorem atMask_exact {A B : Type*} [DecidableEq A] (ts : List (PlaneTerm A B))
    (s : Finset A) (x : B → Bool) :
    eval (atMask ts s) x = parityPlane ts x s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : t.1 ⊆ s <;>
      simp [atMask,ht,eval,parityPlane] at ih ⊢ <;> rw [ih]

private theorem atMask_linear {A B : Type*} [DecidableEq A] (ts : List (PlaneTerm A B))
    (s : Finset A) : degreeLE (atMask ts s) 1 := by
  intro t ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
  rfl

def flagTerms (k : ℕ) : List (PlaneTerm (Fin k) (ControlledWire k)) :=
  (List.finRange k).map fun i => ({i}, Sum.inl i)

private theorem flagTerms_exact (k : ℕ) (s : Finset (Fin k)) (x : ControlledWire k → Bool) :
    parityPlane (flagTerms k) x s = fires k (x ∘ Sum.inl) (point s) := by
  rw [fires, positions_toMask]
  unfold flagTerms
  have e (is : List (Fin k)) :
      parityPlane (is.map fun i => ({i}, (Sum.inl i : ControlledWire k))) x s =
        Junction.parity ((is.filter (x ∘ Sum.inl)).map (point s)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      by_cases hi : i ∈ s <;> cases hx : x (Sum.inl i) <;>
        simp [point,hi,hx,Junction.parity,parityPlane,Function.comp_def] at ih ⊢ <;> rw [ih]
  exact e _

/-- Select the coefficient bits belonging to this low plane. -/
noncomputable def coefficientSources (k : ℕ) (j : Fin k) (hj : j.val < lowPlanes k) :
    List (PlaneTerm (Fin k) (ControlledWire k)) :=
  (Finset.univ : Finset (Coeff (Fin k) (2^j.val))).toList.map
    fun t => (t.val, Sum.inr (Sum.inl ⟨⟨j,hj⟩,t⟩))

noncomputable def lowSources (k : ℕ) (j : Fin k) (hj : j.val < lowPlanes k) :
    List (PlaneTerm (Fin k) (CodeLiteral k)) :=
  ((coefficientSources k j hj) ++ flagTerms k).map
    fun t => (t.1, Sum.inl t.2)

theorem lowSources_degree (k : ℕ) (j : Fin k) (hj : j.val < lowPlanes k)
    (t : PlaneTerm (Fin k) (CodeLiteral k)) (ht : t ∈ lowSources k j hj) :
    t.1.card ≤ 2^j.val := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact v.property.2
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rw [Finset.card_singleton]
    exact Nat.succ_le_of_lt (Nat.two_pow_pos j.val)

private theorem coefficientSources_exact (k : ℕ) (j : Fin k) (hj : j.val < lowPlanes k)
    (s : Finset (Fin k)) (x : ControlledWire k → Bool) :
    parityPlane (coefficientSources k j hj) x s =
      evaluate (fun t : Coeff (Fin k) (2^j.val) => x (Sum.inr (Sum.inl ⟨⟨j,hj⟩,t⟩))) s := by
  let f : Coeff (Fin k) (2^j.val) → ControlledWire k := fun t => Sum.inr (Sum.inl ⟨⟨j,hj⟩,t⟩)
  let all : Finset (Coeff (Fin k) (2^j.val)) := Finset.univ
  let selected := all.filter (fun t => t.val ⊆ s)
  let selector : Coeff (Fin k) (2^j.val) → Bool := fun t => decide (t.val ⊆ s)
  let coeffs := all.toList.filter selector
  have perm : coeffs.Perm selected.toList := by
    apply (List.perm_ext_iff_of_nodup (all.nodup_toList.filter _) selected.nodup_toList).mpr
    intro t
    simp [selected,selector]
  have rows : atMask (coefficientSources k j hj) s = renamePoly f (coeffs.map fun t => [t]) := by
    simp [atMask,coefficientSources,renamePoly,coeffs,selector,all,f,List.filter_map,List.map_map,
      Function.comp_def]
  rw [← atMask_exact,rows,renamePoly_exact]
  change eval (coeffs.map fun t => [t]) (x ∘ f) = evaluate (x ∘ f) s
  have sub : eval (selected.toList.map fun t => [t]) (x ∘ f) = evaluate (x ∘ f) s :=
    subsetRows_exact _ _
  rw [← sub]
  apply bit_injective
  rw [bit_eval_copies,bit_eval_copies]
  exact (perm.map (fun t => bit ((x ∘ f) t))).sum_eq

private theorem parityPlane_append {A B : Type*} [DecidableEq A] (ts us : List (PlaneTerm A B))
    (x : B → Bool) (s : Finset A) :
    parityPlane (ts ++ us) x s = xor (parityPlane ts x s) (parityPlane us x s) := by
  induction ts with
  | nil => simp [parityPlane]
  | cons t ts ih =>
    change xor (decide (t.1 ⊆ s) && x t.2) (parityPlane (ts ++ us) x s) = _
    rw [ih]
    simp [parityPlane]

private theorem parityPlane_rename {A B C : Type*} [DecidableEq A] (ts : List (PlaneTerm A B))
    (f : B → C) (x : C → Bool) (s : Finset A) :
    parityPlane (ts.map (fun t => (t.1,f t.2))) x s = parityPlane ts (x ∘ f) s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change xor (decide (t.1 ⊆ s) && x (f t.2)) (parityPlane _ x s) = _
    rw [ih]
    rfl

noncomputable def codeword (k : ℕ) (x : ControlledWire k → Bool) : LiveMask k → ZMod (2^k) :=
  (physicalSeedEquiv k (x ∘ Sum.inr)).val

noncomputable def controlledPlanes (k : ℕ) (x : ControlledWire k → Bool) :
    (Fin k → Bool) → BitVec k :=
  xorPlanes k (x ∘ Sum.inl) (oriented k (codeword k x))

private theorem codeword_oriented (k : ℕ) (x : ControlledWire k → Bool) :
    oriented k (codeword k x) =
      tableToWords (encodeTable (lowPlanes k) k (x ∘ Sum.inr)) := by
  rw [codeword,physicalSeedEquiv_apply,oriented_toPhysical]
  simp [tableToWords,support]

private theorem code_bit (k : ℕ) (x : ControlledWire k → Bool) (j : Fin k) (s : Mask (Fin k)) :
    (oriented k (codeword k x) (point s.val)).getLsbD j.val =
      encodeTable (lowPlanes k) k (x ∘ Sum.inr) (j,s) := by
  rw [codeword_oriented,tableToWords_apply,wordBits_symm_apply]

/-- Each high-plane literal is a linear row XORed with the membership-controlled
Bell parity. -/
noncomputable def codeLiteralRows (k : ℕ) : CodeLiteral k → Poly (ControlledWire k)
  | .inl i => lit i
  | .inr (j,s) =>
    if h : s.Nonempty then
      renamePoly Sum.inr (tableRows (lowPlanes k) k (j,⟨s,h⟩)) ++ atMask (flagTerms k) s
    else []

theorem codeLiteralRows_linear (k : ℕ) (b : CodeLiteral k) : degreeLE (codeLiteralRows k b) 1 := by
  rcases b with i | ⟨j,s⟩
  · exact degree_lit _
  · simp only [codeLiteralRows]
    split
    · exact degree_add (renamePoly_degree _ _ _ (tableRows_linear _ _ _)) (atMask_linear _ _)
    · simp [degreeLE]

theorem codeLiteralRows_exact (k : ℕ) (x : ControlledWire k → Bool) (j : Fin k)
    (s : Finset (Fin k)) :
    eval (codeLiteralRows k (Sum.inr (j,s))) x =
      (controlledPlanes k x (point s)).getLsbD j.val := by
  simp only [codeLiteralRows,controlledPlanes,xorPlanes_bit j.isLt]
  split
  · rename_i h
    rw [eval_add,renamePoly_exact,tableRows_exact,atMask_exact,flagTerms_exact]
    rw [code_bit k x j ⟨s,h⟩]
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, point_empty]
    simp [oriented_empty, (fires_plane k (x ∘ Sum.inl)).empty,eval]

theorem lowSources_exact (k : ℕ) (j : Fin k) (hj : j.val < lowPlanes k)
    (x : ControlledWire k → Bool) (s : Finset (Fin k)) :
    parityPlane (lowSources k j hj) (fun b => eval (codeLiteralRows k b) x) s =
      (controlledPlanes k x (point s)).getLsbD j.val := by
  rw [lowSources,parityPlane_rename]
  have e : (fun b => eval (codeLiteralRows k b) x) ∘ Sum.inl = x := by
    funext b
    exact eval_lit _ _
  rw [e,parityPlane_append,coefficientSources_exact,flagTerms_exact,
    controlledPlanes,xorPlanes_bit j.isLt]
  congr 1
  by_cases hs : s.Nonempty
  · rw [code_bit k x j ⟨s,hs⟩]
    simp [encodeTable,hj,encode]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,point_empty]
    simp [oriented_empty]


end DepthReduction.Efficient.Factory
