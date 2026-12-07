module

public import DepthReduction.Uniform.TerminalMergeSecondTerms
public import DepthReduction.Uniform.TerminalMergeBanksEdges

/-! # Recover the inner swap from an outer endpoint

A non-fixed endpoint belongs to exactly one swap. The inner catalyst
uses the smaller endpoint as its address. The numeric queries compute
both that address and the non-fixed flag. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData TerminalSeedSerialize TerminalMergeRecords

def aEndpointQuery (n card j : Query) : Query :=
  let odd := eqQuery (.arithAt .mod card (smallQuery 2)) (smallQuery 1)
  let offset := chooseQuery odd (smallQuery 0) (smallQuery 2)
  .arithAt .mod (.arithAt .sub (.arithAt .add n offset) j) n

theorem aEndpointQuery_eval {k : ℕ} (S : Finset (Fin k)) (x : ZMod (2^k))
    (n card j : Query) (t : Input) (i : ℕ)
    (nVal : n.eval t i = 2^k) (cardVal : card.eval t i = S.card) (jVal : j.eval t i = x.val) :
    (aEndpointQuery n card j).eval t i = (CatalystSplitting.A_S S x).val := by
  unfold aEndpointQuery
  have flag : (eqQuery (.arithAt .mod card (smallQuery 2)) (smallQuery 1)).eval t i =
      (decide (Odd S.card)).toNat := by
    simp only [eqQuery_eval,Query.eval,Arith.eval,smallQuery_eval,cardVal,Nat.odd_iff]
  have h := chooseQuery_eval t i _ (smallQuery 0) (smallQuery 2) (by rw [flag]; exact Bool.toNat_le _)
  change (n.eval t i + _ - j.eval t i) % n.eval t i = _
  rw [h,flag,nVal,jVal]
  by_cases odd : Odd S.card
  · simp only [odd,decide_true,Bool.toNat_true,ite_true,smallQuery_eval,Nat.add_zero]
    change cyclicSub (2^k) 0 x.val = _
    rw [cyclicSub_eq_val]
    simp [CatalystSplitting.A_S,DepthReduction.Catalyst.A,odd]
  · simp only [odd,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,smallQuery_eval]
    change cyclicSub (2^k) 2 x.val = _
    rw [cyclicSub_eq_val]
    simp [CatalystSplitting.A_S,DepthReduction.Catalyst.A,odd]

def swapFirstQuery (n card j : Query) : Query :=
  let other := aEndpointQuery n card j
  chooseQuery (lessQuery j other) j other

def swapPresentQuery (n card j : Query) : Query :=
  notQuery (eqQuery j (aEndpointQuery n card j))

theorem swapQueries_eval {k : ℕ} (S : Finset (Fin k)) (x : ZMod (2^k))
    (n card j : Query) (t : Input) (i : ℕ)
    (nVal : n.eval t i = 2^k) (cardVal : card.eval t i = S.card) (jVal : j.eval t i = x.val) :
    (swapFirstQuery n card j).eval t i = min x.val (CatalystSplitting.A_S S x).val ∧
    (swapPresentQuery n card j).eval t i = (decide (x ≠ CatalystSplitting.A_S S x)).toNat := by
  have other := aEndpointQuery_eval S x n card j t i nVal cardVal jVal
  constructor
  · rw [swapFirstQuery,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,jVal,other]
    by_cases h : x.val < (CatalystSplitting.A_S S x).val
    · simp [h,Nat.min_eq_left h.le]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_gt h)]
  · unfold swapPresentQuery
    have eq : (eqQuery j (aEndpointQuery n card j)).eval t i =
        (decide (x = CatalystSplitting.A_S S x)).toNat := by
      rw [eqQuery_eval,jVal,other]
      simp only [(ZMod.val_injective (2^k)).eq_iff]
    rw [notQuery_eval eq]
    by_cases h : x = CatalystSplitting.A_S S x
    · rw [decide_eq_true h,decide_eq_false (fun hn => hn h)]
      rfl
    · rw [decide_eq_false h,decide_eq_true h]
      rfl

def swapAt (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (j : ZMod (2^P.k2 m)) : Option (P.Tau m S) :=
  let v := CatalystSplitting.A_S S.val j
  if h : j.val < v.val then some ⟨j,h⟩
  else if h : v.val < j.val then some ⟨v,by
    change v.val < (CatalystSplitting.A_S S.val (CatalystSplitting.A_S S.val j)).val
    rw [show CatalystSplitting.A_S S.val (CatalystSplitting.A_S S.val j) = j from
      DepthReduction.Catalyst.A_involution _ j]
    exact h⟩
  else none

theorem swapAt_eq_some (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (j : ZMod (2^P.k2 m)) (τ : P.Tau m S) :
    swapAt P m S j = some τ ↔ τ.val = j ∨ CatalystSplitting.A_S S.val τ.val = j := by
  let A := CatalystSplitting.A_S S.val
  have ht : τ.val.val < (A τ.val).val := τ.property
  have invol (x : ZMod (2^P.k2 m)) : A (A x) = x :=
    DepthReduction.Catalyst.A_involution _ x
  by_cases left : j.val < (A j).val
  · have eq : swapAt P m S j = some ⟨j,left⟩ := by
      rw [swapAt]
      exact dite_eq_left left
    rw [eq,Option.some.injEq]
    constructor
    · intro h
      exact Or.inl (congrArg Subtype.val h).symm
    · rintro (h|h)
      · exact Subtype.ext h.symm
      · have : A j = τ.val := by rw [← h,invol]
        rw [this,← h] at left
        omega
  · by_cases right : (A j).val < j.val
    · have good : (A j).val < (A (A j)).val := by rw [invol]; exact right
      have eq : swapAt P m S j = some ⟨A j,good⟩ := by
        simp only [swapAt,show ¬ j.val < (CatalystSplitting.A_S S.val j).val from left,
          dite_false,show (CatalystSplitting.A_S S.val j).val < j.val from right,dite_true]
        rfl
      rw [eq,Option.some.injEq]
      constructor
      · intro h
        exact Or.inr (by rw [← congrArg Subtype.val h]; exact invol j)
      · rintro (h|h)
        · rw [h] at ht
          omega
        · apply Subtype.ext
          change A j = τ.val
          rw [← h,invol]
    · have same : A j = j := ZMod.val_injective _ (by omega)
      have eq : swapAt P m S j = none := by
        simp only [swapAt,show ¬ j.val < (CatalystSplitting.A_S S.val j).val from left,
          dite_false,show ¬ (CatalystSplitting.A_S S.val j).val < j.val from right]
      rw [eq]
      constructor
      · intro bad
        cases bad
      · rintro (h|h)
        · rw [h,same] at ht
          omega
        · have : τ.val = j := by rw [← same,← h,invol]
          rw [this,same] at ht
          omega

/-- The coordinate and presence queries describe the actual selected
swap. At a fixed point the coordinate remains unchanged. -/
theorem swapQueries_swapAt (P : PairData) (m : P.T2) (S : CatalystSplitting.Subsets (P.k2 m))
    (x : ZMod (2^P.k2 m)) (n card j : Query) (t : Input) (i : ℕ)
    (nVal : n.eval t i = 2^P.k2 m) (cardVal : card.eval t i = S.val.card)
    (jVal : j.eval t i = x.val) :
    (swapFirstQuery n card j).eval t i =
      ((swapAt P m S x).map (fun τ => τ.val.val)).getD x.val ∧
    (swapPresentQuery n card j).eval t i = (swapAt P m S x).isSome.toNat := by
  obtain ⟨first,present⟩ := swapQueries_eval S.val x n card j t i nVal cardVal jVal
  let v := CatalystSplitting.A_S S.val x
  rw [first,present]
  change min x.val v.val = _ ∧ (decide (x ≠ v)).toNat = _
  by_cases h₁ : x.val < v.val
  · simp only [swapAt,show x.val < (CatalystSplitting.A_S S.val x).val from h₁,
      dite_true,Option.map_some,Option.getD_some,Option.isSome_some,Bool.toNat_true]
    have unequal : x ≠ v := fun h => (Nat.ne_of_lt h₁) (congrArg ZMod.val h)
    rw [Nat.min_eq_left h₁.le,decide_eq_true unequal]
    exact ⟨rfl,rfl⟩
  · by_cases h₂ : v.val < x.val
    · simp only [swapAt,show ¬ x.val < (CatalystSplitting.A_S S.val x).val from h₁,
        dite_false,show (CatalystSplitting.A_S S.val x).val < x.val from h₂,dite_true,
        Option.map_some,Option.getD_some,Option.isSome_some,Bool.toNat_true]
      have unequal : x ≠ v := fun h => (Nat.ne_of_lt h₂) (congrArg ZMod.val h.symm)
      rw [Nat.min_eq_right h₂.le,decide_eq_true unequal]
      exact ⟨rfl,rfl⟩
    · simp only [swapAt,show ¬ x.val < (CatalystSplitting.A_S S.val x).val from h₁,
        dite_false,show ¬ (CatalystSplitting.A_S S.val x).val < x.val from h₂,
        Option.map_none,Option.getD_none,Option.isSome_none,Bool.toNat_false]
      have eq : x = v := ZMod.val_injective _ (by omega)
      rw [Nat.min_eq_left (Nat.le_of_not_gt h₂),decide_eq_false (fun h => h eq)]
      exact ⟨rfl,rfl⟩

/-- The source query's optional swap determines the whole outer shift.
A fixed point produces no inner contribution. -/
theorem outerShiftTerms_swapAt (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (j : ZMod (2^(pairData c J).k2 m)) :
    outerShiftTerms z c J m S j =
      ((swapAt (pairData c J) m S j).map (fun τ => innerDeltaTerms z c J ⟨m,S,τ⟩)).getD [] := by
  unfold outerShiftTerms
  let candidates := (Finset.univ : Finset ((pairData c J).Tau m S)).filter
    fun τ => τ.val = j ∨ CatalystSplitting.A_S S.val τ.val = j
  have belongs (τ : (pairData c J).Tau m S) :
      τ ∈ candidates ↔ swapAt (pairData c J) m S j = some τ := by
    simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,swapAt_eq_some]
  change candidates.toList.flatMap _ = _
  cases h : swapAt (pairData c J) m S j with
  | none =>
    have empty : candidates = ∅ := by
      ext τ
      simp [belongs τ,h]
    rw [empty]
    simp
  | some τ =>
    have one : candidates = {τ} := by
      ext u
      simp only [belongs u,h,Option.some.injEq,Finset.mem_singleton]
      exact eq_comm
    rw [one,Finset.toList_singleton]
    simp

end DepthReduction.Uniform.TerminalMergeBanks
