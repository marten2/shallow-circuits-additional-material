module

public import DepthReduction.Uniform.TerminalMergeGraphEdgeTally

/-! # Count every outer graph port before a source descriptor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev GraphMonomial (right : Bool) (P : PairData) :=
  {u : Fin (allocationBank right P).length // (allocationBank right P).get u ≠ []}

private def outerGraphCountIfNonempty (right : Bool) (bound : ℕ) (target : Query) : Query :=
  let arity := allocationTermArity right 4 pairIndexValue pairNameValue
  chooseQuery (eqQuery arity (smallQuery 0)) (smallQuery 0)
    (outerGraphSourceCountBefore right 4 bound pairIndexValue pairNameValue (.reindex target (smallQuery 0)))

@[no_expose] def rawOuterGraphCountBefore (right : Bool) (bound : ℕ) (target : Query) : Query :=
  allocationSum rawPairSlots (outerGraphCountIfNonempty right bound target)

private theorem outerGraphCountIfNonempty_eval (right : Bool) (bound : ℕ) (target : Query) (t : Input) (i : ℕ) :
    (outerGraphCountIfNonempty right bound target).eval t i =
      if (allocationTermArity right 4 pairIndexValue pairNameValue).eval t i = 0 then 0 else
        (outerGraphSourceCountBefore right 4 bound pairIndexValue pairNameValue (.reindex target (smallQuery 0))).eval t i := by
  unfold outerGraphCountIfNonempty
  rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),eqQuery_eval,smallQuery_eval]
  by_cases zero : (allocationTermArity right 4 pairIndexValue pairNameValue).eval t i = 0 <;> simp [zero,smallQuery_eval]

private theorem rawOuterGraphCountBefore_eval (right : Bool) (bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (val : ∀ J : Fin (nPairs c), GraphMonomial right (pairData c J) → ℕ)
    (real : ∀ (J : Fin (nPairs c)) (m : GraphMonomial right (pairData c J)) (r : ℕ),
      let t := mergeTape cuts (encodedBanks c name)
      r < (t.length+2)^4 → pairIndexValue.eval t r = J.val → pairNameValue.eval t r = m.val.val →
      (outerGraphSourceCountBefore right 4 bound pairIndexValue pairNameValue (.reindex target (smallQuery 0))).eval t r = val J m) :
    (rawOuterGraphCountBefore right bound target).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ m : GraphMonomial right (pairData c J), val J m := by
  let t := mergeTape cuts (encodedBanks c name)
  let W := outerGraphCountIfNonempty right bound target
  let S := t.length+1
  change (allocationSum rawPairSlots W).eval t 0 = _
  rw [allocationSum_eval,rawPairSlots_eval c name cuts,← Fin.sum_univ_eq_sum_range]
  have rect : (∑ i : Fin (nPairs c*S), W.eval t i.val) =
      ∑ J : Fin (nPairs c), ∑ m : Fin S, W.eval t (mergePosition t J.val m.val) := by
    rw [← (finProdFinEquiv (m := nPairs c) (n := S)).sum_comp (fun i => W.eval t i.val), Fintype.sum_prod_type]
    simp only [finProdFinEquiv_apply_val,S,mergePosition,Nat.mul_comm,Nat.add_comm]
  change (∑ i : Fin (nPairs c*S), _) = _
  rw [rect]
  apply Finset.sum_congr rfl
  intro J _
  let P := pairData c J
  let orig := allocationBank right P
  let T := GraphMonomial right P
  let F (i : Fin S) := W.eval t (mergePosition t J.val i.val)
  have size : orig.length ≤ S := (allocationBank_fits right c name cuts hd hro J.val).trans (Nat.le_succ t.length)
  let emb : T ↪ Fin S := ⟨fun i => i.val.castLE size, fun a b eq => Subtype.ext (Fin.ext (congrArg (fun q : Fin S => q.val) eq))⟩
  have pick (i : Fin S) := pairKey_eval t J.val i.val (encodedPairIndex_fits c name cuts J) i.isLt
  have jFit : J.val ≤ t.length := encodedPairIndex_fits c name cuts J
  have room (i : Fin S) : mergePosition t J.val i.val < (t.length+2)^4 :=
    mergePosition_bound t J.val i.val (by omega) i.isLt
  have ar (i : Fin S) : (allocationTermArity right 4 pairIndexValue pairNameValue).eval t
      (mergePosition t J.val i.val) = ((orig[i.val]?).getD []).length :=
    allocationTermArity_eval right 4 pairIndexValue pairNameValue c name cuts hd hro J.val t _ i.val
      rfl (room i) (pick i).1 (pick i).2
  change ∑ m : Fin S, F m = ∑ m : T, val J m
  calc
    _ = ∑ m ∈ (Finset.univ : Finset T).map emb, F m := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ off
      have zero : ((orig[i.val]?).getD []).length = 0 := by
        by_cases hit : i.val < orig.length
        · have empty : orig.get ⟨i.val,hit⟩ = [] := by
            by_contra some
            apply off
            exact Finset.mem_map.mpr ⟨⟨⟨i.val,hit⟩,some⟩,Finset.mem_univ _,rfl⟩
          rw [List.getElem?_eq_getElem hit,Option.getD_some]
          exact congrArg List.length empty
        · rw [List.getElem?_eq_none (Nat.le_of_not_gt hit)]
          rfl
      change (outerGraphCountIfNonempty right bound target).eval t _ = 0
      rw [outerGraphCountIfNonempty_eval,ar i,zero,if_pos rfl]
    _ = ∑ m : T, F (emb m) := Finset.sum_map _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      change (outerGraphCountIfNonempty right bound target).eval t _ = _
      rw [outerGraphCountIfNonempty_eval,ar (emb m)]
      have hit : (emb m).val < orig.length := m.val.isLt
      rw [List.getElem?_eq_getElem hit,Option.getD_some]
      have nz : (orig.get m.val).length ≠ 0 := fun h => m.property (List.length_eq_zero_iff.mp h)
      rw [if_neg (show orig[(emb m).val].length ≠ 0 from nz)]
      exact real J m _ (room (emb m)) (pick (emb m)).1 (pick (emb m)).2

theorem rawOuterGraphCountBefore_left (bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    (rawOuterGraphCountBefore false bound target).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ m : (pairData c J).T1,
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k1_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inl m,e.1,e.2⟩⟩ <
          target.eval (mergeTape cuts (encodedBanks c name)) 0).card := by
  apply rawOuterGraphCountBefore_eval _ _ _ c name cuts hd hro
  intro J m r
  dsimp only
  intro room jVal mVal
  let t := mergeTape cuts (encodedBanks c name)
  rw [outerGraphSourceCountBefore_left 4 bound pairIndexValue pairNameValue _ c name cuts hd hro J m t r
    rfl room (Width.k1_le bounded J.val m) jVal mVal]
  simp only [Query.eval,smallQuery_eval]
  rfl

theorem rawOuterGraphCountBefore_right (bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) :
    (rawOuterGraphCountBefore true bound target).eval (mergeTape cuts (encodedBanks c name)) 0 =
      ∑ J : Fin (nPairs c), ∑ m : (pairData c J).T2,
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k2_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inr (.inl m),e.1,e.2⟩⟩ <
          target.eval (mergeTape cuts (encodedBanks c name)) 0).card := by
  apply rawOuterGraphCountBefore_eval _ _ _ c name cuts hd hro
  intro J m r
  dsimp only
  intro room jVal mVal
  let t := mergeTape cuts (encodedBanks c name)
  rw [outerGraphSourceCountBefore_right 4 bound pairIndexValue pairNameValue _ c name cuts hd hro J m t r
    rfl room (Width.k2_le bounded J.val m) jVal mVal]
  simp only [Query.eval,smallQuery_eval]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
