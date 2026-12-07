module

public import DepthReduction.Uniform.TerminalMergeOuterGraphTally

/-! # Count outer graph-edge descriptors at a packed raw source request -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def indexedOuterGraphContribution (right : Bool) (k bound : ℕ) (target : Query) : Query :=
  let d := rawPairSlots.outputDegree
  let index := packedOffset k d
  let pair := Query.reindex pairIndexValue index
  let mono := Query.reindex pairNameValue index
  let focus := Query.reindex target (packedRequest k d)
  let degree := k+d
  let arity := allocationTermArity right degree pair mono
  chooseQuery (eqQuery arity (smallQuery 0)) (smallQuery 0)
    (outerGraphSourceCountBefore right degree bound pair mono focus)

/-- Count all actual outer graph edges with smaller descriptors, relative
to a packed request from an enclosing physical gate serializer. -/
@[no_expose] def indexedOuterGraphCountBefore (right : Bool) (k bound : ℕ) (target : Query) : Query :=
  indexedAllocationSum k rawPairSlots (indexedOuterGraphContribution right k bound target)

private theorem indexedOuterGraphCountBefore_eval (right : Bool) (k bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (val : ∀ J : Fin (nPairs c), GraphMonomial right (pairData c J) → ℕ)
    (real : let t := mergeTape cuts (encodedBanks c name)
      ∀ (degree : ℕ) (pair mono focus : Query) (J : Fin (nPairs c)) (m : GraphMonomial right (pairData c J)) (i : ℕ),
      i < (t.length+2)^degree → pair.eval t i = J.val → mono.eval t i = m.val.val →
        focus.eval t i = target.eval t r →
        (outerGraphSourceCountBefore right degree bound pair mono focus).eval t i = val J m) :
    (indexedOuterGraphCountBefore right k bound target).eval (mergeTape cuts (encodedBanks c name)) r =
      ∑ J : Fin (nPairs c), ∑ m : GraphMonomial right (pairData c J), val J m := by
  let t := mergeTape cuts (encodedBanks c name)
  let d := rawPairSlots.outputDegree
  let degree := k+d
  let idx := packedOffset k d
  let pair := Query.reindex pairIndexValue idx
  let mono := Query.reindex pairNameValue idx
  let focus := Query.reindex target (packedRequest k d)
  let W := indexedOuterGraphContribution right k bound target
  let S := t.length+1
  let pos := addressOf t d r
  have room' : r < (t.length+2)^k := room
  have length : rawPairSlots.eval t r = nPairs c*S := rawPairSlots_eval c name cuts
  change (indexedAllocationSum k rawPairSlots W).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,length,← Fin.sum_univ_eq_sum_range]
  have rect : (∑ i : Fin (nPairs c*S), W.eval t (pos i.val)) =
      ∑ J : Fin (nPairs c), ∑ m : Fin S, W.eval t (pos (mergePosition t J.val m.val)) := by
    rw [← (finProdFinEquiv (m := nPairs c) (n := S)).sum_comp (fun i => W.eval t (pos i.val)), Fintype.sum_prod_type]
    simp only [finProdFinEquiv_apply_val,S,mergePosition,Nat.mul_comm,Nat.add_comm]
  change (∑ i : Fin (nPairs c*S), _) = _
  rw [rect]
  apply Finset.sum_congr rfl
  intro J _
  let P := pairData c J
  let orig := allocationBank right P
  let T := GraphMonomial right P
  let F (i : Fin S) := W.eval t (pos (mergePosition t J.val i.val))
  have size : orig.length ≤ S := (allocationBank_fits right c name cuts hd hro J.val).trans (Nat.le_succ t.length)
  let emb : T ↪ Fin S := ⟨fun i => i.val.castLE size, fun a b eq => Subtype.ext (Fin.ext (congrArg (fun q : Fin S => q.val) eq))⟩
  have fit (i : Fin S) : mergePosition t J.val i.val < (t.length+2)^d := by
    have low : mergePosition t J.val i.val < nPairs c*S := by
      change J.val*S+i.val < nPairs c*S
      have valid := Nat.mul_le_mul_right S J.isLt
      change (J.val+1)*S ≤ nPairs c*S at valid
      rw [Nat.add_mul,Nat.one_mul] at valid
      have hi := i.isLt
      omega
    exact low.trans (length ▸ rawPairSlots.eval_lt t r)
  have both (i : Fin S) : pos (mergePosition t J.val i.val) < (t.length+2)^degree := by
    simpa only [pos,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room',degree] using
      Query.requestAddress_lt (degree := k) (request := r) (fit i)
  have keys (i : Fin S) :
      pair.eval t (pos (mergePosition t J.val i.val)) = J.val ∧
        mono.eval t (pos (mergePosition t J.val i.val)) = i.val ∧
        focus.eval t (pos (mergePosition t J.val i.val)) = target.eval t r := by
    have points := packedSplit_eval k d t r (mergePosition t J.val i.val) room' (fit i)
    have pick := pairKey_eval t J.val i.val (encodedPairIndex_fits c name cuts J) i.isLt
    refine ⟨?_,?_,?_⟩
    · change pairIndexValue.eval t (idx.eval t (pos (mergePosition t J.val i.val))) = _
      rw [show idx.eval t (pos (mergePosition t J.val i.val)) = _ from points.2]
      exact pick.1
    · change pairNameValue.eval t (idx.eval t (pos (mergePosition t J.val i.val))) = _
      rw [show idx.eval t (pos (mergePosition t J.val i.val)) = _ from points.2]
      exact pick.2
    · change target.eval t ((packedRequest k d).eval t (pos (mergePosition t J.val i.val))) = _
      rw [show (packedRequest k d).eval t (pos (mergePosition t J.val i.val)) = _ from points.1]
  have ar (i : Fin S) : (allocationTermArity right degree pair mono).eval t
      (pos (mergePosition t J.val i.val)) = ((orig[i.val]?).getD []).length :=
    allocationTermArity_eval right degree pair mono c name cuts hd hro J.val t _ i.val
      rfl (both i) (keys i).1 (keys i).2.1
  have localCount (i : Fin S) : F i =
      if ((orig[i.val]?).getD []).length = 0 then 0 else
        (outerGraphSourceCountBefore right degree bound pair mono focus).eval t
          (pos (mergePosition t J.val i.val)) := by
    let j := pos (mergePosition t J.val i.val)
    let arity := allocationTermArity right degree pair mono
    change (chooseQuery (eqQuery arity (smallQuery 0)) (smallQuery 0)
        (outerGraphSourceCountBefore right degree bound pair mono focus)).eval t j = _
    rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),
      eqQuery_eval,show arity.eval t j = _ from ar i,smallQuery_eval]
    by_cases zero : ((orig[i.val]?).getD []).length = 0
    · simp [zero,smallQuery_eval]
    · rw [decide_eq_false zero,Bool.toNat_false,ite_eq_right (by decide),ite_eq_right zero]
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
      rw [localCount,zero,ite_eq_left rfl]
    _ = ∑ m : T, F (emb m) := Finset.sum_map _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [localCount]
      have hit : (emb m).val < orig.length := m.val.isLt
      rw [List.getElem?_eq_getElem hit,Option.getD_some]
      have nz : (orig.get m.val).length ≠ 0 := fun h => m.property (List.length_eq_zero_iff.mp h)
      rw [ite_eq_right (show orig[(emb m).val].length ≠ 0 from nz)]
      exact real degree pair mono focus J m _ (both (emb m)) (keys (emb m)).1 (keys (emb m)).2.1 (keys (emb m)).2.2

theorem indexedOuterGraphCountBefore_left (k bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    (indexedOuterGraphCountBefore false k bound target).eval (mergeTape cuts (encodedBanks c name)) r =
      ∑ J : Fin (nPairs c), ∑ m : (pairData c J).T1,
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k1_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inl m,e.1,e.2⟩⟩ <
          target.eval (mergeTape cuts (encodedBanks c name)) r).card := by
  apply indexedOuterGraphCountBefore_eval _ _ _ _ c name cuts hd hro r room
  dsimp only
  intro degree pair mono focus J m i cap jVal mVal f
  rw [outerGraphSourceCountBefore_left degree bound pair mono focus c name cuts hd hro J m
    (mergeTape cuts (encodedBanks c name)) i rfl cap (Width.k1_le bounded J.val m) jVal mVal,f]

theorem indexedOuterGraphCountBefore_right (k bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    (indexedOuterGraphCountBefore true k bound target).eval (mergeTape cuts (encodedBanks c name)) r =
      ∑ J : Fin (nPairs c), ∑ m : (pairData c J).T2,
      (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).k2_pos m) S =>
        graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inr (.inl m),e.1,e.2⟩⟩ <
          target.eval (mergeTape cuts (encodedBanks c name)) r).card := by
  apply indexedOuterGraphCountBefore_eval _ _ _ _ c name cuts hd hro r room
  dsimp only
  intro degree pair mono focus J m i cap jVal mVal f
  rw [outerGraphSourceCountBefore_right degree bound pair mono focus c name cuts hd hro J m
    (mergeTape cuts (encodedBanks c name)) i rfl cap (Width.k2_le bounded J.val m) jVal mVal,f]

end

end DepthReduction.Uniform.TerminalMergeReceiver
