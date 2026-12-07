module

public import DepthReduction.Uniform.TerminalMergePhaseAllocation

/-! # Exact local GraphPhase scratch ranks

GraphPhase uses a fresh port for each matching edge of each nonempty
catalyst subset. Sort the subsets by mask and the matching edges by their
even endpoint, with both ranks given by their source coordinates.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalOrdinaryElimination CircuitCode SerializedSeedNames
  ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev GraphEdges {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :=
  {e : ZMod (2^k) × ZMod (2^k) // e ∈ (Popout.catReg hk S).matchEdges (Popout.catReg hk S).B}

private theorem bEdgesLength {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (bEdges hk S).length = 2^k/2 := by
  simp [bEdges,evenCoords]

private theorem bEdgesNodup {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    (bEdges hk S).Nodup :=
  (bEdges_perm hk S).nodup_iff.mpr (Finset.nodup_toList _)

/-- The allocated graph ports of one subset are in the even-vertex order. -/
@[no_expose] def graphEdgeLocalRank {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k) :
    GraphEdges hk S ≃ Fin (2^k/2) :=
  (Equiv.subtypeEquivRight (fun _ => (Finset.mem_toList.symm.trans (bEdges_perm hk S).mem_iff.symm)))
    |>.trans (((bEdgesNodup hk S).getEquiv _).symm.trans (finCongr (bEdgesLength hk S)))

theorem graphEdgeLocalRank_val {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (e : GraphEdges hk S) : (graphEdgeLocalRank hk S e).val = e.val.1.val / 2 := by
  have mem : e.val ∈ bEdges hk S := (bEdges_perm hk S).mem_iff.mpr (Finset.mem_toList.mpr e.property)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  have fit : i.val < 2^k/2 := i.isLt.trans_le (bEdgesLength hk S).le
  have evenFit : 2 * i.val < 2^k := by omega
  have vertex : 2*i.val = e.val.1.val := by
    have vv := congrArg (fun p : ZMod (2^k) × ZMod (2^k) => p.1.val) hi
    simpa only [bEdges,evenCoords,List.get_eq_getElem,List.getElem_map,List.getElem_range,
      ZMod.val_natCast,Nat.mod_eq_of_lt evenFit] using vv
  have idx : (graphEdgeLocalRank hk S e).val = i.val := by
    change (bEdges hk S).idxOf e.val = i.val
    rw [← hi]
    exact (bEdgesNodup hk S).idxOf_getElem i.val i.isLt
  rw [idx,← vertex]
  omega

private def nonzeroMaskRank (k : ℕ) : CatalystSplitting.Subsets k ≃ Fin (2^k-1) where
  toFun S := ⟨subsetName S-1, by
    have lo := subsetName_positive S
    have hi := subsetName_lt S
    omega⟩
  invFun i := subsetFromName k (i.val+1) (by omega) (by have := i.isLt; omega)
  left_inv S := subsetName_injective <| by
    change subsetName (subsetFromName k (subsetName S-1+1) _ _) = subsetName S
    rw [subsetFromName_spec]
    have lo := subsetName_positive S
    omega
  right_inv i := Fin.ext <| by
    change subsetName (subsetFromName k (i.val+1) _ _) - 1 = i.val
    rw [subsetFromName_spec]
    omega

/-- Coordinates of all scratch positions for the `B` graph of one catalyst. -/
@[no_expose] def catalystGraphRank {k : ℕ} (hk : 1 ≤ k) :
    (Σ S : CatalystSplitting.Subsets k, GraphEdges hk S) ≃ Fin ((2^k-1)*(2^k/2)) :=
  (Equiv.sigmaCongrRight (graphEdgeLocalRank hk)).trans <|
    (Equiv.sigmaEquivProd _ _).trans <|
      (Equiv.prodCongr (nonzeroMaskRank k) (Equiv.refl _)).trans finProdFinEquiv

theorem catalystGraphRank_val {k : ℕ} (hk : 1 ≤ k)
    (e : Σ S : CatalystSplitting.Subsets k, GraphEdges hk S) :
    (catalystGraphRank hk e).val = (subsetName e.1-1)*(2^k/2)+(e.2.val.1.val/2) := by
  change (finProdFinEquiv (nonzeroMaskRank k e.1, graphEdgeLocalRank hk e.1 e.2)).val = _
  rw [finProdFinEquiv_apply_val,graphEdgeLocalRank_val]
  change e.2.val.1.val/2 + (2^k/2)*(subsetName e.1-1) = _
  rw [Nat.mul_comm,Nat.add_comm]

/-- Compute the local GraphPhase scratch offset from the bounded catalyst
arity, subset mask, and matching edge's even endpoint already on the source. -/
@[no_expose] def catalystGraphRankQuery (bound : ℕ) (arity subset even : Query) : Query :=
  let edges := .arithAt .div (modulusQuery bound arity) (smallQuery 2)
  .arithAt .add (.arithAt .mul (.arithAt .sub subset (smallQuery 1)) edges)
    (.arithAt .div even (smallQuery 2))

theorem catalystGraphRankQuery_eval (bound : ℕ) (arity subset even : Query) (t : Input) (i : ℕ)
    {k : ℕ} (hk : 1 ≤ k) (fit : k ≤ bound) (e : Σ S : CatalystSplitting.Subsets k, GraphEdges hk S)
    (arityVal : arity.eval t i = k) (maskVal : subset.eval t i = subsetName e.1)
    (coordVal : even.eval t i = e.2.val.1.val) :
    (catalystGraphRankQuery bound arity subset even).eval t i = (catalystGraphRank hk e).val := by
  change (subset.eval t i - (smallQuery 1).eval t i) *
    ((modulusQuery bound arity).eval t i / (smallQuery 2).eval t i) + even.eval t i / (smallQuery 2).eval t i = _
  rw [modulusQuery_eval _ _ _ _ (arityVal.symm ▸ fit),arityVal,maskVal,coordVal,
    smallQuery_eval,smallQuery_eval,catalystGraphRank_val]

end

end DepthReduction.Uniform.TerminalMergeReceiver
