module

public import DepthReduction.Uniform.TerminalMergeGraphEdgeTally
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeSwap

/-! # Count every inner graph port of an addressed outer swap -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def innerGraphFactorCount (degree bound : ℕ) (pair mono subset swap target : Query) : Query :=
  let count := rightFactorCount degree bound pair mono subset
  let d := count.outputDegree
  let req := packedRequest degree d
  let slot := packedOffset degree d
  let lift := fun q => Query.reindex q req
  let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
  let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset) (packAddress stride req slot)
  innerGraphSourceCountBefore (degree+d) (lift pair) (lift mono) (lift subset) (lift swap) factor (lift target)

/-- Read the actual ordered factors of a right-bank monomial and sum
their lower-edge counts for the selected swap. -/
@[no_expose] def innerSwapGraphCountBefore (degree bound : ℕ) (pair mono subset swap target : Query) : Query :=
  indexedAllocationSum degree (rightFactorCount degree bound pair mono subset)
    (innerGraphFactorCount degree bound pair mono subset swap target)

def innerGraphCountSpec (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (boundary : ℕ) : ℕ :=
  (Finset.univ.filter fun e : Σ S, GraphEdges ((pairData c J).catArity_pos (.inr (.inr x))) S =>
    graphPortKey old ⟨J,⟨.inr (.inr x),e.1,e.2⟩⟩ < boundary).card

theorem innerSwapGraphCountBefore_eval (degree bound : ℕ) (pair mono subset swap target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (tVal : swap.eval t r = τ.val.val) :
    (innerSwapGraphCountBefore degree bound pair mono subset swap target).eval t r =
      ∑ i : Fin ((pairData c J).hPrime m S).length,
        innerGraphCountSpec c (fun a : c.Register => name a.val) J ⟨m,S,τ,i⟩ (target.eval t r) := by
  let P := pairData c J
  let old := fun a : c.Register => name a.val
  let n := (orderedFactors P m S bound).length
  let count := rightFactorCount degree bound pair mono subset
  let d := count.outputDegree
  let Q := innerGraphFactorCount degree bound pair mono subset swap target
  let rank := shiftFactorRank c J m S τ bound left
  have countVal : count.eval t r = n :=
    rightFactorCount_eval degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room arity jVal mVal sVal
  have selected (i : Fin n) : Q.eval t (addressOf t d r i.val) =
      innerGraphCountSpec c old J ⟨m,S,τ,rank i⟩ (target.eval t r) := by
    let b := addressOf t d r i.val
    let req := packedRequest degree d
    let slot := packedOffset degree d
    let stride := (rightFactorStream degree bound pair mono subset).lengthQuery.outputDegree
    let lift := fun query => Query.reindex query req
    let factor := Query.reindex (rightFactorRead degree bound stride pair mono subset) (packAddress stride req slot)
    have fit : i.val < (t.length+2)^d := i.isLt.trans (countVal ▸ count.eval_lt t r)
    have idx : b < (t.length+2)^(degree+d) := by
      simpa only [b,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := degree) (request := r) fit
    obtain ⟨atReq,atSlot⟩ := packedSplit_eval degree d t r i.val room fit
    have replay (u : Query) : (lift u).eval t b = u.eval t r := by simp only [lift,Query.eval,b,req,atReq]
    have addr : (packAddress stride req slot).eval t b = addressOf t stride r i.val := by
      rw [packAddress_eval,show req.eval t b = r from atReq,show slot.eval t b = i.val from atSlot]
    have ord : i.val < (t.length+2)^stride := i.isLt.trans
      (rightFactorOrdinal_lt degree bound pair mono subset c name inj cuts table hd hro J m S t r raw room
        arity jVal mVal sVal)
    let x : P.InnerIdx := ⟨m,S,τ,rank i⟩
    have code : factor.eval t b = factorName (fun a : ActiveY c J => name a.val.val) (P.litOf x) := by
      change (rightFactorRead degree bound stride pair mono subset).eval t ((packAddress stride req slot).eval t b) = _
      rw [addr,rightFactorRead_eval _ _ _ _ _ _ c name inj cuts table hd hro J m S t r i raw room ord
        arity jVal mVal sVal]
      exact congrArg (factorName _) (Classical.choose_spec (orderedFactor_litOf c J m S τ bound left i)).symm
    change (innerGraphSourceCountBefore (degree+d) (lift pair) (lift mono) (lift subset) (lift swap) factor (lift target)).eval t b = _
    rw [innerGraphSourceCountBefore_eval _ _ _ _ _ _ _ c old J x t b idx ((replay _).trans jVal)
      ((replay _).trans mVal) ((replay _).trans sVal) ((replay _).trans tVal) code,replay]
    rfl
  change (indexedAllocationSum degree count Q).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,countVal,← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl (fun i _ => selected i)]
  let score := fun i => innerGraphCountSpec c old J ⟨m,S,τ,i⟩ (target.eval t r)
  change ∑ i : Fin n, score (rank i) = ∑ i : Fin (P.hPrime m S).length, score i
  have rhs : ((Finset.univ : Finset (Fin (P.hPrime m S).length)).toList.map score).sum = ∑ i, score i := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rw [← List.toFinset_finRange n,List.sum_toFinset _ (List.nodup_finRange _),← rhs]
  simpa only [List.map_map,Function.comp_def] using ((shiftFactorRanks_perm c J m S τ bound left).map score).sum_eq

end

end DepthReduction.Uniform.TerminalMergeReceiver
