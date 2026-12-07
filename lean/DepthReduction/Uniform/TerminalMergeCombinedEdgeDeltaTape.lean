module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgeDelta
public import DepthReduction.Uniform.TerminalMergePhiSlot

/-! # Emission of the selected switch-coordinate rows for a three-literal factor -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream

noncomputable section

open scoped Classical

def edgeDeltaCandidate (k : ℕ) (f : InnerBaseFields) : TermQuery :=
  let d := (smallQuery 512).outputDegree
  let lift := fun q => Query.reindex q (packedRequest k d)
  let slot := packedOffset k d
  let mask := Query.arithAt .add (smallQuery 16) (.arithAt .div slot (smallQuery 32))
  let point := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div slot (smallQuery 2)) (smallQuery 16))
  let arm := Query.arithAt .mod slot (smallQuery 2)
  let g : InnerBaseFields :=
    ⟨lift f.pair,lift f.monomial,lift f.outerSubset,lift f.swap,lift f.factor,mask,lift f.modulus,point⟩
  (phiEdgeRead arm g).guard (switchActiveQuery g.modulus (maskCardQuery 5 g.innerSubset) g.endpoint)

@[no_expose] def edgeDeltaTape (k : ℕ) (f : InnerBaseFields) : Transducer :=
  indexedCandidateBank k (smallQuery 512) (edgeDeltaCandidate k f)

set_option maxHeartbeats 600000 in
theorem edgeDeltaTape_output (k : ℕ) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (width : (pairData c J).tOf x = 3)
    (f : InnerBaseFields) (t : Input) (b : ℕ) (room : b < (t.length+2)^k)
    (jVal : f.pair.eval t b = J.val) (mVal : f.monomial.eval t b = x.1.val.val)
    (sVal : f.outerSubset.eval t b = subsetName x.2.1)
    (tVal : f.swap.eval t b = x.2.2.1.val.val)
    (rVal : f.factor.eval t b = factorName (fun w : ActiveY c J => old w.val) ((pairData c J).litOf x))
    (nVal : f.modulus.eval t b = 2^((pairData c J).tOf x+2)) :
    ∃ rows : Poly (Sym c), rows.Perm (edgeDeltaRows c J x) ∧
      indexedOutput k (edgeDeltaTape k f) t b =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName old)))) := by
  let P := pairData c J
  let count := smallQuery 512
  let d := count.outputDegree
  refine ⟨(List.range 512).filterMap (edgeDeltaGridSpec c J x width),edgeDeltaGrid_perm c J x width,?_⟩
  apply indexedCandidateBank_output k count _ t b 512 room _ _ (smallQuery_eval 512 t b)
  intro j hj
  let pos := addressOf t d b j
  let key := edgeDeltaGrid P x width ⟨j,hj⟩
  let S := key.1
  let u := key.2.1
  let arm := key.2.2
  let lift := fun q => Query.reindex q (packedRequest k d)
  let slot := packedOffset k d
  let mask := Query.arithAt .add (smallQuery 16) (.arithAt .div slot (smallQuery 32))
  let point := Query.arithAt .mul (smallQuery 2)
    (.arithAt .mod (.arithAt .div slot (smallQuery 2)) (smallQuery 16))
  let bit := Query.arithAt .mod slot (smallQuery 2)
  let g : InnerBaseFields :=
    ⟨lift f.pair,lift f.monomial,lift f.outerSubset,lift f.swap,lift f.factor,mask,lift f.modulus,point⟩
  have cap : 512 < (t.length+2)^d := smallQuery_eval 512 t b ▸ count.eval_lt t b
  obtain ⟨req,off⟩ := packedSplit_eval k d t b j room (hj.trans cap)
  have replay (q : Query) : (lift q).eval t pos = q.eval t b := by
    simp only [lift,Query.eval,pos,req]
  have maskVal : mask.eval t pos = subsetName S := by
    change mask.eval t pos = subsetName (edgeDeltaGrid P x width ⟨j,hj⟩).1
    rw [edgeDeltaGrid_mask]
    simp only [mask,Query.eval,Arith.eval,smallQuery_eval,slot,pos,off]
  have pointVal : point.eval t pos = u.val := by
    change point.eval t pos = (edgeDeltaGrid P x width ⟨j,hj⟩).2.1.val
    rw [edgeDeltaGrid_coord]
    simp only [point,Query.eval,Arith.eval,smallQuery_eval,slot,pos,off]
  have armVal : bit.eval t pos = arm.toNat := by
    change bit.eval t pos = (decide (j%2=1)).toNat
    simp only [bit,Query.eval,Arith.eval,smallQuery_eval,slot,pos,off]
    by_cases one : j%2 = 1
    · simp [one]
    · have zero : j%2 = 0 := by omega
      simp [zero]
  have modVal : g.modulus.eval t pos = 2^(P.tOf x+2) := (replay _).trans nVal
  have switched := switchActiveQuery_eval (Kernels.inner_hk _) S u g.modulus (maskCardQuery 5 g.innerSubset)
    g.endpoint t pos modVal (maskCardQuery_subset_eval _ _ _ _ _ (innerArity_le_five x) maskVal) pointVal
  have bytes := phiEdgeRead_matches c old J x S u arm g bit t pos ((replay _).trans jVal)
    ((replay _).trans mVal) ((replay _).trans sVal) ((replay _).trans tVal) ((replay _).trans rVal)
    maskVal modVal pointVal armVal
  have row : phiEdgeTerm c J x S (innerEdgeOf (Kernels.inner_hk _) S (u,arm)) =
      labelEdgeCore c J x S u (innerSwitchPartner arm P x S u) := rfl
  rw [row] at bytes
  have checked := TermQuery.guard_matches t pos (factorSymbolicName old) _ _ _ _ switched bytes
  change (edgeDeltaCandidate k f).Matches t pos _ (edgeDeltaGridSpec c J x width j)
  rw [edgeDeltaGridSpec,dite_eq_left hj]
  simpa only [edgeDeltaCandidate,edgeDeltaOption,decide_eq_true_eq,g,bit,slot,lift,mask,point,d,count,key,S,u,arm,P] using checked

end

end DepthReduction.Uniform.TerminalMergeSchedule
