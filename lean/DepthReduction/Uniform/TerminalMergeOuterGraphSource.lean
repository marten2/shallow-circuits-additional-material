module

public import DepthReduction.Uniform.TerminalMergeGraphEdgeLayout
public import DepthReduction.Uniform.TerminalMergeOuterWidth

/-! # Source descriptors for the native outer GraphPhase ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  ShorProductCoefficientStream PairingQueries

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def outerGraphControl (right : Bool) (pair mono subset coord : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair
    (pairQuery (smallQuery (if right then 6 else 5)) (pairQuery mono (pairQuery subset coord))))

/-- Read the native `B` matching through arity, subset and even-coordinate
fields of an actual left or right source monomial. -/
@[no_expose] def outerGraphPortKeyQuery (right : Bool) (degree bound : ℕ)
    (pair mono subset even : Query) : Query :=
  let arity := allocationTermArity right degree pair mono
  let odd := bEndpointQuery (modulusQuery bound arity) even
  pairQuery (outerGraphControl right pair mono subset even) (outerGraphControl right pair mono subset odd)

private theorem graphEdge_mate {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (e : GraphEdges hk S) : e.val.2 = (Popout.catReg hk S).B e.val.1 := by
  rcases e with ⟨⟨u,v⟩,mem⟩
  unfold SwitchedReadout.Register.matchEdges at mem
  obtain ⟨a,_,same⟩ := Finset.mem_image.mp mem
  have p := congrArg Prod.fst same
  change a = u at p
  subst a
  exact (congrArg Prod.snd same).symm

private theorem outerGraphPortKeyQuery_eval (right : Bool) (degree bound : ℕ)
    (pair mono subset even : Query) (t : Input) (r : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (fit : k ≤ bound) (S : CatalystSplitting.Subsets k) (e : GraphEdges hk S)
    (arity : (allocationTermArity right degree pair mono).eval t r = k)
    (mask : subset.eval t r = subsetName S) (coord : even.eval t r = e.val.1.val) :
    let code (u : ℕ) := Nat.pair 1 (Nat.pair (pair.eval t r)
      (Nat.pair (if right then 6 else 5) (Nat.pair (mono.eval t r) (Nat.pair (subsetName S) u))))
    (outerGraphPortKeyQuery right degree bound pair mono subset even).eval t r = Nat.pair (code e.val.1.val) (code e.val.2.val) := by
  let n := modulusQuery bound (allocationTermArity right degree pair mono)
  have width : n.eval t r = 2^k := by
    change (modulusQuery bound (allocationTermArity right degree pair mono)).eval t r = 2^k
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
  have odd : (bEndpointQuery n even).eval t r = e.val.2.val := by
    rw [bEndpointQuery_eval,width,coord,graphEdge_mate hk S e,catalystB_val]
  dsimp only
  rw [outerGraphPortKeyQuery,pairQuery_eval]
  change Nat.pair ((outerGraphControl right pair mono subset even).eval t r)
    ((outerGraphControl right pair mono subset (bEndpointQuery n even)).eval t r) = _
  simp only [outerGraphControl,pairQuery_eval,smallQuery_eval,mask,coord,odd]

/-- The selected left graph edge's two controls and its local scratch
index are computed from the actual source frame. -/
theorem outerGraphPortKeyQuery_left (degree bound : ℕ) (pair mono subset even : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (e : GraphEdges ((pairData c J).k1_pos m) S) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (fit : (pairData c J).k1 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (mask : subset.eval t r = subsetName S) (coord : even.eval t r = e.val.1.val) :
    (outerGraphPortKeyQuery false degree bound pair mono subset even).eval t r =
      graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inl m,S,e⟩⟩ ∧
      (catalystGraphRankQuery bound (allocationTermArity false degree pair mono) subset even).eval t r =
        (catalystGraphRank ((pairData c J).k1_pos m) ⟨S,e⟩).val := by
  have width : (allocationTermArity false degree pair mono).eval t r = (pairData c J).k1 m := by
    rw [allocationTermArity_eval false degree pair mono c name cuts hd hro J.val t r m.val.val raw room jVal mVal]
    change ((pairData c J).D1[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  refine ⟨?_, catalystGraphRankQuery_eval _ _ _ _ _ _ _ fit ⟨S,e⟩ width mask coord⟩
  rw [outerGraphPortKeyQuery_eval false degree bound pair mono subset even t r _ fit S e width mask coord, jVal,mVal]
  rfl

/-- The same physical descriptor and local rank for the selected right
catalyst, with the right-bank arity read from the source. -/
theorem outerGraphPortKeyQuery_right (degree bound : ℕ) (pair mono subset even : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (e : GraphEdges ((pairData c J).k2_pos m) S) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (fit : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (mask : subset.eval t r = subsetName S) (coord : even.eval t r = e.val.1.val) :
    (outerGraphPortKeyQuery true degree bound pair mono subset even).eval t r =
      graphPortKey (fun a : c.Register => name a.val) ⟨J,⟨.inr (.inl m),S,e⟩⟩ ∧
      (catalystGraphRankQuery bound (allocationTermArity true degree pair mono) subset even).eval t r =
        (catalystGraphRank ((pairData c J).k2_pos m) ⟨S,e⟩).val := by
  have width : (allocationTermArity true degree pair mono).eval t r = (pairData c J).k2 m := by
    rw [allocationTermArity_eval true degree pair mono c name cuts hd hro J.val t r m.val.val raw room jVal mVal]
    change ((pairData c J).D2[m.val.val]?.getD []).length = _
    rw [List.getElem?_eq_getElem m.val.isLt,Option.getD_some]
    rfl
  refine ⟨?_, catalystGraphRankQuery_eval _ _ _ _ _ _ _ fit ⟨S,e⟩ width mask coord⟩
  rw [outerGraphPortKeyQuery_eval true degree bound pair mono subset even t r _ fit S e width mask coord,jVal,mVal]
  rfl

end DepthReduction.Uniform.TerminalMergeReceiver
