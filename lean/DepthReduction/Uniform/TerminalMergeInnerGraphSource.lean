module

public import DepthReduction.Uniform.TerminalMergeOuterGraphSource
public import DepthReduction.Uniform.TerminalMergeSecondFactorChart
public import DepthReduction.Uniform.TerminalMergeSecondModulus

/-! # Source descriptors for the native inner GraphPhase ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  ShorProductCoefficientStream PairingQueries

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- Read the two physical control descriptors from the source factor record.
The literal code determines the coordinate modulus and remains in the wire name. -/
@[no_expose] def innerGraphPortKeyQuery (pair mono outer swap factor inner even : Query) : Query :=
  let control := innerCoordQuery pair mono outer swap factor inner
  pairQuery (control even) (control (bEndpointQuery (innerModulusQuery factor) even))

private theorem innerGraphEdge_mate {k : ℕ} (hk : 1 ≤ k) (S : CatalystSplitting.Subsets k)
    (e : GraphEdges hk S) : e.val.2 = (Popout.catReg hk S).B e.val.1 := by
  rcases e with ⟨⟨u,v⟩,mem⟩
  unfold SwitchedReadout.Register.matchEdges at mem
  obtain ⟨a,_,same⟩ := Finset.mem_image.mp mem
  have p := congrArg Prod.fst same
  change a = u at p
  subst a
  exact (congrArg Prod.snd same).symm

theorem innerGraphPortKeyQuery_eval (pair mono outer swap factor inner even : Query)
    (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (e : GraphEdges ((pairData c J).catArity_pos (.inr (.inr x))) S) (t : Input) (r : ℕ)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (outerVal : outer.eval t r = subsetName x.2.1) (swapVal : swap.eval t r = x.2.2.1.val.val)
    (factorVal : factor.eval t r = factorName (fun a : ActiveY c J => old a.val) ((pairData c J).litOf x))
    (mask : inner.eval t r = subsetName S) (coord : even.eval t r = e.val.1.val) :
    (innerGraphPortKeyQuery pair mono outer swap factor inner even).eval t r =
      graphPortKey old ⟨J,⟨.inr (.inr x),S,e⟩⟩ ∧
      (catalystGraphRankQuery 5 (.arithAt .add (factorArityQuery factor) (smallQuery 2)) inner even).eval t r =
        (catalystGraphRank ((pairData c J).catArity_pos (.inr (.inr x))) ⟨S,e⟩).val := by
  let P := pairData c J
  let a := P.tOf x+2
  let word := fun b : ActiveY c J => old b.val
  have nVal : (innerModulusQuery factor).eval t r = 2^a :=
    innerModulusQuery_eval word factor t r (P.litOf x) factorVal
  have odd : (bEndpointQuery (innerModulusQuery factor) even).eval t r = e.val.2.val := by
    rw [bEndpointQuery_eval,nVal,coord,innerGraphEdge_mate _ S e,catalystB_val]
  have arity : (Query.arithAt .add (factorArityQuery factor) (smallQuery 2)).eval t r = a := by
    change (factorArityQuery factor).eval t r + (smallQuery 2).eval t r = a
    rw [factorArityQuery_eval word factor t r (P.litOf x) factorVal,smallQuery_eval]
    rfl
  have fit : a ≤ 5 := by have := P.tOf_le x; dsimp only [a]; omega
  refine ⟨?_, catalystGraphRankQuery_eval _ _ _ _ _ _ _ fit ⟨S,e⟩ arity mask coord⟩
  have site (q : Query) (u : ZMod (2^a)) (check : q.eval t r = u.val) :
      (innerCoordQuery pair mono outer swap factor inner q).eval t r =
        factorPositionCode old (.inr (.inl ⟨J,⟨P.kinCoord x S u,rfl⟩⟩)) := by
    have exactName := innerCoordQuery_descriptor_eval c old J (inRecv c J x) x S u t r
      pair mono outer swap factor inner q jVal mVal outerVal swapVal factorVal mask check
    rw [exactName]
    rfl
  rw [innerGraphPortKeyQuery,pairQuery_eval,site even e.val.1 coord,site _ e.val.2 odd]
  rfl

end DepthReduction.Uniform.TerminalMergeReceiver
