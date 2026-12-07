module

public import DepthReduction.Uniform.TerminalBoundedProduct
public import DepthReduction.Uniform.TerminalMergeSecondFactorChart
public import DepthReduction.Uniform.TerminalMergeSecondSwap

/-! # A checked inner-catalyst base term on the factor descriptor chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Bank Manuscript Merge Pair PairData TerminalSeedSerialize TerminalMergeReceiver
  TerminalNameFlatten ShorProductExtensionPacking

structure InnerBaseFields where
  pair : Query
  monomial : Query
  outerSubset : Query
  swap : Query
  factor : Query
  innerSubset : Query
  modulus : Query
  endpoint : Query

/-- Base matching arm of an inner catalyst, as a term of maximum
arity three so it shares the switched arm's record type. -/
def innerBaseRead (f : InnerBaseFields) : BoundedTermQuery 3 :=
  let coord := innerCoordQuery f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset
  ⟨smallQuery 2,fun i => if i.val = 0 then coord f.endpoint
    else coord (bEndpointQuery f.modulus f.endpoint)⟩

noncomputable def innerBaseReadTerm (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) : List (Sym c) :=
  let k := (pairData c J).kinCoord x S
  let w := recvOr c J (inRecv c J x)
  [w (k u),w (k (((pairData c J).catIn x S).B u))]

theorem innerBaseRead_matches (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (f : InnerBaseFields) (t : Input) (i : ℕ)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1)
    (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun a => old (show ActiveY c J from a).val)
      ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t i = subsetName S)
    (nVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2)) (uVal : f.endpoint.eval t i = u.val) :
    (innerBaseRead f).Matches t i (factorSymbolicName old) (some (innerBaseReadTerm c J x S u)) := by
  let P := pairData c J
  have partner : (bEndpointQuery f.modulus f.endpoint).eval t i = ((P.catIn x S).B u).val := by
    rw [bEndpointQuery_eval,nVal,uVal,catalystB_val]
  have locate (q : Query) (w : ZMod (2^(P.tOf x+2))) (h : q.eval t i = w.val) :=
    innerCoordQuery_descriptor_eval c old J (inRecv c J x) x S w t i
      f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset q
      jVal mVal sVal tVal rVal iVal h
  refine ⟨by simp [innerBaseReadTerm],by simp [innerBaseReadTerm],by simp [innerBaseRead,innerBaseReadTerm],?_⟩
  intro j w h
  fin_cases j
  · have eq := Option.some.inj h
    subst w
    exact locate f.endpoint u uVal
  · have eq := Option.some.inj h
    subst w
    exact locate _ _ partner
  · simp [innerBaseReadTerm] at h

theorem innerBaseReadTerm_mem_mInR (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (u : ZMod (2^((pairData c J).tOf x+2))) (even : Popout.oddBit (Kernels.inner_hk _) u = false) :
    innerBaseReadTerm c J x S u ∈ mInR c J x S := by
  let P := pairData c J
  let k := P.kinCoord x S
  let v := (P.catIn x S).B u
  have raw : [k u,k v] ∈ innerTerms P x S := by
    unfold innerTerms
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(u,v),List.mem_map.mpr ⟨u,(evenCoords_mem (Kernels.inner_hk _) u).2 even,rfl⟩,rfl⟩
  exact List.mem_map.mpr ⟨[k u,k v],(innerTerms_perm P x S).mem_iff.mp raw,rfl⟩

/-- The two emitted records are an actual term of the selected outer
shift. The X and Z arms use prepared positions zero and one. -/
theorem innerBaseReadTerm_mem_outerShift (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (r : Fin ((pairData c J).hPrime m S).length)
    (inner : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,r⟩+2))
    (v : ZMod (2^((pairData c J).tOf ⟨m,S,τ,r⟩+2)))
    (swapped : swapAt (pairData c J) m S u = some τ)
    (includes : (if z then 1 else 0) ∈ inner.val)
    (even : Popout.oddBit (Kernels.inner_hk _) v = false) :
    innerBaseReadTerm c J ⟨m,S,τ,r⟩ inner v ∈ outerShiftTerms z c J m S u := by
  rw [outerShiftTerms_swapAt,swapped]
  apply List.mem_flatMap.mpr
  refine ⟨r,Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨inner,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,includes⟩),?_⟩
  let P := pairData c J
  let x : P.InnerIdx := ⟨m,S,τ,r⟩
  let k := P.kinCoord x inner
  let w := (P.catIn x inner).B v
  have raw : [k v,k w] ∈ innerTerms P x inner := by
    unfold innerTerms
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(v,w),List.mem_map.mpr ⟨v,(evenCoords_mem (Kernels.inner_hk _) v).2 even,rfl⟩,rfl⟩
  exact List.mem_map.mpr ⟨[k v,k w],raw,rfl⟩

end DepthReduction.Uniform.TerminalMergeBanks
