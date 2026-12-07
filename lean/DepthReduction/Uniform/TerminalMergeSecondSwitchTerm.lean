module

public import DepthReduction.Uniform.TerminalMergeSecondSwitchSlots

/-! # Three-literal inner switch records -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize

def innerSwitchPartnerQuery (conjugated : Bool) (f : InnerBaseFields) : Query :=
  if conjugated then abaEndpointQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint
  else bEndpointQuery f.modulus f.endpoint

noncomputable def innerSwitchPartner (conjugated : Bool) (P : PairData) (x : P.InnerIdx)
    (S : CatalystSplitting.Subsets (P.tOf x+2)) (u : ZMod (2^(P.tOf x+2))) : ZMod (2^(P.tOf x+2)) :=
  let K := P.catIn x S
  if conjugated then (K.A*K.B*K.A) u else K.B u

def innerSwitchRead (conjugated : Bool) (bound degree : ℕ) (f : InnerBaseFields) (slot : Query) :
    BoundedTermQuery 3 :=
  let coord := innerCoordQuery f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset
  ⟨smallQuery 3,fun i =>
    if i.val = 0 then switchLiteralQuery bound degree f.pair f.monomial f.factor slot
    else if i.val = 1 then coord f.endpoint
    else coord (innerSwitchPartnerQuery conjugated f)⟩

noncomputable def innerSwitchReadTerm (conjugated : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2))) : List (Sym c) :=
  let P := pairData c J
  let k := P.kinCoord x S
  let w := recvOr c J (inRecv c J x)
  [w (((P.litOf x).slots p).wire),w (k u),w (k (innerSwitchPartner conjugated P x S u))]

/-- Bound of five bits for the inner subset mask follows from its source
descriptor, independent of the two source polynomial widths. -/
theorem innerArity_le_five {P : PairData} (x : P.InnerIdx) : P.tOf x + 2 ≤ 5 := by
  unfold tOf
  cases P.litOf x <;> simp [Lit.t]

theorem innerSwitchPartner_eval (conjugated : Bool) (P : PairData) (x : P.InnerIdx)
    (S : CatalystSplitting.Subsets (P.tOf x+2)) (u : ZMod (2^(P.tOf x+2)))
    (f : InnerBaseFields) (t : Input) (i : ℕ)
    (iVal : f.innerSubset.eval t i = subsetName S) (nVal : f.modulus.eval t i = 2^(P.tOf x+2))
    (uVal : f.endpoint.eval t i = u.val) :
    (innerSwitchPartnerQuery conjugated f).eval t i = (innerSwitchPartner conjugated P x S u).val := by
  cases conjugated
  · change (bEndpointQuery f.modulus f.endpoint).eval t i = ((P.catIn x S).B u).val
    rw [bEndpointQuery_eval,nVal,uVal,catalystB_val]
  · let K := P.catIn x S
    change (abaEndpointQuery f.modulus (maskCardQuery 5 f.innerSubset) f.endpoint).eval t i = ((K.A*K.B*K.A) u).val
    rw [abaEndpointQuery_eval,nVal,uVal,maskCardQuery_subset_eval _ _ _ _ _ (innerArity_le_five x) iVal,
      catalystABA_val]

theorem innerSwitchRead_matches (conjugated : Bool) (bound degree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2))) (f : InnerBaseFields) (slot : Query)
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name)) (room : i < (t.length+2)^degree)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : f.pair.eval t i = J.val) (mVal : f.monomial.eval t i = x.1.val.val)
    (sVal : f.outerSubset.eval t i = subsetName x.2.1) (tVal : f.swap.eval t i = x.2.2.1.val.val)
    (rVal : f.factor.eval t i = factorName (fun a : ActiveY c J => name a.val.val) ((pairData c J).litOf x))
    (iVal : f.innerSubset.eval t i = subsetName S) (nVal : f.modulus.eval t i = 2^((pairData c J).tOf x+2))
    (uVal : f.endpoint.eval t i = u.val) (pVal : slot.eval t i = p.val) :
    (innerSwitchRead conjugated bound degree f slot).Matches t i (factorSymbolicName (fun a => name a.val))
      (some (innerSwitchReadTerm conjugated c J x S p u)) := by
  let P := pairData c J
  let old : c.Register → ℕ := fun a => name a.val
  have partner := innerSwitchPartner_eval conjugated P x S u f t i iVal nVal uVal
  have locate (q : Query) (w : ZMod (2^(P.tOf x+2))) (h : q.eval t i = w.val) :=
    innerCoordQuery_descriptor_eval c old J (inRecv c J x) x S w t i
      f.pair f.monomial f.outerSubset f.swap f.factor f.innerSubset q jVal mVal sVal tVal rVal iVal h
  have sampled := switchLiteralQuery_eval bound degree f.pair f.monomial f.factor slot
    c name inj cuts table hd hro J x.1 (P.litOf x) p t i raw room leftArity jVal mVal rVal pVal
  rw [factorReceiver_eq_inRecv] at sampled
  refine ⟨by simp [innerSwitchReadTerm],by simp [innerSwitchReadTerm],by simp [innerSwitchRead,innerSwitchReadTerm],?_⟩
  intro j w h
  fin_cases j
  · have eq := Option.some.inj h
    subst w
    exact sampled
  · have eq := Option.some.inj h
    subst w
    exact locate f.endpoint u uVal
  · have eq := Option.some.inj h
    subst w
    exact locate _ _ partner

private theorem innerSwitchWireTerm_mem_terms (conjugated : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2)))
    (selected : p.succ.succ ∈ S.val) (even : Popout.oddBit (Kernels.inner_hk _) u = false)
    (different : ((pairData c J).catIn x S).B u ≠
      (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u) :
    [(((pairData c J).litOf x).slots p).wire,(pairData c J).kinCoord x S u,
      (pairData c J).kinCoord x S (innerSwitchPartner conjugated (pairData c J) x S u)] ∈
        innerTerms (pairData c J) x S := by
  let P := pairData c J
  let k := P.kinCoord x S
  let v := innerSwitchPartner conjugated P x S u
  let w := ((P.litOf x).slots p).wire
  have mv : (u,v) ∈ switchCoords (Kernels.inner_hk _) S := by
    apply (switchCoords_perm (Kernels.inner_hk _) S).mem_iff.mpr
    apply Finset.mem_toList.mpr
    apply (switchEdges_iff (Kernels.inner_hk _) S u v).mpr
    refine ⟨even,different,?_⟩
    cases conjugated
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold innerTerms
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨w, List.mem_map.mpr ⟨p,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩),rfl⟩,
    List.mem_map.mpr ⟨(u,v),mv,rfl⟩⟩

theorem innerSwitchReadTerm_mem_mInR (conjugated : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2)))
    (selected : p.succ.succ ∈ S.val) (even : Popout.oddBit (Kernels.inner_hk _) u = false)
    (different : ((pairData c J).catIn x S).B u ≠
      (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u) :
    innerSwitchReadTerm conjugated c J x S p u ∈ mInR c J x S := by
  exact List.mem_map.mpr ⟨_,(innerTerms_perm _ x S).mem_iff.mp
    (innerSwitchWireTerm_mem_terms conjugated c J x S p u selected even different),rfl⟩

theorem innerSwitchReadTerm_mem_outerShift (conjugated z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (r : Fin ((pairData c J).hPrime m S).length)
    (inner : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,r⟩+2))
    (p : Fin ((pairData c J).tOf ⟨m,S,τ,r⟩)) (v : ZMod (2^((pairData c J).tOf ⟨m,S,τ,r⟩+2)))
    (swapped : swapAt (pairData c J) m S u = some τ)
    (includes : (if z then 1 else 0) ∈ inner.val) (selected : p.succ.succ ∈ inner.val)
    (even : Popout.oddBit (Kernels.inner_hk _) v = false)
    (different : ((pairData c J).catIn ⟨m,S,τ,r⟩ inner).B v ≠
      (((pairData c J).catIn ⟨m,S,τ,r⟩ inner).A*((pairData c J).catIn ⟨m,S,τ,r⟩ inner).B*((pairData c J).catIn ⟨m,S,τ,r⟩ inner).A) v) :
    innerSwitchReadTerm conjugated c J ⟨m,S,τ,r⟩ inner p v ∈ outerShiftTerms z c J m S u := by
  rw [outerShiftTerms_swapAt,swapped]
  apply List.mem_flatMap.mpr
  refine ⟨r,Finset.mem_toList.mpr (Finset.mem_univ _),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨inner,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,includes⟩),?_⟩
  apply List.mem_map.mpr
  exact ⟨_,innerSwitchWireTerm_mem_terms conjugated c J ⟨m,S,τ,r⟩ inner p v selected even different,rfl⟩

end DepthReduction.Uniform.TerminalMergeSchedule
