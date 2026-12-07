module

public import DepthReduction.Uniform.TerminalMergeCombinedInner

/-! # Canonical support of emitted native inner terms -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalSeedSerialize PairingQueries

noncomputable section

private theorem nativeSwitchSym (c : ActiveChain) (J : Fin (nPairs c))
    (receiver : Receiver c) (f : Lit (pairData c J)) (p : Fin f.t) (h : nativeInnerLabel f = true) :
    switchSymL c J f p = lit (recvOr c J receiver (f.slots p).wire) := by
  cases f <;> simp only [nativeInnerLabel,Bool.false_eq_true] at h
  · rfl
  · rfl

set_option maxHeartbeats 800000 in
theorem nativeInnerTerm_mem_combined (conj : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2)))
    (native : nativeInnerLabel ((pairData c J).litOf x) = true) (selected : p.succ.succ ∈ S.val)
    (even : Popout.oddBit (Kernels.inner_hk _) u = false)
    (different : ((pairData c J).catIn x S).B u ≠
      (((pairData c J).catIn x S).A*((pairData c J).catIn x S).B*((pairData c J).catIn x S).A) u) :
    innerSwitchReadTerm conj c J x S p u ∈ nativeInnerPart c J := by
  classical
  let P := pairData c J
  let v := innerSwitchPartner conj P x S u
  let coord := P.kinCoord x S
  let K := P.catIn x S
  let left := recvOr c J (inRecv c J x) ((P.litOf x).slots p).wire
  let z : P.SlotIdx := ⟨x,S,p⟩
  unfold nativeInnerPart nativeInnerTerm
  apply List.mem_flatMap.mpr
  refine ⟨z,?_,?_⟩
  · exact (nativeInnerKeys_mem c J z).mpr ⟨selected,native⟩
  have label : switchSym c J x p = lit left := nativeSwitchSym c J _ _ _ native
  have pairMem : (u,v) ∈ dqEdges K := by
    change (u,v) ∈ dqEdges (Popout.catReg (Kernels.inner_hk _) S)
    rw [dqEdges_catReg]
    apply (switchEdges_iff (Kernels.inner_hk _) S u v).mpr
    refine ⟨even,different,?_⟩
    cases conj <;> first | exact Or.inl rfl | exact Or.inr rfl
  have pair : [coord u,coord v] ∈ dqR K coord := by
    unfold dqR edgePoly quadPoly
    rw [List.map_map]
    exact List.mem_map.mpr ⟨(u,v),Finset.mem_toList.mpr pairMem,rfl⟩
  have coords (w : ZMod (2^(P.tOf x+2))) :
      recvOr c J (inRecv c J x) (coord w) = pairPos c J (coord w) := rfl
  change innerSwitchReadTerm conj c J x S p u ∈
    mul (switchSym c J x p) (Manuscript.rename (pairPos c J) (dqR K coord))
  rw [label]
  apply List.mem_flatMap.mpr
  refine ⟨[left],by simp [lit],List.mem_map.mpr ⟨[pairPos c J (coord u),pairPos c J (coord v)],?_,?_⟩⟩
  · exact List.mem_map.mpr ⟨[coord u,coord v],pair,rfl⟩
  · change [left,pairPos c J (coord u),pairPos c J (coord v)] =
      [left,recvOr c J (inRecv c J x) (coord u),recvOr c J (inRecv c J x) (coord v)]
    rw [coords,coords]


end

end DepthReduction.Uniform.TerminalMergeSchedule
