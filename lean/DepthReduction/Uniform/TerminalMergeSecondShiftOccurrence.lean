module

public import DepthReduction.Uniform.TerminalMergeSecondShiftCover

/-! # Every manuscript inner shift term has a canonical packed visit -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver

theorem innerShiftCandidate_complete (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (bound : ℕ) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (row : List (Sym c)) (swapped : swapAt (pairData c J) m S u = some τ)
    (mem : row ∈ outerShiftTerms z c J m S u) :
    ∃ slot < (orderedFactors (pairData c J) m S bound).length*innerRecordRadix,
      innerShiftCandidate z c J m S τ bound leftArity slot = some row := by
  let P := pairData c J
  rw [outerShiftTerms_swapAt,swapped] at mem
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp mem
  obtain ⟨T,selected,typed⟩ := List.mem_flatMap.mp hk
  let x : P.InnerIdx := ⟨m,S,τ,k⟩
  have includes : (if z then 1 else 0) ∈ T.val := (Finset.mem_filter.mp (Finset.mem_toList.mp selected)).2
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp typed
  change w ∈ innerTerms P x T at hw
  have cap := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (innerArity_le_five x)
  have subFit : subsetName T < 32 := (subsetName_lt T).trans_le cap
  have emit (v : ZMod (2^(P.tOf x+2))) (arm : ℕ) (armFit : arm < 7)
      (eq : innerRecordOption z c J x (subsetName T) (v.val/2) arm = some (w.map (recvOr c J (inRecv c J x)))) :
      ∃ slot < (orderedFactors P m S bound).length*innerRecordRadix,
        innerShiftCandidate z c J m S τ bound leftArity slot = some (w.map (recvOr c J (inRecv c J x))) := by
    have vFit : v.val < 32 := v.val_lt.trans_le cap
    obtain ⟨slot,h,visit⟩ := innerShiftCandidate_visit z c J m S τ bound leftArity k (subsetName T)
      (v.val/2) arm subFit (by omega) armFit
    exact ⟨slot,h,visit.trans eq⟩
  simp only [innerTerms,List.mem_append] at hw
  rcases hw with base | shifted
  · obtain ⟨⟨v,v'⟩,edge,rfl⟩ := List.mem_map.mp base
    obtain ⟨origin,even,code⟩ := List.mem_map.mp edge
    obtain ⟨e,h⟩ := Prod.mk.inj code
    subst v
    subst v'
    exact emit origin 0 (by decide) (innerRecordOption_baseSlot z c J x T origin includes
      ((evenCoords_mem (Kernels.inner_hk _) origin).1 even))
  · obtain ⟨label,lit,term⟩ := List.mem_flatMap.mp shifted
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp lit
    obtain ⟨⟨v,v'⟩,edge,rfl⟩ := List.mem_map.mp term
    have litPos : p.succ.succ ∈ T.val := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    have edgeIn := Finset.mem_toList.mp ((switchCoords_perm (Kernels.inner_hk _) T).mem_iff.mp edge)
    obtain ⟨even,different,ends⟩ := (switchEdges_iff (Kernels.inner_hk _) T v v').mp edgeIn
    have pBound : p.val < P.tOf x := p.isLt
    have aBound := innerArity_le_five x
    rcases ends with h|h
    · subst v'
      exact emit v (switchArm false p.val) (by simp [switchArm]; omega)
        (innerRecordOption_switchSlot z false c J x T v p includes even litPos different)
    · subst v'
      exact emit v (switchArm true p.val) (by simp [switchArm]; omega)
        (innerRecordOption_switchSlot z true c J x T v p includes even litPos different)

end DepthReduction.Uniform.TerminalMergeSchedule
