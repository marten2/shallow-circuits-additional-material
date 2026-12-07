module

public import DepthReduction.Uniform.TerminalMergeSecondShiftKeys
public import DepthReduction.Uniform.TerminalMergeCombinedEdgeKeys

/-! # Multiplicity-preserving correctness for selected κ₂ shift rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver TerminalMergeRecords

noncomputable section

open scoped Classical

private def referenceAt (P : PairData) (x : P.InnerIdx)
    (T : CatalystSplitting.Subsets (P.tOf x+2)) :
    List (ZMod (2^(P.tOf x+2)) × Option (Fin (P.tOf x) × Bool)) :=
  ((evenCoords (2^(P.tOf x+2))).map fun u => (u,none)) ++
    ((P.litPos x T).flatMap fun p =>
      (Finset.univ.filter (innerEdgeLive (Kernels.inner_hk _) T)).toList.map
        fun (u,b) => (u,some (p,b)))

private theorem referenceAt_mem (P : PairData) (x : P.InnerIdx)
    (T : CatalystSplitting.Subsets (P.tOf x+2))
    (u : ZMod (2^(P.tOf x+2))) (arm : Option (Fin (P.tOf x) × Bool)) :
    (u,arm) ∈ referenceAt P x T ↔
      Popout.oddBit (Kernels.inner_hk _) u = false ∧
        match arm with
        | none => True
        | some (p, _) => p.succ.succ ∈ T.val ∧ (P.catIn x T).B u ≠
          ((P.catIn x T).A * (P.catIn x T).B * (P.catIn x T).A) u := by
  cases arm with
  | none => simp [referenceAt,evenCoords_mem]
  | some arm =>
    rcases arm with ⟨p,b⟩
    simp only [referenceAt,List.mem_append,List.mem_map,Prod.mk.injEq,reduceCtorEq,and_false,
      exists_false,false_or,List.mem_flatMap,Option.some.injEq,PairData.litPos,Finset.mem_toList,
      Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨q,hq,⟨v,d⟩,live,rfl,rfl,rfl⟩
      exact ⟨live.1,hq,live.2⟩
    · rintro ⟨even,hp,neq⟩
      exact ⟨p,hp,(u,b),⟨even,neq⟩,rfl,rfl,rfl⟩

private theorem referenceAt_nodup (P : PairData) (x : P.InnerIdx)
    (T : CatalystSplitting.Subsets (P.tOf x+2)) : (referenceAt P x T).Nodup := by
  unfold referenceAt
  refine List.Nodup.append (evenCoords_nodup.map ?_) (List.nodup_flatMap.mpr ⟨?_,?_⟩) ?_
  · intro _ _ e
    exact congrArg Prod.fst e
  · intro p _
    apply (Finset.nodup_toList _).map
    rintro ⟨u,b⟩ ⟨v,d⟩ eq
    simp only [Prod.mk.injEq,Option.some.injEq,true_and] at eq
    exact Prod.ext eq.1 eq.2
  · apply (Finset.nodup_toList _).imp
    intro p q ne key left right
    obtain ⟨⟨u,b⟩,_,eq⟩ := List.mem_map.mp left
    obtain ⟨⟨v,d⟩,_,eq'⟩ := List.mem_map.mp right
    have same := eq.trans eq'.symm
    exact ne (congrArg Prod.fst (Option.some.inj (congrArg Prod.snd same)))
  · intro key base sw
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp base
    obtain ⟨p,_,row⟩ := List.mem_flatMap.mp sw
    obtain ⟨⟨v,b⟩,_,eq⟩ := List.mem_map.mp row
    change (v,some (p,b)) = (u,none) at eq
    have impossible : some (p,b) = (none : Option (Fin (P.tOf x) × Bool)) :=
      congrArg (fun key : ZMod (2^(P.tOf x+2)) × Option (Fin (P.tOf x) × Bool) => key.2) eq
    cases impossible

@[no_expose] def shiftReferenceKeys (z : Bool) (P : PairData) (x : P.InnerIdx) : List (InnerShiftKey P x) :=
  ((Finset.univ : Finset (CatalystSplitting.Subsets (P.tOf x+2))).filter
    (fun T => (if z then 1 else 0) ∈ T.val)).toList.flatMap fun T =>
      (referenceAt P x T).map (Prod.mk T)

theorem shiftReferenceKeys_mem (z : Bool) (P : PairData) (x : P.InnerIdx)
    (a : InnerShiftKey P x) : a ∈ shiftReferenceKeys z P x ↔ shiftKeyLive z a := by
  rcases a with ⟨T,u,w⟩
  simp only [shiftReferenceKeys,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨S,hS,v,hv,rfl,rfl⟩
    exact ⟨hS,(referenceAt_mem P x _ u w).mp hv⟩
  · intro live
    exact ⟨T,live.1,(u,w),(referenceAt_mem P x T u w).mpr live.2,rfl,rfl⟩

private theorem shiftReferenceKeys_nodup (z : Bool) (P : PairData) (x : P.InnerIdx) :
    (shiftReferenceKeys z P x).Nodup := by
  unfold shiftReferenceKeys
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro T _
    exact (referenceAt_nodup P x T).map (fun _ _ h => congrArg Prod.snd h)
  · apply (Finset.nodup_toList _).imp
    intro T S ne key left right
    obtain ⟨u,_,eq⟩ := List.mem_map.mp left
    obtain ⟨v,_,eq'⟩ := List.mem_map.mp right
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))

theorem shiftRectangleKeys_perm (z : Bool) (P : PairData) (x : P.InnerIdx) :
    ((List.range innerRecordRadix).filterMap (shiftRectangleKey z P x)).Perm
      (shiftReferenceKeys z P x) := by
  have nodup : ((List.range innerRecordRadix).filterMap (shiftRectangleKey z P x)).Nodup :=
    List.nodup_range.filterMap fun i j a hi hj =>
      (shiftRectangleKey_right z P x i a hi).2.symm.trans (shiftRectangleKey_right z P x j a hj).2
  apply (List.perm_ext_iff_of_nodup nodup (shiftReferenceKeys_nodup z P x)).mpr
  intro a
  rw [shiftReferenceKeys_mem,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,read⟩
    exact (shiftRectangleKey_right z P x i a read).1
  · intro live
    obtain ⟨fit,read⟩ := shiftRectangleKey_left z P x a live
    exact ⟨shiftKeyAddress a,List.mem_range.mpr fit,read⟩

set_option backward.isDefEq.respectTransparency false in
private theorem referenceAt_write (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) (T : CatalystSplitting.Subsets ((pairData c J).tOf x+2)) :
    ((referenceAt (pairData c J) x T).map fun key => shiftKeyWrite c J x (T,key)).Perm
      (Manuscript.rename (recvOr c J (inRecv c J x)) (innerTerms (pairData c J) x T)) := by
  let P := pairData c J
  let f := recvOr c J (inRecv c J x)
  let coord := P.kinCoord x T
  simp only [referenceAt,innerTerms,Manuscript.rename,List.map_append,List.map_map,List.map_flatMap,List.flatMap_map]
  apply List.Perm.append
  · simp [bEdges,Function.comp_def,shiftKeyWrite,innerBaseReadTerm]
  · apply (List.Perm.refl (P.litPos x T)).flatMap
    intro p _
    have edges := (innerEdgeKeys_perm (Kernels.inner_hk _) T).trans
      (switchCoords_perm (Kernels.inner_hk _) T).symm
    have rows := edges.map (fun uv =>
      [f (((P.litOf x).slots p).wire),f (coord uv.1),f (coord uv.2)])
    simpa only [List.map_map,Function.comp_def,shiftKeyWrite,innerSwitchReadTerm,
      innerEdgeOf,innerSwitchPartner,List.map_cons,List.map_nil] using rows

theorem shiftReferenceKeys_write (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) :
    ((shiftReferenceKeys z (pairData c J) x).map (shiftKeyWrite c J x)).Perm
      (innerShiftTerms c J x (if z then 1 else 0)) := by
  simp only [shiftReferenceKeys,List.map_flatMap,List.map_map,innerShiftTerms]
  exact (List.Perm.refl _).flatMap fun T _ => referenceAt_write c J x T

theorem innerRecordRectangle_perm (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (x : (pairData c J).InnerIdx) :
    ((List.range innerRecordRadix).filterMap
      (fun r => innerRecordOption z c J x (r/(16*7)) (r/7%16) (r%7))).Perm
      (innerShiftTerms c J x (if z then 1 else 0)) := by
  have h := ((shiftRectangleKeys_perm z (pairData c J) x).map (shiftKeyWrite c J x)).trans
    (shiftReferenceKeys_write z c J x)
  rw [List.map_filterMap] at h
  convert h using 2
  exact (shiftKeyRead_write z c J x _ _ _).symm

private theorem range_blocks (count stride : ℕ) :
    List.range (count*stride) =
      (List.range count).flatMap fun i => (List.range stride).map (fun r => i*stride+r) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]

private theorem finRange_range (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]

def shiftFactorRank (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (i : Fin (orderedFactors (pairData c J) m S bound).length) :
    Fin ((pairData c J).hPrime m S).length :=
  Classical.choose (orderedFactor_litOf c J m S τ bound leftArity i)

theorem shiftFactorRanks_perm (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    ((List.finRange (orderedFactors (pairData c J) m S bound).length).map
      (shiftFactorRank c J m S τ bound leftArity)).Perm
      (Finset.univ : Finset (Fin ((pairData c J).hPrime m S).length)).toList := by
  let P := pairData c J
  let ord := shiftFactorRank c J m S τ bound leftArity
  have rank (i : Fin (orderedFactors P m S bound).length) :
      (P.hPrime m S).get (ord i) = (orderedFactors P m S bound).get i :=
    Classical.choose_spec (orderedFactor_litOf c J m S τ bound leftArity i)
  have factors := orderedFactors_perm c J m S bound leftArity
  have nodup : (orderedFactors P m S bound).Nodup := factors.nodup_iff.mpr (hPrime_nodup P m S)
  have inj : Function.Injective ord := by
    intro i j e
    apply nodup.injective_get
    rw [← rank,← rank,e]
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map inj) (Finset.nodup_toList _)).mpr
  intro k
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_map,List.mem_finRange,true_and]
  have hit := factors.mem_iff.mpr (List.get_mem (P.hPrime m S) k)
  obtain ⟨i,e⟩ := List.mem_iff_get.mp hit
  exact ⟨i,(hPrime_nodup P m S).injective_get ((rank i).trans e)⟩

private theorem innerShiftCandidate_block (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (r : ℕ) (fits : r < innerRecordRadix) :
    innerShiftCandidate z c J m S τ bound leftArity (i.val*innerRecordRadix+r) =
      innerRecordOption z c J ⟨m,S,τ,shiftFactorRank c J m S τ bound leftArity i⟩
        (r/(16*7)) (r/7%16) (r%7) := by
  have d : (i.val*innerRecordRadix+r)/innerRecordRadix = i.val := by
    unfold innerRecordRadix at *
    omega
  have mod : (i.val*innerRecordRadix+r)%innerRecordRadix = r := by
    unfold innerRecordRadix at *
    omega
  unfold innerShiftCandidate
  dsimp only
  have fit : (i.val*innerRecordRadix+r)/innerRecordRadix <
      (orderedFactors (pairData c J) m S bound).length := by simpa only [d] using i.isLt
  rw [dite_eq_left fit,mod]
  have ord : (⟨(i.val*innerRecordRadix+r)/innerRecordRadix,fit⟩ :
      Fin (orderedFactors (pairData c J) m S bound).length) = i := Fin.ext d
  change innerRecordOption z c J
      ⟨m,S,τ,shiftFactorRank c J m S τ bound leftArity ⟨_,fit⟩⟩ _ _ _ = _
  rw [ord]

theorem innerShiftCandidates_perm (z : Bool) (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (τ : (pairData c J).Tau m S)
    (bound : ℕ) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (swapped : swapAt (pairData c J) m S u = some τ) :
    ((List.range ((orderedFactors (pairData c J) m S bound).length*innerRecordRadix)).filterMap
        (innerShiftCandidate z c J m S τ bound leftArity)).Perm (outerShiftTerms z c J m S u) := by
  let P := pairData c J
  let n := (orderedFactors P m S bound).length
  let out := fun k : Fin ((P.hPrime m S).length) =>
    innerShiftTerms c J ⟨m,S,τ,k⟩ (if z then 1 else 0)
  rw [range_blocks,List.filterMap_flatMap,← finRange_range n,List.flatMap_map,
    outerShiftTerms_swapAt,swapped]
  change ((List.finRange n).flatMap _).Perm ((Finset.univ : Finset _).toList.flatMap out)
  refine ((List.Perm.refl (List.finRange n)).flatMap (g := fun i => out
    (shiftFactorRank c J m S τ bound leftArity i)) (fun i _ => ?_)).trans ?_
  · rw [List.filterMap_map]
    unfold out
    have read : ((List.range innerRecordRadix).filterMap
        (innerShiftCandidate z c J m S τ bound leftArity ∘ (fun r => i.val*innerRecordRadix+r))) =
        (List.range innerRecordRadix).filterMap (fun r =>
          innerRecordOption z c J ⟨m,S,τ,shiftFactorRank c J m S τ bound leftArity i⟩
            (r/(16*7)) (r/7%16) (r%7)) :=
      List.filterMap_congr (fun r hr =>
        innerShiftCandidate_block z c J m S τ bound leftArity i r (List.mem_range.mp hr))
    rw [read]
    exact innerRecordRectangle_perm z c J _
  · rw [← List.flatMap_map]
    exact (shiftFactorRanks_perm c J m S τ bound leftArity).flatMap (fun _ _ => .refl _)

/-- The selected shift bank is exact in its actual source-emitted order,
with one entry for each manuscript occurrence. -/
theorem innerShiftBankSerializer_writer (z : Bool) (degree bound : ℕ) (pair mono subset outer : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (uVal : outer.eval t r = u.val) :
    ∃ rows : List (List (Sym c)), rows.Perm (outerShiftTerms z c J m S u) ∧
      ShorProductExtensionPacking.indexedOutput degree (innerShiftBankSerializer z degree bound pair mono subset outer) t r =
        Input.ofList (TerminalNameFlatten.putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  have bytes := innerShiftBankSerializer_output z degree bound pair mono subset outer
    c name inj cuts table hd hro J m S u t r raw room arity leftArity jVal mVal sVal uVal
  cases swapped : swapAt (pairData c J) m S u with
  | none =>
    rw [outerShiftTerms_swapAt,swapped]
    refine ⟨[],.refl _,?_⟩
    simpa only [swapped] using bytes
  | some τ =>
    refine ⟨_,innerShiftCandidates_perm z c J m S u τ bound leftArity swapped,?_⟩
    simpa only [swapped] using bytes

end

end DepthReduction.Uniform.TerminalMergeSchedule
