module

public import DepthReduction.Uniform.TerminalMergeCombinedOccurrence
public import DepthReduction.Uniform.TerminalMergeCombinedNativeRanks

/-! # Group the native combined bank by outer swap occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks

noncomputable section

open scoped Classical

private def outerFactor (P : PairData) (a : P.TauIdx) (k : Fin (P.hPrime a.1 a.2.1).length) : P.InnerIdx :=
  ⟨a.1,a.2.1,a.2.2,k⟩

private abbrev NativeOuterRank (c : ActiveChain) (J : Fin (nPairs c)) (a : (pairData c J).TauIdx) :=
  {k : Fin ((pairData c J).hPrime a.1 a.2.1).length //
    nativeInnerLabel ((pairData c J).litOf (outerFactor (pairData c J) a k)) = true}

private def nativeFromOuter (c : ActiveChain) (J : Fin (nPairs c)) (a : (pairData c J).TauIdx)
    (k : NativeOuterRank c J a) : NativeFactor c J :=
  ⟨outerFactor (pairData c J) a k.val,k.property⟩

private def nativeOuterRankOption (c : ActiveChain) (J : Fin (nPairs c)) (a : (pairData c J).TauIdx)
    (i : Fin ((pairData c J).hPrime a.1 a.2.1).length) : Option (NativeOuterRank c J a) :=
  if h : nativeInnerLabel ((pairData c J).litOf (outerFactor (pairData c J) a i)) = true then
    some ⟨i,h⟩ else none

private theorem nativeOuterRankOption_some (c : ActiveChain) (J : Fin (nPairs c))
    (a : (pairData c J).TauIdx) (i : Fin ((pairData c J).hPrime a.1 a.2.1).length)
    (k : NativeOuterRank c J a) : nativeOuterRankOption c J a i = some k ↔ i = k.val := by
  constructor
  · intro h
    unfold nativeOuterRankOption at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · contradiction
  · rintro rfl
    simp [nativeOuterRankOption,k.property]

private theorem nativeOuterRankList_perm (c : ActiveChain) (J : Fin (nPairs c))
    (a : (pairData c J).TauIdx) :
    ((Finset.univ : Finset _).toList.filterMap (nativeOuterRankOption c J a)).Perm
      (Finset.univ : Finset (NativeOuterRank c J a)).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
  · intro k
    simp [List.mem_filterMap,nativeOuterRankOption_some]
  · apply (Finset.nodup_toList _).filterMap
    intro i j k hi hj
    exact ((nativeOuterRankOption_some c J a i k).mp (Option.mem_def.mp hi)).trans
      ((nativeOuterRankOption_some c J a j k).mp (Option.mem_def.mp hj)).symm

private theorem nativeOuterReference_perm (c : ActiveChain) (J : Fin (nPairs c))
    (a : (pairData c J).TauIdx) :
    (nativeOuterReference c J a).Perm
      ((Finset.univ : Finset (NativeOuterRank c J a)).toList.flatMap (fun i =>
        nativeFactorGrid c J (nativeFromOuter c J a i))) := by
  let row := fun i : NativeOuterRank c J a => nativeFactorGrid c J (nativeFromOuter c J a i)
  let opts := nativeOuterRankOption c J a
  let ls := (Finset.univ : Finset (Fin ((pairData c J).hPrime a.1 a.2.1).length)).toList
  have eq : ls.flatMap (fun i => nativeScanRow c J (outerFactor (pairData c J) a i)) =
      (ls.filterMap opts).flatMap row := by
    induction ls with
    | nil => rfl
    | cons i l ih =>
      by_cases h : nativeInnerLabel ((pairData c J).litOf (outerFactor (pairData c J) a i)) = true
      · have someOpt : opts i = some ⟨i,h⟩ := (nativeOuterRankOption_some c J a i ⟨i,h⟩).mpr rfl
        rw [List.filterMap_cons_some someOpt,List.flatMap_cons,List.flatMap_cons,ih]
        congr 1
        unfold nativeScanRow
        apply List.filterMap_congr
        intro s _
        simp only [nativeScanSpec,dite_eq_left h,row,nativeFactorGrid,nativeFromOuter]
      · have noneOpt : opts i = none := by simp only [opts,nativeOuterRankOption,dite_eq_right h]
        rw [List.filterMap_cons_none noneOpt,List.flatMap_cons,ih]
        have noRow : nativeScanSpec c J (outerFactor (pairData c J) a i) = fun _ => none := by
          funext s
          simp only [nativeScanSpec,dite_eq_right h]
        simp only [nativeScanRow,noRow,List.filterMap_none,List.nil_append]

  unfold nativeOuterReference
  rw [show (fun i : Fin ((pairData c J).hPrime a.1 a.2.1).length =>
    nativeScanRow c J ⟨a.1,a.2.1,a.2.2,i⟩) =
      fun i => nativeScanRow c J (outerFactor (pairData c J) a i) from rfl,eq]
  exact (nativeOuterRankList_perm c J a).flatMap (fun i _ => List.Perm.refl (row i))

def nativePairReference (c : ActiveChain) (J : Fin (nPairs c)) : Poly (Sym c) :=
  (Finset.univ : Finset (pairData c J).TauIdx).toList.flatMap (nativeOuterReference c J)

set_option maxHeartbeats 650000 in
theorem nativePairReference_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    (nativePairReference c J).Perm (nativeInnerPart c J) := by
  classical
  let P := pairData c J
  let outers := (Finset.univ : Finset P.TauIdx)
  let groups := fun a : P.TauIdx => (Finset.univ : Finset (NativeOuterRank c J a))
  let lift := nativeFromOuter c J
  let nativeFactors := (Finset.univ : Finset (NativeFactor c J)).toList
  have sorted := combinedGroupedKeys_perm outers groups lift
    (fun h => congrArg (fun x : NativeFactor c J => P.tauOf x.val) h)
    (fun a i j h => by
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun x : NativeFactor c J => x.val.2.2.2.val) h)
    nativeFactors (Finset.nodup_toList _) (by
      rintro ⟨⟨m,S,u,r⟩,native⟩
      simp only [nativeFactors,Finset.mem_toList,Finset.mem_univ,iff_true]
      exact ⟨⟨m,S,u⟩,Finset.mem_univ _,⟨r,native⟩,Finset.mem_univ _,rfl⟩)
  let row := nativeFactorGrid c J
  have grouped := sorted.flatMap (fun i _ => List.Perm.refl (row i))
  simp only [List.flatMap_assoc,List.flatMap_map] at grouped
  unfold nativePairReference
  apply ((List.Perm.refl outers.toList).flatMap (fun a _ => nativeOuterReference_perm c J a)).trans
  exact grouped.trans (nativeCombinedGrid_perm c J)

end

end DepthReduction.Uniform.TerminalMergeSchedule
