module

public import DepthReduction.Uniform.TerminalMergeCombinedNativeScan
public import DepthReduction.Uniform.TerminalMergeSecondShiftPermutation

/-! # Transport the emitted native bank to the manuscript factor order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize TerminalMergeRecords
  TerminalNameFlatten
  ShorProductExtensionPacking ShorProductCoefficientStream

noncomputable section

open scoped Classical

private theorem nativeRangeBlocks (count stride : ℕ) :
    List.range (count*stride) =
      (List.range count).flatMap fun i => (List.range stride).map (fun r => i*stride+r) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,← ih,Nat.succ_mul,List.range_add]

private theorem nativeFinRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]

def nativeScanRow (c : ActiveChain) (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx) : Poly (Sym c) :=
  (List.range 32).filterMap (nativeScanSpec c J x)

def nativeOuterReference (c : ActiveChain) (J : Fin (nPairs c)) (w : (pairData c J).TauIdx) :
    Poly (Sym c) :=
  (Finset.univ : Finset (Fin ((pairData c J).hPrime w.1 w.2.1).length)).toList.flatMap fun i =>
    nativeScanRow c J ⟨w.1,w.2.1,w.2.2,i⟩

private theorem nativeOrderedTerm_block (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (i : Fin (orderedFactors (pairData c J) m S bound).length) (r : ℕ) (fits : r < 32) :
    nativeOrderedTerm c J m S τ bound leftArity (i.val*32+r) =
      nativeScanSpec c J ⟨m,S,τ,shiftFactorRank c J m S τ bound leftArity i⟩ r := by
  have div : (i.val*32+r)/32 = i.val := by omega
  have mod : (i.val*32+r)%32 = r := by omega
  unfold nativeOrderedTerm
  have fit : (i.val*32+r)/32 < (orderedFactors (pairData c J) m S bound).length := by simpa only [div] using i.isLt
  rw [dite_eq_left fit,mod]
  have ord : (⟨(i.val*32+r)/32,fit⟩ : Fin (orderedFactors (pairData c J) m S bound).length) = i := Fin.ext div
  rw [ord]
  rfl

theorem nativeOrderedTerms_perm (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    ((List.range ((orderedFactors (pairData c J) m S bound).length*32)).filterMap
        (nativeOrderedTerm c J m S τ bound leftArity)).Perm (nativeOuterReference c J ⟨m,S,τ⟩) := by
  let P := pairData c J
  let n := (orderedFactors P m S bound).length
  let out := fun k : Fin ((P.hPrime m S).length) => nativeScanRow c J ⟨m,S,τ,k⟩
  rw [nativeRangeBlocks,List.filterMap_flatMap,← nativeFinRange n,List.flatMap_map]
  change ((List.finRange n).flatMap _).Perm ((Finset.univ : Finset _).toList.flatMap out)
  refine ((List.Perm.refl (List.finRange n)).flatMap (g := fun i =>
    out (shiftFactorRank c J m S τ bound leftArity i)) (fun i _ => ?_)).trans ?_
  · rw [List.filterMap_map]
    unfold out nativeScanRow
    exact List.Perm.of_eq (List.filterMap_congr (fun r hr =>
      nativeOrderedTerm_block c J m S τ bound leftArity i r (List.mem_range.mp hr)))
  · rw [← List.flatMap_map]
    exact (shiftFactorRanks_perm c J m S τ bound leftArity).flatMap (fun i _ => List.Perm.refl (out i))

theorem nativeScanSerializer_occurrences (degree bound : ℕ) (pair mono subset swap : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^degree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val)
    (sVal : subset.eval t r = subsetName S) (tVal : swap.eval t r = τ.val.val) :
    ∃ emitted : Poly (Sym c), emitted.Perm (nativeOuterReference c J ⟨m,S,τ⟩) ∧
      indexedOutput degree (nativeScanSerializer degree bound pair mono subset swap) t r =
        Input.ofList (putBank (emitted.map (List.map (factorSymbolicName (fun a => name a.val))))) :=
  ⟨_,nativeOrderedTerms_perm c J m S τ bound leftArity,
    nativeScanSerializer_output degree bound pair mono subset swap c name inj cuts table hd hro J m S τ t r
      raw room arity leftArity jVal mVal sVal tVal⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
