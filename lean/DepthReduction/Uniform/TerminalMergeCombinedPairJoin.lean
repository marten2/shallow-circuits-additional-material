module

public import DepthReduction.Uniform.TerminalMergeCombinedPartialBank
public import DepthReduction.Uniform.TerminalMergeCombinedPairPermutation

/-! # Emit the affine and native inner contributions of a whole source pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize TerminalOrdinaryElimination
  ShorProductExtensionPacking ShorProductCoefficientStream ShorProductCandidateTape

def combinedNativePairRow (degree bound : ℕ) (pair : Query) : Transducer :=
  indexedTermAppend degree (reindexTape degree (labelAffineSerializer degree) pair)
    (nativePairScanSerializer degree bound pair)

/-- Join the entire affine label bank and native inner bank, retaining
multiplicities in the descriptor chart. -/
theorem combinedNativePairRow_output (degree bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (pairFit : J.val < (t.length+2)^degree)
    (jVal : pair.eval t r = J.val)
    (arity : ∀ w : (pairData c J).T2, (pairData c J).k2 w ≤ bound)
    (left : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    ∃ emitted : Poly (Sym c), emitted.Perm (affineWriteBank c J ++ nativeInnerPart c J) ∧
      indexedOutput degree (combinedNativePairRow degree bound pair) t r =
        Input.ofList (putBank (emitted.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let old : c.Register → ℕ := fun a => name a.val
  obtain ⟨affine,affinePerm,affineBytes⟩ :=
    labelAffineSerializer_output degree c name inj cuts table hd J t raw pairFit
  obtain ⟨native,nativePerm,nativeBytes⟩ :=
    nativePairScanSerializer_whole_output degree bound pair c name inj cuts table hd hro J t r raw room jVal arity left
  have same : affine.map (List.map (symbolicName old)) = affine.map (List.map (factorSymbolicName old)) := by
    apply List.map_congr_left
    intro term mem
    exact affineWriteBank_name_eq c J old term (affinePerm.mem_iff.mp mem)
  rw [same] at affineBytes
  have lhs : indexedOutput degree (reindexTape degree (labelAffineSerializer degree) pair) t r =
      Input.ofList (putBank (affine.map (List.map (factorSymbolicName old)))) := by
    rw [reindexTape_output _ _ _ _ _ _ _ room pairFit jVal]
    exact affineBytes
  refine ⟨affine++native,affinePerm.append nativePerm,?_⟩
  simpa only [combinedNativePairRow,List.map_append] using
    indexedBankAppend_output degree _ _ _ _ room _ _ lhs nativeBytes

end DepthReduction.Uniform.TerminalMergeSchedule
