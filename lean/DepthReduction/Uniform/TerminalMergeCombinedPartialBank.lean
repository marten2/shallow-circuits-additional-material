module

public import DepthReduction.Uniform.TerminalMergeCombinedInnerBank
public import DepthReduction.Uniform.TerminalOrdinaryCombinedLabel

/-! # Join actual affine labels and one native inner factor bank

Both rows are computed from the same source tape. This endpoint
joins the full affine label row with the exact native switch row
of the selected factor. It does not enumerate the other factors.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize TerminalOrdinaryElimination
  ShorProductExtensionPacking ShorProductCoefficientStream ShorProductCandidateTape

noncomputable section

theorem affineWriteBank_name_eq (c : ActiveChain) (J : Fin (nPairs c)) (old : c.Register → ℕ)
    (term : List (Sym c)) (h : term ∈ affineWriteBank c J) :
    term.map (symbolicName old) = term.map (factorSymbolicName old) := by
  obtain ⟨w,_,h⟩ := List.mem_flatMap.mp h
  cases cross : isTwoSided c J w.val.val.val
  · have one : term = [pairPos c J (.port w.val),ownSym c J (.lab w)] := by
      simpa [affineLabel,cross,lit,mul] using h
    rw [one]
    rfl
  · have two : term = [pairPos c J (.port w.val),ownSym c J (.lab w)] ∨
        term = [.old w.val.val,ownSym c J (.lab w)] := by
      simpa [affineLabel,cross,lit,mul] using h
    rcases two with rfl|rfl <;> rfl

def combinedNativeFactorRow (degree bound ordinalDegree : ℕ) (pair mono outerSubset tau : Query) :
    Transducer :=
  let k := degree+ordinalDegree
  let selected := Query.reindex pair (packedRequest degree ordinalDegree)
  indexedTermAppend k (reindexTape k (labelAffineSerializer k) selected)
    (nativeInnerBankSerializer degree bound ordinalDegree pair mono outerSubset tau)

theorem combinedNativeFactorRow_output (degree bound ordinalDegree : ℕ) (pair mono outerSubset tau : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (native : nativeInnerLabel ((pairData c J).litOf x) = true)
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) x.1 x.2.1 bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (fits : i.val < (t.length+2)^ordinalDegree)
    (pairFit : J.val < (t.length+2)^(degree+ordinalDegree))
    (rightArity : (pairData c J).k2 x.1 ≤ bound)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rank : (pairData c J).litOf x = (orderedFactors (pairData c J) x.1 x.2.1 bound)[i.val])
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (sVal : outerSubset.eval t r = subsetName x.2.1) (tVal : tau.eval t r = x.2.2.1.val.val) :
    ∃ emitted : List (List (Sym c)), emitted.Perm (affineWriteBank c J ++ nativeFactorReference c J x native) ∧
      indexedOutput (degree+ordinalDegree) (combinedNativeFactorRow degree bound ordinalDegree pair mono outerSubset tau)
        t (addressOf t ordinalDegree r i.val) =
        Input.ofList (putBank (emitted.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  let addr := addressOf t ordinalDegree r i.val
  let k := degree+ordinalDegree
  let choose := Query.reindex pair (packedRequest degree ordinalDegree)
  let grid := (List.range 32).filterMap (nativeGridSpec c J x native)
  let old : c.Register → ℕ := fun a => name a.val
  have fit : addr < (t.length+2)^k := by
    simpa only [addr,k,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := degree) (request := r) fits
  have chooseVal : choose.eval t addr = J.val := by
    change pair.eval t ((packedRequest degree ordinalDegree).eval t addr) = _
    rw [(packedSplit_eval _ _ _ _ _ room fits).1,jVal]
  obtain ⟨affine,affinePerm,affineBytes⟩ := labelAffineSerializer_output k c name inj cuts table hd J t raw pairFit
  have same : affine.map (List.map (symbolicName old)) =
      affine.map (List.map (factorSymbolicName old)) := by
    apply List.map_congr_left
    intro term here
    exact affineWriteBank_name_eq c J old term (affinePerm.mem_iff.mp here)
  rw [same] at affineBytes
  have lhs : indexedOutput k (reindexTape k (labelAffineSerializer k) choose) t addr =
      Input.ofList (putBank (affine.map (List.map (factorSymbolicName old)))) := by
    rw [reindexTape_output _ _ _ _ _ _ _ fit pairFit chooseVal]
    exact affineBytes
  have rhs := nativeInnerBankSerializer_source degree bound ordinalDegree pair mono outerSubset tau
    c name inj cuts table hd hro J x native t r i raw room fits rightArity leftArity rank jVal mVal sVal tVal
  refine ⟨affine++grid,affinePerm.append (nativeGridSpec_perm_reference c J x native),?_⟩
  simpa only [combinedNativeFactorRow,List.map_append] using
    indexedBankAppend_output k _ _ _ _ fit _ _ lhs rhs

end

end DepthReduction.Uniform.TerminalMergeSchedule
