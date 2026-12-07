module

public import DepthReduction.Uniform.TerminalMergeCombinedInner

/-! # Read a native combined inner term at an actual source address -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize
  ShorProductCoefficientStream ShorProductExtensionPacking

def nativeInnerSourceFields (degree bound ordinalDegree : ℕ)
    (pair mono outerSubset tau innerSubset endpoint : Query) : InnerBaseFields :=
  let req := packedRequest degree ordinalDegree
  let factor := rightFactorRead degree bound ordinalDegree pair mono outerSubset
  ⟨.reindex pair req,.reindex mono req,.reindex outerSubset req,.reindex tau req,
    factor,innerSubset,innerModulusQuery factor,endpoint⟩

def nativeInnerSerializer (conj : Bool) (degree bound ordinalDegree : ℕ)
    (pair mono outerSubset tau innerSubset endpoint slot : Query) : Transducer :=
  (nativeInnerRead conj bound (degree+ordinalDegree)
    (nativeInnerSourceFields degree bound ordinalDegree pair mono outerSubset tau innerSubset endpoint)
    slot).serialize (degree+ordinalDegree)

theorem nativeInnerSerializer_source (conj : Bool) (degree bound ordinalDegree : ℕ)
    (pair mono outerSubset tau innerSubset endpoint slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (x : (pairData c J).InnerIdx)
    (S : CatalystSplitting.Subsets ((pairData c J).tOf x+2))
    (p : Fin ((pairData c J).tOf x)) (u : ZMod (2^((pairData c J).tOf x+2)))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) x.1 x.2.1 bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (fits : i.val < (t.length+2)^ordinalDegree)
    (rightArity : (pairData c J).k2 x.1 ≤ bound)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (rank : (pairData c J).litOf x = (orderedFactors (pairData c J) x.1 x.2.1 bound)[i.val])
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = x.1.val.val)
    (sVal : outerSubset.eval t r = subsetName x.2.1) (tVal : tau.eval t r = x.2.2.1.val.val)
    (iVal : innerSubset.eval t (addressOf t ordinalDegree r i.val) = subsetName S)
    (uVal : endpoint.eval t (addressOf t ordinalDegree r i.val) = u.val)
    (pVal : slot.eval t (addressOf t ordinalDegree r i.val) = p.val) :
    indexedOutput (degree+ordinalDegree)
      (nativeInnerSerializer conj degree bound ordinalDegree pair mono outerSubset tau innerSubset endpoint slot)
      t (addressOf t ordinalDegree r i.val) =
      Input.ofList (((nativeInnerReadSpec conj c J x S p u).map
        (fun term => putTerm (term.map (factorSymbolicName (fun a => name a.val))))).getD []) := by
  let pos := addressOf t ordinalDegree r i.val
  let f := nativeInnerSourceFields degree bound ordinalDegree pair mono outerSubset tau innerSubset endpoint
  let fact := rightFactorRead degree bound ordinalDegree pair mono outerSubset
  have atPos : pos < (t.length+2)^(degree+ordinalDegree) := by
    simpa only [pos,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
      Query.requestAddress_lt (degree := degree) (request := r) fits
  have req : (packedRequest degree ordinalDegree).eval t pos = r :=
    (packedSplit_eval _ _ _ _ _ room fits).1
  have factor := rightFactorRead_eval degree bound ordinalDegree pair mono outerSubset c name inj cuts table hd hro
    J x.1 x.2.1 t r i raw room fits rightArity jVal mVal sVal
  change fact.eval t pos =
    factorName (fun a : ActiveY c J => name a.val.val) ((orderedFactors (pairData c J) x.1 x.2.1 bound)[i.val]) at factor
  rw [← rank] at factor
  have mp : f.modulus.eval t pos = 2^((pairData c J).tOf x+2) :=
    innerModulusQuery_eval _ _ _ _ _ factor
  have eval_at (q : Query) : (Query.reindex q (packedRequest degree ordinalDegree)).eval t pos = q.eval t r := by
    change q.eval t ((packedRequest degree ordinalDegree).eval t pos) = _
    rw [req]
  have found := nativeInnerRead_matches conj bound (degree+ordinalDegree) c name inj cuts table hd hro J x S p u f slot
    t pos raw atPos leftArity (by exact (eval_at pair).trans jVal) (by exact (eval_at mono).trans mVal)
    (by exact (eval_at outerSubset).trans sVal) (by exact (eval_at tau).trans tVal)
    factor iVal mp uVal pVal
  exact BoundedTermQuery.serialize_output _ _ _ _ atPos _ _ found

end DepthReduction.Uniform.TerminalMergeSchedule
