module

public import DepthReduction.Uniform.TerminalMergeSecondFactorRead
public import DepthReduction.Uniform.TerminalMergeSecondInnerBase

/-! # Read an inner base record from an actual factor occurrence -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeRecords TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking

theorem orderedFactor_litOf (c : ActiveChain) (J : Fin (nPairs c))
    (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (bound : ℕ)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (i : Fin (orderedFactors (pairData c J) m S bound).length) :
    ∃ k : Fin ((pairData c J).hPrime m S).length,
      (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val] := by
  apply List.mem_iff_get.mp
  exact (orderedFactors_perm c J m S bound leftArity).mem_iff.mp (List.getElem_mem _)

@[no_expose] def sourceInnerBaseFields (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset modulus endpoint : Query) : InnerBaseFields :=
  let request := packedRequest degree indexDegree
  ⟨.reindex pair request,.reindex mono request,.reindex subset request,swap,
    rightFactorRead degree bound indexDegree pair mono subset,innerSubset,modulus,endpoint⟩

theorem sourceInnerBaseRead_matches (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset modulus endpoint : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (k : Fin ((pairData c J).hPrime m S).length)
    (W : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (u : ZMod (2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2)))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (rank : (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val])
    (swapVal : swap.eval t (addressOf t indexDegree r i.val) = τ.val.val)
    (innerVal : innerSubset.eval t (addressOf t indexDegree r i.val) = subsetName W)
    (modVal : modulus.eval t (addressOf t indexDegree r i.val) = 2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (uVal : endpoint.eval t (addressOf t indexDegree r i.val) = u.val) :
    (innerBaseRead (sourceInnerBaseFields degree bound indexDegree pair mono subset swap innerSubset modulus endpoint)).Matches
      t (addressOf t indexDegree r i.val) (factorSymbolicName (fun a : c.Register => name a.val))
        (some (innerBaseReadTerm c J ⟨m,S,τ,k⟩ W u)) := by
  let p := addressOf t indexDegree r i.val
  let request := packedRequest degree indexDegree
  have first : request.eval t p = r := (packedSplit_eval degree indexDegree t r i.val room ordinal).1
  have jPos : (Query.reindex pair request).eval t p = J.val := by
    change pair.eval t (request.eval t p) = _
    rw [first,jVal]
  have mPos : (Query.reindex mono request).eval t p = m.val.val := by
    change mono.eval t (request.eval t p) = _
    rw [first,mVal]
  have sPos : (Query.reindex subset request).eval t p = subsetName S := by
    change subset.eval t (request.eval t p) = _
    rw [first,sVal]
  have factor := rightFactorRead_eval degree bound indexDegree pair mono subset c name inj cuts table hd hro
    J m S t r i raw room ordinal arity jVal mVal sVal
  dsimp only at factor
  rw [← rank] at factor
  exact innerBaseRead_matches c (fun a => name a.val) J ⟨m,S,τ,k⟩ W u _ t p
    jPos mPos sPos swapVal factor innerVal modVal uVal


/-- Emit a complete inner base record at the chosen raw-source occurrence.
The four remaining coordinates are query inputs of the enclosing scheduler. -/
theorem sourceInnerBaseRead_output (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset modulus endpoint : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (k : Fin ((pairData c J).hPrime m S).length)
    (W : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (u : ZMod (2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2)))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (rank : (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val])
    (swapVal : swap.eval t (addressOf t indexDegree r i.val) = τ.val.val)
    (innerVal : innerSubset.eval t (addressOf t indexDegree r i.val) = subsetName W)
    (modVal : modulus.eval t (addressOf t indexDegree r i.val) = 2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (uVal : endpoint.eval t (addressOf t indexDegree r i.val) = u.val) :
    let f := sourceInnerBaseFields degree bound indexDegree pair mono subset swap innerSubset modulus endpoint
    let x : (pairData c J).InnerIdx := ⟨m,S,τ,k⟩
    let p := addressOf t indexDegree r i.val
    indexedOutput (degree+indexDegree) ((innerBaseRead f).serialize (degree+indexDegree)) t p =
      Input.ofList (TerminalNameFlatten.putTerm ((innerBaseReadTerm c J x W u).map
        (factorSymbolicName (fun a : c.Register => name a.val)))) := by
  have matchFields := sourceInnerBaseRead_matches degree bound indexDegree pair mono subset swap innerSubset modulus
    endpoint c name inj cuts table hd hro J m S τ k W u t r i raw room ordinal arity jVal mVal sVal rank
    swapVal innerVal modVal uVal
  let p := addressOf t indexDegree r i.val
  have located : p < (t.length+2)^(degree+indexDegree) := by
    have h := Query.requestAddress_lt (degree := degree) (request := r) ordinal
    rwa [Query.requestAddress,Nat.mod_eq_of_lt room] at h
  exact BoundedTermQuery.serialize_output _ _ _ _ located _ _ matchFields

end DepthReduction.Uniform.TerminalMergeSchedule
