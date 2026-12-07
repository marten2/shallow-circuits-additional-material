module

public import DepthReduction.Uniform.TerminalMergeSecondSwitchTerm

/-! # Emit a chosen inner switch term directly from a merge source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize ShorProductCoefficientStream ShorProductExtensionPacking

def sourceInnerFields (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset endpoint : Query) : InnerBaseFields :=
  let factor := rightFactorRead degree bound indexDegree pair mono subset
  let request := packedRequest degree indexDegree
  ⟨.reindex pair request,.reindex mono request,.reindex subset request,swap,factor,innerSubset,
    innerModulusQuery factor,endpoint⟩

theorem sourceInnerSwitchRead_matches (conjugated : Bool) (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset endpoint slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (k : Fin ((pairData c J).hPrime m S).length)
    (W : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (p : Fin ((pairData c J).tOf ⟨m,S,τ,k⟩)) (u : ZMod (2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2)))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (rank : (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val])
    (swapVal : swap.eval t (addressOf t indexDegree r i.val) = τ.val.val)
    (innerVal : innerSubset.eval t (addressOf t indexDegree r i.val) = subsetName W)
    (uVal : endpoint.eval t (addressOf t indexDegree r i.val) = u.val)
    (pVal : slot.eval t (addressOf t indexDegree r i.val) = p.val) :
    (innerSwitchRead conjugated bound (degree+indexDegree)
      (sourceInnerFields degree bound indexDegree pair mono subset swap innerSubset endpoint) slot).Matches
      t (addressOf t indexDegree r i.val) (factorSymbolicName (fun a : c.Register => name a.val))
        (some (innerSwitchReadTerm conjugated c J ⟨m,S,τ,k⟩ W p u)) := by
  let idx := addressOf t indexDegree r i.val
  let request := packedRequest degree indexDegree
  have fit : idx < (t.length+2)^(degree+indexDegree) := by
    have h := Query.requestAddress_lt (degree := degree) (request := r) ordinal
    rwa [Query.requestAddress,Nat.mod_eq_of_lt room] at h
  have first : request.eval t idx = r := (packedSplit_eval degree indexDegree t r i.val room ordinal).1
  have jPos : (Query.reindex pair request).eval t idx = J.val := by
    change pair.eval t (request.eval t idx) = _
    rw [first,jVal]
  have mPos : (Query.reindex mono request).eval t idx = m.val.val := by
    change mono.eval t (request.eval t idx) = _
    rw [first,mVal]
  have sPos : (Query.reindex subset request).eval t idx = subsetName S := by
    change subset.eval t (request.eval t idx) = _
    rw [first,sVal]
  have factor := rightFactorRead_eval degree bound indexDegree pair mono subset c name inj cuts table hd hro
    J m S t r i raw room ordinal arity jVal mVal sVal
  dsimp only at factor
  rw [← rank] at factor
  have modulus := sourceInnerModulus_eval degree bound indexDegree pair mono subset c name inj cuts table hd hro
    J m S τ k t r i raw room ordinal arity jVal mVal sVal rank
  exact innerSwitchRead_matches conjugated bound (degree+indexDegree) c name inj cuts table hd hro
    J ⟨m,S,τ,k⟩ W p u _ slot t idx raw fit leftArity jPos mPos sPos swapVal factor innerVal modulus uVal pVal

/-- The emitted bytes and typed semantics share the same concrete
factor tape and the same requested inner slot. -/
theorem sourceInnerSwitchRead_output (conjugated : Bool) (degree bound indexDegree : ℕ)
    (pair mono subset swap innerSubset endpoint slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (τ : (pairData c J).Tau m S) (k : Fin ((pairData c J).hPrime m S).length)
    (W : CatalystSplitting.Subsets ((pairData c J).tOf ⟨m,S,τ,k⟩ + 2))
    (p : Fin ((pairData c J).tOf ⟨m,S,τ,k⟩)) (u : ZMod (2^((pairData c J).tOf ⟨m,S,τ,k⟩ + 2)))
    (t : Input) (r : ℕ) (i : Fin (orderedFactors (pairData c J) m S bound).length)
    (raw : t = mergeTape cuts (encodedBanks c name))
    (room : r < (t.length+2)^degree) (ordinal : i.val < (t.length+2)^indexDegree)
    (arity : (pairData c J).k2 m ≤ bound) (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t r = J.val) (mVal : mono.eval t r = m.val.val) (sVal : subset.eval t r = subsetName S)
    (rank : (pairData c J).litOf ⟨m,S,τ,k⟩ = (orderedFactors (pairData c J) m S bound)[i.val])
    (swapVal : swap.eval t (addressOf t indexDegree r i.val) = τ.val.val)
    (innerVal : innerSubset.eval t (addressOf t indexDegree r i.val) = subsetName W)
    (uVal : endpoint.eval t (addressOf t indexDegree r i.val) = u.val)
    (pVal : slot.eval t (addressOf t indexDegree r i.val) = p.val) :
    let f := sourceInnerFields degree bound indexDegree pair mono subset swap innerSubset endpoint
    let x : (pairData c J).InnerIdx := ⟨m,S,τ,k⟩
    let d := degree+indexDegree
    indexedOutput d ((innerSwitchRead conjugated bound d f slot).serialize d) t (addressOf t indexDegree r i.val) =
      Input.ofList (TerminalNameFlatten.putTerm ((innerSwitchReadTerm conjugated c J x W p u).map
        (factorSymbolicName (fun a : c.Register => name a.val)))) := by
  have fields := sourceInnerSwitchRead_matches conjugated degree bound indexDegree pair mono subset
    swap innerSubset endpoint slot c name inj cuts table hd hro J m S τ k W p u t r i raw room ordinal arity
    leftArity jVal mVal sVal rank swapVal innerVal uVal pVal
  have fit : addressOf t indexDegree r i.val < (t.length+2)^(degree+indexDegree) := by
    have h := Query.requestAddress_lt (degree := degree) (request := r) ordinal
    rwa [Query.requestAddress,Nat.mod_eq_of_lt room] at h
  exact BoundedTermQuery.serialize_output _ _ _ _ fit _ _ fields

end DepthReduction.Uniform.TerminalMergeSchedule
