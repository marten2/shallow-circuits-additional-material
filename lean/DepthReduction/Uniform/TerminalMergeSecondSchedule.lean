module

public import DepthReduction.Uniform.TerminalMergeSecondBase
public import DepthReduction.Uniform.TerminalMergeCandidateSchedule

/-! # Source-driven second-stage base candidates

The same packed slot chart selects an original D₂ monomial, subset,
literal occurrence and even endpoint. The raw selected literal
determines the retirement target and the monomial header fixes the
modulus. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  CircuitCode SerializedScan ShorProductCoefficientStream TerminalNamedCut

/-- Read the monomial's actual length header, so the requested modulus
depends on the source degree rather than the scheduler's maximum. -/
def secondArityQuery (degree : ℕ) (pair mono : Query) : Query :=
  let tape := secondMergeTermTape degree pair mono
  .pullbackAt degree logicalWidthQuery tape.lengthQuery tape.bitQuery

theorem secondArityQuery_source (degree : ℕ) (pair mono : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2)
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (mVal : mono.eval t idx = m.val.val) :
    (secondArityQuery degree pair mono).eval t idx = (pairData c J).k2 m := by
  let banks := encodedBanks c name
  have source := secondSourceTerm_eq c hd hro name J.val m
  have hi : 2*J.val+1 < banks.length := by
    by_contra lacks
    have out : banks[2*J.val+1]? = none := List.getElem?_eq_none (Nat.le_of_not_gt lacks)
    simp [banks] at out
    simp [out] at source
  rw [show (encodedBanks c name)[2*J.val+1]?.getD [] = banks[2*J.val+1] by
    exact congrArg (·.getD []) (List.getElem?_eq_getElem hi)] at source
  have hm : m.val.val < banks[2*J.val+1].length := (List.getElem?_eq_some_iff.mp source).1
  rw [List.getElem?_eq_getElem hm,Option.some.injEq] at source
  change logicalWidthQuery.eval (indexedOutput degree (secondMergeTermTape degree pair mono) t idx) 0 = _
  rw [secondMergeTermTape_output degree pair mono cuts banks idx J.val m.val.val t raw fits jVal mVal hi hm,
    source]
  change logicalWidthQuery.eval
    (Input.ofList (putNat (((pairData c J).D2.get m.val).map (fun a => name a.val.val)).length ++
      (((pairData c J).D2.get m.val).map (fun a => name a.val.val)).flatMap putNat)) 0 = _
  rw [readFirstUnary,List.length_map,k2]


def scheduledSecondFields (bound degree : ℕ) (pair slot : Query) : SecondCandidate :=
  let mono := monomialOrdinal bound slot
  let subset := subsetOrdinal bound slot
  let literal := literalOrdinal bound slot
  let name := secondMergeLiteralQuery degree pair mono literal
  ⟨pair,name,mono,subset,modulusQuery bound (secondArityQuery degree pair mono),
    .arithAt .mul (smallQuery 2) (endpointOrdinal bound slot),name,maskBitQuery bound subset literal⟩

theorem scheduledSecondFields_matches (bound degree : ℕ) (pair slot : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (p : Fin ((pairData c J).k2 m)) (u : ZMod (2^((pairData c J).k2 m)))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (degreeFit : (pairData c J).k2 m ≤ bound) (even : Popout.oddBit ((pairData c J).k2_pos m) u = false)
    (chosen : slot.eval t idx = slotIndex bound m.val.val (subsetName S) p.val (u.val/2)) :
    (scheduledSecondFields bound degree pair slot).Matches c name J ((pairData c J).wire2 m p)
      m S p u t idx := by
  let f := scheduledSecondFields bound degree pair slot
  have pFit : p.val < (pairData c J).k2 m := p.isLt
  have coord : u.val < 2^bound := u.val_lt.trans_le (Nat.pow_le_pow_right (by decide) degreeFit)
  have subsetFit : subsetName S < 2^bound :=
    (subsetName_lt S).trans_le (Nat.pow_le_pow_right (by decide) degreeFit)
  obtain ⟨mVal,sVal,pVal,eVal⟩ := slotFields_eval bound m.val.val (subsetName S) p.val
    (u.val/2) slot t idx chosen subsetFit (by omega) (by omega)
  have nameVal := secondMergeLiteralQuery_source degree pair (monomialOrdinal bound slot)
    (literalOrdinal bound slot) c name cuts hd hro J m p t idx raw fits jVal mVal pVal
  have arity := secondArityQuery_source degree pair (monomialOrdinal bound slot) c name cuts hd hro
    J m t idx raw fits jVal mVal
  have coords : f.coord.eval t idx = u.val := by
    change (smallQuery 2).eval t idx * (endpointOrdinal bound slot).eval t idx = _
    rw [smallQuery_eval,eVal]
    rw [oddBit_eq,decide_eq_false_iff_not] at even
    omega
  have modVal : f.modulus.eval t idx = 2^((pairData c J).k2 m) := by
    change (modulusQuery bound (secondArityQuery degree pair (monomialOrdinal bound slot))).eval t idx = _
    rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ degreeFit),arity]
  exact ⟨jVal,nameVal,mVal,sVal,modVal,coords,nameVal,
    maskBitQuery_subset_eval bound _ _ t idx S p sVal pVal (by omega)⟩

/-- Compile a selected base-matching occurrence. All numeric fields
used by the serializer now come from the packed request or source. -/
def scheduledSecondBaseSerializer (bound pairDegree slotDegree : ℕ) (ret : Ret) : Transducer :=
  secondBaseSerializer (pairDegree+slotDegree) ret
    (scheduledSecondFields bound (pairDegree+slotDegree) (packedRequest pairDegree slotDegree)
      (packedOffset pairDegree slotDegree))

theorem scheduledSecondBaseSerializer_output (bound pairDegree slotDegree : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (r : Ret) (m : (pairData c J).T2)
    (S : CatalystSplitting.Subsets ((pairData c J).k2 m)) (p : Fin ((pairData c J).k2 m))
    (u : ZMod (2^((pairData c J).k2 m))) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (pairFit : J.val < (t.length+2)^pairDegree)
    (slotFit : slotIndex bound m.val.val (subsetName S) p.val (u.val/2) < (t.length+2)^slotDegree)
    (degreeFit : (pairData c J).k2 m ≤ bound) (even : Popout.oddBit ((pairData c J).k2_pos m) u = false) :
    let idx := addressOf t slotDegree J.val (slotIndex bound m.val.val (subsetName S) p.val (u.val/2))
    indexedOutput (pairDegree+slotDegree) (scheduledSecondBaseSerializer bound pairDegree slotDegree r) t idx =
      Input.ofList (((secondBaseTerm c J r ((pairData c J).wire2 m p) m S p u).map
        (fun xs => putTerm (xs.map (symbolicName (fun x => name x.val))))).getD []) := by
  let slot := slotIndex bound m.val.val (subsetName S) p.val (u.val/2)
  let idx := addressOf t slotDegree J.val slot
  have fit : idx < (t.length+2)^(pairDegree+slotDegree) := by
    have h := @Query.requestAddress_lt pairDegree slotDegree t.length J.val slot slotFit
    simpa [Query.requestAddress,addressOf,idx,Nat.mod_eq_of_lt pairFit] using h
  obtain ⟨jVal,slotVal⟩ := packedSplit_eval pairDegree slotDegree t J.val slot pairFit slotFit
  exact secondBaseSerializer_output _ c name injective cuts table J r ((pairData c J).wire2 m p) m S p u
    t idx _ raw (scheduledSecondFields_matches bound _ _ _ c name cuts hd hro J m S p u t idx
      raw fit jVal degreeFit even slotVal) fit

end DepthReduction.Uniform.TerminalMergeSchedule
