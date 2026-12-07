module

public import DepthReduction.Uniform.TerminalMergeSecondPieceEmit
public import DepthReduction.Uniform.TerminalMergeSecondFlatten

/-! # Reject holes and emit every second-stage retirement slot -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData CircuitCode TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  SerializedScan ShorProductCoefficientStream TerminalOrdinaryElimination

noncomputable section

def secondBankSizeQuery (degree : ℕ) (pair : Query) : Query :=
  let b := secondMergeBankTape degree pair
  .pullbackAt degree logicalWidthQuery b.lengthQuery b.bitQuery

theorem secondBankSizeQuery_eval (degree : ℕ) (pair : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val) :
    (secondBankSizeQuery degree pair).eval t idx = (pairData c J).D2.length := by
  let bs := encodedBanks c name
  have shape := secondSourceBank_eq c hd hro name J.val
  change logicalWidthQuery.eval (indexedOutput degree (secondMergeBankTape degree pair) t idx) 0 = _
  rw [secondMergeBankTape_output degree pair cuts bs idx J.val t raw fits jVal]
  cases h : bs[2*J.val+1]? with
  | none =>
    have zero := congrArg List.length shape
    change ((bs[2*J.val+1]?).getD []).length = _ at zero
    rw [h] at zero
    simp only [Option.getD_none,List.length_nil,List.length_map] at zero
    rw [← zero,Option.map_none,Option.getD_none]
    rfl
  | some rows =>
    have count := congrArg List.length shape
    change ((bs[2*J.val+1]?).getD []).length = _ at count
    rw [h] at count
    simp only [Option.getD_some,List.length_map] at count
    rw [Option.map_some,Option.getD_some,← count]
    exact unaryHeader_eval rows.length (rows.flatMap putTerm)

theorem secondArityQuery_of_monomial (degree : ℕ) (pair mono : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (m : Fin (pairData c J).D2.length) (t : Input) (idx : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (fits : idx < (t.length+2)^degree)
    (jVal : pair.eval t idx = J.val) (mVal : mono.eval t idx = m.val) :
    (secondArityQuery degree pair mono).eval t idx = ((pairData c J).D2.get m).length := by
  let bs := encodedBanks c name
  have shape := secondSourceBank_eq c hd hro name J.val
  have hit : 2*J.val+1 < bs.length := by
    by_contra miss
    have e := List.getElem?_eq_none (l := bs) (Nat.le_of_not_gt miss)
    change ((bs[2*J.val+1]?).getD []) = _ at shape
    rw [e,Option.getD_none] at shape
    have empty := congrArg List.length shape
    simp only [List.length_map] at empty
    change 0 = (pairData c J).D2.length at empty
    have := m.isLt
    omega
  change ((bs[2*J.val+1]?).getD []) = _ at shape
  rw [List.getElem?_eq_getElem hit,Option.getD_some] at shape
  have hm : m.val < bs[2*J.val+1].length := by rw [shape,List.length_map]; exact m.isLt
  have row : bs[2*J.val+1][m.val] = ((pairData c J).D2.get m).map (fun a => name a.val.val) := by
    have e := congrArg (fun rows : List (List ℕ) => rows[m.val]?) shape
    rw [List.getElem?_eq_getElem hm,List.getElem?_map,List.getElem?_eq_getElem m.isLt,
      Option.map_some,Option.some.injEq] at e
    exact e
  change logicalWidthQuery.eval (indexedOutput degree (secondMergeTermTape degree pair mono) t idx) 0 = _
  rw [secondMergeTermTape_output degree pair mono cuts bs idx J.val m.val t raw fits jVal mVal hit hm,row]
  let values := ((pairData c J).D2.get m).map fun a => name a.val.val
  change logicalWidthQuery.eval (Input.ofList (putNat values.length ++ values.flatMap putNat)) 0 = _
  rw [unaryHeader_eval,List.length_map]

def secondSlotGuard (bound degree : ℕ) (pair slot : Query) : Query :=
  let mono := monomialOrdinal bound slot
  let subset := subsetOrdinal bound slot
  let literal := literalOrdinal bound slot
  let coord := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  let arity := secondArityQuery degree pair mono
  let modulus := modulusQuery bound arity
  andQuery (lessQuery mono (secondBankSizeQuery degree pair))
    (andQuery (lessQuery arity (smallQuery (bound+1)))
      (andQuery (lessQuery literal arity)
        (andQuery (lessQuery (smallQuery 0) subset)
          (andQuery (lessQuery subset modulus) (lessQuery coord modulus)))))

theorem secondSlotGuard_eval (bound degree : ℕ) (pair slot : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c) (J : Fin (nPairs c))
    (t : Input) (idx mono subset literal even : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (sVal : slot.eval t idx = slotIndex bound mono subset literal even)
    (hs : subset < 2^bound) (hl : literal < bound+1) (he : even < 2^bound) :
    (secondSlotGuard bound degree pair slot).eval t idx =
      if h : mono < (pairData c J).D2.length then
        let d := ((pairData c J).D2.get ⟨mono,h⟩).length
        (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      else 0 := by
  let m := monomialOrdinal bound slot
  let q := secondArityQuery degree pair m
  obtain ⟨mVal,subVal,litVal,evenVal⟩ := slotFields_eval bound mono subset literal even slot t idx sVal hs hl he
  have bank := secondBankSizeQuery_eval degree pair c name cuts hd hro J t idx raw fits jVal
  let z := Query.arithAt .mul (smallQuery 2) (endpointOrdinal bound slot)
  have zVal : z.eval t idx = 2*even := by
    change (smallQuery 2).eval t idx * (endpointOrdinal bound slot).eval t idx = _
    rw [smallQuery_eval,evenVal]
  change ((lessQuery m (secondBankSizeQuery degree pair)).eval t idx) *
    ((lessQuery q (smallQuery (bound+1))).eval t idx *
      ((lessQuery (literalOrdinal bound slot) q).eval t idx *
        ((lessQuery (smallQuery 0) (subsetOrdinal bound slot)).eval t idx *
          ((lessQuery (subsetOrdinal bound slot) (modulusQuery bound q)).eval t idx *
            (lessQuery z (modulusQuery bound q)).eval t idx)))) = _
  have mValue : m.eval t idx = mono := mVal
  simp only [lessQuery_eval,mValue,subVal,litVal,zVal,smallQuery_eval,bank]
  by_cases h : mono < (pairData c J).D2.length
  · let d := ((pairData c J).D2.get ⟨mono,h⟩).length
    have arity : q.eval t idx = d :=
      secondArityQuery_of_monomial degree pair m c name cuts hd hro J ⟨mono,h⟩ t idx raw fits jVal mVal
    rw [dite_eq_left h,arity]
    by_cases fit : d ≤ bound
    · have modVal : (modulusQuery bound q).eval t idx = 2^d := by
        rw [modulusQuery_eval _ _ _ _ (arity.symm ▸ fit),arity]
      have hFit : d < bound+1 := Nat.lt_succ_of_le fit
      rw [modVal]
      change _ = (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      by_cases a : literal < d <;> by_cases b : 0 < subset <;> by_cases z : subset < 2^d <;>
        by_cases e : 2*even < 2^d <;> simp [h,fit,hFit,a,b,z,e]
    · have hFit : ¬d < bound+1 := by omega
      change _ = (decide (d ≤ bound ∧ literal < d ∧ 0 < subset ∧ subset < 2^d ∧ 2*even < 2^d)).toNat
      simp [h,fit,hFit]
  · simp [h]


end
end DepthReduction.Uniform.TerminalMergeSchedule
