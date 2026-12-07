module

public import DepthReduction.Uniform.TerminalMergeEndpointLayout
public import DepthReduction.Uniform.TerminalMergeRetireMask
public import DepthReduction.Uniform.TerminalMergePairAllocation

/-! # Count the pair heads which need a fresh output Hadamard -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalInput TerminalMergeRecords
  TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut TerminalMergeSchedule
  TerminalSerializedChain TerminalNameRank ShorProductCoefficientStream ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def isCutPairHead {c : ActiveChain} : Res c → Bool
  | .inl p => p.2.val.readSet
  | _ => false

private def cutPairHeadCode (n : ℕ) : Bool :=
  decide ((Nat.unpair n).1 = 1 ∧ 3 ≤ (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)

private theorem cutPairHeadCode_exact {c : ActiveChain} (old : c.Register → ℕ) (r : Res c) :
    cutPairHeadCode (factorPositionCode old (.inr r)) = isCutPairHead r := by
  rcases r with ⟨J,⟨w,hw⟩⟩ | b | x | z
  · cases w <;> simp [cutPairHeadCode,factorPositionCode,factorPairName,factorWireName,pairWireName,isCutPairHead,PairWire.readSet]
  all_goals simp [cutPairHeadCode,factorPositionCode,isCutPairHead]

private def cutPairHeadFilter (banks : Transducer) : Query :=
  let name := mergeNameAt 0 banks
  let pairwire := secondAt (secondAt name)
  andQuery (eqQuery (firstAt name) (smallQuery 1)) (notQuery (lessQuery (firstAt pairwire) (smallQuery 3)))

private theorem cutPairHeadFilter_eval (banks : Transducer) (t : Input) (i : ℕ) :
    (cutPairHeadFilter banks).eval t i = (cutPairHeadCode ((mergeNameAt 0 banks).eval t i)).toNat := by
  let name := mergeNameAt 0 banks
  let pairwire := secondAt (secondAt name)
  have head : (eqQuery (firstAt name) (smallQuery 1)).eval t i =
      (decide ((Nat.unpair (name.eval t i)).1 = 1)).toNat := by
    rw [eqQuery_eval,firstAt_eval,smallQuery_eval]
  have kind : (lessQuery (firstAt pairwire) (smallQuery 3)).eval t i =
      (decide ((Nat.unpair (Nat.unpair (Nat.unpair (name.eval t i)).2).2).1 < 3)).toNat := by
    rw [lessQuery_eval,firstAt_eval,secondAt_eval,secondAt_eval,smallQuery_eval]
  have yes : (notQuery (lessQuery (firstAt pairwire) (smallQuery 3))).eval t i =
      (decide (3 ≤ (Nat.unpair (Nat.unpair (Nat.unpair (name.eval t i)).2).2).1)).toNat := by
    rw [notQuery_eval kind]
    by_cases h : (Nat.unpair (Nat.unpair (Nat.unpair (name.eval t i)).2).2).1 < 3
    · simp [h,Nat.not_le_of_lt h]
    · simp [h,Nat.le_of_not_gt h]
  rw [cutPairHeadFilter,andQuery_eval head yes,cutPairHeadCode,Bool.decide_and]

/-- The active part of the cut pair heads is read from the exact factor
bank and deduplicated by the source wire descriptor. -/
@[no_expose] def activeCutPairHeadCount (banks : Transducer) : Query :=
  queryThrough nameCountQuery (mergeFilteredNames 0 banks (cutPairHeadFilter banks))

private theorem filterDedup (f : ℕ → Bool) (xs : List ℕ) :
    (xs.filter f).dedup = xs.dedup.filter f := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : f x = true <;> by_cases hx : x ∈ t <;> simp [List.mem_filter,h,hx,ih]

theorem activeCutPairHeadCount_eval {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (banks : Transducer) (t : Input)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old))) :
    (activeCutPairHeadCount banks).eval t 0 = ((retireRoster rows).filter isCutPairHead).length := by
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have filt := mergeFilteredNames_output 0 banks t actual bankExact 0 (by simp)
    (cutPairHeadFilter banks) cutPairHeadCode (fun j hj => by
      rw [cutPairHeadFilter_eval,mergeNameAt_eval 0 banks t actual bankExact 0 j (by simp) hj])
  have tape : (mergeFilteredNames 0 banks (cutPairHeadFilter banks)).output t =
      nameTape ((flatNames actual).filter cutPairHeadCode) := by
    simpa only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using filt
  have fresh (x : ℕ) : cutPairHeadCode x = true → hasMergeTag true 0 x = true := by
    simp only [cutPairHeadCode,hasMergeTag,ite_true,decide_eq_true_eq]
    omega
  have same : (flatNames actual).filter cutPairHeadCode =
      ((flatNames actual).filter (hasMergeTag true 0)).filter cutPairHeadCode := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : cutPairHeadCode x = true
    · simp [h,fresh x h]
    · have off : cutPairHeadCode x = false := Bool.eq_false_iff.mpr h
      simp [off]
  change nameCountQuery.eval ((mergeFilteredNames 0 banks (cutPairHeadFilter banks)).output t) 0 = _
  rw [tape, nameCountQuery_eval,same,filterDedup,retireRoster_codes rows old inj,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  exact cutPairHeadCode_exact old w

private def nonCutHeadChart (c : ActiveChain) :
    {p : PairRes c // p.2.val.readSet = false} ≃ Σ J : Fin (nPairs c), Bool × ActiveY c J where
  toFun := by
    rintro ⟨⟨J,⟨w,physical⟩⟩,off⟩
    cases w <;> simp only [PairWire.readSet,Bool.true_eq_false,PairWire.isData,PairWire.dataY,
      Option.isSome_some,Bool.true_eq_false] at off physical
    case port a => exact ⟨J,false,a⟩
    case work a => exact ⟨J,true,a⟩
  invFun := fun ⟨J,k,a⟩ => match k with
    | false => ⟨⟨J,⟨.port a,rfl⟩⟩,rfl⟩
    | true => ⟨⟨J,⟨.work a,rfl⟩⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨J,⟨w,physical⟩⟩,off⟩
    cases w <;> first | rfl | exact False.elim (by simpa [PairWire.readSet] using off) | exact False.elim (by simpa [PairWire.isData,PairWire.dataY] using physical)
  right_inv := by rintro ⟨J,(_|_),a⟩ <;> rfl

private def cutPairHeadChart (c : ActiveChain) :
    {r : Res c // isCutPairHead r = true} ≃ {p : PairRes c // p.2.val.readSet = true} where
  toFun := by
    rintro ⟨(p|p|r|s),truth⟩
    · exact ⟨p,truth⟩
    all_goals contradiction
  invFun := fun p => ⟨.inl p.val,p.property⟩
  left_inv := by rintro ⟨(p|p|r|s),truth⟩ <;> first | rfl | contradiction
  right_inv := fun _ => rfl

theorem cutPairHead_card (c : ActiveChain) :
    Fintype.card {r : Res c // isCutPairHead r = true} = Fintype.card (PairRes c) -
      2 * ∑ J : Fin (nPairs c), Fintype.card (pairData c J).Y := by
  have split := Fintype.card_congr (Equiv.sumCompl (fun p : PairRes c => p.2.val.readSet = true))
  rw [Fintype.card_sum] at split
  have rest : Fintype.card {p : PairRes c // ¬ p.2.val.readSet = true} =
      2 * ∑ J : Fin (nPairs c), Fintype.card (pairData c J).Y := by
    let iso := (Equiv.subtypeEquivRight (fun p : PairRes c => Bool.eq_false_iff.symm)).trans (nonCutHeadChart c)
    rw [Fintype.card_congr iso,Fintype.card_sigma]
    simp only [Fintype.card_prod,Fintype.card_bool,Finset.mul_sum]
  rw [Fintype.card_congr (cutPairHeadChart c), ← split,rest,Nat.add_sub_cancel]

/-- The extra cut heads are exactly the typed pair resources after
removing the Bell ports/work and the cut heads already used in child banks. -/
@[no_expose] def inactiveCutPairHeadCount (bound : ℕ) (banks : Transducer) : Query :=
  .arithAt .sub (.arithAt .sub (pairResWidthQuery bound)
    (.arithAt .mul (smallQuery 2) (countRawPairField inPairQuery))) (activeCutPairHeadCount banks)

theorem inactiveCutPairHeadCount_eval (bound : ℕ) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (limited : DegreeLE c bound)
    (rows : List (Poly (Pos c))) (banks : Transducer)
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val)))) :
    (inactiveCutPairHeadCount bound banks).eval (mergeTape cuts (encodedBanks c name)) 0 =
      Fintype.card {r : Res c // isCutPairHead r = true} - ((retireRoster rows).filter isCutPairHead).length := by
  let t := mergeTape cuts (encodedBanks c name)
  have both : (countRawPairField inPairQuery).eval t 0 =
      ∑ J : Fin (nPairs c), Fintype.card (pairData c J).Y := by
    rw [countRawPairField_eval c name inj _ _ (fun J a => inPair c J.val a.val)
      (inPairQuery_encoded c name inj cuts table),Fintype.card_sigma]
  change (pairResWidthQuery bound).eval t 0 - (smallQuery 2).eval t 0 * (countRawPairField inPairQuery).eval t 0 -
    (activeCutPairHeadCount banks).eval t 0 = _
  rw [pairResWidthQuery_eval bound c name inj cuts table hd hro limited,smallQuery_eval,both,
    activeCutPairHeadCount_eval rows _ (fun a b eq => Subtype.ext (inj eq)) banks t bankExact,cutPairHead_card]


end

end DepthReduction.Uniform.TerminalMergeReceiver
