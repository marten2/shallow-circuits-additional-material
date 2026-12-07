module

public import DepthReduction.Uniform.TerminalMergeExteriorResolve
public import DepthReduction.Uniform.TerminalMergeGraphEdgeTail
public import DepthReduction.Uniform.TerminalMergePhaseAllocation

/-! # Count the raw endpoint and graph intervals preceding unused cut heads -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalSourceNamedFrame TerminalMergeSchedule TerminalSeedSerialize PairingQueries ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def endpointDescriptorCeiling : Query :=
  pairQuery (smallQuery 1) (pairQuery strideValue (pairQuery (smallQuery 3) strideValue))

private theorem endpointDescriptorCeiling_eval (t : Input) (i : ℕ) :
    endpointDescriptorCeiling.eval t i = Nat.pair 1 (Nat.pair (t.length+1) (Nat.pair 3 (t.length+1))) := by
  simp only [endpointDescriptorCeiling,pairQuery_eval,smallQuery_eval,strideValue_eval]

/-- Every actual endpoint is below the scan ceiling, so the existing
strict-rank scan also counts the entire inactive endpoint interval. -/
@[no_expose] def inactiveEndpointCountQuery (banks : Transducer) : Query :=
  inactiveEndpointRankQuery 0 banks endpointDescriptorCeiling

set_option maxHeartbeats 550000 in
theorem inactiveEndpointCountQuery_eval (banks : Transducer)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val)))) :
    (inactiveEndpointCountQuery banks).eval (mergeTape cuts (encodedBanks c name)) 0 =
      Fintype.card (InactiveEndpoint h rows) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  have check := inactiveEndpointRankQuery_eval 0 banks endpointDescriptorCeiling c name inj cuts table h rows
    bankExact 0 (by simp)
  change (inactiveEndpointRankQuery 0 banks endpointDescriptorCeiling).eval t 0 = _
  rw [check]
  have bound (q : InactiveEndpoint h rows) : endpointDescriptor old q < endpointDescriptorCeiling.eval t 0 := by
    have kind := q.property
    obtain ⟨J,a,work,eq⟩ : ∃ (J : Fin (nPairs c)) (a : ActiveY c J) (work : Bool),
        endpointRes c J a work = q.val.val := by
      rcases found : q.val.val with ⟨J,⟨w,hw⟩⟩ | b | x | z
      · cases w <;> simp only [found,isEndpointRes,Bool.false_eq_true] at kind
        case port a => exact ⟨J,a,false,rfl⟩
        case work a => exact ⟨J,a,true,rfl⟩
      all_goals simp only [found,isEndpointRes,Bool.false_eq_true] at kind
    change factorPositionCode old (.inr q.val.val) < _
    rw [← eq,endpointRes_code,endpointDescriptorCeiling_eval]
    have pairFit : J.val < t.length+1 := Nat.lt_succ_of_le (encodedPairIndex_fits c name cuts J)
    have literalFit : old a.val < t.length+1 := encodedName_fits c name cuts a.val
    have tag : (if work then 2 else 1) < 3 := by cases work <;> decide
    refine Nat.pair_lt_pair_right _ ((Nat.pair_lt_pair_left _ pairFit).trans (Nat.pair_lt_pair_right _ ?_))
    exact (Nat.pair_lt_pair_left _ tag).trans (Nat.pair_lt_pair_right _ literalFit)
  rw [Finset.filter_true_of_mem (fun q _ => bound q),Finset.card_univ]

/-- The active fresh block and unused retire block come before all
inactive Bell endpoints. The offset includes the complete old width. -/
def exteriorRetireTailQuery (banks : Transducer) (oldWidth retiredWidth : Query) : Query :=
  .addLengths (.addLengths oldWidth (mergeTagCount true 0 banks))
    (.arithAt .sub retiredWidth (mergeTagCount false 3 banks))

theorem exteriorRetireTailQuery_eval {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (banks : Transducer) (oldWidth retiredWidth : Query) (t : Input)
    (exactBanks : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (retExact : retiredWidth.eval t 0 = Fintype.card (RetT c)) :
    (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0 = oldWidth.eval t 0 + workspacePrefix rows := by
  have active : (mergeTagCount true 0 banks).eval t 0 = (retireRoster rows).length := by
    rw [mergeTagCount_eval _ _ banks t _ exactBanks,retireRoster_codes rows old inj,List.length_map]
  change oldWidth.eval t 0 + (mergeTagCount true 0 banks).eval t 0 +
    (retiredWidth.eval t 0 - (mergeTagCount false 3 banks).eval t 0) = _
  rw [active,retExact,activeRetireCount_eval rows old inj banks t exactBanks,workspacePrefix,Nat.add_assoc]

/-- The start of the unused cut-head interval, after the graph scratch. -/
def exteriorGraphTailQuery (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : Query :=
  .addLengths (.addLengths (exteriorRetireTailQuery banks oldWidth retiredWidth)
    (inactiveEndpointCountQuery banks)) (catalystPhaseEdgeCount bound)

set_option maxHeartbeats 550000 in
theorem exteriorGraphTailQuery_eval (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (hro : NoReadOnly c) (degree : DegreeLE c bound)
    {bs : List (Poly (Merge.Sym c))} (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : c.Register => name a.val))))
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks c name)) 0 = Fintype.card (RetT c)) :
    let t := mergeTape cuts (encodedBanks c name)
    (exteriorGraphTailQuery bound banks oldWidth retiredWidth).eval t 0 = oldWidth.eval t 0 + graphTail h rows := by
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  change (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0 + (inactiveEndpointCountQuery banks).eval t 0 +
    (catalystPhaseEdgeCount bound).eval t 0 = _
  rw [exteriorRetireTailQuery_eval rows old oldInj banks oldWidth retiredWidth t bankExact retExact,
    inactiveEndpointCountQuery_eval banks c name inj cuts table h rows bankExact,
    catalystPhaseEdgeCount_eval bound c name inj cuts table hd hro degree,graphTail,endpointTail]
  rw [show (∑ J : Fin (nPairs c), Fintype.card (pairData c J).QEdge) = Fintype.card (GraphPort c) from
    (Fintype.card_sigma ..).symm]
  simp only [t,Nat.add_assoc]

end

end DepthReduction.Uniform.TerminalMergeReceiver
