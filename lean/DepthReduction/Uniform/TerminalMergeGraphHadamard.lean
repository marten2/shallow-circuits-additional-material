module

public import DepthReduction.Uniform.TerminalMergeGraphPosition

/-! # Emit both GraphPhase Hadamard clocks on the common physical register -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain
  TerminalInput TerminalNameFlatten CircuitCode ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private def graphBoundaryStart (banks : Transducer) (oldWidth retiredWidth : Query) : Query :=
  .addLengths (exteriorRetireTailQuery banks oldWidth retiredWidth) (inactiveEndpointCountQuery banks)

/-- The two GraphPhase boundaries use identical Hadamards on disjoint
ports, so either clock can be emitted in increasing physical order. -/
@[no_expose] def rawGraphHadamard (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : Transducer :=
  let count := catalystPhaseEdgeCount bound
  let k := count.outputDegree
  let wire := Query.arithAt .add (.reindex (graphBoundaryStart banks oldWidth retiredWidth) (smallQuery 0))
    (positionQuery k)
  indexedRecordList count (indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k wire))

private theorem rawGraphHadamard_bytes (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) (t : Input) :
    (rawGraphHadamard bound banks oldWidth retiredWidth).output t = Input.ofList (putList putGate
      ((List.range ((catalystPhaseEdgeCount bound).eval t 0)).map (fun i =>
        GateCode.H ((graphBoundaryStart banks oldWidth retiredWidth).eval t 0+i)))) := by
  let start := graphBoundaryStart banks oldWidth retiredWidth
  let count := catalystPhaseEdgeCount bound
  let k := count.outputDegree
  let wire := Query.arithAt .add (.reindex start (smallQuery 0)) (positionQuery k)
  let g := indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k wire)
  change (indexedRecordList count g).output t = _
  rw [indexedRecordList_output]
  simp only [putList,List.length_map,List.length_range,List.flatMap_map,Function.comp_def]
  apply congrArg (fun body => Input.ofList (putNat (count.eval t 0) ++ body))
  apply List.flatMap_congr
  intro i hi
  have room : i < (t.length+2)^k := (List.mem_range.mp hi).trans (count.eval_lt t 0)
  have exactWire : wire.eval t i = start.eval t 0+i := by
    change start.eval t ((smallQuery 0).eval t i) + (positionQuery k).eval t i = _
    rw [smallQuery_eval,positionQuery_eval _ _ _ room]
  rw [show g = indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k wire) from rfl,
    indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,exactWire,Input.append_ofList,Input.toList_ofList]
  rfl

/-- The emitted wire numbers are the exact physical graph-port positions,
ordered by descriptor rank. -/
theorem rawGraphHadamard_output (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let rank := descriptorRank (graphPortKey old) (graphPortKey_injective old oldInj)
    let chart := cutHeadAmbient s h rows order old oldInj
    (rawGraphHadamard bound banks oldWidth retiredWidth).output t = Input.ofList (putList putGate
      ((List.finRange (Fintype.card (GraphPort s.chain))).map (fun i =>
        GateCode.H (chart (.inr (graphPortRes (rank.symm i)))).val))) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
  let rank := descriptorRank (graphPortKey old) (graphPortKey_injective old oldInj)
  let chart := cutHeadAmbient s h rows order old oldInj
  let start := graphBoundaryStart banks oldWidth retiredWidth
  let n := Fintype.card (GraphPort s.chain)
  have exactCount : (catalystPhaseEdgeCount bound).eval t 0 = n := by
    unfold n
    rw [catalystPhaseEdgeCount_eval bound s.chain name inj cuts table hd hro bounded,Fintype.card_sigma]
  have exactStart : start.eval t 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + endpointTail h rows := by
    change (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0 + (inactiveEndpointCountQuery banks).eval t 0 = _
    rw [exteriorRetireTailQuery_eval rows old oldInj banks oldWidth retiredWidth t bankExact retExact,
      oldExact,inactiveEndpointCountQuery_eval banks s.chain name inj cuts table h rows bankExact,endpointTail,Nat.add_assoc]
  have addr (i : Fin n) : (chart (.inr (graphPortRes (rank.symm i)))).val = start.eval t 0 + i.val := by
    unfold chart
    rw [cutHeadAmbient_graphPort]
    change (activeNames s.chain).length + Fintype.card s.spectators.Wire +
      (graphFreshNumbering h rows old oldInj (graphPortRes (rank.symm i))).val = _
    rw [graphFreshNumbering_port_eq h rows order old oldInj,← descriptorRank_val _ (graphPortKey_injective old oldInj), exactStart]
    rw [← Nat.add_assoc]
    change _ + (rank (rank.symm i)).val = _
    rw [Equiv.apply_symm_apply]
  dsimp only
  rw [rawGraphHadamard_bytes,exactCount,← List.map_coe_finRange_eq_range,List.map_map]
  apply congrArg (Input.ofList ∘ putList putGate)
  apply List.map_congr_left
  intro i _
  exact congrArg GateCode.H (addr i).symm

theorem rawGraphHadamard_workspace (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (rawGraphHadamard bound banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphHadamard bound banks oldWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
