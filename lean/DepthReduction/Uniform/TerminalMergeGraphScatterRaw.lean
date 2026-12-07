module

public import DepthReduction.Uniform.TerminalMergeGraphScatterSchedule
public import DepthReduction.Uniform.TerminalMergeGraphUnusedPosition
public import DepthReduction.Uniform.TerminalMergeExteriorRaw

/-! # Emit and decode all GraphPhase clocks from the raw merge operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- All five physical graph clocks, including their serialized circuit
header. The original source fixes the graph keys, fresh widths, scratch
ports and the addresses of both live and unused catalyst controls. -/
@[no_expose] def rawGraphPhaseSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  graphPhaseScheduleSerializer bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    (graphKeyLimitQuery bound) (fun second k edge =>
      rawGraphControlPositionQuery second k bound banks oldWidth retiredWidthQuery edge)

theorem rawGraphPhaseSerializer_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
    let p := physicalGraphPhaseProgram old oldInj place ((graphKeyLimitQuery bound).eval t 0)
    (rawGraphPhaseSerializer bound oldWidth).output t = Input.ofList (encode p).bits := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let banks := rawExteriorBanks bound
  let limit := graphKeyLimitQuery bound
  let k := limit.outputDegree
  let place := alignedPrepAmbient s h rows order old oldInj
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro bounded h bankExact
  have controlExact (second : Bool) (p : GraphPort s.chain) (inside : graphPortKey old p < limit.eval t 0) :
      (rawGraphControlPositionQuery second k bound banks oldWidth retiredWidthQuery (positionQuery k)).eval
        t (graphPortKey old p) = (place (.inr (.inl (graphControlHead second p)))).val := by
    have room := inside.trans (limit.eval_lt t 0)
    exact rawGraphControlPositionQuery_eval second k bound banks oldWidth retiredWidthQuery _ s name inj cuts
      table hd hro bounded h rows order bankExact oldExact ret _ room p (positionQuery_eval _ _ _ room)
  exact graphPhaseScheduleSerializer_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery limit
    _ s name inj cuts table hd hro bounded h rows order bankExact oldExact fresh ret controlExact

/-- The scan covers every original graph edge, and the complete byte
stream parses and decodes on the physical merge register. -/
theorem rawGraphPhaseSerializer_decodes (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let cap := (graphKeyLimitQuery bound).eval t 0
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h) old oldInj).toEmbedding
    let p := physicalGraphPhaseProgram old oldInj place cap
    (∀ e : GraphPort s.chain, e ∈ graphEdgesInKeyOrder old cap) ∧
      parse ((rawGraphPhaseSerializer bound oldWidth).output t).toList = some (encode p) ∧
      (encode p).decode = some p ∧ depth p = 5 := by
  dsimp only
  refine ⟨?_,?_,decode_encode _,rfl⟩
  · intro p
    exact (graphEdgesInKeyOrder_mem (fun x : s.chain.Register => name x.val)
      (inj.comp Subtype.val_injective) _ p).mpr
        (graphKeyLimitQuery_covers bound s.chain name cuts hd hro bounded 0 p)
  · rw [rawGraphPhaseSerializer_output bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact,
      Input.toList_ofList,parse_bits]

theorem rawGraphPhaseSerializer_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawGraphPhaseSerializer bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphPhaseSerializer bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
