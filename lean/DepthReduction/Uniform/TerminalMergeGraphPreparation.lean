module

public import DepthReduction.Uniform.TerminalMergeGraphOdd
public import DepthReduction.Uniform.TerminalMergeGraphScatterRaw
public import DepthReduction.Uniform.TerminalMergeGraphPhaseAction
public import DepthReduction.Uniform.TerminalMergeExteriorEnter

/-! # Emit and verify the full six-clock graph preparation stage -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The placed odd boundary followed by the physical GraphPhase program. -/
def physicalGraphPreparation {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) : Program (Fin n) :=
  physicalGraphOdd old inj place cap :: physicalGraphPhaseProgram old inj place cap

theorem physicalGraphPreparation_depth {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) : depth (physicalGraphPreparation old inj place cap) = 6 := rfl

/-- Emit the width and all six clocks on the raw merge operand. The
first row is the original odd-catalyst Hadamard mask. -/
@[no_expose] def rawGraphPreparationSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  let odd := rawGraphOddSerializer bound banks oldWidth retiredWidthQuery
  let graph := stripCopyRowCount.comp (rawGraphPhaseSerializer bound oldWidth)
  (unaryStream (Query.addLengths oldWidth (rawExteriorFreshWidth bound))).append (prependExteriorRow odd graph)

theorem rawGraphPreparationSerializer_output (bound : ℕ) (oldWidth : Query)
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
    let p := physicalGraphPreparation old oldInj place ((graphKeyLimitQuery bound).eval t 0)
    (rawGraphPreparationSerializer bound oldWidth).output t = Input.ofList (encode p).bits := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let place : Res c ↪ Fin N := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let cap := (graphKeyLimitQuery bound).eval t 0
  let p := physicalGraphPreparation old oldInj place cap
  let graph := physicalGraphPhaseProgram old oldInj place cap
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro bounded h bankExact
  have width : (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 = N := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,fresh]
  have graphBytes : (rawGraphPhaseSerializer bound oldWidth).output t = Input.ofList (encode graph).bits :=
    rawGraphPhaseSerializer_output bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact
  have clocks : (stripCopyRowCount.comp (rawGraphPhaseSerializer bound oldWidth)).output t =
      Input.ofList (putList (putList putGate) (encode graph).clocks) := by
    rw [Transducer.comp_output,graphBytes,CircuitCode.bits,stripCopyRowCount_output]
  have odd : (rawGraphOddSerializer bound banks oldWidth retiredWidthQuery).output t =
      Input.ofList (putList putGate ((physicalGraphOdd old oldInj place cap).gates.map GateCode.encode)) :=
    rawGraphOddSerializer_output bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro bounded
      h rows order bankExact oldExact ret
  have stage := prependExteriorRow_output _ _ t _ _ odd clocks
  change (rawGraphPreparationSerializer bound oldWidth).output t = Input.ofList (encode p).bits
  rw [rawGraphPreparationSerializer,Transducer.append_output,unaryStream_output,width,stage,Input.append_ofList]
  rfl

theorem rawGraphPreparationSerializer_decodes (bound : ℕ) (oldWidth : Query)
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
    let p := physicalGraphPreparation old oldInj place cap
    (∀ e : GraphPort s.chain, graphPortKey old e < cap) ∧
      parse ((rawGraphPreparationSerializer bound oldWidth).output t).toList = some (encode p) ∧
      (encode p).decode = some p ∧ depth p = 6 := by
  dsimp only
  refine ⟨graphKeyLimitQuery_covers bound s.chain name cuts hd hro bounded 0,?_,decode_encode _,rfl⟩
  rw [rawGraphPreparationSerializer_output bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact,
    Input.toList_ofList,parse_bits]

theorem rawGraphPreparationSerializer_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawGraphPreparationSerializer bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphPreparationSerializer bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
