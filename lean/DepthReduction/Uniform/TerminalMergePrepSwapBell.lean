module

public import DepthReduction.Uniform.TerminalMergePrepSwapBellRow
public import DepthReduction.Uniform.TerminalMergeGraphPreparation

/-! # Decode both Bell rotations directly from the raw merge operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

def physicalPrepBell {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N) (bound stride : ℕ)
    (inv : Bool) : Program (Fin N) :=
  [physicalPrepBellLayer place bound stride inv,physicalPrepBellLayer place bound stride (!inv)]

/-- Two source-derived Bell clocks on the same aligned preparation chart as
the graph and the port rotations. -/
@[no_expose] def rawPrepBellSerializer (inv : Bool) (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  let row := fun had => prepBellRowSerializer had bound banks oldWidth retiredWidthQuery
  (unaryStream (Query.addLengths oldWidth (rawExteriorFreshWidth bound))).append
    ((unaryStream (smallQuery 2)).append ((row inv).append (row (!inv))))

theorem rawPrepBellSerializer_output (inv : Bool) (bound : ℕ) (oldWidth : Query)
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
    (rawPrepBellSerializer inv bound oldWidth).output t =
      Input.ofList (encode (physicalPrepBell place bound (t.length+1) inv)).bits := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let N := (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c)
  let place : Res c ↪ Fin N := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let p := physicalPrepBell place bound (t.length+1) inv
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
  have row (had : Bool) : (prepBellRowSerializer had bound banks oldWidth retiredWidthQuery).output t =
      Input.ofList (putList putGate ((physicalPrepBellLayer place bound (t.length+1) had).gates.map GateCode.encode)) :=
    prepBellRowSerializer_output had bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro
      bounded h rows order bankExact oldExact ret
  change (rawPrepBellSerializer inv bound oldWidth).output t = Input.ofList (encode p).bits
  rw [rawPrepBellSerializer,Transducer.append_output,Transducer.append_output,Transducer.append_output,
    unaryStream_output,unaryStream_output,width,smallQuery_eval,row,row,Input.append_ofList,
    Input.append_ofList,Input.append_ofList]
  simp only [p,physicalPrepBell,CircuitCode.bits,CircuitCode.encode,putList,List.length_cons,
    List.length_nil,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil]

/-- The raw bytes decode to both numbered Bell clocks, in either direction. -/
theorem rawPrepBellSerializer_decodes (inv : Bool) (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let t := mergeTape cuts (encodedBanks s.chain name)
      let rows := factorExpandedBanks h
      let old := fun x : s.chain.Register => name x.val
      let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h)
        old (inj.comp Subtype.val_injective)).toEmbedding
      let p := physicalPrepBell place bound (t.length+1) inv
      parse ((rawPrepBellSerializer inv bound oldWidth).output t).toList = some (encode p) ∧
        (encode p).decode = some p ∧ depth p = 2 := by
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound s.chain name inj cuts table hd hro bounded
  refine ⟨bs,h,?_,decode_encode _,rfl⟩
  rw [rawPrepBellSerializer_output inv bound oldWidth s name inj cuts table hd hro bounded h symbolic oldExact,
    Input.toList_ofList,parse_bits]

theorem rawPrepBellSerializer_workspace (inv : Bool) (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawPrepBellSerializer inv bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPrepBellSerializer inv bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
