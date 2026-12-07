module

public import DepthReduction.Uniform.TerminalMergePortLabelDecode
public import DepthReduction.Uniform.TerminalMergePortPrepLaterDecode
public import DepthReduction.Uniform.TerminalMergeExteriorRaw

/-! # Decode the five source-emitted Bell, Ω and label preparation clocks

This is the port and label part of the pair preparations. The catalyst
subfamily of the teleportation clock, controlled swaps and write programs
are handled by separate schedules.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private def joinPrepRow (p q : Transducer) : Transducer :=
  let size := Query.addLengths (queryThrough logicalWidthQuery p) (queryThrough logicalWidthQuery q)
  ((unaryStream size).append (stripCopyRowCount.comp p)).append (stripCopyRowCount.comp q)

private theorem joinPrepRow_output (p q : Transducer) (t : Input) (l r : List GateCode)
    (outP : p.output t = Input.ofList (putList putGate l))
    (outQ : q.output t = Input.ofList (putList putGate r)) :
    (joinPrepRow p q).output t = Input.ofList (putList putGate (l ++ r)) := by
  have lp : (queryThrough logicalWidthQuery p).eval t 0 = l.length := by
    change logicalWidthQuery.eval (p.output t) 0 = _
    rw [outP]
    exact readFirstUnary _ _
  have lq : (queryThrough logicalWidthQuery q).eval t 0 = r.length := by
    change logicalWidthQuery.eval (q.output t) 0 = _
    rw [outQ]
    exact readFirstUnary _ _
  have size : (Query.addLengths (queryThrough logicalWidthQuery p) (queryThrough logicalWidthQuery q)).eval t 0 =
      (l ++ r).length := by
    change (queryThrough logicalWidthQuery p).eval t 0 + (queryThrough logicalWidthQuery q).eval t 0 = _
    rw [lp,lq,List.length_append]
  rw [joinPrepRow,Transducer.append_output,Transducer.append_output,unaryStream_output,size,
    Transducer.comp_output,Transducer.comp_output,outP,outQ]
  simp only [putList,stripCopyRowCount_output,Input.append_ofList,List.flatMap_append,List.append_assoc]

/-- First emit port and label Hadamards in a single clock. Then place the
Bell CNOT or the Ω pre-hop CNOT and its three controlled-sign clocks. -/
@[no_expose] def portLabelPrepSerializer (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth : Query) : Transducer :=
  let first := joinPrepRow (portPrepFirstRowSerializer banks oldWidth retiredWidth)
    (labelPrepRowSerializer bound banks oldWidth retiredWidth)
  let later := fun i : Fin 4 => portPrepLaterRowSerializer i bound banks oldWidth retiredWidth
  let header := (unaryStream (Query.addLengths oldWidth freshWidth)).append (unaryStream (smallQuery 5))
  (((((header.append first).append (later 0)).append (later 1)).append (later 2)).append (later 3))

def portLabelPrepCode (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) : CircuitCode :=
  let ports := (List.finRange _).flatMap (portPrepFirstSiteGates s h rows old inj)
  let labels := (List.finRange _).flatMap (labelPrepSiteGates s h rows order old inj)
  let later := fun i : Fin 4 => ((List.finRange _).flatMap (portPrepLaterSiteGates i s h rows order old inj)).map GateCode.encode
  ⟨(activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain),
    (ports ++ labels).map GateCode.encode :: [later 0,later 1,later 2,later 3]⟩

theorem portLabelPrepCode_decodes (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    ∃ p : Program (Fin (portLabelPrepCode s h rows order old inj).width),
      (portLabelPrepCode s h rows order old inj).decode = some p ∧ depth p = 5 := by
  obtain ⟨first,_,firstDec⟩ := portLabelFirstRow_decodes s h rows order old inj
  obtain ⟨p0,_,dec0⟩ := portPrepLaterRow_decodes 0 s h rows order old inj
  obtain ⟨p1,_,dec1⟩ := portPrepLaterRow_decodes 1 s h rows order old inj
  obtain ⟨p2,_,dec2⟩ := portPrepLaterRow_decodes 2 s h rows order old inj
  obtain ⟨p3,_,dec3⟩ := portPrepLaterRow_decodes 3 s h rows order old inj
  refine ⟨[first,p0,p1,p2,p3],?_,rfl⟩
  simp only [portLabelPrepCode,CircuitCode.decode,List.mapM_cons,List.mapM_nil,firstDec,dec0,dec1,dec2,dec3]
  rfl

theorem portLabelPrepSerializer_output (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshExact : freshWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (Res s.chain))
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (portLabelPrepSerializer bound banks oldWidth freshWidth retiredWidth).output
      (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (portLabelPrepCode s h rows order (fun x => name x.val) (inj.comp Subtype.val_injective)).bits := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let code := portLabelPrepCode s h rows order old oldInj
  have width : (Query.addLengths oldWidth freshWidth).eval t 0 = code.width := by
    change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldExact,freshExact]
    rfl
  have port := portPrepFirstRowSerializer_output banks oldWidth retiredWidth s name inj cuts table h rows
    bankExact oldExact retExact
  have lab := labelPrepRowSerializer_output bound banks oldWidth retiredWidth s name inj cuts table hd hro degree h rows order
    bankExact oldExact retExact
  have first := joinPrepRow_output _ _ t _ _ port lab
  have later (i : Fin 4) :
      (portPrepLaterRowSerializer i bound banks oldWidth retiredWidth).output t =
        Input.ofList (putList putGate (((List.finRange _).flatMap
          (portPrepLaterSiteGates i s h rows order old oldInj)).map GateCode.encode)) :=
    portPrepLaterRowSerializer_output i bound banks oldWidth retiredWidth s name inj cuts table
      hd hro degree h rows order bankExact oldExact retExact
  change (portLabelPrepSerializer bound banks oldWidth freshWidth retiredWidth).output t = Input.ofList code.bits
  simp only [portLabelPrepSerializer,Transducer.append_output,unaryStream_output,width,smallQuery_eval,
    first,later,Input.append_ofList,code,portLabelPrepCode,CircuitCode.bits,putList,
    List.map_append,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,Nat.reduceAdd]
  rfl

/-- Raw source endpoint for the five physical port and label clocks. The
child banks and scratch width are produced by the checked merge scans. -/
def rawPortLabelPrepSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  portLabelPrepSerializer bound (rawExteriorBanks bound) oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery

theorem rawPortLabelPrepSerializer_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let code := portLabelPrepCode s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
        (fun x => name x.val) (inj.comp Subtype.val_injective)
      ∃ p : Program (Fin code.width),
        parse ((rawPortLabelPrepSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name))).toList =
          some code ∧ code.decode = some p ∧ depth p = 5 := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let banks := rawExteriorBanks bound
  let code := portLabelPrepCode s h rows (factorExpandedBanks_perm h) old oldInj
  have exactBanks : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have retired := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h exactBanks
  have bytes := portLabelPrepSerializer_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows (factorExpandedBanks_perm h) exactBanks oldExact fresh retired
  obtain ⟨p,decode,depth⟩ := portLabelPrepCode_decodes s h rows (factorExpandedBanks_perm h) old oldInj
  refine ⟨bs,h,p,?_,decode,depth⟩
  change parse ((rawPortLabelPrepSerializer bound oldWidth).output t).toList = some code
  rw [rawPortLabelPrepSerializer,show (portLabelPrepSerializer bound banks oldWidth
    (rawExteriorFreshWidth bound) retiredWidthQuery).output t = Input.ofList code.bits from bytes,
    Input.toList_ofList,parse_bits]

theorem rawPortLabelPrepSerializer_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawPortLabelPrepSerializer bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawPortLabelPrepSerializer bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
