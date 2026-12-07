module

public import DepthReduction.Uniform.TerminalMergeExtractionEnter

/-! # The source-emitted input and output programs of a physical merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalChain
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNamedCut
  TerminalNameFlatten TerminalMergeBanks SerializedScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

@[no_expose] def countedClockAppend (head tail : Transducer) : Transducer :=
  let clockCount := Query.addLengths (queryThrough logicalWidthQuery head) (queryThrough logicalWidthQuery tail)
  let strip := suffixSerializer (unary 0 1)
  (unaryStream clockCount).append ((strip.comp head).append (strip.comp tail))

theorem countedClockAppend_output (head tail : Transducer) (t : Input)
    (rs qs : List (List GateCode))
    (headBytes : head.output t = Input.ofList (putList (putList putGate) rs))
    (tailBytes : tail.output t = Input.ofList (putList (putList putGate) qs)) :
    (countedClockAppend head tail).output t = Input.ofList (putList (putList putGate) (rs ++ qs)) := by
  have count : (Query.addLengths (queryThrough logicalWidthQuery head) (queryThrough logicalWidthQuery tail)).eval t 0 =
      (rs ++ qs).length := by
    change logicalWidthQuery.eval (head.output t) 0 + logicalWidthQuery.eval (tail.output t) 0 = _
    rw [headBytes,tailBytes]
    change logicalWidthQuery.eval (Input.ofList (putNat rs.length ++ rs.flatMap (putList putGate))) 0 +
      logicalWidthQuery.eval (Input.ofList (putNat qs.length ++ qs.flatMap (putList putGate))) 0 = _
    rw [readFirstUnary,readFirstUnary,List.length_append]
  rw [countedClockAppend,Transducer.append_output,Transducer.append_output,unaryStream_output,count,
    Transducer.comp_output,Transducer.comp_output,headBytes,tailBytes]
  change Input.append _ (Input.append ((suffixSerializer (unary 0 1)).output
    (Input.ofList (putNat rs.length ++ rs.flatMap (putList putGate))))
    ((suffixSerializer (unary 0 1)).output (Input.ofList (putNat qs.length ++ qs.flatMap (putList putGate))))) = _
  rw [stripUnary_output,stripUnary_output,Input.append_ofList,Input.append_ofList]
  simp only [putList,List.flatMap_append,List.length_append]

private def physicalInputRoutingProgram (s : RoundState) (outgoing : Bool)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :=
  sortedBoundary (if outgoing then physicalOutputHadamardCut s h rows order old inj
    else physicalInputRoutingCut s h rows old inj) ::
    ((List.finRange _).flatMap (exteriorSiteProgram outgoing s h rows old inj))

private theorem routingProgram_encode (s : RoundState) (outgoing : Bool)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (encode (physicalInputRoutingProgram s outgoing h rows order old inj)).clocks =
    sortedBoundaryRow (if outgoing then physicalOutputHadamardCut s h rows order old inj
      else physicalInputRoutingCut s h rows old inj) ::
        ((List.finRange _).flatMap (exteriorSiteClocks outgoing s h rows old inj)) := by
  unfold physicalInputRoutingProgram
  change _ :: (((List.finRange _).flatMap (exteriorSiteProgram outgoing s h rows old inj)).map
    (fun l => l.gates.map GateCode.encode)) = _
  rw [List.map_flatMap]
  congr 1
  · exact sortedBoundaryRow_encode _
  · exact List.flatMap_congr (fun w _ => exteriorSiteProgram_encode outgoing s h rows old inj w)

def rawLeaveSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  countedClockAppend (rawPreSerializer bound oldWidth) (rawExtractionClockList banks oldWidth retiredWidthQuery
    (selectedExtractionHeadQuery bound banks oldWidth retiredWidthQuery))

/-- The two emitted exterior programs share one source-derived child
allocation. The output program restores the manuscript output amplitudes
after the checked preparation and middle chain. -/
theorem rawPhysicalExterior_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj : Function.Injective old := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain))
      (input exit : Program (Fin N)),
      let e := extractionAmbient s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
      (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
      (rawEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode input).clocks) ∧
      (rawLeaveSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate) (encode exit).clocks) ∧
      (∀ ξ : Ket (Wl s.chain s.spectators.Wire), run input (relabel e ξ) =
        relabel e (run (ι := Wl s.chain s.spectators.Wire) (enterProg s.chain s.spectators.Wire) ξ)) ∧
      ∀ ψ : Ket s.old.Wire,
        run exit (relabel e (execute (W := Wl s.chain s.spectators.Wire) (mergeEmitter.namedSteps s) (run
          (ι := Wl s.chain s.spectators.Wire) g.enter
          (tensor ψ (run (ι := Res s.chain) g.prepare (NativeBank.basis fun _ => false)))))) =
        relabel e (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h bankExact
  let input := physicalInputRoutingProgram s false h rows order old oldInj
  let pre := physicalInputRoutingProgram s true h rows order old oldInj
  have inH := resolvedInputRoutingRow_output banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd h rows bankExact oldExact fresh ret
  have bells := exteriorStageSerializer_output false banks oldWidth retiredWidthQuery
    s name inj cuts table hd h rows bankExact oldExact ret
  have outH := outputIntervalRow_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows bankExact oldExact fresh ret
  rw [outputIntervalCut_eq s h rows order old oldInj] at outH
  have swaps := exteriorStageSerializer_output true banks oldWidth retiredWidthQuery
    s name inj cuts table hd h rows bankExact oldExact ret
  have inputBytes : (rawEnterSerializer bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode input).clocks) := by
    unfold rawEnterSerializer
    rw [show rawInputRoutingRow bound oldWidth = resolvedInputRoutingRow banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery from rfl,
      prependExteriorRow_output _ _ _ _ _ inH bells,routingProgram_encode]
    rfl
  have preBytes : (rawPreSerializer bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode pre).clocks) := by
    rw [rawPreSerializer,prependExteriorRow_output _ _ _ _ _ outH swaps,routingProgram_encode]
    rfl
  obtain ⟨clocks,p,bytes,decode,act⟩ := rawSelectedExtraction_contract bound banks oldWidth retiredWidthQuery
    s name inj cuts table hd hro degree h rows order bankExact oldExact ret
  -- Extract the canonical typed program for the same selected frame list.
  have canonical := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
    s name inj cuts table hd hro degree h rows order bankExact oldExact ret
  have clockUnique : clocks = numberedExtractionClocks (selectedExtractionAmbient s h rows order old oldInj)
      ((List.finRange _).flatMap (extractionSiteAxes c s.spectators.Wire)) := by
    have eq := congrArg Input.toList (bytes.symm.trans canonical)
    simp only [Input.toList_ofList] at eq
    have codes := congrArg (fun ts => parse (putNat (Fintype.card (Fin ((activeNames c).length +
      Fintype.card s.spectators.Wire + Fintype.card (Res c)))) ++ ts)) eq
    rw [Fintype.card_fin] at codes
    change parse (CircuitCode.mk _ clocks).bits = parse (CircuitCode.mk _ _).bits at codes
    rw [parse_bits,parse_bits,Option.some.injEq] at codes
    exact congrArg CircuitCode.clocks codes
  rw [clockUnique,numberedExtractionClocks_encode] at decode
  change (encode (_ : Program (Fin _))).decode = some p at decode
  rw [decode_encode,Option.some.injEq] at decode
  have pcode : (encode p).clocks = clocks :=
    (congrArg (fun pr => (encode pr).clocks) decode.symm).trans
      (((numberedExtractionClocks_encode _ _).symm).trans clockUnique.symm)
  refine ⟨bs,h,input,pre ++ p,symbolic,inputBytes,?_,?_,act⟩
  · rw [rawLeaveSerializer,countedClockAppend_output _ _ _ _ _ preBytes bytes]
    change Input.ofList (putList (putList putGate) ((encode pre).clocks ++ clocks)) =
      Input.ofList (putList (putList putGate) ((pre ++ p).map (fun l => l.gates.map GateCode.encode)))
    rw [List.map_append]
    exact congrArg (fun z => Input.ofList (putList (putList putGate) ((encode pre).clocks ++ z))) pcode.symm
  · exact exteriorEnterOnExtractionChart_action s h rows order old oldInj

theorem rawLeaveSerializer_workspace (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawLeaveSerializer bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawLeaveSerializer bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
