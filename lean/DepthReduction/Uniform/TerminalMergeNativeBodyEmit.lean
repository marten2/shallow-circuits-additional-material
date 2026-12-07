module

public import DepthReduction.Uniform.TerminalMergeNativeBody
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # The single native readout of the ordinary merge body -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalCompose TerminalNameFlatten
  TerminalSerializedChain TerminalSeedSerialize TerminalOrdinaryElimination SerializedScan TerminalNamedCut
  TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem nativeBodyBoundary_decode {n : ℕ} (ss : List (Step (Fin n))) (p : Program (Fin n))
    (rows : List (List GateCode)) (decoded : rows.mapM (decodeClock n) = some p) :
    rows.mapM (decodeClock (n+privateWidth ss)) = some (nativeBodyBoundary ss p) := by
  let e := (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Aux ss).trans (chainLayout ss).toEmbedding
  have same := ShorIntervalSource.clocks_decode_rename e id (fun _ => rfl) rows p decoded
  have gate : GateCode.mapWires id = id := by
    funext g
    cases g <;> simp [GateCode.mapWires]
  rw [gate,List.map_id_fun,List.map_id_fun] at same
  rw [nativeBodyBoundary,Pair.parallel_nil_eq,Pair.map_rename_rename]
  exact same

/-- All four stages are streamed at the ambient width computed by the
actual middle program, whose extra workspace lies after the old wires. -/
@[no_expose] def rawNativeMergeBody (bound : ℕ) (oldWidth : Query) : Transducer :=
  let copy := rawCopyRetireClocks bound oldWidth
  let enter := rawEnterSerializer bound oldWidth
  let middle := rawPhysicalMiddle bound oldWidth
  let exit := rawLeaveSerializer bound oldWidth
  let width := unaryStream (queryThrough logicalWidthQuery middle)
  let middleClocks := (suffixSerializer (unary 0 1)).comp middle
  (width.append (countedClockAppend
    (countedClockAppend (countedClockAppend copy enter) middleClocks) exit))

/-- The native body emitted directly from the ordinary source encoding. -/
@[no_expose] def ordinaryNativeMergeBody : Transducer :=
  (rawNativeMergeBody 4 exteriorOldCount).comp ordinaryBodyOperand

/-- The body, its circuit bytes, and the occurrence witness used by the
preparation stages all come from the same raw operand. -/
theorem rawNativeMergeBody_bank_read (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ∃ (code : CircuitCode) (program : Program (Fin (N+privateWidth ss))),
        (rawMergedBanks bound).output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))) ∧
        (rawNativeMergeBody bound oldWidth).output t = Input.ofList code.bits ∧
        code.width = N+privateWidth ss ∧
        read code.bits = some ⟨N+privateWidth ss,program⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run program (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
          relabel (chainLayout ss) (cleanInput (relabel leave
            (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  obtain ⟨bs,h,prepCode,prep,input,exit,bank,copyBytes,decode,entryBytes,midBytes,_,exitBytes,act⟩ :=
    rawNativeMergeAfterPairs_bank_output bound oldWidth s name inj cuts table hd hro degree oldExact
  let t := mergeTape cuts (encodedBanks s.chain name)
  let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
  let ss := physicalMiddleSteps s h (factorExpandedBanks h) (factorExpandedBanks_perm h)
    (fun a => name a.val) (inj.comp Subtype.val_injective)
  let copy := rawCopyRetireClocks bound oldWidth
  let enter := rawEnterSerializer bound oldWidth
  let middle := rawPhysicalMiddle bound oldWidth
  let finish := rawLeaveSerializer bound oldWidth
  let mid := (suffixSerializer (unary 0 1)).comp middle
  let code := terminalChainCode ss
  let prog := nativeBodyBoundary ss (prep ++ input) ++ terminalChainProgram ss ++ nativeBodyBoundary ss exit
  change middle.output t = Input.ofList code.bits at midBytes
  have midCount : (queryThrough logicalWidthQuery middle).eval t 0 = N+privateWidth ss := by
    change logicalWidthQuery.eval (middle.output t) 0 = _
    rw [midBytes]
    exact readFirstUnary _ _
  have midClocks : mid.output t = Input.ofList (putList (putList putGate) code.clocks) := by
    rw [show mid = (suffixSerializer (unary 0 1)).comp middle from rfl,Transducer.comp_output,midBytes]
    exact stripUnary_output _ _
  let raw := ((prepCode.clocks ++ (encode input).clocks) ++ code.clocks) ++ (encode exit).clocks
  have bytes := countedClockAppend_output _ finish t _ _
    (countedClockAppend_output _ mid t _ _
      (countedClockAppend_output copy enter t _ _ copyBytes entryBytes) midClocks) exitBytes
  have out : (rawNativeMergeBody bound oldWidth).output t =
      Input.ofList (CircuitCode.mk (N+privateWidth ss) raw).bits := by
    rw [rawNativeMergeBody,Transducer.append_output,unaryStream_output,midCount,bytes,Input.append_ofList]
    rfl
  refine ⟨bs,h,⟨N+privateWidth ss,raw⟩,prog,bank,out,rfl,?_,act⟩
  rw [read_bits]
  change Option.map (Sigma.mk (β := fun w => Program (Fin w)) (N+privateWidth ss))
    (raw.mapM (decodeClock (N+privateWidth ss))) = _
  have beginDecode : (prepCode.clocks ++ (encode input).clocks).mapM (decodeClock N) =
      some (prep ++ input) := by
    rw [List.mapM_append,show prepCode.clocks.mapM (decodeClock N) = some prep from decode,
      show (encode input).clocks.mapM (decodeClock N) = some input from decode_encode input]
    rfl
  dsimp only [raw]
  rw [List.mapM_append,List.mapM_append,nativeBodyBoundary_decode ss _ _ beginDecode,
    show code.clocks.mapM (decodeClock (N+privateWidth ss)) = some (terminalChainProgram ss) from
      terminalChainCode_decode ss,nativeBodyBoundary_decode ss _ _ (decode_encode exit)]
  rfl

/-- One fixed logspace transducer on the original ordinary encoding
decodes the whole body from the pair-preparation boundary. The circuit
returns its private middle workspace and implements the exact round action. -/
theorem ordinaryNativeMergeBody_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let name := ordinaryBodyName p
    let inj := ordinaryBodyName_injective p
    let hd : IsHD s.chain := orderedEliminated_isHD p ordinary
    let hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
    let old := fun a : s.chain.Register => name a.val
    let oldInj := inj.comp Subtype.val_injective
    let N := (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)
    let g := mergeGadget s
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let ss := physicalMiddleSteps s h rows order old oldInj
      let entry := selectedExtractionAmbient s h rows order old oldInj
      let leave := extractionAmbient s h rows order old oldInj
      ∃ (program : Program (Fin (N+privateWidth ss))),
        read (ordinaryNativeMergeBody.output t).toList = some ⟨N+privateWidth ss,program⟩ ∧
        ∀ ψ : Ket s.old.Wire,
          run program (relabel (chainLayout ss) (cleanInput (relabel entry
            (tensor ψ (run (pairsProg s.chain) (NativeBank.basis fun _ => false)))))) =
          relabel (chainLayout ss) (cleanInput (relabel leave
            (tensor (execute s.steps ψ) (g.physical (merge_branches s hd hro)).records))) := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let cuts := emittedEliminatedCuts p
  have source : ordinaryBodyOperand.output (Input.ofList (encode p).bits) =
      mergeTape cuts (encodedBanks s.chain name) :=
    ordinaryEliminatedRaw_output p ordinary
  have width : exteriorOldCount.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← source,ordinaryBodyOperand_width p ordinary,show Fintype.card s.spectators.Wire = 0 by
      exact Fintype.card_pempty,Nat.add_zero]
  obtain ⟨bs,h,code,prog,_,bytes,_,decoded,action⟩ :=
    rawNativeMergeBody_bank_read 4 exteriorOldCount s name (ordinaryBodyName_injective p) cuts
      (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
      (orderedEliminated_noReadOnly p) (ordinaryEliminated_degree p ordinary) width
  refine ⟨bs,h,prog,?_,action⟩
  rw [ordinaryNativeMergeBody,Transducer.comp_output,source,bytes,Input.toList_ofList]
  exact decoded

theorem ordinaryNativeMergeBody_workspace :
    ∃ C, ∀ size, ordinaryNativeMergeBody.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,ordinaryNativeMergeBody.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
