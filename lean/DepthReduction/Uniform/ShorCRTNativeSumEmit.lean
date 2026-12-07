module

public import DepthReduction.Uniform.ShorCRTNativeResidueEmit
public import DepthReduction.Uniform.ShorSourceRemainderEmit

/-! # Numbered emission of the rounded sum and the subtotal/remainder tail -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit CircuitCode ShorUniform ShorManySum ShorResidueSource
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output clocks_decode_rename)
open ShorSubtotalRemainderBridge (sumWidthQuery sumWidthQuery_eval remainderWidthQuery remainderWidthQuery_eval)
open ShorCRTReconstructionCircuit (sumPorts tailPorts)
open Manuscript.Pair (placeProg placeProg_eq map_rename_rename)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

noncomputable section

private def add := Query.arithAt .add
private def sub := Query.arithAt .sub

@[no_expose] def sourceTailStart : Query := add sourceResidueBankWidth roundWidthQuery
@[no_expose] def sourceTailLength : Query := add sumWidthQuery remainderWidthQuery

theorem sourceTailStart_eval (src : Source) :
    sourceTailStart.eval src.tape 0 = residueNumberedWidth src+roundWidth src := by
  simp only [sourceTailStart,add,Query.eval,Arith.eval,residueNumberedWidth_eval,roundWidthQuery_eval]

theorem sourceTailLength_eval (src : Source) : sourceTailLength.eval src.tape 0 = tailWidth src := by
  simp only [sourceTailLength,add,Query.eval,Arith.eval,sumWidthQuery_eval,remainderWidthQuery_eval]

private def stageFrame (pre own : Query) (p : Transducer) : Transducer :=
  parallelFrame (idleFrame pre) (parallelFrame p (idleFrame (sub sourceNumberedWidth (add pre own))))

private def shiftedCode (w pre : ℕ) (c : CircuitCode) : CircuitCode :=
  ⟨w,c.clocks.map (List.map (GateCode.mapWires (pre+·)))⟩

private theorem stageFrame_output (src : Source) (pre own : Query) (p : Transducer)
    (c : CircuitCode) (off : ℕ) (hPre : pre.eval src.tape 0 = off)
    (hOwn : own.eval src.tape 0 = c.width) (fit : off+c.width ≤ numberedWidth src)
    (exact : p.output src.tape = Input.ofList c.bits) :
    (stageFrame pre own p).output src.tape =
      Input.ofList (shiftedCode (numberedWidth src) off c).bits := by
  have tail : (sub sourceNumberedWidth (add pre own)).eval src.tape 0 =
      numberedWidth src-(off+c.width) := by
    simp only [sub,add,Query.eval,Arith.eval,sourceNumberedWidth_eval,hPre,hOwn]
  have idlePre := idleFrame_output pre src.tape
  have idlePost := idleFrame_output (sub sourceNumberedWidth (add pre own)) src.tape
  rw [hPre] at idlePre
  rw [tail] at idlePost
  rw [stageFrame,parallelFrame_output _ _ _ _ _ idlePre
    (parallelFrame_output _ _ _ _ _ exact idlePost)]
  have widths : off+(c.width+(numberedWidth src-(off+c.width))) = numberedWidth src := by omega
  have left (xs : List (List GateCode)) : parallelRows [] xs = xs := by cases xs <;> rfl
  have right (xs : List (List GateCode)) : parallelRows xs [] = xs := by cases xs <;> rfl
  simp only [parallelCode,List.map_nil,left,right,widths,shiftedCode]

private theorem shiftedCode_read {w off : ℕ} (c : CircuitCode) (p : Program (Fin c.width))
    (e : Fin c.width ↪ Fin w) (mapAddr : ∀ j, (e j).val = off+j.val)
    (h : c.decode = some p) :
    read (shiftedCode w off c).bits = some ⟨w,p.map (Layer.rename e)⟩ := by
  have d := clocks_decode_rename e (off+·) (fun j => (mapAddr j).symm) c.clocks p h
  rw [read_bits]
  change Option.map (@Sigma.mk Nat (fun w => Program (Fin w)) w)
    ((c.clocks.map (List.map (GateCode.mapWires (off+·)))).mapM (decodeClock w)) = _
  rw [d]
  rfl

def roundChartPort (src : Source) : Fin (roundWidth src) ↪ Fin (numberedWidth src) :=
  ((chart (sourceArms src) (roundedWordWidth src)).symm.toEmbedding.trans (sumPorts src)).trans
    ((reconPorts src).trans (numberedChart src).toEmbedding)

def tailChartPort (src : Source) : Fin (tailWidth src) ↪ Fin (numberedWidth src) :=
  (tailPorts src).trans ((reconPorts src).trans (numberedChart src).toEmbedding)

theorem roundChartPort_val (src : Source) (j : Fin (roundWidth src)) :
    (roundChartPort src j).val = residueNumberedWidth src+j.val := by
  simp [roundChartPort,sumPorts,reconPorts,numberedChart,suffixChart,reconstructionChart,
    Function.Embedding.trans_apply]

theorem tailChartPort_val (src : Source) (j : Fin (tailWidth src)) :
    (tailChartPort src j).val = residueNumberedWidth src+roundWidth src+j.val := by
  simp [tailChartPort,tailPorts,reconPorts,numberedChart,suffixChart,reconstructionChart,
    tailAndCorrectionChart,Function.Embedding.trans_apply,Nat.add_assoc]

@[no_expose] def emitNumberedRoundSum : Transducer :=
  stageFrame sourceResidueBankWidth roundWidthQuery emitRounded

@[no_expose] def emitNumberedRemainderTail : Transducer :=
  stageFrame sourceTailStart sourceTailLength ShorSubtotalRemainderBridge.emit

def numberedRoundSum (src : Source) : Program (Fin (numberedWidth src)) :=
  (placeProg (reconPorts src) (ShorCRTReconstructionCircuit.sumStage src)).map
    (Layer.rename (numberedChart src).toEmbedding)

def numberedRemainderTail (src : Source) : Program (Fin (numberedWidth src)) :=
  (placeProg (reconPorts src) (ShorCRTReconstructionCircuit.tailStage src)).map
    (Layer.rename (numberedChart src).toEmbedding)

theorem emitNumberedRoundSum_decode (src : Source) :
    read (emitNumberedRoundSum.output src.tape).toList =
      some ⟨numberedWidth src,numberedRoundSum src⟩ := by
  let c := ShorManySum.code (sourceArms src) (roundedWordWidth src)
  have fit : residueNumberedWidth src+c.width ≤ numberedWidth src := by
    change residueNumberedWidth src+roundWidth src ≤ _
    dsimp [numberedWidth,suffixWidth,reconstructionWidth]
    omega
  rw [emitNumberedRoundSum,stageFrame_output src _ _ _ c _ (residueNumberedWidth_eval src 0)
    (roundWidthQuery_eval src) fit (emitRounded_output src),Input.toList_ofList,
    shiftedCode_read c _ (roundChartPort src) (roundChartPort_val src) (code_decode _ _)]
  rw [numberedRoundSum,ShorCRTReconstructionCircuit.sumStage,placeProg_eq,placeProg_eq,map_rename_rename,
    map_rename_rename,flatProgram,map_rename_rename]
  congr 2
  apply Manuscript.Pair.rename_congr
  intro j
  simp [roundChartPort,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  exact (chart (sourceArms src) (roundedWordWidth src)).symm_apply_apply j

private def normalizedTail (src : Source) : CircuitCode :=
  ⟨tailWidth src,(ShorSubtotalRemainderBridge.tailCode src).clocks⟩

private theorem tailCode_eq (src : Source) : ShorSubtotalRemainderBridge.tailCode src = normalizedTail src := by
  let c := ShorSubtotalRemainderBridge.tailCode src
  have action := ShorSubtotalRemainderBridge.emit_read src
  rw [ShorSubtotalRemainderBridge.emit_output,Input.toList_ofList,read_bits] at action
  have width : c.width = tailWidth src := by
    cases h : c.decode with
    | none => rw [show (ShorSubtotalRemainderBridge.tailCode src).decode = none from h] at action; contradiction
    | some q =>
      rw [show (ShorSubtotalRemainderBridge.tailCode src).decode = some q from h] at action
      exact congrArg Sigma.fst (Option.some.inj action)
  exact congrArg (fun w => (⟨w,c.clocks⟩ : CircuitCode)) width

private theorem tailCode_decode (src : Source) :
    (normalizedTail src).decode = some (ShorSubtotalRemainderBridge.program src) := by
  have action := ShorSubtotalRemainderBridge.emit_read src
  rw [ShorSubtotalRemainderBridge.emit_output,Input.toList_ofList,tailCode_eq,read_bits] at action
  cases h : (normalizedTail src).decode with
  | none => rw [h] at action; contradiction
  | some q =>
    rw [h] at action
    exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj action)).2)

theorem emitNumberedRemainderTail_decode (src : Source) :
    read (emitNumberedRemainderTail.output src.tape).toList =
      some ⟨numberedWidth src,numberedRemainderTail src⟩ := by
  let c := normalizedTail src
  have bytes : ShorSubtotalRemainderBridge.emit.output src.tape = Input.ofList c.bits := by
    rw [ShorSubtotalRemainderBridge.emit_output,tailCode_eq]
  have fit : residueNumberedWidth src+roundWidth src+c.width ≤ numberedWidth src := by
    change residueNumberedWidth src+roundWidth src+tailWidth src ≤ _
    dsimp [numberedWidth,suffixWidth,reconstructionWidth]
    omega
  rw [emitNumberedRemainderTail,stageFrame_output src _ _ _ c _ (sourceTailStart_eval src)
    (sourceTailLength_eval src) fit bytes,Input.toList_ofList,
    shiftedCode_read c _ (tailChartPort src) (tailChartPort_val src) (tailCode_decode src)]
  rw [numberedRemainderTail,ShorCRTReconstructionCircuit.tailStage,placeProg_eq,placeProg_eq,
    map_rename_rename,map_rename_rename]
  rfl

def numberedRoundSelector (src : Source) : Program (Fin (numberedWidth src)) :=
  (roundStage src).map (Layer.rename (numberedChart src).toEmbedding)

def numberedWideSelector (src : Source) : Program (Fin (numberedWidth src)) :=
  (wideStage src).map (Layer.rename (numberedChart src).toEmbedding)

def numberedCorrection (src : Source) : Program (Fin (numberedWidth src)) :=
  (placeProg (reconPorts src) (ShorCRTReconstructionCircuit.correctionStage src)).map
    (Layer.rename (numberedChart src).toEmbedding)

/-- The exact numbered stage order, including both replays of the selectors
and the actual byte-emitted residue, sum, and remainder programs. -/
theorem numberedProgram_schedule (src : Source) :
    numberedProgram src = numberedResidueStage src ++ numberedRoundSelector src ++ numberedWideSelector src ++
      numberedRoundSum src ++ numberedCorrection src ++ numberedRemainderTail src ++ numberedCorrection src ++
      numberedRoundSum src ++ numberedWideSelector src ++ numberedRoundSelector src ++ numberedResidueStage src := by
  simp only [numberedProgram,program,reconStage,ShorCRTReconstructionCircuit.program,numberedResidueStage,
    numberedRoundSelector,numberedWideSelector,numberedRoundSum,numberedCorrection,numberedRemainderTail,
    placeProg_eq,List.map_append,List.append_assoc]

theorem emitNumberedRoundSum_workspace :
    ∃ C, ∀ n, emitNumberedRoundSum.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitNumberedRoundSum.workspaceBits_le⟩

theorem emitNumberedRemainderTail_workspace :
    ∃ C, ∀ n, emitNumberedRemainderTail.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitNumberedRemainderTail.workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorCRTNativePipeline
