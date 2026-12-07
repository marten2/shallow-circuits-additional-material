module

public import DepthReduction.Uniform.ShorColdCorrection

/-! # Emit the complete clean interval correction block -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform
open ShorParityEmit (serialGen serialGen_output)
open ShorCorrectionSchedule
open Manuscript.Pair (parallel_nil_eq nil_parallel_eq map_rename_rename)

private theorem mapWires_id_local (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires]

/-- Pad an already validated gate stream with an idle register. -/
theorem parallelCode_idle_right (c : CircuitCode) (p : Program (Fin c.width)) (v : ℕ)
    (action : c.decode = some p) :
    (parallelCode c ⟨v,[]⟩).decode =
      some ((parallel p ([] : Program (Fin v))).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  let e : Fin c.width ↪ Fin (c.width+v) :=
    Function.Embedding.inl.trans finSumFinEquiv.toEmbedding
  have h := clocks_decode_rename e id (fun _ => rfl) c.clocks p action
  have idMap (row : List GateCode) : row.map (GateCode.mapWires id) = row := by
    induction row with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons,mapWires_id_local,ih]
  have all : c.clocks.map (List.map (GateCode.mapWires id)) = c.clocks := by
    have eq : List.map (GateCode.mapWires id) = id := funext idMap
    rw [eq,List.map_id]
  rw [all] at h
  have row : parallelRows c.clocks [] = c.clocks := by cases c.clocks <;> rfl
  change (parallelRows c.clocks []).mapM (decodeClock (c.width+v)) = _
  rw [row,h,parallel_nil_eq,map_rename_rename]

theorem parallelCode_idle_left (c : CircuitCode) (q : Program (Fin c.width)) (v : ℕ)
    (action : c.decode = some q) :
    (parallelCode ⟨v,[]⟩ c).decode =
      some ((parallel ([] : Program (Fin v)) q).map (Layer.rename finSumFinEquiv.toEmbedding)) := by
  let e : Fin c.width ↪ Fin (v+c.width) :=
    Function.Embedding.inr.trans finSumFinEquiv.toEmbedding
  have h := clocks_decode_rename e (v+·) (fun _ => rfl) c.clocks q action
  change (c.clocks.map (List.map (GateCode.mapWires (v+·)))).mapM (decodeClock (v+c.width)) = _
  rw [h,nil_parallel_eq,map_rename_rename]

noncomputable def intervalStage (src : Source) : CircuitCode :=
  parallelCode (coldIntervalCode src) ⟨ShorFlagBroadcast.width (src.paddedWidth+1),[]⟩

def copyStage (src : Source) : CircuitCode := encode (ShorIntervalFlagBridge.program src.paddedWidth)

def correctionStage (src : Source) : CircuitCode :=
  parallelCode ⟨frameWidth src.paddedWidth,[]⟩ (correctionCode src)

noncomputable def coldCorrectionCode (src : Source) : CircuitCode :=
  ⟨frameWidth src.paddedWidth+ShorFlagBroadcast.width (src.paddedWidth+1),
    (intervalStage src).clocks ++ (copyStage src).clocks ++ (correctionStage src).clocks ++
      (copyStage src).clocks ++ (intervalStage src).clocks⟩

private def emitIntervalStage : Transducer :=
  parallelFrame emitColdInterval (idleFrame ShorIntervalFlagBridge.correctionWidthQuery)

private def emitCorrectionStage : Transducer :=
  parallelFrame (idleFrame frameWidthQuery) emitCorrection

private theorem emitIntervalStage_output (src : Source) :
    emitIntervalStage.output src.tape = Input.ofList (intervalStage src).bits := by
  unfold emitIntervalStage intervalStage
  apply parallelFrame_output _ _ _ _ _ (emitColdInterval_output src)
  rw [idleFrame_output,ShorIntervalFlagBridge.correctionWidthQuery_eval]

private theorem emitCorrectionStage_output (src : Source) :
    emitCorrectionStage.output src.tape = Input.ofList (correctionStage src).bits := by
  unfold emitCorrectionStage correctionStage
  apply parallelFrame_output _ _ _ _ _ _ (emitCorrection_output src)
  rw [idleFrame_output,frameWidthQuery_eval]

@[no_expose] def emitColdCorrection : Transducer :=
  let copy := ShorIntervalFlagBridge.emit
  serialGen (serialGen (serialGen (serialGen emitIntervalStage copy) emitCorrectionStage) copy) emitIntervalStage

set_option maxHeartbeats 600000 in
theorem emitColdCorrection_output (src : Source) :
    emitColdCorrection.output src.tape = Input.ofList (coldCorrectionCode src).bits := by
  let i := intervalStage src
  let c := copyStage src
  let q := correctionStage src
  let ip := emitIntervalStage
  let cp := ShorIntervalFlagBridge.emit
  let qp := emitCorrectionStage
  have first := serialGen_output ip cp src.tape i c rfl
    (emitIntervalStage_output src) (ShorIntervalFlagBridge.emit_output src)
  have mid := serialGen_output (serialGen ip cp) qp src.tape ⟨i.width,i.clocks++c.clocks⟩ q rfl
    first (emitCorrectionStage_output src)
  have erase := serialGen_output (serialGen (serialGen ip cp) qp) cp src.tape
    ⟨i.width,i.clocks++c.clocks++q.clocks⟩ c rfl mid (ShorIntervalFlagBridge.emit_output src)
  exact serialGen_output (serialGen (serialGen (serialGen ip cp) qp) cp) ip src.tape
    ⟨i.width,i.clocks++c.clocks++q.clocks++c.clocks⟩ i rfl erase (emitIntervalStage_output src)

theorem coldCorrectionCode_decode (src : Source) :
    (coldCorrectionCode src).decode = some (coldCorrectionProgram src) := by
  let w := src.paddedWidth
  have i : (intervalStage src).clocks.mapM (decodeClock (frameWidth w+ShorFlagBroadcast.width (w+1))) =
      some (correctionLeft w (coldIntervalProgram src)) :=
    parallelCode_idle_right _ _ _ (coldIntervalCode_decode src)
  have c : (copyStage src).clocks.mapM (decodeClock (frameWidth w+ShorFlagBroadcast.width (w+1))) =
      some (ShorIntervalFlagBridge.program w) := decode_encode (ShorIntervalFlagBridge.program w)
  have q : (correctionStage src).clocks.mapM (decodeClock (frameWidth w+ShorFlagBroadcast.width (w+1))) =
      some (correctionRight w (correctionProgram src)) :=
    parallelCode_idle_left _ _ _ (correctionCode_decode src)
  change (((intervalStage src).clocks ++ (copyStage src).clocks ++ (correctionStage src).clocks ++
    (copyStage src).clocks ++ (intervalStage src).clocks).mapM (decodeClock (frameWidth w+ShorFlagBroadcast.width (w+1)))) = _
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,i,c,q]
  rfl

theorem emitColdCorrection_read (src : Source) :
    read (emitColdCorrection.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth+ShorFlagBroadcast.width (src.paddedWidth+1),coldCorrectionProgram src⟩ := by
  rw [emitColdCorrection_output,Input.toList_ofList,read_bits,coldCorrectionCode_decode]
  rfl

theorem emitColdCorrection_workspace : ∃ C, ∀ n,
    emitColdCorrection.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitColdCorrection.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
