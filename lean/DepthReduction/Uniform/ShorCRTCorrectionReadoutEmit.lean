module

public import DepthReduction.Uniform.ShorCRTCorrectionSelect
public import DepthReduction.Uniform.ShorParityComposition

/-! # Emit the correction matrix's masked parity reader -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionReadoutEmit

open Circuit CircuitCode ShorUniform ShorCRTCorrectionSelect ShorCRTTruthSelect
open ShorWideCorrectionTape ShorProductRemainderSource ShorFinalEmit ShorWeightedCopy
open ShorIntervalSource ShorParityEmit

set_option backward.isDefEq.respectTransparency false

abbrev rows (src : Source) := 2^quotientWidth src
abbrev cells (src : Source) := rows src*src.residueWidth
abbrev width (src : Source) := cells src+cells src+src.residueWidth

private def matrix : Transducer := sourceCorrectionMatrix productRemainderBits.query

theorem rowCount_eq (src : Source) : sourceCorrectionRows.eval src.tape 0 = rows src :=
  sourceCorrectionRows_eval src

theorem cellCount_eq (src : Source) : sourceMatrixLength.eval src.tape 0 = cells src :=
  sourceMatrixLength_eval src

set_option maxHeartbeats 800000 in
private theorem matrix_shape (src : Source) :
    matrix.output src.tape = ⟨cells src,masks (sourceTable src)⟩ := by
  have len : (matrix.output src.tape).length = cells src := cellCount_eq src
  apply Input.eq_of_read len
  intro i
  by_cases h : i < cells src
  · let f : Cells (quotientWidth src) src.residueWidth := ⟨i,h⟩
    let j := finProdFinEquiv.symm f
    have mulIdx : j.1.val*src.residueWidth+j.2.val = i := by
      have eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply f)
      change j.2.val+src.residueWidth*j.1.val = i at eq
      rw [Nat.mul_comm,Nat.add_comm]
      exact eq
    have rhs : (⟨cells src,masks (sourceTable src)⟩ : Input).read i =
        (matrix.output src.tape).read (j.1.val*src.residueWidth+j.2.val) := by
      simp only [Input.read,dif_pos h]
      change sourceTable src (finProdFinEquiv.symm f) = _
      rw [ShorCRTCorrectionSelect.sourceTable]
      rfl
    rw [rhs,mulIdx]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right h]

private def emitMask : Transducer :=
  parallelFrame (ShorFinalEmit.emitMask.comp matrix) (idleFrame sourceCorrectionWidth)

def maskCode (src : Source) : CircuitCode :=
  layerCode (width src) (rowRecords 1 (fun k => (masks (sourceTable src) k).toNat))

private theorem emitMask_output (src : Source) :
    emitMask.output src.tape = Input.ofList (maskCode src).bits := by
  let t : Input := ⟨cells src,masks (sourceTable src)⟩
  have shape : occurrenceWeights t = fun k => (masks (sourceTable src) k).toNat := by
    funext k
    simp [occurrenceWeights,Input.read,k.isLt,t]
  have mask := (ShorFinalEmit.emitMask_output t)
  rw [shape] at mask
  have idle : (idleFrame sourceCorrectionWidth).output src.tape =
      Input.ofList (⟨src.residueWidth,[]⟩ : CircuitCode).bits := by
    rw [idleFrame_output,sourceCorrectionWidth_eval]
  have active := (Transducer.comp_output ShorFinalEmit.emitMask matrix src.tape).trans
    (show ShorFinalEmit.emitMask.output (matrix.output src.tape) =
      Input.ofList (layerCode (t.length+t.length*1)
        (rowRecords 1 (fun k => (masks (sourceTable src) k).toNat))).bits by
      rw [matrix_shape]; exact mask)
  rw [emitMask,parallelFrame_output _ _ _ _ _ active idle]
  have idMap : GateCode.mapWires id = id := by
    funext g
    cases g <;> simp [GateCode.mapWires,id]
  simp [maskCode,parallelCode,layerCode,parallelRows,idMap,t]

private def dimensions : Transducer :=
  (emitUnary sourceMatrixLength).append
    ((emitUnary sourceCorrectionRows).append (emitUnary sourceCorrectionWidth))

private def emitGather : Transducer := ShorParityEmit.emit.comp dimensions

private theorem emitGather_output (src : Source) :
    emitGather.output src.tape = Input.ofList (schedule (cells src) (rows src) src.residueWidth).bits := by
  rw [emitGather,Transducer.comp_output,dimensions,Transducer.append_output,Transducer.append_output,
    emitUnary_output,emitUnary_output,emitUnary_output,cellCount_eq,rowCount_eq,sourceCorrectionWidth_eval,
    Input.append_ofList,Input.append_ofList]
  simpa only [ShorParityEmit.dimensions,List.append_assoc] using
    ShorParityEmit.emit_output (cells src) (rows src) src.residueWidth

/-- A fixed five-clock emitter for the actual correction coefficient table. -/
@[no_expose] def emit : Transducer := serialGen (serialGen emitMask emitGather) emitMask

def code (src : Source) : CircuitCode :=
  ⟨width src,(maskCode src).clocks++(schedule (cells src) (rows src) src.residueWidth).clocks++
    (maskCode src).clocks⟩

theorem emit_output (src : Source) : emit.output src.tape = Input.ofList (code src).bits := by
  let m := maskCode src
  let g := schedule (cells src) (rows src) src.residueWidth
  have one := serialGen_output _ _ src.tape m g rfl (emitMask_output src) (emitGather_output src)
  exact serialGen_output _ _ src.tape ⟨m.width,m.clocks++g.clocks⟩ m rfl one (emitMask_output src)

noncomputable def native (src : Source) : Program (Fin (width src)) :=
  [maskLayer (rows src) src.residueWidth (masks (sourceTable src))] ++
    nativeProgram (cells src) (rows src) src.residueWidth ++
    [maskLayer (rows src) src.residueWidth (masks (sourceTable src))]

theorem code_decode (src : Source) : (code src).decode = some (native src) := by
  have m := maskLayer_decode (rows src) src.residueWidth (masks (sourceTable src))
  have g := schedule_decode (cells src) (rows src) src.residueWidth
  change (maskCode src).clocks.mapM (decodeClock (width src)) = _ at m
  change (schedule (cells src) (rows src) src.residueWidth).clocks.mapM (decodeClock (width src)) = _ at g
  change (((maskCode src).clocks++(schedule (cells src) (rows src) src.residueWidth).clocks++
    (maskCode src).clocks).mapM (decodeClock (width src))) = _
  rw [List.mapM_append,List.mapM_append,m,g]
  rfl

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList = some ⟨width src,native src⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,code_decode]
  rfl

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTCorrectionReadoutEmit
