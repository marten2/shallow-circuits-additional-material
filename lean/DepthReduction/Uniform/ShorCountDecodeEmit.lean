module

public import DepthReduction.Uniform.ShorCountDecode
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.TerminalScatterEmitBank
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Emit the native binary weight decoder from the register size -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountDecode

open Circuit CircuitCode ShorParityEmit TerminalSource TerminalScatterEmit TerminalSeedSerialize
  ShorWideCorrectionTape ShorProductNumeratorSourceContext ShorProductCoefficientStream

/-- The number of flag wires is one more than the data width. -/
def decodeTape (r : ℕ) : Input := ShorParityEmit.dimensions 0 r (Nat.clog 2 r)

private def rows : Query := contextDividend
private def cols : Query := contextCount
private def cells : Query := .arithAt .mul rows cols
private def width : Query := .arithAt .add rows (.arithAt .add cells cols)
private def slot : Query := positionQuery 3
private def row : Query := .arithAt .div slot cols
private def col : Query := .arithAt .mod slot cols
private def placeValue : Query := .reindex ShorCountPrepRadix.twoPowAt col
private def selectedBit : Query :=
  .arithAt .mod (.arithAt .div row placeValue) (smallQuery 2)

private def originField : Query := .arithAt .mul selectedBit (.arithAt .add row (smallQuery 1))

private theorem shape (r i : ℕ) :
    let t := decodeTape r
    let c := Nat.clog 2 r
    rows.eval t i = r ∧ cols.eval t i = c ∧ cells.eval t i = r*c ∧
      width.eval t i = r+r*c+c := by
  let t := decodeTape r
  let c := Nat.clog 2 r
  have vals := dimensionsValues 0 r c i
  have hr : rows.eval t i = r := vals.2.1
  have hc : cols.eval t i = c := vals.2.2
  have hm : cells.eval t i = r*c := by change rows.eval t i*cols.eval t i = _; rw [hr,hc]
  refine ⟨hr,hc,hm,?_⟩
  change rows.eval t i+(cells.eval t i+cols.eval t i) = _
  rw [hr,hc,hm,Nat.add_assoc]

private theorem tapeLength (r : ℕ) : (decodeTape r).length = r+Nat.clog 2 r+3 := by
  simp [decodeTape,ShorParityEmit.dimensions,Input.ofList,putNat]
  omega

private theorem originField_eval (r : ℕ) (j : Fin (r*Nat.clog 2 r)) :
    originField.eval (decodeTape r) j.val = (digitOrigin j).elim 0 (fun i => i.val+1) := by
  let t := decodeTape r
  let c := Nat.clog 2 r
  have lj : j.val < r*c := j.isLt
  have tp : t.length = r+c+3 := tapeLength r
  have room : j.val < (t.length+2)^3 := by
    have small : j.val < (t.length+2)^2 := by rw [tp]; nlinarith
    exact small.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have rr : row.eval t j.val = (rowDigits j).1.val := by
    change slot.eval t j.val / cols.eval t j.val = _
    rw [slot,positionQuery_eval _ _ _ room,(shape r j.val).2.1]
    rfl
  have cc : col.eval t j.val = (rowDigits j).2.val := by
    change slot.eval t j.val % cols.eval t j.val = _
    rw [slot,positionQuery_eval _ _ _ room,(shape r j.val).2.1]
    rfl
  have powFit : 2^(rowDigits j).2.val ≤ t.length+2 := by
    have hc := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (rowDigits j).2.isLt
    exact hc.le.trans (by omega)
  have pow : placeValue.eval t j.val = 2^(rowDigits j).2.val := by
    change ShorCountPrepRadix.twoPowAt.eval t (col.eval t j.val) = _
    rw [cc,ShorCountPrepRadix.twoPowAt_eval _ _ powFit]
  have bit : selectedBit.eval t j.val = ((rowDigits j).1.val.testBit (rowDigits j).2.val).toNat := by
    change row.eval t j.val / placeValue.eval t j.val % (smallQuery 2).eval t j.val = _
    rw [rr,pow,smallQuery_eval,Nat.testBit_eq_decide_div_mod_eq]
    have parity := Nat.mod_two_eq_zero_or_one ((rowDigits j).1.val/2^(rowDigits j).2.val)
    rcases parity with h | h <;> simp [h]
  change selectedBit.eval t j.val * (row.eval t j.val + (smallQuery 1).eval t j.val) = _
  rw [bit,rr,smallQuery_eval]
  unfold digitOrigin
  dsimp only
  cases h : (rowDigits j).1.val.testBit (rowDigits j).2.val <;> simp

private def origins : Transducer :=
  (emitUnary rows).append ((emitUnary cells).append (unaryBank cells originField))

private theorem origins_output (r : ℕ) :
    origins.output (decodeTape r) =
      originTape r (originRecords (digitOrigin (r := r) (c := Nat.clog 2 r))) := by
  let c := Nat.clog 2 r
  let record := originRecords (digitOrigin (r:=r) (c:=c))
  have len : record.length = r*c := by simp [record,originRecords]
  have all : (List.range (r*c)).map (originField.eval (decodeTape r)) = record := by
    apply List.ext_getElem (by simp [len])
    intro j h₁ h₂
    have fit : j < r*c := by simpa using h₁
    simp only [List.getElem_map,List.getElem_range,record,originRecords,List.getElem_ofFn]
    exact originField_eval r ⟨j,fit⟩
  rw [origins,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    unaryBank_output,(shape r 0).1,(shape r 0).2.2.1,Input.append_ofList,Input.append_ofList]
  change _ = originTape r record
  simp only [originTape,putList,len]
  rw [← all,List.flatMap_map]

private def emitLoad : Transducer :=
  (emitUnary width).append ((emitUnary (smallQuery 1)).append (rowSerializer.comp origins))

private theorem loadLayer_codes (r c : ℕ) :
    (loadLayer r c).gates.map GateCode.encode =
      TerminalCompose.scatterRow r (originRecords (digitOrigin (r:=r) (c:=c))) := by
  rw [← TerminalCompose.scatterRow_encode (digitOrigin (r:=r) (c:=c))]
  unfold loadLayer
  simp only [Layer.rename,List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply]
  have chart : (finSumFinEquiv : Fin r ⊕ Fin (r*c) ≃ Fin (r+r*c)).toEmbedding.trans
      (Fin.castAddEmb c) = loadEmbed r c := by
    apply Function.Embedding.ext
    intro i
    exact Fin.ext (loadEmbed_val r c i).symm
  rw [← chart,← Manuscript.Pair.gate_rename_rename]
  rw [TerminalMiddleBank.encode_rename_offset 0 (Fin.castAddEmb c) (fun _ => by simp)]
  cases (GateCode.encode (g.rename (finSumFinEquiv : Fin r ⊕ Fin (r*c) ≃ Fin (r+r*c)).toEmbedding)) <;>
    simp [GateCode.mapWires]

private theorem emitLoad_output (r : ℕ) :
    emitLoad.output (decodeTape r) = Input.ofList (encode [loadLayer r (Nat.clog 2 r)]).bits := by
  rw [emitLoad,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    Transducer.comp_output,origins_output,rowSerializer_output,Input.append_ofList,Input.append_ofList,
    (shape r 0).2.2.2,smallQuery_eval,scatterRows_eq_boundary]
  simp only [CircuitCode.bits,encode,List.map_cons,List.map_nil,putList,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [loadLayer_codes]

private def gatherDimensions : Transducer :=
  (emitUnary rows).append ((emitUnary rows).append (emitUnary cols))

private theorem gatherDimensions_output (r : ℕ) :
    gatherDimensions.output (decodeTape r) = ShorParityEmit.dimensions r r (Nat.clog 2 r) := by
  rw [gatherDimensions,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    (shape r 0).1,(shape r 0).2.1,Input.append_ofList,Input.append_ofList]
  simp [ShorParityEmit.dimensions,List.append_assoc]

private def gather : Transducer := ShorParityEmit.emit.comp gatherDimensions

/-- Exact source-generated decoder, consisting of a sparse fanout,
the native column XOR, and the same fanout to erase private copies. -/
@[no_expose] def emitDecode : Transducer :=
  serialGen (serialGen emitLoad gather) emitLoad

noncomputable def decodeCode (r : ℕ) : CircuitCode :=
  let c := Nat.clog 2 r
  let load := encode [loadLayer r c]
  ⟨r+r*c+c,load.clocks ++ (schedule r r c).clocks ++ load.clocks⟩

theorem emitDecode_output (r : ℕ) :
    emitDecode.output (decodeTape r) = Input.ofList (decodeCode r).bits := by
  let t := decodeTape r
  let c := Nat.clog 2 r
  let l := encode [loadLayer r c]
  let g := schedule r r c
  have native : gather.output t = Input.ofList g.bits := by
    rw [gather,Transducer.comp_output,gatherDimensions_output,ShorParityEmit.emit_output]
  have lg := serialGen_output emitLoad gather t l g rfl (emitLoad_output r) native
  change (serialGen (serialGen emitLoad gather) emitLoad).output t =
    Input.ofList (⟨r+r*c+c,l.clocks++g.clocks++l.clocks⟩ : CircuitCode).bits
  rw [← show l.width = r+r*c+c from rfl]
  exact serialGen_output (serialGen emitLoad gather) emitLoad
      t ⟨l.width,l.clocks++g.clocks⟩ l rfl lg (emitLoad_output r)

theorem emitDecode_read (r : ℕ) :
    read (emitDecode.output (decodeTape r)).toList =
      some ⟨r+r*Nat.clog 2 r+Nat.clog 2 r,program r (Nat.clog 2 r)⟩ := by
  rw [emitDecode_output,Input.toList_ofList]
  unfold CircuitCode.read
  rw [CircuitCode.parse_bits]
  let c := Nat.clog 2 r
  let l := encode [loadLayer r c]
  let g := schedule r r c
  have load := decode_encode [loadLayer r c]
  have mid := schedule_decode r r c
  change l.clocks.mapM (decodeClock _) = some [loadLayer r c] at load
  change g.clocks.mapM (decodeClock _) = some (nativeProgram r r c) at mid
  have parsed : (decodeCode r).decode = some (program r c) := by
    change (List.mapM (decodeClock (r+r*c+c)) (l.clocks++g.clocks++l.clocks)) = _
    rw [List.mapM_append,List.mapM_append,load,mid]
    rfl
  change ((decodeCode r).decode.bind
    (fun p => some (⟨(decodeCode r).width,p⟩ : (w : ℕ) × Program (Fin w)))) = _
  rw [parsed]
  rfl

theorem emitDecode_workspace :
    ∃ C, ∀ n, emitDecode.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitDecode.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountDecode
