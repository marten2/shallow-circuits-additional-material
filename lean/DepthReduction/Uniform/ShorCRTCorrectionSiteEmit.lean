module

public import DepthReduction.Uniform.ShorCRTCorrectionComparisonEmit
public import DepthReduction.Uniform.ShorCRTCorrectionReadoutEmit
public import DepthReduction.Uniform.ShorCRTTruthSiteAction

/-! # Emit the complete numbered CRT correction selector -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionSiteEmit

open Circuit CircuitCode ShorUniform NativeBank
open ShorCRTCorrectionComparisonEmit (quotientWidth)
open ShorCRTEqualityLeavesEmit (localWidth treeWidth)
open ShorWideCorrectionTape ShorResidueSource TerminalSeedSerialize ShorFrameSerial
open ShorCountingSeed (probeWidthQuery probeWidthQuery_eval)
open ShorCountingReadout (nodes height nodes_formula)
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output clocks_decode_rename)
open ShorParityEmit (serialGen serialGen_output)
open SerializedScan

set_option backward.isDefEq.respectTransparency false

abbrev width (src : Source) := ShorCRTTruthSiteEmit.width (quotientWidth src) src.residueWidth

private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def sub := Query.arithAt .sub
private def div := Query.arithAt .div
private def atZero (q : Query) : Query := .reindex q (smallQuery 0)

@[no_expose] def quotientWidthQuery : Query := add (smallQuery 1)
  (.pullback probeWidthQuery sourceCRTCount (blankLength sourceCRTCount).bitQuery)

theorem quotientWidthQuery_eval (src : Source) (i : ℕ) :
    quotientWidthQuery.eval src.tape i = quotientWidth src := by
  change (smallQuery 1).eval src.tape i +
    probeWidthQuery.eval ((blankLength sourceCRTCount).output src.tape) i = _
  rw [smallQuery_eval,probeWidthQuery_eval]
  change 1 + Nat.clog 2 (sourceCRTCount.eval src.tape 0+1) = _
  rw [sourceCRTCount_eval]
  exact Nat.add_comm ..

private def comparisonNodes : Query := sub
  (.pullback (atZero rowCountPower) quotientWidthQuery (blankLength quotientWidthQuery).bitQuery)
  (smallQuery 1)

private theorem comparisonNodes_eval (src : Source) (i : ℕ) :
    comparisonNodes.eval src.tape i = nodes (height (quotientWidth src)) := by
  let t := (blankLength quotientWidthQuery).output src.tape
  change rowCountPower.eval t ((smallQuery 0).eval t i) - (smallQuery 1).eval src.tape i = _
  rw [smallQuery_eval,rowCountPower_eval,smallQuery_eval]
  change 2^(Nat.clog 2 (quotientWidthQuery.eval src.tape 0+1)+1)-1 = _
  rw [quotientWidthQuery_eval]
  change 2^(height (quotientWidth src)+1)-1 = _
  rw [← nodes_formula (height (quotientWidth src))]
  omega

private def rows : Query := atZero sourceCorrectionRows
private def columns : Query := atZero sourceCorrectionWidth
private def cells : Query := mul rows columns

private theorem rows_eval (src : Source) (i : ℕ) : rows.eval src.tape i = 2^quotientWidth src := by
  simp [rows,atZero,Query.eval,smallQuery_eval,sourceCorrectionRows_eval]

private theorem columns_eval (src : Source) (i : ℕ) : columns.eval src.tape i = src.residueWidth := by
  simp [columns,atZero,Query.eval,smallQuery_eval,sourceCorrectionWidth_eval]

private theorem cells_eval (src : Source) (i : ℕ) :
    cells.eval src.tape i = 2^quotientWidth src*src.residueWidth := by
  change rows.eval src.tape i * columns.eval src.tape i = _
  rw [rows_eval,columns_eval]

@[no_expose] def compareWidthQuery : Query :=
  add (add (add quotientWidthQuery rows) (mul rows (add quotientWidthQuery (smallQuery 1))))
    (mul rows comparisonNodes)

@[no_expose] def readWidthQuery : Query := add (add cells cells) columns

@[no_expose] def siteWidthQuery : Query := add compareWidthQuery readWidthQuery

theorem compareWidthQuery_eval (src : Source) (i : ℕ) :
    compareWidthQuery.eval src.tape i = localWidth (quotientWidth src) := by
  simp only [compareWidthQuery,add,mul,Query.eval,Arith.eval,quotientWidthQuery_eval,rows_eval,
    smallQuery_eval,comparisonNodes_eval]

theorem readWidthQuery_eval (src : Source) (i : ℕ) :
    readWidthQuery.eval src.tape i = ShorCRTTruthSiteEmit.readWidth (quotientWidth src) src.residueWidth := by
  simp only [readWidthQuery,add,Query.eval,Arith.eval,cells_eval,columns_eval]

theorem siteWidthQuery_eval (src : Source) (i : ℕ) : siteWidthQuery.eval src.tape i = width src := by
  change compareWidthQuery.eval src.tape i + readWidthQuery.eval src.tape i = _
  rw [compareWidthQuery_eval,readWidthQuery_eval]

private def fanoutField : Query :=
  let i := positionQuery readWidthQuery.outputDegree
  chooseQuery (lessQuery i cells) (add (add quotientWidthQuery (div i columns)) (smallQuery 1))
    (smallQuery 0)

private theorem fanoutField_eval (src : Source)
    (i : Fin (ShorCRTTruthSiteEmit.readWidth (quotientWidth src) src.residueWidth)) :
    fanoutField.eval src.tape i.val =
      (ShorCRTTruthSiteEmit.scatterOrigin (quotientWidth src) src.residueWidth i).elim 0
        (fun j => j.val+1) := by
  have frame := readWidthQuery.eval_lt src.tape i.val
  rw [readWidthQuery_eval] at frame
  have fit := i.isLt.trans frame
  have p := positionQuery_eval _ src.tape i.val fit
  have b : (lessQuery (positionQuery readWidthQuery.outputDegree) cells).eval src.tape i.val ≤ 1 := by
    rw [lessQuery_eval]
    exact Bool.toNat_le _
  rw [fanoutField,chooseQuery_eval _ _ _ _ _ b,lessQuery_eval,p,cells_eval]
  by_cases h : i.val < 2^quotientWidth src * src.residueWidth
  · have yes : (decide (i.val < 2^quotientWidth src*src.residueWidth)).toNat = 1 := by
      rw [decide_eq_true h]
      rfl
    rw [yes,ite_eq_left rfl,ShorCRTTruthSiteEmit.scatterOrigin,dite_eq_left h,Option.elim_some,
      ShorCRTTruthSiteEmit.comparisonChart_flag]
    simp [add,div,Query.eval,Arith.eval,quotientWidthQuery_eval,columns_eval,smallQuery_eval,p]
  · have no : (decide (i.val < 2^quotientWidth src*src.residueWidth)).toNat = 0 := by
      rw [decide_eq_false h]
      rfl
    rw [no,ite_eq_right (by decide : (0 : ℕ) ≠ 1),ShorCRTTruthSiteEmit.scatterOrigin,dite_eq_right h]
    exact smallQuery_eval ..

private def fanout : Transducer := emitScatter compareWidthQuery readWidthQuery fanoutField

private theorem fanout_output (src : Source) :
    fanout.output src.tape = Input.ofList (encode (ShorCRTTruthSiteEmit.fanoutProgram
      (quotientWidth src) src.residueWidth)).bits := by
  exact emitScatter_output _ _ _ _ _ (compareWidthQuery_eval src 0)
    (readWidthQuery_eval src 0) (fanoutField_eval src)

private def comparison : Transducer :=
  parallelFrame ShorCRTCorrectionComparisonEmit.emit (idleFrame readWidthQuery)

private def readout : Transducer :=
  parallelFrame (idleFrame compareWidthQuery) ShorCRTCorrectionReadoutEmit.emit

private theorem parallelRows_nil (xs : List (List GateCode)) : parallelRows xs [] = xs := by
  cases xs <;> rfl

private theorem comparison_output (src : Source) :
    comparison.output src.tape = Input.ofList (⟨width src,
      (encode (ShorCRTEqualityComparisonEmit.comparisonProgram (quotientWidth src))).clocks⟩ : CircuitCode).bits := by
  have idle := idleFrame_output readWidthQuery src.tape
  rw [readWidthQuery_eval] at idle
  rw [comparison,parallelFrame_output _ _ _ _ _ (ShorCRTCorrectionComparisonEmit.emit_output src) idle]
  simp only [parallelCode,List.map_nil,parallelRows_nil]
  rfl

private theorem readout_output (src : Source) :
    readout.output src.tape = Input.ofList (⟨width src,
      (ShorCRTCorrectionReadoutEmit.code src).clocks.map
        (List.map (GateCode.mapWires (localWidth (quotientWidth src)+·)))⟩ : CircuitCode).bits := by
  have idle := idleFrame_output compareWidthQuery src.tape
  rw [compareWidthQuery_eval] at idle
  rw [readout,parallelFrame_output _ _ _ _ _ idle (ShorCRTCorrectionReadoutEmit.emit_output src)]
  rfl

/-- The complete compare, fanout, readout, unfanout and uncompare schedule. -/
@[no_expose] def emit : Transducer :=
  serialGen comparison (serialGen fanout (serialGen readout (serialGen fanout comparison)))

noncomputable def code (src : Source) : CircuitCode :=
  let n := quotientWidth src
  let d := src.residueWidth
  let cmp := (encode (ShorCRTEqualityComparisonEmit.comparisonProgram n)).clocks
  let fan := (encode (ShorCRTTruthSiteEmit.fanoutProgram n d)).clocks
  let par := (ShorCRTCorrectionReadoutEmit.code src).clocks.map
    (List.map (GateCode.mapWires (localWidth n+·)))
  ⟨width src,cmp++(fan++(par++(fan++cmp)))⟩

private theorem serial_output (l r : Transducer) (t : Input) (w : ℕ) (p q : List (List GateCode))
    (hl : l.output t = Input.ofList (⟨w,p⟩ : CircuitCode).bits)
    (hr : r.output t = Input.ofList (⟨w,q⟩ : CircuitCode).bits) :
    (serialGen l r).output t = Input.ofList (⟨w,p++q⟩ : CircuitCode).bits :=
  serialGen_output l r t ⟨w,p⟩ ⟨w,q⟩ rfl hl hr

set_option maxHeartbeats 600000 in
theorem emit_output (src : Source) : emit.output src.tape = Input.ofList (code src).bits := by
  have cp := comparison_output src
  have fan := fanout_output src
  have par := readout_output src
  exact serial_output _ _ _ _ _ _ cp
    (serial_output _ _ _ _ _ _ fan (serial_output _ _ _ _ _ _ par
      (serial_output _ _ _ _ _ _ fan cp)))

noncomputable def program (src : Source) : Program (Fin (width src)) :=
  ShorCRTTruthSiteEmit.placedProgram (quotientWidth src) src.residueWidth
    (ShorCRTCorrectionReadoutEmit.native src)

private theorem mapWires_id (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires]

private theorem placed_decode (n d : ℕ) (rows : List (List GateCode))
    (par : Program (Fin (ShorCRTTruthSiteEmit.readWidth n d)))
    (parse : rows.mapM (decodeClock (ShorCRTTruthSiteEmit.readWidth n d)) = some par) :
    let cmp := (encode (ShorCRTEqualityComparisonEmit.comparisonProgram n)).clocks
    let fan := (encode (ShorCRTTruthSiteEmit.fanoutProgram n d)).clocks
    let readout := rows.map (List.map (GateCode.mapWires (localWidth n+·)))
    (cmp++(fan++(readout++(fan++cmp)))).mapM (decodeClock (ShorCRTTruthSiteEmit.width n d)) =
      some (ShorCRTTruthSiteEmit.placedProgram n d par) := by
  let cmp := ShorCRTEqualityComparisonEmit.comparisonProgram n
  let fan := ShorCRTTruthSiteEmit.fanoutProgram n d
  have hc := clocks_decode_rename (ShorCRTTruthSiteEmit.comparePorts n d) id (fun _ => rfl)
    (encode cmp).clocks cmp (decode_encode cmp)
  have hf := decode_encode fan
  have hr := clocks_decode_rename (ShorCRTTruthSiteEmit.parityPorts n d) (localWidth n+·) (fun _ => rfl)
    rows par parse
  have mid : ((encode cmp).clocks.map (List.map (GateCode.mapWires id))) = (encode cmp).clocks := by
    conv_rhs => rw [← List.map_id (encode cmp).clocks]
    apply List.map_congr_left
    intro l _
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left (fun g _ => mapWires_id g)
  rw [mid] at hc
  change (((encode cmp).clocks++((encode fan).clocks++
    ((rows.map (List.map (GateCode.mapWires (localWidth n+·))))++
      ((encode fan).clocks++(encode cmp).clocks)))).mapM
        (decodeClock (ShorCRTTruthSiteEmit.width n d))) = _
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,hc,hr]
  change ((encode fan).clocks.mapM (decodeClock (ShorCRTTruthSiteEmit.width n d))) = some fan at hf
  rw [hf]
  rfl

theorem code_decode (src : Source) : (code src).decode = some (program src) := by
  exact placed_decode (quotientWidth src) src.residueWidth _ _ (ShorCRTCorrectionReadoutEmit.code_decode src)

theorem emit_read (src : Source) : read (emit.output src.tape).toList = some ⟨width src,program src⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,code_decode]
  rfl

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

/-- The emitted local correction site XORs the source-derived correction row
into the output and clears its scratch for every logical input ket. -/
theorem program_clean (src : Source)
    (ψ : Ket (ShorCRTTruthSelect.Data (quotientWidth src) src.residueWidth)) :
    run (program src) (relabel (ShorCRTTruthSiteEmit.chart _ _)
        (cleanInput (A := ShorCRTTruthSelect.Work _ _) ψ)) =
      relabel (ShorCRTTruthSiteEmit.chart _ _)
        (cleanInput (ψ ∘ ShorCRTTruthSelect.move (ShorCRTCorrectionSelect.sourceTable src))) := by
  exact ShorCRTTruthSiteEmit.placedProgram_clean (ShorCRTCorrectionSelect.sourceTable src)
    (ShorCRTCorrectionReadoutEmit.native src) rfl ψ

/-- The ordinary clock count of the complete emitted correction selector. -/
theorem program_depth (src : Source) :
    depth (program src) = 40 * height (quotientWidth src) + 65 := by
  rw [program,ShorCRTTruthSiteEmit.placedProgram_depth]
  have len : (ShorParityEmit.nativeProgram (2^quotientWidth src*src.residueWidth)
      (2^quotientWidth src) src.residueWidth).length = 3 :=
    ShorParityEmit.nativeProgram_depth _ _ _
  simp only [ShorCRTCorrectionReadoutEmit.native,depth,List.length_append,List.length_singleton,len]

/-- The allocated local frame is polynomial in the supplied-square tape length. -/
theorem width_polynomial : ∃ k, ∀ src : Source, width src < (src.tape.length+2)^k := by
  refine ⟨siteWidthQuery.outputDegree, fun src => ?_⟩
  rw [← siteWidthQuery_eval src 0]
  exact siteWidthQuery.eval_lt src.tape 0

end DepthReduction.Uniform.ShorCRTCorrectionSiteEmit
