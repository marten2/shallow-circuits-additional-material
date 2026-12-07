module

public import DepthReduction.Uniform.ShorCRTEqualityComparisonEmit
public import DepthReduction.Uniform.ShorCRTTruthFanoutEmit
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Emit a complete CRT truth-table selector on a single numbered site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthSiteEmit

open Circuit CircuitCode ShorUniform
open ShorCRTTruthSelect
open ShorCRTEqualityFlags (Candidate)
open ShorCRTEqualityLeavesEmit (localWidth)
open ShorCRTEqualityCopyEmit ShorRawCRTArm ShorFrameSerial ShorWideCorrectionTape
open ShorManySum (roundedWidthQuery roundedWidthQuery_eval sourceArms sourceLog roundedWordWidth)
open TerminalSeedSerialize TerminalSource ShorProductCoefficientStream
open ShorProductExtensionPacking ShorProductReciprocalRows ShorResidueSource
open ShorIntervalSource (clocks_decode_rename idleFrame idleFrame_output parallelFrame parallelFrame_output)
open SerializedScan

set_option backward.isDefEq.respectTransparency false

abbrev readWidth (n d : ℕ) := 2^n*d+2^n*d+d
abbrev width (n d : ℕ) := localWidth n+readWidth n d

def comparisonChart (n : ℕ) : ShorCRTEqualityFlags.Wires n ≃ Fin (localWidth n) :=
  (scatterChart n).trans (finCongr (ShorCRTEqualityComparisonEmit.width_eq n))

def splitSite (n d : ℕ) :
    Wires n d ≃ ShorCRTEqualityFlags.Wires n ⊕ ShorParityEmit.SourceWires (2^n*d) (2^n) d where
  toFun
    | .inl (.inl j) => .inl (.inl (.inl j))
    | .inl (.inr j) => .inr (.inr (.inl j))
    | .inr (.inl (.inl v)) => .inl (.inl (.inr v))
    | .inr (.inl (.inr w)) => .inl (.inr w)
    | .inr (.inr (.inl j)) => .inr (.inl j)
    | .inr (.inr (.inr j)) => .inr (.inr (.inr j))
  invFun := Sum.elim (flagPorts n d) (readPorts n d)
  left_inv := by rintro ((j|j)|((v|w)|(j|j))) <;> rfl
  right_inv := by rintro (((j|v)|w)|(j|(j|j))) <;> rfl

def splitNumbered (n d : ℕ) : Wires n d ≃ Fin (localWidth n) ⊕ Fin (readWidth n d) :=
  (splitSite n d).trans (Equiv.sumCongr (comparisonChart n)
    (ShorParityEmit.layout (2^n*d) (2^n) d))

/-- Comparison wires first, followed by the parity emitter's contiguous frame. -/
def chart (n d : ℕ) : Wires n d ≃ Fin (width n d) :=
  (splitNumbered n d).trans finSumFinEquiv

def comparePorts (n d : ℕ) : Fin (localWidth n) ↪ Fin (width n d) :=
  Fin.castLEEmb (Nat.le_add_right _ _)

def parityPorts (n d : ℕ) : Fin (readWidth n d) ↪ Fin (width n d) :=
  Fin.natAddEmb (localWidth n)

theorem chart_compare (n d : ℕ) (u : ShorCRTEqualityFlags.Wires n) :
    chart n d (flagPorts n d u) = comparePorts n d (comparisonChart n u) := by
  rcases u with (i|i)|i <;> rfl

theorem chart_parity (n d : ℕ) (u : ShorParityEmit.SourceWires (2^n*d) (2^n) d) :
    chart n d (readPorts n d u) = parityPorts n d (ShorParityEmit.layout (2^n*d) (2^n) d u) := by
  rcases u with u|(u|u) <;> rfl

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div

@[no_expose] def columns (wide : Bool) : Query := .reindex
  (if wide then sourceCorrectionWidth else roundedWidthQuery) (N 0)
@[no_expose] def cells (wide : Bool) : Query := mul sourceAddressRows (columns wide)
@[no_expose] def compareWidthQuery : Query := add sourceAddressWidth sourceTailWidth
@[no_expose] def readWidthQuery (wide : Bool) : Query :=
  add (add (cells wide) (cells wide)) (columns wide)

theorem columns_eval (wide : Bool) (src : Source) (i : ℕ) :
    (columns wide).eval src.tape i = digits wide src := by
  cases wide <;> simp [columns,N,Query.eval,sourceCorrectionWidth_eval,roundedWidthQuery_eval,digits]

theorem cells_eval (wide : Bool) (src : Source) (i : ℕ) :
    (cells wide).eval src.tape i = 2^addressWidth src*digits wide src := by
  change sourceAddressRows.eval src.tape i*(columns wide).eval src.tape i = _
  rw [sourceAddressRows_eval,columns_eval]

theorem compareWidthQuery_eval (src : Source) (i : ℕ) :
    compareWidthQuery.eval src.tape i = localWidth (addressWidth src) := by
  simp only [compareWidthQuery,add,Query.eval,Arith.eval,sourceAddressWidth_eval,sourceTailWidth_eval]
  exact ShorCRTEqualityComparisonEmit.width_eq _

theorem readWidthQuery_eval (wide : Bool) (src : Source) (i : ℕ) :
    (readWidthQuery wide).eval src.tape i = readWidth (addressWidth src) (digits wide src) := by
  simp only [readWidthQuery,add,Query.eval,Arith.eval,cells_eval,columns_eval]

theorem rank_fit (src : Source) (s : Fin (sourceArms src)) :
    s.val < (src.tape.length+2)^1 := by
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have h := s.isLt.trans_le ((Exact.ShorModExp.oddBankSize_bound _).trans K)
  simpa using h.trans_le (show src.tape.length ≤ src.tape.length+2 by omega)

/-- Read the same record regardless of the selected site rank. -/
@[no_expose] def static (m : Transducer) : Transducer :=
  let length := Query.reindex m.lengthQuery (N 0)
  ⟨length, .reindex m.bitQuery (packedOffset 1 length.outputDegree)⟩

theorem static_output (m : Transducer) (t : Input) (s : ℕ)
    (hs : s < (t.length+2)^1) : indexedOutput 1 (static m) t s = m.output t := by
  let l := (static m).lengthQuery
  let out := indexedOutput 1 (static m) t s
  have ln : out.length = (m.output t).length := by
    change m.lengthQuery.eval t ((N 0).eval t _) = _
    rw [show (N 0).eval t (s%(t.length+2)^1) = 0 from smallQuery_eval 0 _ _]
    rfl
  apply Input.eq_of_read ln
  intro i
  by_cases hi : i < out.length
  · have fit : i < (t.length+2)^l.outputDegree := hi.trans (l.eval_lt t _)
    have loc := (packedSplit_eval 1 l.outputDegree t s i hs fit).2
    have hh : i < (m.output t).length := ln ▸ hi
    rw [Input.read,dite_eq_left hi,Input.read,dite_eq_left hh]
    change (m.bitQuery.eval t ((packedOffset 1 l.outputDegree).eval t
      (Query.requestAddress 1 l.outputDegree t.length s i))).testBit 0 = _
    have eq : Query.requestAddress 1 l.outputDegree t.length s i = addressOf t l.outputDegree s i := by
      unfold Query.requestAddress addressOf
      rw [Nat.mod_eq_of_lt hs]
    rw [eq,loc]
    rfl
  · rw [Input.read,dite_eq_right hi,Input.read,dite_eq_right (by rwa [← ln])]

private theorem readWidth_fit (wide : Bool) (src : Source) :
    readWidth (addressWidth src) (digits wide src) ≤ (src.tape.length+2)^6 := by
  let L := src.tape.length+2
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  have s : sourceArms src ≤ src.tape.length := (Exact.ShorModExp.oddBankSize_bound _).trans K
  have log : sourceLog src ≤ src.tape.length+1 :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans (by omega)
  have d : digits wide src ≤ 3*L := by
    cases wide <;> dsimp [L,digits,roundedWordWidth] <;> omega
  have rows : 2^addressWidth src ≤ 2*L := (addressRows_bound src).trans (by omega)
  have prod := Nat.mul_le_mul rows d
  have L2 : 2≤L := by omega
  have small : 3*L ≤ 2*L^2 := by
    have h := Nat.mul_le_mul_right L (show 3≤2*L by omega)
    simpa [pow_two,Nat.mul_assoc] using h
  calc
    _ ≤ 2*L*(3*L)+2*L*(3*L)+3*L := Nat.add_le_add (Nat.add_le_add prod prod) d
    _ = 12*L^2+3*L := by ring
    _ ≤ 14*L^2 := by omega
    _ ≤ _ := by
      have h : 14 ≤ L^4 := (show 14 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left L2 4)
      exact (Nat.mul_le_mul_right (L^2) h).trans_eq (by ring)

/-- Only the truth-copy prefix is loaded. Each cell pulls its own flag
directly from the comparison bank, skipping all other comparison wires. -/
def scatterOrigin (n d : ℕ) (i : Fin (readWidth n d)) : Option (Fin (localWidth n)) :=
  if h : i.val < 2^n*d then
    some (comparisonChart n (.inl (.inr (finProdFinEquiv.symm (⟨i.val,h⟩ : Cells n d)).1)))
  else none

private def fanoutField (wide : Bool) : Query :=
  let i := positionQuery 6
  chooseQuery (lessQuery i (cells wide))
    (add (add sourceAddressWidth (div i (columns wide))) (N 1)) (N 0)

theorem comparisonChart_flag (n : ℕ) (j : Candidate n) :
    (comparisonChart n (.inl (.inr j))).val = n+j.val := by
  change (scatterChart n (.inl (.inr j))).val = _
  rw [chart_numeric,ShorCRTEqualityFlags.chart_flag]

private theorem fanoutField_eval (wide : Bool) (src : Source)
    (i : Fin (readWidth (addressWidth src) (digits wide src))) :
    (fanoutField wide).eval src.tape i.val =
      (scatterOrigin (addressWidth src) (digits wide src) i).elim 0 (fun j => j.val+1) := by
  have p := positionQuery_eval 6 src.tape i.val (i.isLt.trans_le (readWidth_fit wide src))
  have b : (lessQuery (positionQuery 6) (cells wide)).eval src.tape i.val ≤ 1 := by
    rw [lessQuery_eval]
    exact Bool.toNat_le _
  rw [fanoutField,chooseQuery_eval _ _ _ _ _ b,lessQuery_eval,p,cells_eval]
  by_cases h : i.val < 2^addressWidth src * digits wide src
  · have yes : (decide (i.val < 2^addressWidth src*digits wide src)).toNat = 1 := by
      rw [decide_eq_true h]
      rfl
    rw [yes,ite_eq_left rfl,scatterOrigin,dite_eq_left h,Option.elim_some,comparisonChart_flag]
    simp [add,div,Query.eval,Arith.eval,sourceAddressWidth_eval,columns_eval,N,p]
  · have no : (decide (i.val < 2^addressWidth src*digits wide src)).toNat = 0 := by
      rw [decide_eq_false h]
      rfl
    rw [no,ite_eq_right (by decide : (0 : ℕ) ≠ 1), scatterOrigin,dite_eq_right h]
    simp [N]

@[no_expose] def emitFanout (wide : Bool) : Transducer :=
  emitScatter compareWidthQuery (readWidthQuery wide) (fanoutField wide)

def fanoutProgram (n d : ℕ) : Program (Fin (width n d)) :=
  [(generatedLayer (scatterOrigin n d)).rename finSumFinEquiv.toEmbedding]

theorem emitFanout_output (wide : Bool) (src : Source) :
    (emitFanout wide).output src.tape = Input.ofList (encode (fanoutProgram (addressWidth src)
      (digits wide src))).bits := by
  exact emitScatter_output _ _ _ _ _ (compareWidthQuery_eval src 0)
    (readWidthQuery_eval wide src 0) (fanoutField_eval wide src)

private def liftedComparison (wide : Bool) : Transducer :=
  parallelFrame ShorCRTEqualityComparisonEmit.emit (idleFrame (readWidthQuery wide))

private def liftedReadout (wide : Bool) : Transducer :=
  indexedComp parallelTransducer
    (indexedAppend 1 (static (idleFrame compareWidthQuery)) (ShorCRTTruthReadoutEmit.emit wide))

private def serial (l r : Transducer) : Transducer := indexedComp serialTransducer (indexedAppend 1 l r)

private theorem serial_output (l r : Transducer) (t : Input) (i : ℕ) (fit : i < (t.length+2)^1)
    (w : ℕ) (p q : List (List GateCode))
    (hl : indexedOutput 1 l t i = Input.ofList (⟨w,p⟩ : CircuitCode).bits)
    (hr : indexedOutput 1 r t i = Input.ofList (⟨w,q⟩ : CircuitCode).bits) :
    indexedOutput 1 (serial l r) t i = Input.ofList (⟨w,p++q⟩ : CircuitCode).bits := by
  rw [serial,indexedComp_output _ _ _ _ fit,indexedAppend_output _ _ _ _ _ fit,hl,hr,Input.append_ofList]
  simpa only [Transducer.compute,Input.ofList_toList] using congrArg Input.ofList
    (serialTransducer_compute (⟨w,p⟩ : CircuitCode) (⟨w,q⟩ : CircuitCode) rfl)

private theorem parallelRows_nil (xs : List (List GateCode)) : parallelRows xs [] = xs := by
  cases xs <;> rfl

private theorem liftedComparison_output (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    indexedOutput 1 (static (liftedComparison wide)) src.tape s.val =
      Input.ofList (⟨width (addressWidth src) (digits wide src),
        (encode (ShorCRTEqualityComparisonEmit.comparisonProgram (addressWidth src))).clocks⟩ : CircuitCode).bits := by
  rw [static_output _ _ _ (rank_fit src s),liftedComparison]
  have idle := idleFrame_output (readWidthQuery wide) src.tape
  rw [readWidthQuery_eval] at idle
  rw [parallelFrame_output _ _ _ _ _ (ShorCRTEqualityComparisonEmit.emit_output src) idle]
  simp only [parallelCode,List.map_nil,parallelRows_nil]
  rfl

private theorem liftedReadout_output (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    indexedOutput 1 (liftedReadout wide) src.tape s.val =
      Input.ofList (⟨width (addressWidth src) (digits wide src),
        (ShorCRTTruthReadoutEmit.code wide src s).clocks.map
          (List.map (GateCode.mapWires (localWidth (addressWidth src)+·)))⟩ : CircuitCode).bits := by
  have fit := rank_fit src s
  rw [liftedReadout,indexedComp_output _ _ _ _ fit, indexedAppend_output _ _ _ _ _ fit,
    static_output _ _ _ fit,idleFrame_output,compareWidthQuery_eval,
    ShorCRTTruthReadoutEmit.emit_output,Input.append_ofList]
  let idle : CircuitCode := ⟨localWidth (addressWidth src),[]⟩
  let c := ShorCRTTruthReadoutEmit.code wide src s
  have p := parallelTransducer_compute idle c
  change parallelTransducer.output (Input.ofList (idle.bits++c.bits)) = Input.ofList (parallelCode idle c).bits
  simpa only [Transducer.compute,Input.ofList_toList] using congrArg Input.ofList p

/-- All five physical stages, indexed only by the sorted CRT site rank. -/
@[no_expose] def emit (wide : Bool) : Transducer :=
  let pre := static (liftedComparison wide)
  let copy := static (emitFanout wide)
  serial pre (serial copy (serial (liftedReadout wide) (serial copy pre)))

noncomputable def code (wide : Bool) (src : Source) (s : Fin (sourceArms src)) : CircuitCode :=
  let n := addressWidth src
  let d := digits wide src
  let cmp := (encode (ShorCRTEqualityComparisonEmit.comparisonProgram n)).clocks
  let fan := (encode (fanoutProgram n d)).clocks
  let readout := (ShorCRTTruthReadoutEmit.code wide src s).clocks.map
    (List.map (GateCode.mapWires (localWidth n+·)))
  ⟨width n d,cmp++(fan++(readout++(fan++cmp)))⟩

set_option maxHeartbeats 600000 in
theorem emit_output (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    indexedOutput 1 (emit wide) src.tape s.val = Input.ofList (code wide src s).bits := by
  have fit := rank_fit src s
  have cp := liftedComparison_output wide src s
  have fan := (static_output (emitFanout wide) src.tape s.val fit).trans (emitFanout_output wide src)
  have parity := liftedReadout_output wide src s
  exact serial_output _ _ _ _ fit _ _ _ cp
    (serial_output _ _ _ _ fit _ _ _ fan (serial_output _ _ _ _ fit _ _ _ parity
      (serial_output _ _ _ _ fit _ _ _ fan cp)))

/-- The numbered comparison and fanout shell accepts any five-clock parity
reader on its contiguous local frame. -/
noncomputable def placedProgram (n d : ℕ) (readout : Program (Fin (readWidth n d))) :
    Program (Fin (width n d)) :=
  let cmp := (ShorCRTEqualityComparisonEmit.comparisonProgram n).map (Layer.rename (comparePorts n d))
  let fan := fanoutProgram n d
  let parity := readout.map (Layer.rename (parityPorts n d))
  cmp++(fan++(parity++(fan++cmp)))

noncomputable def program (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    Program (Fin (width (addressWidth src) (digits wide src))) :=
  placedProgram (addressWidth src) (digits wide src) (ShorCRTTruthReadoutEmit.native wide src s)

private theorem mapWires_id (g : GateCode) : g.mapWires id = g := by
  cases g <;> simp [GateCode.mapWires]

set_option maxHeartbeats 600000 in
theorem code_decode (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    (code wide src s).decode = some (program wide src s) := by
  let n := addressWidth src
  let d := digits wide src
  let cmp := ShorCRTEqualityComparisonEmit.comparisonProgram n
  let fan := fanoutProgram n d
  let raw := ShorCRTTruthReadoutEmit.code wide src s
  let par := ShorCRTTruthReadoutEmit.native wide src s
  have hc := clocks_decode_rename (comparePorts n d) id (fun _ => rfl) (encode cmp).clocks cmp (decode_encode cmp)
  have hf := decode_encode fan
  have hr := clocks_decode_rename (parityPorts n d) (localWidth n+·) (fun _ => rfl)
    raw.clocks par (ShorCRTTruthReadoutEmit.code_decode wide src s)
  have mid : ((encode cmp).clocks.map (List.map (GateCode.mapWires id))) = (encode cmp).clocks := by
    conv_rhs => rw [← List.map_id (encode cmp).clocks]
    apply List.map_congr_left
    intro l _
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left (fun g _ => mapWires_id g)
  rw [mid] at hc
  change (((encode cmp).clocks++((encode fan).clocks++
    ((raw.clocks.map (List.map (GateCode.mapWires (localWidth n+·))))++
      ((encode fan).clocks++(encode cmp).clocks)))).mapM (decodeClock (width n d))) = _
  rw [List.mapM_append,List.mapM_append,List.mapM_append,List.mapM_append,hc,hr]
  change ((encode fan).clocks.mapM (decodeClock (width n d))) = some fan at hf
  rw [hf]
  rfl

theorem emit_read (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    read (indexedOutput 1 (emit wide) src.tape s.val).toList = some ⟨_,program wide src s⟩ := by
  rw [emit_output,Input.toList_ofList,read_bits,code_decode]
  rfl

theorem emit_workspace (wide : Bool) : ∃ C, ∀ n, (emit wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit wide).workspaceBits_le⟩


end DepthReduction.Uniform.ShorCRTTruthSiteEmit
