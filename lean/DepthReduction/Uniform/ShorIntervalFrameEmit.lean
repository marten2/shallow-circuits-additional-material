module

public import DepthReduction.Uniform.ShorIntervalReadoutGather

/-! # A single numbered frame for interval load, readout, and cleanup -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorWideCorrectionTape ShorParityEmit
open ShorProductCandidateTape SerializedScan

abbrev scatterWidth (w : ℕ) := railWires w + literalWires w
abbrev rowBankWidth (w : ℕ) := clauseRows w * ShorCountingReadout.nodes (ShorCountingReadout.height w)
abbrev frameWidth (w : ℕ) := scatterWidth w + flagWidth w + rowBankWidth w

private def wordWidth : Query := .reindex paddedModulus.lengthQuery (smallConstant 0)
private def columns : Query := .arithAt .add wordWidth (smallConstant 1)
private def rows : Query := .arithAt .mul columns wordWidth
private def literals : Query := .arithAt .mul rows columns
private def railsWidth : Query := .arithAt .add (.arithAt .add wordWidth wordWidth) (smallConstant 1)
private def beforeGather : Query := .arithAt .add railsWidth literals
private def gatherWidth : Query := .arithAt .add (.arithAt .add rows
  (.arithAt .mul (.arithAt .mul wordWidth (smallConstant 2)) columns)) columns
private def rowNodeCount : Query := .arithAt .sub
  (.pullback rowCountPower wordWidth (blankLength wordWidth).bitQuery) (smallConstant 1)
private def rowBank : Query := .arithAt .mul rows rowNodeCount
private def afterScatter : Query := .arithAt .add gatherWidth rowBank

private theorem wordWidth_eval (src : Source) (i : ℕ) : wordWidth.eval src.tape i = src.paddedWidth := by
  have h := congrArg Input.length (paddedModulus_output src)
  change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
  rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
  change paddedModulus.lengthQuery.eval src.tape ((smallConstant 0).eval src.tape i) = _
  rw [smallConstant_eval _ _ _ (by decide),h]

private theorem columns_eval (src : Source) (i : ℕ) : columns.eval src.tape i = src.paddedWidth+1 := by
  change wordWidth.eval src.tape i + (smallConstant 1).eval src.tape i = _
  rw [wordWidth_eval, smallConstant_eval _ _ _ (by decide)]

private theorem rows_eval (src : Source) (i : ℕ) : rows.eval src.tape i = clauseRows src.paddedWidth := by
  change columns.eval src.tape i * wordWidth.eval src.tape i = _
  rw [columns_eval,wordWidth_eval]

private theorem beforeGather_eval (src : Source) : beforeGather.eval src.tape 0 = scatterWidth src.paddedWidth := by
  change wordWidth.eval src.tape 0 + wordWidth.eval src.tape 0 + (smallConstant 1).eval src.tape 0 +
    rows.eval src.tape 0 * columns.eval src.tape 0 = _
  rw [wordWidth_eval,smallConstant_eval _ _ _ (by decide),rows_eval,columns_eval]

private theorem gatherWidth_eval (src : Source) : gatherWidth.eval src.tape 0 = flagWidth src.paddedWidth := by
  change rows.eval src.tape 0 + wordWidth.eval src.tape 0 * (smallConstant 2).eval src.tape 0 *
    columns.eval src.tape 0 + columns.eval src.tape 0 = _
  rw [rows_eval,wordWidth_eval,smallConstant_eval _ _ _ (by decide),columns_eval]

private theorem rowBank_eval (src : Source) : rowBank.eval src.tape 0 = rowBankWidth src.paddedWidth := by
  change rows.eval src.tape 0 * (rowCountPower.eval ((blankLength wordWidth).output src.tape) 0 -
    (smallConstant 1).eval src.tape 0) = _
  rw [rows_eval,rowCountPower_eval,smallConstant_eval _ _ _ (by decide)]
  change _ * (2^(Nat.clog 2 (wordWidth.eval src.tape 0+1)+1)-1) = _
  rw [wordWidth_eval, ← ShorCountingReadout.height, ← ShorCountingReadout.nodes_formula, Nat.add_sub_cancel]

private theorem afterScatter_eval (src : Source) :
    afterScatter.eval src.tape 0 = flagWidth src.paddedWidth + rowBankWidth src.paddedWidth := by
  change gatherWidth.eval src.tape 0 + rowBank.eval src.tape 0 = _
  rw [gatherWidth_eval,rowBank_eval]

/-- Widths used by the source-derived flat address queries. -/
@[no_expose] def frameWidthQuery : Query := .arithAt .add (.arithAt .add beforeGather gatherWidth) rowBank
@[no_expose] def literalWidthQuery : Query := literals
@[no_expose] def railWidthQuery : Query := railsWidth

theorem frameWidthQuery_eval (src : Source) : frameWidthQuery.eval src.tape 0 = frameWidth src.paddedWidth := by
  change beforeGather.eval src.tape 0 + gatherWidth.eval src.tape 0 + rowBank.eval src.tape 0 = _
  rw [beforeGather_eval,gatherWidth_eval,rowBank_eval]

theorem literalWidthQuery_eval (src : Source) (i : ℕ) :
    literalWidthQuery.eval src.tape i = literalWires src.paddedWidth := by
  change rows.eval src.tape i * columns.eval src.tape i = _
  rw [rows_eval,columns_eval]

theorem railWidthQuery_eval (src : Source) (i : ℕ) :
    railWidthQuery.eval src.tape i = railWires src.paddedWidth := by
  change wordWidth.eval src.tape i + wordWidth.eval src.tape i + (smallConstant 1).eval src.tape i = _
  rw [wordWidth_eval,smallConstant_eval _ _ _ (by decide)]

/-- An idle register needs only its unary width and an empty clock list. -/
def idleFrame (width : Query) : Transducer := (emitUnary width).append (emitUnary (smallConstant 0))

theorem idleFrame_output (w : Query) (t : Input) :
    (idleFrame w).output t = Input.ofList (⟨w.eval t 0,[]⟩ : CircuitCode).bits := by
  rw [idleFrame,Transducer.append_output,emitUnary_output,emitUnary_output,Input.append_ofList,
    smallConstant_eval _ _ _ (by decide)]
  rfl

/-- Zip two source-generated frames using the checked native serializer. -/
def parallelFrame (p q : Transducer) : Transducer := parallelTransducer.comp (p.append q)

theorem parallelFrame_output (p q : Transducer) (t : Input) (a b : CircuitCode)
    (hp : p.output t = Input.ofList a.bits) (hq : q.output t = Input.ofList b.bits) :
    (parallelFrame p q).output t = Input.ofList (parallelCode a b).bits := by
  have hpa : p.compute t.toList = a.bits := by
    simpa only [Transducer.compute,Input.ofList_toList,Input.toList_ofList] using congrArg Input.toList hp
  have hqb : q.compute t.toList = b.bits := by
    simpa only [Transducer.compute,Input.ofList_toList,Input.toList_ofList] using congrArg Input.toList hq
  simpa only [parallelFrame,Transducer.compute,Input.ofList_toList] using
    congrArg Input.ofList (parallel_from_generators p q t.toList a b hpa hqb)

/-- Literal loading/unloading in the common frame, with the other registers idle. -/
@[no_expose] def emitPlacedScatter : Transducer := parallelFrame emitIntervalLiterals (idleFrame afterScatter)

def placedScatterCode (src : Source) : CircuitCode :=
  let w := src.paddedWidth
  ⟨frameWidth w,(parallelCode (encode [literalLayer src]) ⟨flagWidth w + rowBankWidth w,[]⟩).clocks⟩

theorem emitPlacedScatter_output (src : Source) :
    emitPlacedScatter.output src.tape = Input.ofList (placedScatterCode src).bits := by
  let w := src.paddedWidth
  let a := encode [literalLayer src]
  let b : CircuitCode := ⟨flagWidth w + rowBankWidth w,[]⟩
  have h : (idleFrame afterScatter).output src.tape = Input.ofList b.bits := by
    rw [idleFrame_output,afterScatter_eval]
  rw [emitPlacedScatter,parallelFrame_output _ _ _ a b (emitIntervalLiterals_output src) h]
  congr 2
  have wd : (parallelCode a b).width = frameWidth w := by
    change scatterWidth w+(flagWidth w+rowBankWidth w) = scatterWidth w+flagWidth w+rowBankWidth w
    omega
  change parallelCode a b = ⟨frameWidth w,(parallelCode a b).clocks⟩
  cases hEq : parallelCode a b
  simpa [hEq] using wd

/-- Gather clocks on the same frame, with rails, literal rows and readout work idle. -/
@[no_expose] def emitPlacedGather : Transducer :=
  parallelFrame (parallelFrame (idleFrame beforeGather) emitIntervalFlags) (idleFrame rowBank)

def placedGatherCode (src : Source) : CircuitCode :=
  let w := src.paddedWidth
  parallelCode (parallelCode ⟨scatterWidth w,[]⟩ (intervalFlagsCode w)) ⟨rowBankWidth w,[]⟩

theorem emitPlacedGather_output (src : Source) :
    emitPlacedGather.output src.tape = Input.ofList (placedGatherCode src).bits := by
  unfold emitPlacedGather placedGatherCode
  apply parallelFrame_output _ _ _ _ _
  · apply parallelFrame_output _ _ _ _ _ _ (emitIntervalFlags_output src)
    rw [idleFrame_output,beforeGather_eval]
  · rw [idleFrame_output,rowBank_eval]

theorem placedScatter_width (src : Source) : (placedScatterCode src).width = frameWidth src.paddedWidth := by
  rfl

theorem placedGather_width (src : Source) : (placedGatherCode src).width = frameWidth src.paddedWidth := rfl

theorem placedScatter_clocks (src : Source) : (placedScatterCode src).clocks.length = 1 := by
  simp [placedScatterCode,parallelCode,encode,parallelRows]

theorem placedGather_clocks (src : Source) : (placedGatherCode src).clocks.length = 5 := by
  simp only [placedGatherCode,parallelCode,parallelRows,parallelRows_length,List.length_map,List.length_nil,max_zero]
  rfl

/-- The common serializer takes a stream for the readout on the full frame.
The same stream is replayed around the gather. -/
def emitIntervalFrame (readout : Transducer) : Transducer :=
  serialGen (serialGen (serialGen (serialGen emitPlacedScatter readout) emitPlacedGather) readout) emitPlacedScatter

def intervalFrameCode (src : Source) (readout : CircuitCode) : CircuitCode :=
  ⟨frameWidth src.paddedWidth,
    (placedScatterCode src).clocks ++ readout.clocks ++ (placedGatherCode src).clocks ++
      readout.clocks ++ (placedScatterCode src).clocks⟩

theorem emitIntervalFrame_output (src : Source) (readout : Transducer) (p : CircuitCode)
    (fit : p.width = frameWidth src.paddedWidth) (emit : readout.output src.tape = Input.ofList p.bits) :
    (emitIntervalFrame readout).output src.tape = Input.ofList (intervalFrameCode src p).bits := by
  let s := placedScatterCode src
  let g := placedGatherCode src
  let t := src.tape
  let w := frameWidth src.paddedWidth
  have sw : s.width = w := placedScatter_width src
  have gw : g.width = w := placedGather_width src
  let a := serialGen emitPlacedScatter readout
  have ha : a.output t = Input.ofList (⟨w,s.clocks ++ p.clocks⟩ : CircuitCode).bits := by
    rw [serialGen_output _ _ _ s p (sw.trans fit.symm) (emitPlacedScatter_output src) emit,sw]
  let b := serialGen a emitPlacedGather
  have hb := serialGen_output a emitPlacedGather t ⟨w,s.clocks ++ p.clocks⟩ g gw.symm ha (emitPlacedGather_output src)
  let c := serialGen b readout
  have hc := serialGen_output b readout t ⟨w,s.clocks ++ p.clocks ++ g.clocks⟩ p fit.symm hb emit
  exact serialGen_output c emitPlacedScatter t ⟨w,s.clocks ++ p.clocks ++ g.clocks ++ p.clocks⟩ s sw.symm hc
    (emitPlacedScatter_output src)

theorem intervalFrameCode_clocks (src : Source) (p : CircuitCode) :
    (intervalFrameCode src p).clocks.length = 2*p.clocks.length + 7 := by
  simp only [intervalFrameCode,List.length_append,placedScatter_clocks,placedGather_clocks]
  omega

theorem emitIntervalFrame_workspace (readout : Transducer) : ∃ C, ∀ n,
    (emitIntervalFrame readout).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_,(emitIntervalFrame readout).workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
