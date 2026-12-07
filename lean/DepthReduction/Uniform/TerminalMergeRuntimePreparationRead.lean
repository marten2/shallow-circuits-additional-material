module

public import DepthReduction.Uniform.TerminalMergePreparationEmit
public import DepthReduction.Uniform.TerminalMergePaddedLocalOutput
public import DepthReduction.Uniform.TerminalMergeRuntimeAddress

/-! # Selected preparation bytes and staging addresses from the ordinary source -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationRead

open Circuit CircuitCode MergeViewDriver TerminalMergeSchedule TerminalNamedCut
  TransferExecutor TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false

def emitter := rawMergePrepareOnly 12 exteriorOldCount

def byteCode := paddedLocalOutputCode emitter

def byteCapacity (C E N : ℕ) : ℕ :=
  paddedTableCapacity (byteCode C E) (paddedViewBound C E N)

abbrev Writer (C E N j : ℕ) :=
  Padded.Phase (paddedTableSlots (byteCode C E)) (byteCapacity C E N) (2*j+2)

def writerTick (C E j : ℕ) (root : Input) (i : Fin (j+1)) :=
  paddedLocalOutputTick emitter C E j root i

def initial (C E N j : ℕ) : Option (Writer C E N j) := some (Padded.initial (compilerGraphTarget j))

theorem output_lt (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    (emitter.output (operandTapeAt root i.val)).length < byteCapacity C E root.length := by
  let code := byteCode C E
  let size := paddedViewBound C E root.length
  let P := paddingSize C E root.length
  let v : MergeVertex j := ⟨i.val,by omega⟩
  have earlier : v ≠ compilerGraphTarget j := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val = 2*j+1 at e
    omega
  have live := fits v earlier
  rw [compilerGraphTape,ite_eq_left (show v.val ≤ j from by dsimp [v]; omega)] at live
  let t := operandTapeAt root i.val
  have len : (paddedTape P t).length ≤ size := by
    rw [paddedTape_length_of_fit P t live]
    exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
  have degree := paddedTableDegree_le code .terminal true
  change VirtualOperand.Local.transducerDegree (emitter.comp TerminalMergeVirtualPair.left) ≤
    paddedTableDegree code at degree
  change (emitter.output t).length < (size+2)^(paddedTableDegree code+1)
  rw [← paddedTape_left_output P t,← Transducer.comp_output]
  change (emitter.comp TerminalMergeVirtualPair.left).lengthQuery.eval (paddedTape P t) 0 < _
  apply (Query.eval_lt ..).trans_le
  exact ((Nat.pow_le_pow_left (Nat.add_le_add_right len 2) _).trans
    (Nat.pow_le_pow_right (by omega) ((Query.outputDegree_le_workDegree _).trans
      ((le_max_left ..).trans (degree.trans (Nat.le_succ _))))))

/-- The selected round's genuine preparation bytes, with no supplied
preparation tapes or workspace descriptors. Selection is runtime data. -/
theorem ordinaryWriter_exact {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits))
    (i : Fin k) :
    let root := Input.ofList (encode p).bits
    let a := ordinaryPreparationSet p ord k i
    let w := a.decoded.width
    let src := a.decoded.program
    ∃ c : CircuitCode,
      Padded.Writes (writerTick C E j root (Fin.castLE control i)) (initial C E root.length j) c.bits ∧
      c.bits.length < byteCapacity C E root.length ∧
      read c.bits = some ⟨w,src⟩ ∧ depth src ≤ 62 + Manuscript.Pair.catDepth 12 := by
  intro root a w src
  have out : (emitter.output (operandTapeAt root i.val)).toList = (emitter.output a.tape).toList := by
    change (emitter.output (compactRoundEmitter ordinaryBodyOperand i.val |>.output root)).toList = _
    rw [ordinaryCompactRoundEmitter_output p ord]
    rfl
  have trace := paddedLocalOutput_stream emitter C E j root (Fin.castLE control i) fits
  have room := output_lt C E j root (Fin.castLE control i) fits
  change Padded.Writes _ _ (emitter.output (operandTapeAt root i.val)).toList at trace
  change (emitter.output (operandTapeAt root i.val)).length < _ at room
  have readLocal := a.decoded.readable
  obtain ⟨records,bytes,decoded⟩ := decodedWidthSource emitter a.tape src readLocal
  let c : CircuitCode := ⟨w,records⟩
  refine ⟨c,?_,?_,?_,a.decoded.depth_le⟩
  · rw [out,bytes,Input.toList_ofList] at trace
    exact trace
  · rw [← Input.toList_ofList c.bits,← bytes,← out]
    simpa only [Input.toList,List.length_ofFn] using room
  · rw [read_bits,decoded]
    rfl

/-- Prefix widths of earlier preparations use the runtime width scanner.
The count returns the simultaneous preparation chart position, separately
from the chart for per-round entry and exit port addresses. -/
theorem stageAddress_runs {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ)
    (control : k ≤ j+1)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits))
    (i : Fin k) (v : Fin (preparationBlockWidth (ordinaryPreparationSet p ord k) i)) :
    let root := Input.ofList (encode p).bits
    let reader := RuntimeAddress.scalarHandler C E j root
    CallRuns reader.step (reader.start (.width .declared i.val))
      ((preparationFamilyLayout (ordinaryPreparationSet p ord k) n (.inr ⟨i,v⟩)).val - n - v.val) := by
  intro root reader
  have read := RuntimeAddress.scalarWidth_runs C E j root fits .declared i.val
    (i.isLt.le.trans control)
  have addr := ordinaryPreparationFamily_block p ord i v
  have widths : RuntimeAddress.widths root .declared i.val =
      ∑ j : Fin i.val, (declaredCircuitWidth (ordinaryRoundPreparation j.val)).eval root 0 := by
    rw [RuntimeAddress.ordinaryWidthPrefix_eq p ord .declared i.val]
    apply Finset.sum_congr rfl
    intro j _
    change (ordinaryPreparationSet p ord i.val j).decoded.width = _
    exact (PreparationOperand.decoded_width _ 0).symm.trans
      (declaredCircuitWidth_congr _ _ _ _ (ordinaryRoundPreparation_output p ord j).symm 0 0)
  change CallRuns reader.step (reader.start (.width .declared i.val))
    (RuntimeAddress.widths root .declared i.val) at read
  rw [widths] at read
  rw [addr]
  change CallRuns reader.step (reader.start (.width .declared i.val))
    (n + (∑ j : Fin i.val, (declaredCircuitWidth (ordinaryRoundPreparation j.val)).eval root 0) +
      v.val - n - v.val)
  convert read using 1
  omega

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationRead
