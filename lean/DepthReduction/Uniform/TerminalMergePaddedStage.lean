module

public import DepthReduction.Uniform.TerminalMergeCompilerGraph

/-! # Fixed stages with a shared padded tape length -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open TerminalSeedSerialize TerminalSerializedChain

noncomputable section

/-- The uniform tape size selected by the root input length. -/
def paddingSize (C E n : ℕ) : ℕ := 2*(C*(n+2)^E)+1

def paddingZeros (n : ℕ) : Input := ⟨n,fun _ => false⟩

private theorem paddingZeros_read (n i : ℕ) : (paddingZeros n).read i = false := by
  by_cases inside : i < (paddingZeros n).length
  · rw [Input.read,dite_eq_left inside]
    rfl
  · rw [Input.read,dite_eq_right inside]

/-- Keep the entire raw tape in the left field and fill its unused tail
with zero bits. Oversize raw tapes get an empty tail. -/
def paddedTape (P : ℕ) (raw : Input) : Input :=
  TerminalMergeVirtualPair.frame raw (paddingZeros (P-(2*raw.length+1)))

@[simp] theorem paddedTape_left_output (P : ℕ) (raw : Input) :
    TerminalMergeVirtualPair.left.output (paddedTape P raw) = raw :=
  TerminalMergeVirtualPair.left_output _ _

theorem paddedTape_length (P : ℕ) (raw : Input) :
    (paddedTape P raw).length = max P (2*raw.length+1) := by
  rw [paddedTape,TerminalMergeVirtualPair.frame_length]
  change raw.length+1+raw.length+(P-(2*raw.length+1)) = _
  by_cases fits : 2*raw.length+1 ≤ P
  · rw [max_eq_left fits]
    omega
  · rw [max_eq_right (by omega)]
    omega

theorem paddedTape_length_of_fit (P : ℕ) (raw : Input) (fit : 2*raw.length+1 ≤ P) :
    (paddedTape P raw).length = P := by
  rw [paddedTape_length,max_eq_left fit]

/-- Padding and out-of-range positions after the payload both read zero. -/
theorem paddedTape_read_tail (P : ℕ) (raw : Input) (i : ℕ) (after : 2*raw.length+1 ≤ i) :
    (paddedTape P raw).read i = false := by
  let j := i-(2*raw.length+1)
  have offset : i = raw.length+1+raw.length+j := by dsimp [j]; omega
  rw [paddedTape,offset,TerminalMergeVirtualPair.frame_read_right]
  exact paddingZeros_read _ _

private def tapeLength : Query := .counter ⟨0,0,.set 0 .length⟩

private theorem tapeLength_eval (t : Input) (i : ℕ) : tapeLength.eval t i = t.length := by
  change t.length % (t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

def paddedPowerQuery (base : Query) : ℕ → Query
  | 0 => smallQuery 1
  | k+1 => .arithAt .mul (paddedPowerQuery base k) base

theorem paddedPowerQuery_eval (base : Query) (k : ℕ) (t : Input) (i : ℕ) :
    (paddedPowerQuery base k).eval t i = (base.eval t i)^k := by
  induction k with
  | zero => simp [paddedPowerQuery]
  | succ k ih => simp only [paddedPowerQuery,Query.eval,Arith.eval,ih,pow_succ]

@[no_expose] def paddedSizeQuery (C E : ℕ) : Query :=
  let base := Query.arithAt .add tapeLength (smallQuery 2)
  let payload := Query.arithAt .mul (smallQuery C) (paddedPowerQuery base E)
  .arithAt .add (.arithAt .mul (smallQuery 2) payload) (smallQuery 1)

theorem paddedSizeQuery_eval (C E : ℕ) (t : Input) (i : ℕ) :
    (paddedSizeQuery C E).eval t i = paddingSize C E t.length := by
  simp only [paddedSizeQuery,Query.eval,Arith.eval,smallQuery_eval,paddedPowerQuery_eval,tapeLength_eval,paddingSize]

/-- Frame an actual emitted tape, using the remaining portion of the
requested size as the zero padding. -/
private def padEmitter (target : Query) (raw : Transducer) : Transducer :=
  let len := raw.lengthQuery
  let used := Query.arithAt .add (.addLengths len len) (smallQuery 1)
  TerminalMergeVirtualPair.emit raw ⟨.arithAt .sub target used,zeroValue⟩

private theorem zeroEmitter_output (len : Query) (t : Input) :
    (⟨len,zeroValue⟩ : Transducer).output t = paddingZeros (len.eval t 0) := by
  change Input.mk (len.eval t 0) (fun j => (zeroValue.eval t j.val).testBit 0) =
    Input.mk (len.eval t 0) (fun _ => false)
  apply congrArg (Input.mk (len.eval t 0))
  funext j
  change (0 % (t.length+2)^1).testBit 0 = _
  simp

private theorem padEmitter_output (target : Query) (raw : Transducer) (t : Input) :
    (padEmitter target raw).output t = paddedTape (target.eval t 0) (raw.output t) := by
  rw [padEmitter,TerminalMergeVirtualPair.emit_output,paddedTape,zeroEmitter_output]
  apply congrArg (TerminalMergeVirtualPair.frame (raw.output t))
  apply congrArg paddingZeros
  change target.eval t 0 - (raw.lengthQuery.eval t 0 + raw.lengthQuery.eval t 0 +
    (smallQuery 1).eval t 0) = target.eval t 0 - (2*(raw.lengthQuery.eval t 0)+1)
  rw [smallQuery_eval]
  omega

private def decodedStage : MergeOperation → Transducer
  | .seed => MergeOperation.emitter .seed
  | .successor => (MergeOperation.emitter .successor).comp TerminalMergeVirtualPair.left
  | .terminal => (MergeOperation.emitter .terminal).comp TerminalMergeVirtualPair.left
  | .merge => (MergeOperation.emitter .merge).comp (TerminalMergeVirtualPair.emit
      (TerminalMergeVirtualPair.left.comp TerminalMergeVirtualPair.left)
      (TerminalMergeVirtualPair.left.comp TerminalMergeVirtualPair.right))

private def stageSize (C E : ℕ) : MergeOperation → Query
  | .seed => paddedSizeQuery C E
  | .successor | .terminal => tapeLength
  | .merge => TerminalMergeVirtualPair.left.lengthQuery

/-- Intermediate outputs use one common padded size. A final stage emits
the decoded operation’s raw output. -/
@[no_expose] def paddedStage (C E : ℕ) (op : MergeOperation) (final : Bool) : Transducer :=
  if final then decodedStage op else padEmitter (stageSize C E op) (decodedStage op)

theorem paddedStage_seed_output (C E : ℕ) (final : Bool) (root : Input) :
    (paddedStage C E .seed final).output root =
      if final then (MergeOperation.emitter .seed).output root
      else paddedTape (paddingSize C E root.length) ((MergeOperation.emitter .seed).output root) := by
  cases final <;> simp [paddedStage,padEmitter_output,stageSize,decodedStage,paddedSizeQuery_eval]

theorem paddedStage_successor_output (C E : ℕ) (final : Bool) (P : ℕ) (raw : Input)
    (fit : 2*raw.length+1 ≤ P) :
    (paddedStage C E .successor final).output (paddedTape P raw) =
      if final then (MergeOperation.emitter .successor).output raw
      else paddedTape P ((MergeOperation.emitter .successor).output raw) := by
  cases final <;> simp [paddedStage,padEmitter_output,stageSize,decodedStage,tapeLength_eval,
    paddedTape_length_of_fit P raw fit]

theorem paddedStage_terminal_output (C E : ℕ) (final : Bool) (P : ℕ) (raw : Input)
    (fit : 2*raw.length+1 ≤ P) :
    (paddedStage C E .terminal final).output (paddedTape P raw) =
      if final then (MergeOperation.emitter .terminal).output raw
      else paddedTape P ((MergeOperation.emitter .terminal).output raw) := by
  cases final <;> simp [paddedStage,padEmitter_output,stageSize,decodedStage,tapeLength_eval,
    paddedTape_length_of_fit P raw fit]

theorem paddedStage_merge_output (C E : ℕ) (final : Bool) (P : ℕ) (raw child : Input)
    (fit : 2*raw.length+1 ≤ P) :
    let input := TerminalMergeVirtualPair.frame (paddedTape P raw) (paddedTape P child)
    let compiled := (MergeOperation.emitter .merge).output (TerminalMergeVirtualPair.frame raw child)
    (paddedStage C E .merge final).output input = if final then compiled else paddedTape P compiled := by
  intro input compiled
  have frameWidth : TerminalMergeVirtualPair.left.lengthQuery.eval input 0 = P := by
    change (TerminalMergeVirtualPair.left.output (TerminalMergeVirtualPair.frame (paddedTape P raw)
      (paddedTape P child))).length = P
    rw [TerminalMergeVirtualPair.left_output,paddedTape_length_of_fit P raw fit]
  have comp : (decodedStage .merge).output input = compiled := by
    simp [decodedStage,input,compiled]
  cases final
  · change (padEmitter TerminalMergeVirtualPair.left.lengthQuery (decodedStage .merge)).output input = _
    rw [padEmitter_output,frameWidth,comp]
    rfl
  · exact comp

end

end DepthReduction.Uniform.TerminalMergeReceiver
