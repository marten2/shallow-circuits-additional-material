module

public import DepthReduction.Uniform.TerminalMergeOverlayControl

/-! # Four source overlays with the shared scalar gate-record protocol -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimeExitPreOverlay

open CircuitCode TransferExecutor
open RuntimeEntryOverlay (Request Control resume Legal gateOpcode gateFirst gateSecond answer row)

/-- Use the shared count-and-emit controller with a four-clock header
and stopping clock. Every row transition and scalar reply is unchanged. -/
def step (k : ℕ) : Control → Instruction Control Request
  | .clockHeader => .writeNat 4 (.clock 0)
  | .clock c => if c < 4 then .continue (.count c 0 0) else .done
  | s => RuntimeEntryOverlay.step k s

/-- Only the clock and round indices the controller visits are requested. -/
def inRange (k : ℕ) : Request → Prop
  | .width => True
  | .gateCount c r | .opcode c r _ | .first c r _ | .second c r _ => c < 4 ∧ r < k

instance (k : ℕ) (req : Request) : Decidable (inRange k req) := by
  cases req <;> unfold inRange <;> infer_instance

def boundedAnswer (width k : ℕ) (rows : ℕ → ℕ → List GateCode) (req : Request) : Option ℕ :=
  if inRange k req then answer width rows req else none

def code (width k : ℕ) (rows : ℕ → ℕ → List GateCode) : CircuitCode :=
  ⟨width,(List.range 4).map (row k rows)⟩

variable (width k : ℕ) (rows : ℕ → ℕ → List GateCode)

private abbrev Trace := SourceRuns (step k) resume (boundedAnswer width k rows)

private theorem gates_exact (c r i : ℕ) (left : ℕ) (eq : (rows c r).length-i = left)
    (fitC : c < 4) (fitR : r < k) (legal : ∀ g ∈ rows c r, Legal g) {tail : List Bool}
    (next : Trace width k rows (.round c (r+1)) tail) :
    Trace width k rows (.gate c r i left) (((rows c r).drop i).flatMap putGate ++ tail) := by
  induction left generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega),List.flatMap_nil,List.nil_append]
    exact .continue rfl next
  | succ left ih =>
    have fit : i < (rows c r).length := by omega
    have drop : (rows c r).drop i = (rows c r)[i] :: (rows c r).drop (i+1) :=
      List.cons_getElem_drop_succ.symm
    have get : (rows c r)[i]? = some (rows c r)[i] := List.getElem?_eq_getElem fit
    rw [drop,List.flatMap_cons,List.append_assoc]
    obtain ⟨q,h⟩ | ⟨q,t,h⟩ := legal _ (List.getElem_mem _)
    · rw [h,putGate,List.append_assoc]
      apply SourceRuns.ask (next := .opcodeReply c r i (left+1)) (by simp [step,RuntimeEntryOverlay.step])
        (show boundedAnswer width k rows (.opcode c r i) = some 0 by simp [boundedAnswer,inRange,fitC,fitR,answer,get,h,gateOpcode])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.first c r i) = some q by simp [boundedAnswer,inRange,fitC,fitR,answer,get,h,gateFirst])
      apply SourceRuns.writeNat (step := step k) rfl
      exact ih (i+1) (by omega)
    · rw [h,putGate,List.append_assoc,List.append_assoc]
      apply SourceRuns.ask (next := .opcodeReply c r i (left+1)) (by simp [step,RuntimeEntryOverlay.step])
        (show boundedAnswer width k rows (.opcode c r i) = some 3 by simp [boundedAnswer,inRange,fitC,fitR,answer,get,h,gateOpcode])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.first c r i) = some q by simp [boundedAnswer,inRange,fitC,fitR,answer,get,h,gateFirst])
      apply SourceRuns.writeNat (step := step k) rfl
      apply SourceRuns.ask (step := step k) (resume := resume) rfl
        (show boundedAnswer width k rows (.second c r i) = some t by simp [boundedAnswer,inRange,fitC,fitR,answer,get,h,gateSecond])
      apply SourceRuns.writeNat (step := step k) rfl
      exact ih (i+1) (by omega)

private theorem rounds_exact (c r : ℕ) (fitC : c < 4) (legal : ∀ r < k, ∀ g ∈ rows c r, Legal g)
    {tail : List Bool} (next : Trace width k rows (.clock (c+1)) tail) :
    Trace width k rows (.round c r)
      ((((List.range' r (k-r)).flatMap (rows c)).flatMap putGate) ++ tail) := by
  generalize eq : k-r = rem
  induction rem generalizing r with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append]
    exact .continue (by simp [step,RuntimeEntryOverlay.step,show ¬r < k by omega]) next
  | succ rem ih =>
    have fit : r < k := by omega
    rw [List.range'_succ,List.flatMap_cons,List.flatMap_append,List.append_assoc]
    apply SourceRuns.ask (next := .roundReply c r) (by simp [step,RuntimeEntryOverlay.step,fit])
      (show boundedAnswer width k rows (.gateCount c r) = some (rows c r).length by
        simp [boundedAnswer,inRange,fitC,fit,answer])
    simpa only [resume,List.drop_zero,Nat.sub_zero] using
      gates_exact width k rows c r 0 (rows c r).length (by simp) fitC fit (legal r fit) (ih (r+1) (by omega))

private theorem counts_exact (c r acc : ℕ) (fitC : c < 4) {tail : List Bool}
    (next : Trace width k rows (.rowHeader c (acc + ((List.range' r (k-r)).flatMap (rows c)).length)) tail) :
    Trace width k rows (.count c r acc) tail := by
  generalize eq : k-r = rem at next
  induction rem generalizing r acc with
  | zero =>
    simp only [List.range'_zero,List.flatMap_nil,List.length_nil,Nat.add_zero] at next
    exact .continue (by simp [step,RuntimeEntryOverlay.step,show ¬r < k by omega]) next
  | succ rem ih =>
    have fit : r < k := by omega
    apply SourceRuns.ask (next := .countReply c r acc) (by simp [step,RuntimeEntryOverlay.step,fit])
      (show boundedAnswer width k rows (.gateCount c r) = some (rows c r).length by
        simp [boundedAnswer,inRange,fitC,fit,answer])
    apply ih (r+1) _ (by omega)
    simpa only [List.range'_succ,List.flatMap_cons,List.length_append,Nat.add_assoc] using next

private theorem clocks_exact (c : ℕ) (legal : ∀ c < 4, ∀ r < k, ∀ g ∈ rows c r, Legal g) :
    Trace width k rows (.clock c) ((List.range' c (4-c)).flatMap (fun j => putList putGate (row k rows j))) := by
  generalize eq : 4-c = rem
  induction rem generalizing c with
  | zero => exact .done (by simp [step,show ¬c < 4 by omega])
  | succ rem ih =>
    have fit : c < 4 := by omega
    rw [List.range'_succ,List.flatMap_cons,putList,List.append_assoc]
    apply SourceRuns.continue (next := .count c 0 0) (by simp [step,fit])
    apply counts_exact (fitC := fit)
    rw [Nat.zero_add,Nat.sub_zero,← List.range_eq_range']
    apply SourceRuns.writeNat (step := step k) (next := Control.round c 0)
      (s := Control.rowHeader c (row k rows c).length) rfl
    simpa only [Nat.sub_zero,← List.range_eq_range',row] using
      rounds_exact width k rows c 0 fit (legal c fit) (ih (c+1) (by omega))

/-- The controller writes exactly the four rows on the shared chart. -/
theorem control_exact_bounded (legal : ∀ c < 4, ∀ r < k, ∀ g ∈ rows c r, Legal g) :
    SourceRuns (step k) resume (boundedAnswer width k rows) .start (code width k rows).bits := by
  change Trace width k rows .start
    (putNat width ++ putList (putList putGate) ((List.range 4).map (row k rows)))
  rw [putList,List.length_map,List.length_range,List.flatMap_map]
  apply SourceRuns.ask (step := step k) (resume := resume) (next := .start) rfl
    (show boundedAnswer width k rows .width = some width from rfl)
  apply SourceRuns.writeNat (step := step k) (next := Control.clockHeader) rfl
  apply SourceRuns.writeNat (step := step k) (next := Control.clock 0) rfl
  simpa only [Nat.sub_zero,← List.range_eq_range',Function.comp_def] using clocks_exact width k rows 0 legal

private theorem widenTrace {s : Control} {out : List Bool}
    (trace : Trace width k rows s out) : SourceRuns (step k) resume (answer width rows) s out := by
  induction trace with
  | done h => exact .done h
  | «continue» h _ ih => exact .continue h ih
  | emit h _ ih => exact .emit h ih
  | writeNat h _ ih => exact .writeNat h ih
  | @ask s next req v out h reply _ ih =>
    have exactReply : answer width rows req = some v := by
      by_cases good : inRange k req <;> simp [boundedAnswer,good] at reply
      exact reply
    exact .ask h exactReply ih

/-- The same controller also runs with an unrestricted scalar specification. -/
theorem control_exact (legal : ∀ c < 4, ∀ r < k, ∀ g ∈ rows c r, Legal g) :
    SourceRuns (step k) resume (answer width rows) .start (code width k rows).bits :=
  widenTrace width k rows (control_exact_bounded width k rows legal)

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimeExitPreOverlay
