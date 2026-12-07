module

public import DepthReduction.Uniform.TerminalMergeCompilerGraph
public import DepthReduction.Uniform.TerminalMergeVirtualBudget
public import DepthReduction.Uniform.TerminalMergeVirtualPad

/-! # Stream the actual variable-round compiler with fixed local code -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Bank Manuscript MergeViewDriver VirtualOperand VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def compilerOperationSlots (op : MergeOperation) : ℕ :=
  (transducerRoutine (show 2 ≤ 2 by decide) op.emitter).layout.slots

def compilerGraphSlots : ℕ :=
  max (max (compilerOperationSlots .seed) (compilerOperationSlots .successor)) (max (compilerOperationSlots .terminal) (compilerOperationSlots .merge))

private theorem compilerOperationSlots_le (op : MergeOperation) : compilerOperationSlots op ≤ compilerGraphSlots := by
  cases op with
  | seed => exact (le_max_left ..).trans (le_max_left ..)
  | successor => exact (le_max_right ..).trans (le_max_left ..)
  | terminal => exact (le_max_left ..).trans (le_max_right ..)
  | merge => exact (le_max_right ..).trans (le_max_right ..)

def compilerGraphDegree : ℕ :=
  max (max (transducerDegree (MergeOperation.emitter .seed)) (transducerDegree (MergeOperation.emitter .successor)))
    (max (transducerDegree (MergeOperation.emitter .terminal)) (transducerDegree (MergeOperation.emitter .merge)))

private theorem operationDegree_le (op : MergeOperation) : transducerDegree op.emitter ≤ compilerGraphDegree := by
  cases op with
  | seed => exact (le_max_left ..).trans (le_max_left ..)
  | successor => exact (le_max_right ..).trans (le_max_left ..)
  | terminal => exact (le_max_left ..).trans (le_max_right ..)
  | merge => exact (le_max_right ..).trans (le_max_right ..)

def compilerGraphCapacity (size : ℕ) : ℕ := (size+2)^(compilerGraphDegree+1)

theorem compilerGraphCapacity_enough (size : ℕ) : 2 ≤ compilerGraphCapacity size := by
  unfold compilerGraphCapacity
  exact (by omega : 2 ≤ size+2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem localSlots_le {cap : ℕ} (enough : 2 ≤ cap) (op : MergeOperation) :
    (transducerRoutine enough op.emitter).layout.slots ≤ compilerGraphSlots :=
  (transducerSlots enough (by decide : 2 ≤ 2) op.emitter).trans_le (compilerOperationSlots_le op)

/-- The only instruction tables used by the compiler are the four
fixed local tables. The current vertex selects between them. -/
def compilerGraphPlan (j size : ℕ) : Plan compilerGraphSlots (compilerGraphCapacity size) (2*j+2) where
  machine v :=
    let enough := compilerGraphCapacity_enough size
    let op := operation j v
    (transducerMachine enough op.emitter).pad enough (localSlots_le enough op)
  input := compilerGraphView j

private theorem compilerGraphPlan_realizes (j size : ℕ) (v : MergeVertex j) :
    ((compilerGraphPlan j size).machine v).Realizes (operation j v).emitter
      (fun input => (input.length+2)^(transducerDegree (operation j v).emitter) < compilerGraphCapacity size) := by
  unfold compilerGraphPlan
  exact LocalMachine.pad_realizes _ _ _ _ _ (transducerMachine_realizes _ _)

/-- The provided common size is a resource bound on what the actual
compiler computes, rather than a description of its tapes. The trace
starts with zero stored lengths and emits raw bits in order. -/
theorem compilerGraph_stream (j size : ℕ) (root : Input)
    (sourceBound : ∀ v, ((compilerGraphView j v).tape v root (compilerGraphTape j root)).length ≤ size)
    (outputBound : ∀ v, (compilerGraphTape j root v).length ≤ size) :
    let machine := compilerGraphPlan j size
    let enough := compilerGraphCapacity_enough size
    ∃ cache : Cache (2*j+2) (compilerGraphCapacity size),
      Bootstrap.Finishes (Bootstrap.next machine enough root) (Bootstrap.initial enough (by omega)) cache ∧
      Writer.Writes (Writer.next machine enough root cache (compilerGraphTarget j))
        (Writer.initial enough (compilerGraphTarget j) cache) (fixedViewCompiler j (ordinaryBodyOperand.output root)).toList := by
  let machine := compilerGraphPlan j size
  let enough := compilerGraphCapacity_enough size
  let out := compilerGraphTape j root
  let emit := fun v => (operation j v).emitter
  let ok := fun v (input : Input) => (input.length+2)^(transducerDegree (emit v)) < compilerGraphCapacity size
  have admissible (v : MergeVertex j) : ok v ((machine.input v).tape v root out) := by
    have le : ((machine.input v).tape v root out).length+2 ≤ size+2 := by
      exact Nat.add_le_add_right (sourceBound v) 2
    exact (Nat.pow_le_pow_left le _).trans_lt
      (Nat.pow_lt_pow_right (by omega) ((operationDegree_le (operation j v)).trans_lt (Nat.lt_succ_self _)))
  have capRoom : size < compilerGraphCapacity size := by
    have h := Nat.le_self_pow (Nat.succ_ne_zero compilerGraphDegree) (size+2)
    exact (by omega : size < size+2).trans_le h
  have fitsIn (v : MergeVertex j) : ((machine.input v).tape v root out).length < compilerGraphCapacity size :=
    (sourceBound v).trans_lt capRoom
  have fitsOut (v : MergeVertex j) : (out v).length < compilerGraphCapacity size :=
    (outputBound v).trans_lt capRoom
  have step (v : MergeVertex j) : out v = (emit v).output ((machine.input v).tape v root out) :=
    compilerGraphTape_step j root v
  obtain ⟨cache,boot,correct⟩ := Bootstrap.exact machine emit ok (compilerGraphPlan_realizes j size)
    enough root out step admissible fitsIn fitsOut (by omega)
  refine ⟨cache,boot,?_⟩
  have output := Writer.exact machine emit ok (compilerGraphPlan_realizes j size)
    enough root out cache step admissible fitsIn fitsOut correct (compilerGraphTarget j)
  change Writer.Writes _ _ (compilerGraphTape j root (compilerGraphTarget j)).toList at output
  rwa [compilerGraphTape_target] at output

/-- After charging stored caller IDs, all cached lengths and the output
cursor, the workspace is linear in the round count at a common word capacity. -/
theorem compilerGraph_stream_space (j size : ℕ) :
    MergeViewDriver.Packet.bits compilerGraphSlots (compilerGraphCapacity size) (2*j+2) ≤
      (2*j+3)*Nat.clog 2 (2*j+2)+Nat.clog 2 (2*j+3)+2+
        ((compilerGraphSlots+1)*(2*j+3)+1)*(compilerGraphDegree+1)*Nat.clog 2 (size+2) := by
  have bound := MergeViewDriver.Packet.bits_le compilerGraphSlots (compilerGraphCapacity size) (2*j+2)
    size (compilerGraphDegree+1) (le_refl _)
  convert bound using 1

/-- The runtime round count comes from the original ordinary bytes.
This connects the abstract stream to the exact decoded fixed-round
compiler for those bytes. -/
theorem ordinaryCompilerGraph_stream {n : ℕ} (p : Program (Fin n)) (size : ℕ)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (sourceBound : let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ v, ((compilerGraphView j v).tape v root (compilerGraphTape j root)).length ≤ size)
    (outputBound : let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ v, (compilerGraphTape j root v).length ≤ size) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let machine := compilerGraphPlan j size
    let enough := compilerGraphCapacity_enough size
    ∃ cache : Cache (2*j+2) (compilerGraphCapacity size),
      Bootstrap.Finishes (Bootstrap.next machine enough root) (Bootstrap.initial enough (by omega)) cache ∧
      Writer.Writes (Writer.next machine enough root cache (compilerGraphTarget j))
        (Writer.initial enough (compilerGraphTarget j) cache) ((ordinaryFixedMergeCompiler j).output root).toList := by
  dsimp only
  let root := Input.ofList (encode p).bits
  let j := ordinaryMergeRoundCount.eval root 0
  obtain ⟨cache,boot,stream⟩ := compilerGraph_stream j size root sourceBound outputBound
  refine ⟨cache,boot,?_⟩
  have exactOutput := compilerGraphTape_ordinary p ord
  change compilerGraphTape j root (compilerGraphTarget j) = (ordinaryFixedMergeCompiler j).output root at exactOutput
  rw [compilerGraphTape_target] at exactOutput
  rwa [exactOutput] at stream

end

end DepthReduction.Uniform.TerminalMergeReceiver
