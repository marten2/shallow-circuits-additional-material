module

public import DepthReduction.Uniform.TerminalMergeCompilerGraph
public import DepthReduction.Uniform.TerminalMergeVirtualBudget
public import DepthReduction.Uniform.TerminalMergeVirtualPad

/-! # Fixed instruction tables with a separate final-stage code choice -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver VirtualOperand VirtualOperand.Local

/-- A fixed maximum over the two variants of each of the four operations. -/
def paddedTableMaximum (f : MergeOperation → Bool → ℕ) : ℕ :=
  let pair := fun op => max (f op false) (f op true)
  max (max (pair .seed) (pair .successor)) (max (pair .terminal) (pair .merge))

private theorem paddedTableMaximum_le (f : MergeOperation → Bool → ℕ) (op : MergeOperation) (last : Bool) :
    f op last ≤ paddedTableMaximum f := by
  have pair : f op last ≤ max (f op false) (f op true) := by
    cases last
    · exact le_max_left ..
    · exact le_max_right ..
  apply pair.trans
  cases op
  · exact (le_max_left ..).trans (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_left ..)
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

/-- The register-slot bound depends only on the eight local routines. -/
def paddedTableSlots (code : MergeOperation → Bool → Transducer) : ℕ :=
  paddedTableMaximum (fun op last => (transducerRoutine (show 2 ≤ 2 by decide)
    (code op last)).layout.slots)

/-- The largest local working exponent among the eight choices. -/
def paddedTableDegree (code : MergeOperation → Bool → Transducer) : ℕ :=
  paddedTableMaximum (fun op last => transducerDegree (code op last))

theorem paddedTableDegree_le (code : MergeOperation → Bool → Transducer)
    (op : MergeOperation) (last : Bool) : transducerDegree (code op last) ≤ paddedTableDegree code :=
  paddedTableMaximum_le (fun op variant => transducerDegree (code op variant)) op last

def paddedTableCapacity (code : MergeOperation → Bool → Transducer) (size : ℕ) : ℕ :=
  (size+2)^(paddedTableDegree code+1)

theorem paddedTableEnough (code : MergeOperation → Bool → Transducer) (size : ℕ) :
    2 ≤ paddedTableCapacity code size := by
  unfold paddedTableCapacity
  exact (by omega : 2 ≤ size+2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem paddedTableSize_lt (code : MergeOperation → Bool → Transducer) (size : ℕ) :
    size < paddedTableCapacity code size := by
  unfold paddedTableCapacity
  exact (by omega : size < size+2).trans_le (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem paddedTableLocalSlots_le {cap : ℕ} (enough : 2 ≤ cap)
    (code : MergeOperation → Bool → Transducer) (op : MergeOperation) (last : Bool) :
    (transducerRoutine enough (code op last)).layout.slots ≤ paddedTableSlots code :=
  (transducerSlots enough (by decide : 2 ≤ 2) (code op last)).trans_le
    (paddedTableMaximum_le (fun op variant => (transducerRoutine (show 2 ≤ 2 by decide)
      (code op variant)).layout.slots) op last)

/-- The current vertex selects an operation and whether its output is
the final tape. Both choices are made from the compiler graph indices. -/
def paddedTableStage (code : MergeOperation → Bool → Transducer) (j : ℕ)
    (v : MergeVertex j) : Transducer :=
  code (operation j v) (decide (v = compilerGraphTarget j))

def paddedTablePlan (code : MergeOperation → Bool → Transducer) (j size : ℕ) :
    Plan (paddedTableSlots code) (paddedTableCapacity code size) (2*j+2) where
  machine v :=
    let enough := paddedTableEnough code size
    (transducerMachine enough (paddedTableStage code j v)).pad enough
      (paddedTableLocalSlots_le enough code (operation j v) (decide (v = compilerGraphTarget j)))
  input := compilerGraphView j

theorem paddedTablePlan_input (code : MergeOperation → Bool → Transducer) (j size : ℕ) :
    (paddedTablePlan code j size).input = compilerGraphView j := rfl

theorem paddedTablePlan_realizes (code : MergeOperation → Bool → Transducer)
    (j size : ℕ) (v : MergeVertex j) :
    ((paddedTablePlan code j size).machine v).Realizes (paddedTableStage code j v)
      (fun input => input.length ≤ size) := by
  let enough := paddedTableEnough code size
  let stage := paddedTableStage code j v
  let fits := paddedTableLocalSlots_le enough code (operation j v) (decide (v = compilerGraphTarget j))
  have machine := LocalMachine.pad_realizes (transducerMachine enough stage) enough fits stage
    (fun input => (input.length+2)^(transducerDegree stage) < paddedTableCapacity code size)
    (transducerMachine_realizes enough stage)
  intro input len r exactLen supported valueFits inside
  have base : input.length+2 ≤ size+2 := Nat.add_le_add_right supported 2
  have deg : transducerDegree stage ≤ paddedTableDegree code :=
    paddedTableDegree_le code (operation j v) (decide (v = compilerGraphTarget j))
  have room : (input.length+2)^(transducerDegree stage) < paddedTableCapacity code size :=
    (Nat.pow_le_pow_left base _).trans_lt
      (Nat.pow_lt_pow_right (by omega) (deg.trans_lt (Nat.lt_succ_self _)))
  exact machine input len r exactLen room valueFits inside

end DepthReduction.Uniform.TerminalMergeReceiver
