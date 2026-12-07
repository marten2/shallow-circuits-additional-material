module

public import DepthReduction.Uniform.TerminalMergePaddedStage

/-! # Exact common-length tapes on the variable-round compiler graph

Every non-target cache entry uses one padded address space. The target
returns the original circuit bytes. The virtual edges still use exactly
`compilerGraphView`, including its raw input and paired child views.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

/-- The standalone writer consumes the final raw output. All other
vertices expose a fixed-length, self-delimiting version of their tape. -/
def paddedCompilerGraphTape (j P : ℕ) (root : Input) (v : MergeVertex j) : Input :=
  if v = compilerGraphTarget j then compilerGraphTape j root v
  else paddedTape P (compilerGraphTape j root v)

/-- Use the same operation and dependency graph as the raw compiler. -/
def paddedCompilerGraphStage (j C E : ℕ) (v : MergeVertex j) : Transducer :=
  paddedStage C E (operation j v) (decide (v = compilerGraphTarget j))

theorem paddedCompilerGraphTape_target (j P : ℕ) (root : Input) :
    paddedCompilerGraphTape j P root (compilerGraphTarget j) =
      fixedViewCompiler j (ordinaryBodyOperand.output root) := by
  rw [paddedCompilerGraphTape,ite_eq_left rfl,compilerGraphTape_target]

theorem paddedCompilerGraphTape_target_ordinary {n : ℕ} (p : Circuit.Program (Fin n)) (P : ℕ)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let root := Input.ofList (CircuitCode.encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    paddedCompilerGraphTape j P root (compilerGraphTarget j) = (ordinaryFixedMergeCompiler j).output root := by
  intro root j
  rw [paddedCompilerGraphTape,ite_eq_left rfl]
  exact compilerGraphTape_ordinary p ord

private theorem previous_ne_compilerGraphTarget (j : ℕ) (v : MergeVertex j) (u : Fin v.val) :
    previous v u ≠ compilerGraphTarget j := by
  intro same
  have eq := congrArg Fin.val same
  change u.val = 2*j+1 at eq
  have earlier := u.isLt
  have final := v.isLt
  omega

theorem paddedCompilerGraphTape_previous (j P : ℕ) (root : Input) (v : MergeVertex j) (u : Fin v.val) :
    paddedCompilerGraphTape j P root (previous v u) = paddedTape P (compilerGraphTape j root (previous v u)) :=
  ite_eq_right (previous_ne_compilerGraphTarget j v u)

/-- Only tapes visible to later vertices need to fit with their header. -/
def PaddedCompilerGraphFits (j P : ℕ) (root : Input) : Prop :=
  ∀ v : MergeVertex j, v ≠ compilerGraphTarget j → 2*(compilerGraphTape j root v).length+1 ≤ P

theorem paddedCompilerGraphFits_of_bound (j C E : ℕ) (root : Input)
    (bound : ∀ v : MergeVertex j, (compilerGraphTape j root v).length ≤ C*(root.length+2)^E) :
    PaddedCompilerGraphFits j (paddingSize C E root.length) root := by
  intro v _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound v)) 1

theorem paddedCompilerGraphTape_length (j P : ℕ) (root : Input) (fits : PaddedCompilerGraphFits j P root)
    (v : MergeVertex j) (earlier : v ≠ compilerGraphTarget j) :
    (paddedCompilerGraphTape j P root v).length = P := by
  rw [paddedCompilerGraphTape,ite_eq_right earlier]
  exact paddedTape_length_of_fit P (compilerGraphTape j root v) (fits v earlier)

/-- Every input query sees the raw root, one padded predecessor, or an
actual unary frame of two padded predecessors. -/
theorem paddedCompilerGraphView_length (j P : ℕ) (root : Input) (fits : PaddedCompilerGraphFits j P root)
    (v : MergeVertex j) :
    ((compilerGraphView j v).tape v root (paddedCompilerGraphTape j P root)).length ≤
      max root.length (3*P+1) := by
  have previousLength (u : Fin v.val) : (paddedCompilerGraphTape j P root (previous v u)).length = P :=
    paddedCompilerGraphTape_length j P root fits _ (previous_ne_compilerGraphTarget j v u)
  have PBound : P ≤ max root.length (3*P+1) := (by omega : P ≤ 3*P+1).trans (le_max_right ..)
  unfold compilerGraphView
  by_cases raw : v.val ≤ j
  · simp only [raw,dite_true]
    by_cases first : v.val = 0
    · simp only [first,dite_true,View.tape,Atom.tape]
      exact le_max_left ..
    · simp only [first,dite_false,View.tape,Atom.tape,previousLength]
      exact PBound
  · simp only [raw,dite_false]
    by_cases terminal : v.val = j+1
    · simp only [terminal,dite_true,View.tape,Atom.tape,previousLength]
      exact PBound
    · simp only [terminal,dite_false,View.tape,Atom.tape,TerminalMergeVirtualPair.frame_length,previousLength]
      exact (by omega : P+1+P+P ≤ 3*P+1).trans (le_max_right ..)

private theorem outputChoice (j P : ℕ) (v : MergeVertex j) (raw : Input) :
    (if (decide (v = compilerGraphTarget j) : Bool) then raw else paddedTape P raw) =
      if v = compilerGraphTarget j then raw else paddedTape P raw := by
  simp

/-- The actual selected local byte formulas realize every edge of the
padded semantic graph. The padded length is recovered at the predecessor
views, so only the root stage needs the size formula explicitly. -/
theorem paddedCompilerGraphTape_step (j C E : ℕ) (root : Input) (v : MergeVertex j)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let P := paddingSize C E root.length
    paddedCompilerGraphTape j P root v =
      (paddedCompilerGraphStage j C E v).output ((compilerGraphView j v).tape v root (paddedCompilerGraphTape j P root)) := by
  intro P
  let final := decide (v = compilerGraphTarget j)
  let rawTape := compilerGraphTape j root
  let emit := (operation j v).emitter
  have choose : paddedCompilerGraphTape j P root v =
      (if final then rawTape v else paddedTape P (rawTape v)) :=
    (outputChoice j P v (rawTape v)).symm
  have recovered (u : Fin v.val) :
      paddedCompilerGraphTape j P root (previous v u) = paddedTape P (rawTape (previous v u)) :=
    paddedCompilerGraphTape_previous j P root v u
  have fitsAt (u : Fin v.val) : 2*(rawTape (previous v u)).length+1 ≤ P :=
    fits (previous v u) (previous_ne_compilerGraphTarget j v u)
  rw [choose]
  have update : rawTape v = emit.output ((compilerGraphView j v).tape v root rawTape) :=
    compilerGraphTape_step j root v
  rw [update]
  change (if final then emit.output ((compilerGraphView j v).tape v root rawTape)
      else paddedTape P (emit.output ((compilerGraphView j v).tape v root rawTape))) =
    (paddedStage C E (operation j v) final).output ((compilerGraphView j v).tape v root (paddedCompilerGraphTape j P root))
  unfold compilerGraphView
  by_cases raw : v.val ≤ j
  · simp only [raw,dite_true]
    by_cases first : v.val = 0
    · simp only [emit,operation,first,ite_true,dite_true,View.tape,Atom.tape,MergeOperation.emitter]
      exact (paddedStage_seed_output C E final root).symm
    · simp only [emit,operation,raw,first,ite_true,ite_false,dite_false,View.tape,Atom.tape,
        MergeOperation.emitter,recovered]
      exact (paddedStage_successor_output C E final P (rawTape (previous v ⟨v.val-1,by omega⟩))
        (fitsAt ⟨v.val-1,by omega⟩)).symm
  · simp only [raw,dite_false]
    by_cases terminal : v.val = j+1
    · have failed : ¬ j+1 ≤ j := by omega
      simp only [emit,operation,terminal,failed,ite_true,ite_false,dite_true,View.tape,Atom.tape,
        MergeOperation.emitter,recovered]
      exact (paddedStage_terminal_output C E final P (rawTape (previous v ⟨j,by omega⟩))
        (fitsAt ⟨j,by omega⟩)).symm
    · simp only [emit,operation,raw,terminal,ite_false,dite_false,View.tape,Atom.tape,
        MergeOperation.emitter,recovered]
      exact (paddedStage_merge_output C E final P (rawTape (previous v ⟨2*j+1-v.val,by omega⟩))
        (rawTape (previous v ⟨v.val-1,by omega⟩)) (fitsAt ⟨2*j+1-v.val,by omega⟩)).symm

/-- A common resource budget can cover the raw target as well, even though
it does not send its unpadded bytes to any other stage. -/
theorem paddedCompilerGraphTape_le (j P : ℕ) (root : Input) (fits : PaddedCompilerGraphFits j P root)
    (targetBound : (compilerGraphTape j root (compilerGraphTarget j)).length ≤ P) (v : MergeVertex j) :
    (paddedCompilerGraphTape j P root v).length ≤ P := by
  by_cases final : v = compilerGraphTarget j
  · subst v
    rwa [paddedCompilerGraphTape,ite_eq_left rfl]
  · exact (paddedCompilerGraphTape_length j P root fits v final).le

end

end DepthReduction.Uniform.TerminalMergeReceiver
