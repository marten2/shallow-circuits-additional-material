module

public import DepthReduction.Uniform.TerminalMergePaddedObserver

/-! # Stream a fixed local transducer on a runtime-selected round -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode MergeViewDriver TerminalMergeVirtualPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def paddedLocalOutputCode (emitter : Transducer) (C E : ℕ) (op : MergeOperation) (last : Bool) : Transducer :=
  if last then emitter.comp left else paddedStage C E op false

def paddedLocalOutputPlan (emitter : Transducer) (C E j size : ℕ) (i : Fin (j+1)) :
    Plan (paddedTableSlots (paddedLocalOutputCode emitter C E))
      (paddedTableCapacity (paddedLocalOutputCode emitter C E) size) (2*j+2) where
  machine := (paddedTablePlan (paddedLocalOutputCode emitter C E) j size).machine
  input := paddedObserverView j i.val (by omega)

def paddedLocalOutputPadding (emitter : Transducer) (C E : ℕ) (root : Input) :
    Fin (paddedTableCapacity (paddedLocalOutputCode emitter C E) (paddedViewBound C E root.length)) :=
  ⟨paddingSize C E root.length, ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
    (le_max_right ..)).trans_lt (paddedTableSize_lt _ _)⟩

/-- Local code is fixed. The runtime round changes just the final input
edge, and the writer uses the same fixed-size intermediate views as the
ordinary compiler. -/
def paddedLocalOutputTick (emitter : Transducer) (C E j : ℕ) (root : Input) (i : Fin (j+1)) :=
  let code := paddedLocalOutputCode emitter C E
  let size := paddedViewBound C E root.length
  Padded.tick (paddedLocalOutputPlan emitter C E j size i) (paddedTableEnough code size) root
    (paddedLocalOutputPadding emitter C E root) (compilerGraphTarget j)

private theorem previous_ne_target (j : ℕ) (v : MergeVertex j) (u : Fin v.val) :
    previous v u ≠ compilerGraphTarget j := by
  intro eq
  have h := congrArg Fin.val eq
  change u.val = 2*j+1 at h
  have := v.isLt
  have := u.isLt
  omega

private theorem view_congr_of_earlier (j : ℕ) (v : MergeVertex j) (view : View v.val) (root : Input)
    {a b : MergeVertex j → Input} (same : ∀ w, w ≠ compilerGraphTarget j → a w = b w) :
    view.tape v root a = view.tape v root b := by
  have atom (u : Atom v.val) : u.tape v root a = u.tape v root b := by
    cases u with
    | none => rfl
    | some k => exact same (previous v k) (previous_ne_target j v k)
  cases view with
  | plain u => exact atom u
  | paired u w => simp only [View.tape,atom]

theorem paddedLocalOutput_stream (emitter : Transducer) (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    Padded.Writes (paddedLocalOutputTick emitter C E j root i)
      (some (Padded.initial (compilerGraphTarget j))) (emitter.output (operandTapeAt root i.val)).toList := by
  let target := compilerGraphTarget j
  let code := paddedLocalOutputCode emitter C E
  let size := paddedViewBound C E root.length
  let plan := paddedLocalOutputPlan emitter C E j size i
  let P := paddingSize C E root.length
  let old := paddedCompilerGraphTape j P root
  let payload := emitter.output (operandTapeAt root i.val)
  let out := fun v : MergeVertex j => if v = target then payload else old v
  have valid : i.val ≤ j := by omega
  have earlier (v : MergeVertex j) (hv : v ≠ target) : out v = old v := ite_eq_right hv
  have rawVertex (v : MergeVertex j) (raw : v.val ≤ j) :
      old v = paddedTape P (operandTapeAt root v.val) := by
    have hv : v ≠ target := by
      intro eq
      have h := congrArg Fin.val eq
      change v.val = 2*j+1 at h
      omega
    change (if v = target then compilerGraphTape j root v else paddedTape P (compilerGraphTape j root v)) = _
    rw [ite_eq_right hv,compilerGraphTape,ite_eq_left raw]
  have targetTape : ((plan.input target).tape target root out) =
      paddedTape P (operandTapeAt root i.val) := by
    change ((paddedObserverView j i.val valid target).tape target root out) = _
    rw [paddedObserverView,dite_eq_left rfl]
    let u : Fin target.val := ⟨i.val,by change i.val < 2*j+1; omega⟩
    let v := previous target u
    change out v = _
    rw [earlier v (previous_ne_target j target u),rawVertex v (by change i.val ≤ j; omega)]
    rfl
  have earlierTape (v : MergeVertex j) (hv : v ≠ target) :
      (plan.input v).tape v root out = (compilerGraphView j v).tape v root old := by
    change (paddedObserverView j i.val valid v).tape v root out = _
    rw [paddedObserverView,dite_eq_right hv]
    exact view_congr_of_earlier j v (compilerGraphView j v) root earlier
  have viewFits (v : MergeVertex j) : ((plan.input v).tape v root out).length ≤ size := by
    by_cases final : v = target
    · subst v
      rw [targetTape]
      let u : Fin target.val := ⟨i.val,by change i.val < 2*j+1; omega⟩
      let w := previous target u
      have fit := fits w (previous_ne_target j target u)
      have hw : w.val ≤ j := by change i.val ≤ j; omega
      rw [compilerGraphTape,ite_eq_left hw] at fit
      change 2*(operandTapeAt root i.val).length+1 ≤ P at fit
      rw [paddedTape_length_of_fit P _ fit]
      exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
    · rw [earlierTape v final]
      exact paddedCompilerGraphView_length j P root fits v
  let stage := paddedTableStage code j
  have spec (v : MergeVertex j) : out v = (stage v).output ((plan.input v).tape v root out) := by
    by_cases final : v = target
    · subst v
      rw [targetTape]
      change (if target = target then payload else old target) =
        (paddedLocalOutputCode emitter C E (operation j target) (decide (target = target))).output _
      simp only [ite_true,decide_true,paddedLocalOutputCode,Transducer.comp_output,payload,paddedTape_left_output]
    · rw [earlier v final,earlierTape v final]
      have same : stage v = paddedCompilerGraphStage j C E v := by
        simp [stage,code,paddedTableStage,paddedLocalOutputCode,paddedCompilerGraphStage,target,final]
      rw [same]
      exact paddedCompilerGraphTape_step j C E root v fits
  have outputFits (v : MergeVertex j) : (out v).length < paddedTableCapacity code size := by
    let t := (plan.input v).tape v root out
    let m := stage v
    have deg : m.lengthQuery.outputDegree ≤ paddedTableDegree code :=
      (m.lengthQuery.outputDegree_le_workDegree).trans ((le_max_left ..).trans
        (paddedTableDegree_le code (operation j v) (decide (v = compilerGraphTarget j))))
    rw [spec v]
    change m.lengthQuery.eval t 0 < (size+2)^(paddedTableDegree code+1)
    exact (m.lengthQuery.eval_lt t 0).trans_le ((Nat.pow_le_pow_left (Nat.add_le_add_right (viewFits v) 2) _).trans
      (Nat.pow_le_pow_right (by omega) (deg.trans (Nat.le_succ _))))
  have streamed := Padded.stream plan stage (fun _ input => input.length ≤ size)
    (paddedTablePlan_realizes code j size) (paddedTableEnough code size) root out spec viewFits
    (fun v => (viewFits v).trans_lt (paddedTableSize_lt code size)) outputFits
    (paddedLocalOutputPadding emitter C E root) target (fun v hv =>
      (congrArg Input.length (earlier v hv)).trans (paddedCompilerGraphTape_length j P root fits v hv))
  rw [show out target = payload from ite_eq_left rfl] at streamed
  exact streamed

/-- The source promise supplies both constants uniformly over emitter
transducers and requested rounds. -/
theorem ordinaryPaddedLocalOutput_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)) (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ (i : Fin (j+1)) (emitter : Transducer),
        Padded.Writes (paddedLocalOutputTick emitter C E j root i)
          (some (Padded.initial (compilerGraphTarget j))) (emitter.output (operandTapeAt root i.val)).toList := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i emitter
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact paddedLocalOutput_stream emitter C E j root i (paddedCompilerGraphFits_of_bound j C E root bound)

end

end DepthReduction.Uniform.TerminalMergeReceiver
