module

public import DepthReduction.Uniform.TerminalMergePaddedSpace

/-! # Fixed observers of a runtime-selected compact operand

The compiler's last slot runs a bounded observer instead of emitting the
circuit. All its predecessors are the same virtual padded graph. The
observer's numeric answer is returned by a length request, without
materializing any part of the virtual operand or observer output.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalSeedSerialize MergeViewDriver VirtualOperand
  VirtualOperand.Local TerminalMergeVirtualPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The selected observer reads the compact payload of an earlier padded
operand. Its bit stream is irrelevant since it receives a length request. -/
def paddedObserverCode (q : Query) (C E : ℕ) (op : MergeOperation) (last : Bool) : Transducer :=
  if last then (⟨q,smallQuery 0⟩ : Transducer).comp left else paddedStage C E op false

/-- A runtime round simply selects the last vertex's earlier input. -/
def paddedObserverView (j i : ℕ) (valid : i ≤ j) (v : MergeVertex j) : View v.val :=
  if final : v = compilerGraphTarget j then
    .plain (some ⟨i, by have h := congrArg Fin.val final; change v.val = 2*j+1 at h; omega⟩)
  else compilerGraphView j v

def paddedObserverPlan (q : Query) (C E j i size : ℕ) (valid : i ≤ j) :
    Plan (paddedTableSlots (paddedObserverCode q C E))
      (paddedTableCapacity (paddedObserverCode q C E) size) (2*j+2) where
  machine := (paddedTablePlan (paddedObserverCode q C E) j size).machine
  input := paddedObserverView j i valid

private theorem observerVertex_previous_ne (j : ℕ) (v : MergeVertex j) (u : Fin v.val) :
    previous v u ≠ compilerGraphTarget j := by
  intro eq
  have h := congrArg Fin.val eq
  change u.val = 2*j+1 at h
  have := v.isLt
  have := u.isLt
  omega

private theorem observerTape_congr (j : ℕ) (v : MergeVertex j) (view : View v.val) (root : Input)
    (a b : MergeVertex j → Input) (same : ∀ w, w ≠ compilerGraphTarget j → a w = b w) :
    view.tape v root a = view.tape v root b := by
  have atom (u : Atom v.val) : u.tape v root a = u.tape v root b := by
    cases u with
    | none => rfl
    | some k => exact same (previous v k) (observerVertex_previous_ne j v k)
  cases view with
  | plain u => exact atom u
  | paired u w => simp only [View.tape,atom]

/-- Trajectories are computed by the original tape reads and a fixed
instruction table. `out` below appears only in the proof of correctness. -/
theorem paddedOperandObserver_exact (q : Query) (C E j i : ℕ) (valid : i ≤ j) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let target := compilerGraphTarget j
    let code := paddedObserverCode q C E
    let size := paddedViewBound C E root.length
    let plan := paddedObserverPlan q C E j i size valid
    let enough := paddedTableEnough code size
    let pad : Fin (paddedTableCapacity code size) := ⟨paddingSize C E root.length,
      ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
        (le_max_right ..)).trans_lt (paddedTableSize_lt code size)⟩
    ∃ value : Fin (paddedTableCapacity code size), value.val = q.eval (operandTapeAt root i) 0 ∧
      Runs (step plan enough root (fun _ => pad))
        (State.enter target .length (.empty target)) ⟨target,.answered value,.empty target⟩ := by
  intro target code size plan enough pad
  let P := paddingSize C E root.length
  let old := paddedCompilerGraphTape j P root
  let tape := paddedTape P (operandTapeAt root i)
  let out := fun v : MergeVertex j =>
    if v = target then (⟨q,smallQuery 0⟩ : Transducer).output (operandTapeAt root i) else old v
  have rawVertex : ∀ v : MergeVertex j, v.val ≤ j → old v = paddedTape P (operandTapeAt root v.val) := by
    intro v raw
    have earlier : v ≠ target := by
      intro h
      have eq := congrArg Fin.val h
      change v.val = 2*j+1 at eq
      omega
    change (if v = target then compilerGraphTape j root v else paddedTape P (compilerGraphTape j root v)) = _
    rw [ite_eq_right earlier,compilerGraphTape,ite_eq_left raw]
  have targetTape : ((plan.input target).tape target root out) = tape := by
    change ((paddedObserverView j i valid target).tape target root out) = tape
    unfold paddedObserverView
    rw [dite_eq_left rfl]
    let u : Fin target.val := ⟨i,by change i < 2*j+1; omega⟩
    have early : previous target u ≠ target := observerVertex_previous_ne j target u
    change (if previous target u = target then _ else old (previous target u)) = tape
    rw [ite_eq_right early,rawVertex _ (show (previous target u).val ≤ j from valid)]
    rfl
  have earlierTape (v : MergeVertex j) (early : v ≠ target) :
      (plan.input v).tape v root out = (compilerGraphView j v).tape v root old := by
    change (paddedObserverView j i valid v).tape v root out = _
    rw [paddedObserverView,dite_eq_right early]
    exact observerTape_congr j v (compilerGraphView j v) root out old (fun w h => ite_eq_right h)
  have viewFits (v : MergeVertex j) : ((plan.input v).tape v root out).length ≤ size := by
    by_cases final : v = target
    · subst v
      rw [targetTape]
      have early : (⟨i,by omega⟩ : MergeVertex j) ≠ target := by
        intro eq
        have e := congrArg Fin.val eq
        change i = 2*j+1 at e
        omega
      have fit := fits ⟨i,by omega⟩ early
      change 2*(if i ≤ j then operandTapeAt root i else _).length+1 ≤ P at fit
      rw [ite_eq_left valid] at fit
      rw [paddedTape_length_of_fit P _ fit]
      exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
    · rw [earlierTape v final]
      exact paddedCompilerGraphView_length j P root fits v
  let stage := paddedTableStage code j
  have spec (v : MergeVertex j) : out v = (stage v).output ((plan.input v).tape v root out) := by
    by_cases final : v = target
    · subst v
      rw [targetTape]
      change (if target = target then _ else _) =
        (paddedObserverCode q C E (operation j target) (decide (target = target))).output tape
      rw [ite_eq_left rfl]
      simp only [decide_true,paddedObserverCode,ite_true,Transducer.comp_output,tape,paddedTape_left_output]
    · rw [earlierTape v final]
      change (if v = target then _ else old v) = _
      rw [ite_eq_right final]
      have same : stage v = paddedCompilerGraphStage j C E v := by
        simp [stage,code,paddedTableStage,paddedObserverCode,paddedCompilerGraphStage,target,final]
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
  have earlier : Cache.ExactBelow (fun _ => pad : Cache (2*j+2) _) out target.val := by
    intro v h
    have early : v ≠ target := by intro e; exact (Nat.ne_of_lt h) (congrArg Fin.val e)
    change P = (if v = target then _ else old v).length
    rw [ite_eq_right early]
    exact (paddedCompilerGraphTape_length j P root fits v early).symm
  obtain ⟨value,read,trace⟩ := request_exact plan stage (fun _ input => input.length ≤ size)
    (paddedTablePlan_realizes code j size) enough root (fun _ => pad) out spec viewFits
    (fun v => (viewFits v).trans_lt (paddedTableSize_lt code size)) outputFits
    target .length (.empty target) earlier (by intro i h; cases h)
  refine ⟨value,?_,trace⟩
  change value.val = (if target = target then _ else old target).length at read
  rwa [ite_eq_left rfl] at read

/-- The enlarged word capacity is computed by a fixed setup query. -/
def paddedObserverCapacityQuery (q : Query) (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedViewBoundQuery C E) (smallQuery 2))
    (paddedTableDegree (paddedObserverCode q C E)+1)

theorem paddedObserverCapacityQuery_eval (q : Query) (C E : ℕ) (root : Input) (i : ℕ) :
    (paddedObserverCapacityQuery q C E).eval root i =
      paddedTableCapacity (paddedObserverCode q C E) (paddedViewBound C E root.length) := by
  rw [paddedObserverCapacityQuery,paddedPowerQuery_eval]
  change ((paddedViewBoundQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedViewBoundQuery_eval,smallQuery_eval]
  rfl

/-- A conservative charge for the driver packet (including a redundant
constant cache), setup queries, and bounded words for runtime parameters. -/
def paddedObserverBits (q : Query) (C E N j : ℕ) : ℕ :=
  let code := paddedObserverCode q C E
  let cap := paddedTableCapacity code (paddedViewBound C E N)
  MergeViewDriver.Packet.bits (paddedTableSlots code) cap (2*j+2) +
    ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
    (paddedObserverCapacityQuery q C E).workspaceBits N +
    6*(Nat.clog 2 cap+1)+2*Nat.clog 2 (2*j+3)

/-- A fixed observer only adds a constant to the workspace coefficient.
The charge remains linear in the actual number of compiler rounds. -/
theorem paddedOperandObserver_space (q : Query) (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 → paddedObserverBits q C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) := by
  obtain ⟨A,capacity⟩ := paddedCapacity_wordBits C E
  let code := paddedObserverCode q C E
  let d := paddedTableDegree code+1
  let slots := paddedTableSlots code
  let D := A*d
  let charge := fun a : Query => a.workWords*a.workDegree
  let setup := charge ordinaryMergeRoundCount + charge (paddedSizeQuery C E) +
    charge (paddedObserverCapacityQuery q C E)
  refine ⟨26 + (3*(slots+1)+7)*D + setup,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let s := 2*j+2
  let L := j+1
  let size := paddedViewBound C E N
  let cap := paddedTableCapacity code size
  let oldCap := paddedTableCapacity (paddedStage C E) size
  let W := Nat.clog 2 cap
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have big : size+2 ≤ oldCap :=
    Nat.le_self_pow (Nat.succ_ne_zero (paddedTableDegree (paddedStage C E))) _
  have word : W ≤ D*H := by
    apply Nat.clog_le_of_le_pow
    calc
      cap = (size+2)^d := rfl
      _ ≤ oldCap^d := Nat.pow_le_pow_left big _
      _ ≤ (2^(A*H))^d := Nat.pow_le_pow_left
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (capacity N))) _
      _ = 2^(D*H) := by rw [← Nat.pow_mul]; congr 1; dsimp [D]; ring
  have params : s+1 ≤ (N+2)^3 := by
    have twice := Nat.mul_le_mul_right (N+2) (show 2 ≤ N+2 by omega)
    have thrice := Nat.mul_le_mul_right (N+2) twice
    dsimp [s]
    nlinarith
  have address : Nat.clog 2 (s+1) ≤ 3*H := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,Nat.pow_mul]
    exact params.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have graph : Nat.clog 2 s ≤ 3*H := (Nat.clog_mono_right 2 (Nat.le_succ s)).trans address
  have num : s+1 ≤ 3*L := by dsimp [s,L]; omega
  have fan : (slots+1)*(s+1)+7 ≤ (3*(slots+1)+7)*L := by
    dsimp [s,L]
    nlinarith
  have setupBound : ordinaryMergeRoundCount.workspaceBits N +
      (paddedSizeQuery C E).workspaceBits N + (paddedObserverCapacityQuery q C E).workspaceBits N ≤ setup*H := by
    simp only [setup,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _))
      (Query.workspaceBits_le _ _)
  change (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1) + 2 + ((slots+1)*(s+1)+1)*W +
    ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
    (paddedObserverCapacityQuery q C E).workspaceBits N + 6*(W+1)+2*Nat.clog 2 (s+1) ≤ _
  have addressCharge : (s+1)*Nat.clog 2 s + 3*Nat.clog 2 (s+1) + 8 ≤ 26*L*H := by
    calc
      _ ≤ (3*L)*(3*H) + 3*(3*H) + 8 := Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul num graph) (Nat.mul_le_mul_left _ address)) _
      _ ≤ _ := by
        have hl : 1 ≤ L := by dsimp [L]; omega
        have hh := Nat.mul_le_mul hl hpos
        nlinarith
  calc
    _ = ((s+1)*Nat.clog 2 s + 3*Nat.clog 2 (s+1) + 8) + ((slots+1)*(s+1)+7)*W +
        (ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
         (paddedObserverCapacityQuery q C E).workspaceBits N) := by ring
    _ ≤ 26*L*H + ((3*(slots+1)+7)*L)*(D*H) + setup*H :=
      Nat.add_le_add (Nat.add_le_add addressCharge (Nat.mul_le_mul fan word)) setupBound
    _ ≤ _ := by
      have grow : setup*H ≤ setup*(L*H) := Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (by dsimp [L]; omega))
      change _ ≤ (26+(3*(slots+1)+7)*D+setup)*L*H
      calc
        _ ≤ 26*L*H + ((3*(slots+1)+7)*L)*(D*H) + setup*(L*H) := Nat.add_le_add_left grow _
        _ = _ := by ring

end

end DepthReduction.Uniform.TerminalMergeReceiver
