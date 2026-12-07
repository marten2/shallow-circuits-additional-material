module

public import DepthReduction.Uniform.TerminalMergeExitIncidenceRead

/-! # Write the two linear incidence tables

This tape is generated from source axis reads. The machines which consume
it may replay a requested bit, so the trace below does not require either
square table in workspace.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit CircuitCode ExitTransfer TransferExecutor

namespace LinearTable

abbrev Request := Bool × ℕ

inductive State where
  | start
  | scan (forward : Bool) (index : ℕ)
  | bit (forward : Bool) (index value : ℕ)
  | done

def step (width : ℕ) : State → Instruction State Request
  | .start => .writeNat width (.scan true 0)
  | .scan forward i =>
    if i < width*width then .ask (forward,i) (.bit forward i 0)
    else if forward then .continue (.scan false 0) else .continue .done
  | .bit forward i bit => .emit (bit = 1) (.scan forward (i+1))
  | .done => .done

def resume : State → ℕ → State
  | .bit forward i _, b => .bit forward i b
  | s, _ => s

def bitOrder (forward : Bool) := if forward then ScanOrder.forward else ScanOrder.backward 0

def bitAt {n : ℕ} (us : List (Axis (Fin n))) (forward : Bool) (i : Fin (n*n)) : Bool :=
  let p := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i
  pathInfluence ((bitOrder forward).axes us) p.1 p.2

def bits {n : ℕ} (us : List (Axis (Fin n))) (forward : Bool) :=
  List.ofFn (bitAt us forward)

def answer {n : ℕ} (us : List (Axis (Fin n))) : Request → Option ℕ
  | (forward,i) => if h : i < n*n then some (bitAt us forward ⟨i,h⟩).toNat else none

inductive Reader (Q : Type) where
  | start (forward : Bool) (index : ℕ)
  | path (forward : Bool) (target : ℕ) (callee : PathReadState Q)

def handler {Q : Type} (service : Handler AxisRequest Q) (count width : ℕ) : Handler Request (Reader Q) where
  start r := .start r.1 r.2
  step
    | .start forward i =>
      let route := incidenceHandler service count (bitOrder forward) (i%width)
      .continue (.path forward (i%width) (route.start (i/width)))
    | .path forward target callee =>
      match (incidenceHandler service count (bitOrder forward) target).step callee with
      | .return v => .return v
      | .continue next => .continue (.path forward target next)
      | .stuck => .stuck

theorem handler_exact {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us)) :
    (handler service us.length n).Realizes (answer us) := by
  intro ⟨forward,i⟩ v eq
  by_cases bound : i < n*n
  · have hv : (bitAt us forward ⟨i,bound⟩).toNat = v := by
      simpa only [answer,dite_eq_left bound,Option.some.injEq] using eq
    rw [← hv]
    let p := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm ⟨i,bound⟩
    have readPath := incidenceHandler_exact service us exactRead (bitOrder forward) p.1 p.2
    have route {q : PathReadState Q} {result : ℕ}
        (r : CallRuns (incidenceHandler service us.length (bitOrder forward) p.2.val).step q result) :
        CallRuns (handler service us.length n).step (.path forward p.2.val q) result := by
      induction r with
      | ret h => exact .ret (by simp only [handler,h])
      | more h _ tail => exact .more (by simp only [handler,h]) tail
    exact .more rfl (route readPath)
  · simp [answer,bound] at eq

private theorem scan_source {n : ℕ} (us : List (Axis (Fin n))) (forward : Bool) (i : ℕ)
    (valid : i ≤ n*n)
    (rest : SourceRuns (step n) resume (answer us) (if forward then .scan false 0 else .done)
      (if forward then bits us false else [])) :
    SourceRuns (step n) resume (answer us) (.scan forward i)
      ((bits us forward).drop i ++ (if forward then bits us false else [])) := by
  by_cases earlier : i < n*n
  · let j : Fin (n*n) := ⟨i,earlier⟩
    have within : i < (bits us forward).length := by simpa [bits] using earlier
    have head : (bits us forward)[i] = bitAt us forward j := by simp [bits,j]
    rw [List.drop_eq_getElem_cons within,head,List.cons_append]
    have exact_ : answer us (forward,i) = some (bitAt us forward j).toNat := by
      rw [answer,dite_eq_left earlier]
    apply SourceRuns.ask (next := .bit forward i 0) (r := (forward,i)) (by simp only [step,earlier,ite_true]) exact_
    apply SourceRuns.emit (next := .scan forward (i+1)) (by cases bitAt us forward j <;> rfl)
    exact scan_source us forward (i+1) (by omega) rest
  · have stopped : (bits us forward).drop i = [] := by
      apply List.drop_eq_nil_of_le
      simp only [bits,List.length_ofFn]
      omega
    rw [stopped,List.nil_append]
    apply SourceRuns.continue _ rest
    cases forward <;> simp [step,earlier]
termination_by n*n-i

theorem table_source {n : ℕ} (us : List (Axis (Fin n))) :
    SourceRuns (step n) resume (answer us) .start
      (putNat n ++ bits us true ++ bits us false) := by
  have back := scan_source us false 0 (Nat.zero_le _) (.done rfl)
  have fwd := scan_source us true 0 (Nat.zero_le _) (by simpa using back)
  rw [List.append_assoc]
  apply SourceRuns.writeNat (step := step n) (s := State.start) (next := .scan true 0) rfl
  simpa only [List.drop_zero,ite_true] using fwd

theorem table_emits {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us)) :
    Runs (tick (step n) resume (handler service us.length n)) (.ready .start)
      (putNat n ++ bits us true ++ bits us false) (.ready .done) := by
  obtain ⟨last,h,trace⟩ := (table_source us).lower (handler_exact service us exactRead)
  cases last with
  | start => simp [step] at h
  | scan forward i => by_cases b : i < n*n <;> cases forward <;> simp [step,b] at h
  | bit forward i v => simp [step] at h
  | done => exact trace

theorem bits_length {n : ℕ} (us : List (Axis (Fin n))) (forward : Bool) :
    (bits us forward).length = n*n := by simp [bits]

theorem bits_get {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (forward : Bool) (i j : Fin n) :
    (bits us forward)[(finProdFinEquiv (i,j)).val]'(by rw [bits_length]; exact (finProdFinEquiv (i,j)).isLt) =
    LinearNetwork.backward (if forward then (linear us).symm else linear us) (wireBit i) j := by
  rw [show (bits us forward)[(finProdFinEquiv (i,j)).val]'(by rw [bits_length]; exact (finProdFinEquiv (i,j)).isLt) =
      bitAt us forward (finProdFinEquiv (i,j)) by simp only [bits,List.getElem_ofFn]]
  simp only [bitAt,Equiv.symm_apply_apply]
  cases forward
  · simpa only [bitOrder,Bool.false_eq_true,ite_false,List.drop_zero] using
      (incidence_backward us level unique ranked 0 i j).symm
  · simpa only [bitOrder,ite_true] using (incidence_forward us level unique ranked i j).symm

end LinearTable

end DepthReduction.Uniform.ExitCompile
