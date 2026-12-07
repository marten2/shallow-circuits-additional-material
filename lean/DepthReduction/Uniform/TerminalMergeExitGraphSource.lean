module

public import DepthReduction.Uniform.TerminalMergeExitEdgeScan
public import DepthReduction.Uniform.TerminalMergeRuntimeGraphPhase

/-! # Emit the five phase clocks directly from axis field reads -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open Circuit CircuitCode ExitTransfer TransferExecutor

def graphRequest : RuntimeGraphPhase.Request → Option EdgeRequest
  | .width => none
  | .edgeCount => some .count
  | .endpoint left rank => some (.endpoint left rank)

def graphHandler {Q : Type} (service : Handler AxisRequest Q) (count n : ℕ) :
    Handler RuntimeGraphPhase.Request (Option (EdgeScanState Q)) where
  start req := (graphRequest req).map (edgeScanHandler service count n).start
  step
    | none => .return n
    | some scan =>
      match (edgeScanHandler service count n).step scan with
      | .return v => .return v
      | .continue next => .continue (some next)
      | .stuck => .stuck

theorem graphHandler_realizes {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us)) :
    (graphHandler service us.length n).Realizes (RuntimeGraphPhase.answer (first (edgeList us)) (second (edgeList us))) := by
  let scan := edgeScanHandler service us.length n
  let h := graphHandler service us.length n
  have relay {q : EdgeScanState Q} {v : ℕ} (runs : CallRuns scan.step q v) :
      CallRuns h.step (some q) v := by
    induction runs with
    | ret h₁ => exact .ret (by simp only [h,graphHandler,show (edgeScanHandler service us.length n).step _ = _ from h₁])
    | more h₁ _ ih => exact .more (by simp only [h,graphHandler,show (edgeScanHandler service us.length n).step _ = _ from h₁]) ih
  have exactScan := edgeScanHandler_realizes service us exactRead
  intro r v hit
  cases r with
  | width =>
    have eq : n = v := Option.some.inj hit
    exact eq ▸ CallRuns.ret rfl
  | edgeCount => exact relay (exactScan .count v hit)
  | endpoint left i =>
    apply relay (exactScan (.endpoint left i) v ?_)
    by_cases valid : i < (edgeList us).length
    · cases left <;> simpa [RuntimeGraphPhase.answer,valid,RuntimeGraphPhase.endpointSide,first,second,
        edgeAnswer,List.getElem?_eq_getElem valid] using hit
    · simp [RuntimeGraphPhase.answer,valid] at hit

theorem graph_emits {n : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us)) :
    let es := edgeList us
    let h := graphHandler service us.length n
    let program := GraphPhaseEmit.program (first es) (second es)
    ∃ last : RuntimeGraphPhase.Control,
      Runs (tick RuntimeGraphPhase.step RuntimeGraphPhase.resume h) (.ready .start)
        (encode program).bits (.ready last) ∧
      tick RuntimeGraphPhase.step RuntimeGraphPhase.resume h (.ready last) = none ∧
      read (encode program).bits = some ⟨n+es.length,program⟩ :=
  RuntimeGraphPhase.emits _ _ _ (graphHandler_realizes service us exactRead)

theorem graph_emitsAt {n base : ℕ} {Q : Type} (service : Handler AxisRequest Q)
    (us : List (Axis (Fin n))) (exactRead : service.Realizes (axisAnswer us))
    (fits : n ≤ base) :
    let es := edgeList us
    let h := graphHandler service us.length n
    let p := RuntimeGraphPhase.placedProgram (first es) (second es) fits
    ∃ last : RuntimeGraphPhase.Control,
      Runs (tick (RuntimeGraphPhase.stepAt base) RuntimeGraphPhase.resume h) (.ready .start)
        (encode p).bits (.ready last) ∧
      tick (RuntimeGraphPhase.stepAt base) RuntimeGraphPhase.resume h (.ready last) = none ∧
      read (encode p).bits = some ⟨base+es.length,p⟩ :=
  RuntimeGraphPhase.emitsAt _ _ fits _ (graphHandler_realizes service us exactRead)

theorem graph_emitted_action {n : ℕ} (us : List (Axis (Fin n))) (level : Fin n → ℕ)
    (unique : (us.map Axis.port).Nodup)
    (ranked : ∀ a ∈ us, a.x = true → level a.data < level a.port)
    (ψ : Ket (Fin n)) :
    let es := edgeList us
    run (GraphPhaseEmit.program (first es) (second es)) (relabel finSumFinEquiv (cleanInput ψ)) =
      relabel finSumFinEquiv (cleanInput (fun y => Slots.phase (ExitTransfer.transfer us y).2 * ψ y)) := by
  intro es
  rw [GraphPhaseEmit.program_clean]
  simpa only [graphPhase_bit,es,edgeList_bit us level unique ranked]

end DepthReduction.Uniform.ExitCompile
