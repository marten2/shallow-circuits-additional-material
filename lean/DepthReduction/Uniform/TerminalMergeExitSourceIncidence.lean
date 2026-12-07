module

public import DepthReduction.Uniform.TerminalMergeExitRectangleRecords
public import DepthReduction.Uniform.TerminalMergeExitPathRead

/-! # The ordinary circuit source supplies every incidence query -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode ExitTransfer TransferExecutor

def pathField : AxisField → ExitAxisField
  | .x => .opcode
  | .port => .control
  | .data => .target

def pathFieldValue : AxisField → ℕ → ℕ
  | .x, opcode => (decide (opcode = 3)).toNat
  | _, v => v

def sourceAxisHandler {Q : Type} (service : Handler GlobalExitAxis.Request Q) :
    Handler AxisRequest (AxisField × Q) where
  start r := (r.2,service.start (.field r.1 (pathField r.2)))
  step q :=
    match service.step q.2 with
    | .return v => .return (pathFieldValue q.1 v)
    | .continue next => .continue (q.1,next)
    | .stuck => .stuck

private theorem sourceAxisRuns {Q : Type} (service : Handler GlobalExitAxis.Request Q) (f : AxisField)
    {q : Q} {v : ℕ} (runs : CallRuns service.step q v) :
    CallRuns (sourceAxisHandler service).step (f,q) (pathFieldValue f v) := by
  induction runs with
  | ret h => exact .ret (by simp only [sourceAxisHandler,h])
  | more h _ tail => exact .more (by simp only [sourceAxisHandler,h]) tail

theorem sourceAxisHandler_realizes {n : ℕ} {Q : Type} (service : Handler GlobalExitAxis.Request Q)
    (rows : ℕ → List ExitAxisCode) (k : ℕ) (us : List (Axis (Fin n)))
    (codes : us.map rectangleAxisCode = RuntimeExit.blocks rows k)
    (exactRead : service.Realizes (GlobalExitAxis.answer rows k)) :
    (sourceAxisHandler service).Realizes (axisAnswer us) := by
  intro ⟨index,f⟩ out expected
  cases h : us[index]? with
  | none => simp [axisAnswer,h] at expected
  | some a =>
    let v := (pathField f).value (rectangleAxisCode a)
    have value : pathFieldValue f v = out := by
      simp only [axisAnswer,h,Option.map_some,Option.some.injEq] at expected
      rw [← expected]
      cases f with
      | x =>
        change (decide ((if a.x then 3 else 0) = (3 : ℕ))).toNat = a.x.toNat
        cases a.x <;> rfl
      | port => rfl
      | data => rfl
    have reply : GlobalExitAxis.answer rows k (.field index (pathField f)) = some v := by
      simp only [GlobalExitAxis.answer,← codes,List.getElem?_map,h,Option.map_some,v]
    have call := exactRead (.field index (pathField f)) v reply
    exact value ▸ sourceAxisRuns service f call

private theorem reindex_program {A B : Type} [DecidableEq A] [DecidableEq B] (f : A ↪ B)
    (us : List (Axis A)) :
    ExitTransfer.program (us.map (Axis.reindex f)) = (ExitTransfer.program us).map (Layer.rename f) := by
  have gates (a : Axis A) : (Axis.reindex f a).gates = a.gates.map (Gate.rename f) := by
    cases h : a.x <;> simp [Axis.gates,Axis.reindex,h,Gate.rename]
  unfold ExitTransfer.program
  have allGates : (us.map (Axis.reindex f)).flatMap Axis.gates = (us.flatMap Axis.gates).map (Gate.rename f) := by
    rw [List.flatMap_map,List.map_flatMap]
    exact List.flatMap_congr fun a _ => gates a
  rw [allGates]
  simp only [Circuit.serial,List.map_map]
  rfl

/-- The witness axes exist only in the proof of the scalar controller.
The runtime source is the original ordinary circuit tape. -/
theorem ordinaryExitSourceIncidence_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (k : ℕ) (valid : k ≤ j+1) :
    let root := Input.ofList (encode p).bits
    let W := ordinaryCollectedDenseWidth p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    let global := GlobalExitAxis.ordinaryHandler C E j k root
    let service := sourceAxisHandler global
    ∃ dense : List (Axis (Fin W)),
      (dense.map Axis.port).Nodup ∧
      (∀ a ∈ dense, ordinaryExitAllocation p ord k (chart a.data) <
        ordinaryExitAllocation p ord k (chart a.port)) ∧
      (∀ ξ, run ((ExitTransfer.program dense).map (Layer.rename chart)) ξ =
        run (ExitTransfer.program (ordinaryCollectedExitAxes p ord k)) ξ) ∧
      service.Realizes (axisAnswer dense) ∧
      CallRuns global.step (global.start .count) dense.length := by
  intro root W chart global service
  obtain ⟨dense,codes,hchart,unique,ranked⟩ :=
    ordinaryRectangleDense_records_of_fits p ord k C E j fits valid
  have raw := GlobalExitAxis.ordinaryHandler_realizes_of_fits C E j p ord fits k valid
  refine ⟨dense,unique,ranked,?_,sourceAxisHandler_realizes global _ k dense codes raw,?_⟩
  · intro ξ
    rw [← reindex_program, hchart]
    exact ordinaryRectangleExitAll_run p ord k ξ
  · apply raw
    rw [GlobalExitAxis.answer,← codes,List.length_map]

end DepthReduction.Uniform.TerminalMergeReceiver
