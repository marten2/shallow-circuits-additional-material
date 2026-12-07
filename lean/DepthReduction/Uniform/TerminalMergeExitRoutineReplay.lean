module

public import DepthReduction.Uniform.TerminalMergeExitByteJoin
public import DepthReduction.Uniform.TerminalMergeVirtualQueryExact

/-! # Evaluate the fixed linear emitter on replayed path bits -/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile

open TransferExecutor VirtualOperand.Local

/-- The input-reading local routine is suspended while a single fresh scan
of the source-derived table supplies its requested bit. -/
inductive Replay (Local Writer : Type) where
  | run (state : Local)
  | read (resume : Local) (remaining : ℕ) (writer : Writer)

def replayStep {cap : ℕ} {A S : Type} (q : Routine cap A (Fin cap))
    (write : S → Option (Option Bool × S)) (start : S) :
    Replay q.State S → Call (Replay q.State S)
  | .run state =>
    match q.step state with
    | .done value => .return value.val
    | .internal next => .continue (.run next)
    | .read position resume => .continue (.read resume position.val start)
  | .read resume remaining writer =>
    match write writer with
    | none => .continue (.run (q.answer resume false))
    | some (none,next) => .continue (.read resume remaining next)
    | some (some b,next) =>
      match remaining with
      | 0 => .continue (.run (q.answer resume b))
      | k+1 => .continue (.read resume k next)

private theorem replay_read {cap : ℕ} {A S : Type} (q : Routine cap A (Fin cap))
    {write : S → Option (Option Bool × S)} (start : S) {a z : S} {out : List Bool}
    (trace : ByteJoin.Writes write a out z) (done : write z = none)
    (resume : q.State) (idx v : ℕ)
    (next : CallRuns (replayStep q write start) (.run (q.answer resume (out[idx]?.getD false))) v) :
    CallRuns (replayStep q write start) (.read resume idx a) v := by
  induction trace generalizing idx with
  | stop s =>
    refine CallRuns.more (r := Replay.run (q.answer resume false)) (by simp only [replayStep,done]) ?_
    simpa using next
  | @more cur target last suffix bit h _ ih =>
    cases bit with
    | none =>
      refine CallRuns.more (r := Replay.read resume idx target) (by simp only [replayStep,h]) ?_
      exact ih done idx (by simpa using next)
    | some b =>
      cases idx with
      | zero =>
        refine CallRuns.more (r := Replay.run (q.answer resume b)) (by simp only [replayStep,h]) ?_
        simpa using next
      | succ i =>
        refine CallRuns.more (r := Replay.read resume i target) (by simp only [replayStep,h]) ?_
        exact ih done i (by simpa using next)

theorem replay_exact {cap : ℕ} {A S : Type} (q : Routine cap A (Fin cap))
    {write : S → Option (Option Bool × S)} {a z : S} {out : List Bool}
    (trace : ByteJoin.Writes write a out z) (finish : write z = none)
    {state : q.State} {value : Fin cap} (run : q.Runs (Input.ofList out) state value) :
    CallRuns (replayStep q write a) (.run state) value.val := by
  induction run with
  | done h => exact .ret (by simp only [replayStep,h])
  | internal h _ tail => exact .more (by simp only [replayStep,h]) tail
  | @read cur idx resume _ h _ tail =>
    have bit : (Input.ofList out).read idx.val = out[idx.val]?.getD false := by
      by_cases good : idx.val < out.length <;> simp [Input.read,Input.ofList,good]
    rw [bit] at tail
    exact .more (by simp only [replayStep,h]) (replay_read q a trace finish resume idx.val _ tail)

/-- Run a query with a bounded register file on the original generated
table. The only active source state is the replay for the requested bit. -/
theorem replay_query_exact {cap : ℕ} {S : Type} {write : S → Option (Option Bool × S)}
    {a z : S} {out : List Bool} (trace : ByteJoin.Writes write a out z) (done : write z = none)
    (q : Query) (enough : 2 ≤ cap) (n i : Fin cap) (size : n.val = out.length)
    (fits : (out.length+2)^q.workDegree < cap) :
    let routine := queryRoutine enough q
    CallRuns (replayStep routine write a) (.run (routine.start (n,i))) (q.eval (Input.ofList out) i.val) := by
  obtain ⟨value,run,eq⟩ := queryRoutine_exact enough q (Input.ofList out) n i size fits
  rw [← eq]
  exact replay_exact _ trace done run

end DepthReduction.Uniform.ExitCompile
