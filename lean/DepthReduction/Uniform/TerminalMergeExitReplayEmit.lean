module

public import DepthReduction.Uniform.TerminalMergeExitRoutineReplay
public import DepthReduction.Uniform.TerminalMergeVirtualRead

/-! # Write a fixed transducer's output with a replayed read-only input

The emitter holds the output length and optimal indexing is unnecessary.
A bounded query routine recomputes each requested output bit, asking the
source writer only for single bits of its implicit input.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile.ReplayEmit

open TransferExecutor VirtualOperand.Local

inductive Request where
  | length
  | bit (index : ℕ)

def query (emit : Transducer) : Request → Query
  | .length => emit.lengthQuery
  | .bit _ => emit.bitQuery

def position : Request → ℕ
  | .length => 0
  | .bit i => i

inductive Reader (cap : ℕ) (emit : Transducer) (enough : 2 ≤ cap) (S : Type) where
  | invalid
  | work (req : Request) (reader : Replay (queryRoutine enough (query emit req)).State S)

def handler {cap : ℕ} {S : Type} (enough : 2 ≤ cap) (emit : Transducer)
    (write : S → Option (Option Bool × S)) (start : S) (inputLen : Fin cap) :
    Handler Request (Reader cap emit enough S) where
  start req :=
    if within : position req < cap then
      .work req (.run ((queryRoutine enough (query emit req)).start (inputLen,⟨position req,within⟩)))
    else .invalid
  step
    | .invalid => .stuck
    | .work req reader =>
      match replayStep (queryRoutine enough (query emit req)) write start reader with
      | .return v => .return v
      | .continue next => .continue (.work req next)
      | .stuck => .stuck

def answer (emit : Transducer) (t : Input) (req : Request) : Option ℕ :=
  if position req < max 1 (emit.output t).length then
    some ((query emit req).eval t (position req))
  else none

inductive Control where
  | start
  | length
  | scan (index left : ℕ)
  | bit (index left value : ℕ)
  | done

def step : Control → Instruction Control Request
  | .start => .ask .length .length
  | .length => .done
  | .scan _ 0 => .continue .done
  | .scan i (k+1) => .ask (.bit i) (.bit i k 0)
  | .bit i k v => .emit (v.testBit 0) (.scan (i+1) k)
  | .done => .done

def resume : Control → ℕ → Control
  | .length, n => .scan 0 n
  | .bit i k _, v => .bit i k v
  | s, _ => s

theorem handler_exact {cap : ℕ} {S : Type} (enough : 2 ≤ cap) (emit : Transducer)
    {write : S → Option (Option Bool × S)} {a z : S} {out : List Bool}
    (trace : ByteJoin.Writes write a out z) (finish : write z = none)
    (len : Fin cap) (lenExact : len.val = out.length)
    (fits : (out.length+2)^(max (transducerDegree emit) emit.lengthQuery.outputDegree) < cap) :
    (handler enough emit write a len).Realizes (answer emit (Input.ofList out)) := by
  let t := Input.ofList out
  let H := handler enough emit write a len
  have large : (emit.output t).length < cap :=
    (emit.output_length_lt t).trans ((Nat.pow_le_pow_right (by simp [t]) (le_max_right ..)).trans_lt fits)
  intro req v exactValue
  have hits : position req < max 1 (emit.output t).length := by
    by_contra outside
    simp [answer,t,outside] at exactValue
  have within : position req < cap := hits.trans_le (max_le (by omega) large.le)
  have room : (out.length+2)^(query emit req).workDegree < cap := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) _) fits
    apply le_trans _ (le_max_left ..)
    cases req with
    | length => exact le_max_left ..
    | bit => exact le_max_right ..
  have eq : (query emit req).eval t (position req) = v := by
    simpa only [answer,show position req < max 1 (emit.output (Input.ofList out)).length from hits,
      ite_true,Option.some.injEq] using exactValue
  have replay := replay_query_exact trace finish (query emit req) enough len ⟨position req,within⟩ lenExact room
  have lift {r : Replay (queryRoutine enough (query emit req)).State S} {result : ℕ}
      (call : CallRuns (replayStep (queryRoutine enough (query emit req)) write a) r result) :
      CallRuns H.step (.work req r) result := by
    induction call with
    | ret h₀ => exact .ret (by simp only [H,handler,h₀])
    | @more cur next result h₀ _ ih =>
      exact CallRuns.more (r := Reader.work req next) (by simp only [H,handler,h₀]) ih
  simpa only [H,handler,dite_eq_left within] using lift (eq ▸ replay)

theorem control_exact (emit : Transducer) (t : Input) :
    SourceRuns step resume (answer emit t) .start (emit.output t).toList := by
  let out := (emit.output t).toList
  have len : out.length = (emit.output t).length := by simp [out,Input.toList]
  have atBit (i : ℕ) (h : i < out.length) : out[i] = ((emit.bitQuery.eval t i).testBit 0) := by
    simp [out,Input.toList,Transducer.output]
  have loop (i k : ℕ) (h : i+k = out.length) :
      SourceRuns step resume (answer emit t) (.scan i k) (out.drop i) := by
    induction k generalizing i with
    | zero =>
      rw [List.drop_eq_nil_of_le (by omega)]
      exact .continue rfl (.done rfl)
    | succ k ih =>
      have bound : i < out.length := by omega
      rw [List.drop_eq_getElem_cons bound,atBit i bound]
      have queryEq : answer emit t (.bit i) = some (emit.bitQuery.eval t i) := by
        have less : i < max 1 (emit.output t).length := by
          rw [← len]
          exact bound.trans_le (le_max_right ..)
        exact ite_eq_left less
      exact .ask (next := .bit i k 0) rfl queryEq (.emit rfl (ih (i+1) (by omega)))
  have count : (emit.lengthQuery.eval t 0) = out.length := len.symm
  refine SourceRuns.ask (step := step) (resume := resume) (next := .length) (r := .length)
    (value := out.length) rfl ?_ ?_
  · have nz : 0 < max 1 (emit.output t).length := Nat.zero_lt_one.trans_le (le_max_left ..)
    change (if 0 < max 1 (emit.output t).length then some (emit.lengthQuery.eval t 0) else none) = _
    rw [ite_eq_left nz,count]
  · change SourceRuns step resume (answer emit t) (.scan 0 out.length) out
    simpa only [List.drop_zero] using loop 0 out.length (Nat.zero_add _)

theorem emits {cap : ℕ} {S : Type} (enough : 2 ≤ cap) (emit : Transducer)
    {write : S → Option (Option Bool × S)} {a z : S} {out : List Bool}
    (trace : ByteJoin.Writes write a out z) (finish : write z = none)
    (len : Fin cap) (lenExact : len.val = out.length)
    (fits : (out.length+2)^(max (transducerDegree emit) emit.lengthQuery.outputDegree) < cap) :
    let h := handler enough emit write a len
    ∃ last : Control,
      Runs (tick step resume h) (.ready .start) (emit.output (Input.ofList out)).toList (.ready last) ∧
        tick step resume h (.ready last) = none := by
  obtain ⟨last,h,run⟩ := (control_exact emit (Input.ofList out)).lower
    (handler_exact enough emit trace finish len lenExact fits)
  exact ⟨last,run,by simp [tick,h]⟩

end DepthReduction.Uniform.ExitCompile.ReplayEmit
