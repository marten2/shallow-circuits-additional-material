module

public import DepthReduction.Uniform.TerminalMergeExitByteJoin
public import DepthReduction.Uniform.TerminalMergeRuntimeGlobalExitAxis

/-! # Read the source width and axis count before starting the exit writer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.ExitStart

open Circuit CircuitCode TransferExecutor
open DepthReduction.Uniform.ExitCompile.ByteJoin (Writes)

set_option backward.isDefEq.respectTransparency false

/-- The state holds one active reader or writer. After the width request,
only the returned scalar is kept while counting the axes. -/
inductive State (A B : Type) (S : ℕ → ℕ → Type) where
  | start
  | width (reader : A)
  | count (width : ℕ) (reader : B)
  | write (width count : ℕ) (writer : S width count)

variable {A B R Q : Type} {S : ℕ → ℕ → Type}
    (width : Handler R A) (count : Handler Q B) (wr : R) (cr : Q)
    (write : ∀ w n, S w n → Option (Option Bool × S w n)) (begin : ∀ w n, S w n)

/-- The first two calls produce no bytes. The writer is initialized with
the computed width and axis count. -/
def tick : State A B S → Option (Option Bool × State A B S)
  | .start => some (none,.width (width.start wr))
  | .width reader => match width.step reader with
    | .continue next => some (none,.width next)
    | .return w => some (none,.count w (count.start cr))
    | .stuck => none
  | .count w reader => match count.step reader with
    | .continue next => some (none,.count w next)
    | .return n => some (none,.write w n (begin w n))
    | .stuck => none
  | .write w n writer => (write w n writer).map (fun (b,s) => (b,.write w n s))

private theorem count_trace {r : B} {w n : ℕ} (read : CallRuns count.step r n) :
    Writes (tick width count wr cr write begin) (.count w r) [] (.write w n (begin w n)) := by
  induction read with
  | ret h => exact .more (bit := none) (by simp only [tick,h]) (.stop _)
  | more h _ tail => exact .more (bit := none) (by simp only [tick,h]) tail

private theorem width_trace {r : A} {w n : ℕ} (a : CallRuns width.step r w)
    (b : CallRuns count.step (count.start cr) n) :
    Writes (tick width count wr cr write begin) (.width r) [] (.write w n (begin w n)) := by
  induction a with
  | ret h => exact .more (bit := none) (by simp only [tick,h]) (count_trace width count wr cr write begin b)
  | more h _ tail => exact .more (bit := none) (by simp only [tick,h]) tail

/-- Exact, silent initialization from the two scalar subroutine traces. -/
theorem starts {w n : ℕ} (a : CallRuns width.step (width.start wr) w)
    (b : CallRuns count.step (count.start cr) n) :
    Writes (tick width count wr cr write begin) .start [] (.write w n (begin w n)) :=
  .more (bit := none) rfl (width_trace width count wr cr write begin a b)

private theorem write_trace {w n : ℕ} {a z : S w n} {bytes : List Bool}
    (trace : Writes (write w n) a bytes z) :
    Writes (tick width count wr cr write begin) (.write w n a) bytes (.write w n z) := by
  induction trace with
  | stop => exact .stop _
  | more h _ tail => exact .more (by simp only [tick,h,Option.map_some]) tail

/-- Extending an already-verified writer by the two source queries preserves
its exact output and final state. -/
theorem writes_exact {w n : ℕ} (a : CallRuns width.step (width.start wr) w)
    (b : CallRuns count.step (count.start cr) n) {z : S w n} {bytes : List Bool}
    (trace : Writes (write w n) (begin w n) bytes z) :
    Writes (tick width count wr cr write begin) .start bytes (.write w n z) :=
  (starts width count wr cr write begin a b).append (write_trace width count wr cr write begin trace)

/-- The ordinary source fills both scalars using the actual collected width
and routed global axis readers. -/
noncomputable def ordinaryTick (C E j k : ℕ) (root : Input)
    (write : ∀ w n, S w n → Option (Option Bool × S w n)) (begin : ∀ w n, S w n) :=
  tick (RuntimeAddress.handler C E j root) (GlobalExitAxis.ordinaryHandler C E j k root) (.width k) .count write begin

/-- Instantiate any writer with source-derived dimensions. No numeric width
or axis count is supplied to the production initial state. -/
theorem ordinaryWrites_of_fits (C E j : ℕ) {live : ℕ} (p : Program (Fin live))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (k : ℕ) (valid : k ≤ j+1) :
    let root := Input.ofList (encode p).bits
    let w := ordinaryCollectedDenseWidth p ord k
    let n := (RuntimeExit.blocks (GlobalExitAxis.ordinaryRows p ord k) k).length
    ∀ (write : ∀ w n, S w n → Option (Option Bool × S w n)) (begin : ∀ w n, S w n)
      (z : S w n) (bytes : List Bool),
      Writes (write w n) (begin w n) bytes z →
        Writes (ordinaryTick C E j k root write begin) .start bytes (.write w n z) := by
  intro root w n write begin z bytes trace
  have hw := (RuntimeAddress.ordinaryHandler_exact_of_fits C E j p ord fits k valid).1
  have hn := GlobalExitAxis.ordinaryHandler_realizes_of_fits C E j p ord fits k valid .count n rfl
  exact writes_exact _ _ _ _ _ _ hw hn trace

end DepthReduction.Uniform.TerminalMergeReceiver.ExitStart
