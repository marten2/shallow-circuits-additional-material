module

public import DepthReduction.Uniform.InversePaddedNativeDecoded
public import DepthReduction.Uniform.TerminalMergeExitReplayEmit
public import DepthReduction.Uniform.TerminalNamedBankEmitPipeline

/-! # Write the matched native cleanup from the forward source writer

The inverse scanner receives the forward circuit as an implicit tape.
It replays the original source writer for individual bits. The forward
writer's measured byte count is a setup word, and no circuit description
is retained as input advice.
-/

@[expose] public section

namespace DepthReduction.Uniform.CollectedInverseEmit

open Circuit CircuitCode TransferExecutor VirtualOperand.Local
open ExitCompile
open TerminalNamedBankEmit (preserveTape preserveTape_run)

/-- Read the native width and reversed clocks from the virtual tape. -/
def emitter : Transducer :=
  InversePaddedNative.emit preserveTape (TerminalMergeReceiver.declaredCircuitWidth preserveTape)

def addressDegree : ℕ := max (transducerDegree emitter) emitter.lengthQuery.outputDegree

def capacity (len : ℕ) : ℕ := (len+2)^(addressDegree+1)

theorem capacity_room (len : ℕ) : len+2 ≤ capacity len :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem capacity_bits (len : ℕ) : Nat.clog 2 (capacity len) ≤
    (addressDegree+1)*Nat.clog 2 (len+2) := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem enough (len : ℕ) : 2 ≤ capacity len := (by omega : 2 ≤ len+2).trans (capacity_room len)

abbrev InverseState (S : Type) (len : ℕ) :=
  TransferExecutor.State ReplayEmit.Control (ReplayEmit.Reader (capacity len) emitter (enough len) S)

/-- The measured source length fixes the bounded state type, and no bit
of the forward circuit is a controller parameter. -/
def runTick {S : Type} (write : S → Option (Option Bool × S)) (start : S) (len : ℕ) :
    InverseState S len → Option (Option Bool × InverseState S len) :=
  let lenWord : Fin (capacity len) := ⟨len, (by omega : len < len+2).trans_le (capacity_room len)⟩
  tick ReplayEmit.step ReplayEmit.resume (ReplayEmit.handler (enough len) emitter write start lenWord)

/-- The emitted inverse decodes on exactly the original physical width.
The parser may have accepted duplicate targets in a native fanout row. -/
theorem emits_of_length {S : Type} (write : S → Option (Option Bool × S))
    {start last : S} {out : List Bool} (trace : ByteJoin.Writes write start out last) (finish : write last = none)
    (len : ℕ) (measured : len = out.length) {w : ℕ} (p : Program (Fin w)) (valid : read out = some ⟨w,p⟩) :
    ∃ (bytes : List Bool) (ret : ReplayEmit.Control),
      Runs (runTick write start len) (.ready .start) bytes (.ready ret) ∧
      runTick write start len (.ready ret) = none ∧
      read bytes = some ⟨w,InversePaddedNative.program p⟩ ∧
      depth (InversePaddedNative.program p) = 4*depth p ∧
      ∀ ψ, run (InversePaddedNative.program p) (run p ψ) = ψ := by
  let lenWord : Fin (capacity len) := ⟨len, (by omega : len < len+2).trans_le (capacity_room len)⟩
  have capFits : (out.length+2)^addressDegree < capacity len := by
    change (out.length+2)^addressDegree < (len+2)^(addressDegree+1)
    rw [← measured]
    exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  obtain ⟨ret,run,done⟩ := ReplayEmit.emits (enough len) emitter trace finish lenWord measured capFits
  refine ⟨(emitter.output (Input.ofList out)).toList,ret,run,done,?_,InversePaddedNative.program_depth _,
    InversePaddedNative.program_cancel _⟩
  apply InversePaddedNative.emit_read_of_read preserveTape (Input.ofList out) p
  rwa [preserveTape_run,Input.toList_ofList]


/-- Measurement stores one cursor and discards every forward payload bit.
The second phase restarts the same writer whenever it needs one bit. -/
inductive MeasuredState (S : Type) where
  | measure (length : ℕ) (state : S)
  | write (length : ℕ) (state : InverseState S length)

def measuredTick {S : Type} (write : S → Option (Option Bool × S)) (start : S) :
    MeasuredState S → Option (Option Bool × MeasuredState S)
  | .measure n s =>
    match write s with
    | none => some (none,.write n (.ready .start))
    | some (bit,next) => some (none,.measure (n+bit.toList.length) next)
  | .write n s => (runTick write start n s).map fun (bit,next) => (bit,.write n next)

private theorem measure_exact {S : Type} (write : S → Option (Option Bool × S)) (start : S)
    {a b : S} {out : List Bool} (trace : ByteJoin.Writes write a out b) (n : ℕ) :
    ByteJoin.Writes (measuredTick write start) (.measure n a) [] (.measure (n+out.length) b) := by
  induction trace generalizing n with
  | stop s => exact .stop _
  | @more cur next last tail bit h _ ih =>
    rw [List.length_append,← Nat.add_assoc]
    exact ByteJoin.Writes.more (bit := none) (by simp only [measuredTick,h]) (ih _)

private theorem lift_inverse {S : Type} (write : S → Option (Option Bool × S)) (start : S) (len : ℕ)
    {a b : InverseState S len} {out : List Bool} (trace : Runs (runTick write start len) a out b) :
    ByteJoin.Writes (measuredTick write start) (.write len a) out (.write len b) := by
  induction trace with
  | refl => exact .stop _
  | more h _ tail => exact .more (by simp only [measuredTick,h,Option.map_some]) tail

/-- Replay the original writer, measure its output, and emit the native
inverse with the same wire layout. Only the original source writer is a
machine parameter. -/
theorem emits {S : Type} (write : S → Option (Option Bool × S))
    {start last : S} {out : List Bool} (trace : ByteJoin.Writes write start out last) (finish : write last = none)
    {w : ℕ} (p : Program (Fin w)) (valid : read out = some ⟨w,p⟩) :
    ∃ (bytes : List Bool) (ret : MeasuredState S),
      ByteJoin.Writes (measuredTick write start) (.measure 0 start) bytes ret ∧
      measuredTick write start ret = none ∧
      read bytes = some ⟨w,InversePaddedNative.program p⟩ ∧
      depth (InversePaddedNative.program p) = 4*depth p ∧
      ∀ ψ, run (InversePaddedNative.program p) (run p ψ) = ψ := by
  obtain ⟨bytes,ret,run,done,decode,depth,action⟩ := emits_of_length write trace finish out.length rfl p valid
  refine ⟨bytes,.write out.length (.ready ret),?_,?_,decode,depth,action⟩
  · have measure := measure_exact write start trace 0
    simp only [Nat.zero_add] at measure
    exact measure.append (ByteJoin.Writes.more (bit := none) (by simp only [measuredTick,finish])
      (lift_inverse write start out.length run))
  · simp only [measuredTick,done,Option.map_none]

end DepthReduction.Uniform.CollectedInverseEmit
