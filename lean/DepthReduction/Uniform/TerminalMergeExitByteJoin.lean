module

public import DepthReduction.Uniform.TerminalMergeTransferExecutor

/-! # Join three native clock streams without buffering them

The source streams use the same physical numbering. Each component's
local width and clock-count header is discarded and the common header
is written once. A live state holds one component, the remaining header
length, or a counter for writing the common header.
-/

@[expose] public section

namespace DepthReduction.Uniform.ExitCompile.ByteJoin

open CircuitCode TransferExecutor

/-- A finished byte stream can be followed by a second write stepper.
The pending prefix count applies only to actual output bits. -/
inductive State (A B : Type) where
  | first (skip : ℕ) (s : A)
  | second (skip : ℕ) (s : B)

def dropBit (skip : ℕ) (bit : Option Bool) : Option Bool × ℕ :=
  match skip, bit with
  | k+1, some _ => (none,k)
  | _, _ => (bit,skip)

def next {A B : Type} (a : A → Option (Option Bool × A)) (b : B → Option (Option Bool × B))
    (start : B) (skipB : ℕ) : State A B → Option (Option Bool × State A B)
  | .first skip s =>
    match a s with
    | none => some (none,.second skipB start)
    | some (bit,new) =>
      let fb := dropBit skip bit
      some (fb.1,.first fb.2 new)
  | .second skip s =>
    (b s).map fun (bit,new) =>
      let fb := dropBit skip bit
      (fb.1,.second fb.2 new)

-- The labels of these traces are proof objects. Neither component
-- receives the previous outputs as part of its machine state.
inductive Writes {S : Type} (tick : S → Option (Option Bool × S)) : S → List Bool → S → Prop where
  | stop (s : S) : Writes tick s [] s
  | more {s a b : S} {out : List Bool} {bit : Option Bool} :
      tick s = some (bit,a) → Writes tick a out b → Writes tick s (bit.toList++out) b

theorem Writes.ofRuns {S Q : Type} {tick : TransferExecutor.State S Q → Option
      (Option Bool × TransferExecutor.State S Q)} {u v out} (trace : Runs tick u out v) :
    Writes tick u out v := by
  induction trace with
  | refl => exact .stop _
  | more h _ tail => exact .more h tail

theorem Writes.append {S : Type} {t : S → Option (Option Bool × S)}
    {a b c : S} {u v : List Bool} (x : Writes t a u b) (y : Writes t b v c) :
    Writes t a (u++v) c := by
  induction x with
  | stop => exact y
  | more h _ tail => rw [List.append_assoc]; exact .more h (tail y)

theorem first_writes {A B : Type} (a : A → Option (Option Bool × A))
    (b : B → Option (Option Bool × B)) (start : B) (skipB : ℕ)
    {s t : A} {out : List Bool} (trace : Writes a s out t) (skip : ℕ) :
    Writes (next a b start skipB) (.first skip s) (out.drop skip) (.first (skip-out.length) t) := by
  induction trace generalizing skip with
  | stop cur =>
    simpa only [List.drop_nil,List.length_nil,Nat.sub_zero] using
      Writes.stop (tick := next a b start skipB) (State.first skip cur)
  | @more cur target last suffix bit h _ ih =>
    cases bit with
    | none =>
      have move : next a b start skipB (.first skip cur) = some (none,.first skip target) := by
        simp only [next,h]
        cases skip <;> rfl
      simpa only [Option.toList,List.nil_append] using Writes.more move (ih skip)
    | some value =>
      cases skip with
      | zero =>
        have move : next a b start skipB (.first 0 cur) = some (some value,.first 0 target) := by
          simp only [next,h,dropBit]
        simpa only [Option.toList,List.singleton_append,List.drop_zero,Nat.zero_sub] using
          Writes.more move (ih 0)
      | succ count =>
        have move : next a b start skipB (.first (count+1) cur) = some (none,.first count target) := by
          simp only [next,h,dropBit]
        simpa only [Option.toList,List.singleton_append,List.drop_succ_cons,List.length_cons,
          Nat.succ_sub_succ_eq_sub,List.nil_append] using Writes.more move (ih count)

theorem second_writes {A B : Type} (a : A → Option (Option Bool × A))
    (b : B → Option (Option Bool × B)) (start : B) (skipB : ℕ)
    {s t : B} {out : List Bool} (trace : Writes b s out t) (skip : ℕ) :
    Writes (next a b start skipB) (.second skip s) (out.drop skip) (.second (skip-out.length) t) := by
  induction trace generalizing skip with
  | stop cur =>
    simpa only [List.drop_nil,List.length_nil,Nat.sub_zero] using
      Writes.stop (tick := next a b start skipB) (State.second skip cur)
  | @more cur target last suffix bit h _ ih =>
    cases bit with
    | none =>
      have move : next a b start skipB (.second skip cur) = some (none,.second skip target) := by
        simp only [next,h,Option.map_some]
        cases skip <;> rfl
      simpa only [Option.toList,List.nil_append] using Writes.more move (ih skip)
    | some value =>
      cases skip with
      | zero =>
        have move : next a b start skipB (.second 0 cur) = some (some value,.second 0 target) := by
          simp only [next,h,Option.map_some,dropBit]
        simpa only [Option.toList,List.singleton_append,List.drop_zero,Nat.zero_sub] using
          Writes.more move (ih 0)
      | succ count =>
        have move : next a b start skipB (.second (count+1) cur) = some (none,.second count target) := by
          simp only [next,h,Option.map_some,dropBit]
        simpa only [Option.toList,List.singleton_append,List.drop_succ_cons,List.length_cons,
          Nat.succ_sub_succ_eq_sub,List.nil_append] using Writes.more move (ih count)

theorem joined {A B : Type} (a : A → Option (Option Bool × A))
    (b : B → Option (Option Bool × B)) {a₀ a₁ : A} {b₀ b₁ : B} {u v : List Bool}
    (hu : Writes a a₀ u a₁) (done : a a₁ = none) (hv : Writes b b₀ v b₁)
    (skipA skipB : ℕ) :
    Writes (next a b b₀ skipB) (.first skipA a₀)
      (u.drop skipA ++ v.drop skipB) (.second (skipB-v.length) b₁) :=
  (first_writes a b b₀ skipB hu skipA).append
    (.more (bit := none) (by simp only [next,done]) (second_writes a b b₀ skipB hv skipB))

theorem joined_done {A B : Type} (a : A → Option (Option Bool × A))
    (b : B → Option (Option Bool × B)) (b₀ b₁ : B) (skip skipB : ℕ) (done : b b₁ = none) :
    next a b b₀ skipB (.second skip b₁) = none := by simp only [next,done,Option.map_none]

def header (w d : ℕ) := putNat w ++ putNat d

def payload (p : CircuitCode) := p.clocks.flatMap (putList putGate)

theorem bits_header_payload (p : CircuitCode) : p.bits = header p.width p.clocks.length ++ payload p := by
  simp only [bits,putList,header,payload,List.append_assoc]

theorem payload_drop (p : CircuitCode) :
    p.bits.drop (header p.width p.clocks.length).length = payload p := by
  rw [bits_header_payload,List.drop_left]

/-- Write a shared width and depth before starting the payload writer. -/
inductive HeaderState (S : Type) where
  | width (remaining : ℕ)
  | depth (remaining : ℕ)
  | payload (state : S)

def withHeaderStep {S : Type} (depth : ℕ) (write : S → Option (Option Bool × S)) (start : S) :
    HeaderState S → Option (Option Bool × HeaderState S)
  | .width 0 => some (some false,.depth depth)
  | .width (k+1) => some (some true,.width k)
  | .depth 0 => some (some false,.payload start)
  | .depth (k+1) => some (some true,.depth k)
  | .payload s => (write s).map fun (bit,next) => (bit,.payload next)

private theorem emitWidth {S : Type} (depth : ℕ) (write : S → Option (Option Bool × S))
    (start : S) (width : ℕ) : Writes (withHeaderStep depth write start) (.width width) (putNat width) (.depth depth) := by
  induction width with
  | zero => exact .more (bit := some false) rfl (.stop (HeaderState.depth (S := S) depth))
  | succ k ih =>
    rw [putNat,List.replicate_succ,List.cons_append]
    exact .more (bit := some true) rfl ih

private theorem emitDepth {S : Type} (depth : ℕ) (write : S → Option (Option Bool × S))
    (start : S) (remaining : ℕ) :
    Writes (withHeaderStep depth write start) (.depth remaining) (putNat remaining) (.payload start) := by
  induction remaining with
  | zero => exact .more (bit := some false) rfl (.stop (HeaderState.payload start))
  | succ k ih =>
    rw [putNat,List.replicate_succ,List.cons_append]
    exact .more (bit := some true) rfl ih

private theorem emitPayload {S : Type} (depth : ℕ) (write : S → Option (Option Bool × S))
    (start : S) {a b : S} {out : List Bool} (run : Writes write a out b) :
    Writes (withHeaderStep depth write start) (.payload a) out (.payload b) := by
  induction run with
  | stop => exact .stop _
  | more h _ tail => exact .more (by simp only [withHeaderStep,h,Option.map_some]) tail

theorem withHeader_writes {S : Type} (w d : ℕ) (write : S → Option (Option Bool × S))
    {a b : S} {out : List Bool} (run : Writes write a out b) :
    Writes (withHeaderStep d write a) (.width w) (header w d ++ out) (.payload b) :=
  ((emitWidth d write a w).append (emitDepth d write a d)).append (emitPayload d write a run)

theorem withHeader_done {S : Type} (d : ℕ) (write : S → Option (Option Bool × S))
    (a b : S) (done : write b = none) : withHeaderStep d write a (.payload b) = none := by
  simp only [withHeaderStep,done,Option.map_none]

end DepthReduction.Uniform.ExitCompile.ByteJoin
