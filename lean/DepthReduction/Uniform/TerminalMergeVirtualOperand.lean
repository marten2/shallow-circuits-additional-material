module

public import DepthReduction.Uniform.TerminalMergeCompactRun

/-! # A bounded stack for reading successive virtual operands

A local runner uses a fixed finite register file and suspends at one tape
read. The outer driver replaces that read with a request at the preceding
level. Only a register file is saved, never a tape or a callable continuation.
-/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand

/-- The original query position is a bounded work word. A length query
needs no dynamic position. -/
inductive Request (cap : ℕ) where
  | length
  | bit (index : Fin cap)

abbrev Registers (slots cap : ℕ) := Fin slots → Fin cap

inductive Event (slots cap : ℕ) where
  | internal (next : Registers slots cap)
  | read (index : Fin cap) (resume : Registers slots cap)
  | done (value : Fin cap)

/-- The fixed local instruction tables. An implementation of these tables
must separately establish its own step cost and its query semantics. -/
structure LocalMachine (slots cap : ℕ) where
  start : Fin cap → Request cap → Registers slots cap
  step : Registers slots cap → Event slots cap
  answer : Registers slots cap → Bool → Registers slots cap

inductive LocalRuns {slots cap : ℕ} (m : LocalMachine slots cap) (t : Input) :
    Registers slots cap → Fin cap → Prop where
  | done {s value} : m.step s = .done value → LocalRuns m t s value
  | internal {s next value} : m.step s = .internal next → LocalRuns m t next value → LocalRuns m t s value
  | read {s i resume value} : m.step s = .read i resume →
      LocalRuns m t (m.answer resume (t.read i.val)) value → LocalRuns m t s value

/-- Pure semantics, used only in the refinement statements. The driver
never holds a value of this type at any level except its original input. -/
def tape (m : Transducer) (t : Input) : ℕ → Input
  | 0 => t
  | j+1 => m.output (tape m t j)

def answerAt {cap : ℕ} (t : Input) : Request cap → ℕ
  | .length => t.length
  | .bit i => (t.read i.val).toNat

inductive Task (slots cap : ℕ) where
  | request (r : Request cap)
  | local (regs : Registers slots cap)
  | answered (value : Fin cap)

/-- The invariant charges a saved register file at every pending tape
request. A descending request replaces the current frame. -/
structure State (slots cap rounds : ℕ) where
  level : ℕ
  task : Task slots cap
  saved : List (Registers slots cap)
  bounded : level + saved.length ≤ rounds

variable {slots cap rounds : ℕ}

def State.initial (level : ℕ) (fits : level ≤ rounds) (r : Request cap) : State slots cap rounds :=
  ⟨level,.request r,[],by simpa using fits⟩

/-- A cache includes one bounded tape-length word for each level. The
semantic agreement predicate is separate from the machine state. -/
abbrev Lengths (cap rounds : ℕ) := Fin (rounds+1) → Fin cap

def Lengths.at (cache : Lengths cap rounds) (j : ℕ) (hj : j ≤ rounds) : Fin cap :=
  cache ⟨j,Nat.lt_succ_of_le hj⟩

def boolWord (h : 2 ≤ cap) (b : Bool) : Fin cap := ⟨b.toNat,(Bool.toNat_le b).trans_lt (by omega)⟩

def zeroWord (h : 2 ≤ cap) : Fin cap := ⟨0,by omega⟩

def outOfBounds (len : Fin cap) : Request cap → Bool
  | .length => false
  | .bit i => decide (len.val ≤ i.val)

/-- Only one local instruction, descent, or return is executed. A
snapshot of the output is absent from both the inputs and the state. -/
def step (m : LocalMachine slots cap) (enough : 2 ≤ cap) (root : Input) (cache : Lengths cap rounds)
    (s : State slots cap rounds) : Option (State slots cap rounds) :=
  match s with
  | ⟨j,.request r,stack,fit⟩ =>
    let bound : j ≤ rounds := by omega
    let len := cache.at j bound
    if outOfBounds len r then some ⟨j,.answered (zeroWord enough),stack,fit⟩ else
      match h : j with
      | 0 => some ⟨0,.answered (match r with
          | .length => ⟨root.length % cap,Nat.mod_lt _ (by omega)⟩
          | .bit i => boolWord enough (root.read i.val)),stack,by omega⟩
      | k+1 => some ⟨k+1,.local (m.start (cache.at k (by omega)) r),stack,by omega⟩
  | ⟨j,.local registers,stack,fit⟩ =>
    match m.step registers with
    | .internal next => some ⟨j,.local next,stack,fit⟩
    | .done value => some ⟨j,.answered value,stack,fit⟩
    | .read index resume =>
      match h : j with
      | 0 => none
      | k+1 => some ⟨k,.request (.bit index),resume::stack,by simp; omega⟩
  | ⟨j,.answered value,[],_⟩ => none
  | ⟨j,.answered value,resume::stack,fit⟩ =>
    some ⟨j+1,.local (m.answer resume (value.val.testBit 0)),stack,by simp at fit; omega⟩

/-- Run traces are propositions containing the time witness. The machine
uses no fuel counter. -/
inductive Reachable (next : State slots cap rounds → Option (State slots cap rounds)) :
    State slots cap rounds → State slots cap rounds → Prop where
  | refl (s) : Reachable next s s
  | more {a b c} : next a = some b → Reachable next b c → Reachable next a c

theorem Reachable.trans {next : State slots cap rounds → Option (State slots cap rounds)}
    {a b c} (ab : Reachable next a b) (bc : Reachable next b c) : Reachable next a c := by
  induction ab with
  | refl => exact bc
  | more h _ ih => exact .more h (ih bc)

/-- The local program needs only its direct input length and answers to
individual bit requests. It must terminate when its output word fits. -/
def LocalMachine.Realizes (m : LocalMachine slots cap) (emit : Transducer) (supports : Input → Prop) : Prop :=
  ∀ (input : Input) (len : Fin cap) (r : Request cap), len.val = input.length → supports input →
    answerAt (emit.output input) r < cap →
    (∀ i, r = .bit i → i.val < (emit.output input).length) →
    ∃ value : Fin cap, LocalRuns m input (m.start len r) value ∧ value.val = answerAt (emit.output input) r

private theorem liftLocalRuns (m : LocalMachine slots cap) (enough : 2 ≤ cap) (root : Input)
    (cache : Lengths cap rounds) (input : Input) (j : ℕ) (stack : List (Registers slots cap))
    (fits : j+1+stack.length ≤ rounds)
    (readChild : ∀ (i : Fin cap) (resume : Registers slots cap),
      ∃ (value : Fin cap), value.val = (input.read i.val).toNat ∧
        Reachable (step m enough root cache)
          ⟨j,.request (.bit i),resume::stack,by simp; omega⟩
          ⟨j,.answered value,resume::stack,by simp; omega⟩)
    {start : Registers slots cap} {value : Fin cap} (run : LocalRuns m input start value) :
    Reachable (step m enough root cache) ⟨j+1,.local start,stack,fits⟩ ⟨j+1,.answered value,stack,fits⟩ := by
  induction run with
  | done done => exact .more (by simp [step,done]) (.refl _)
  | internal tick _ tail => exact .more (by simp [step,tick]) tail
  | @read s i resume v request tail ih =>
    obtain ⟨child,exactChild,traceChild⟩ := readChild i resume
    have bit : child.val.testBit 0 = input.read i.val := by rw [exactChild]; cases input.read i.val <;> rfl
    apply Reachable.more (show step m enough root cache ⟨j+1,.local s,stack,fits⟩ =
      some ⟨j,.request (.bit i),resume::stack,by simp; omega⟩ by simp [step,request])
    apply traceChild.trans
    exact .more (by simp [step,bit]) ih

/-- The known prefix of cached lengths. A length request at the next
level only reads this prefix, so it can also compute the next entry. -/
def ValidBelow (cache : Lengths cap rounds) (emit : Transducer) (root : Input) (j : ℕ) : Prop :=
  ∀ k (bound : k ≤ rounds), k < j → (cache.at k bound).val = (tape emit root k).length

theorem request_exact (m : LocalMachine slots cap) (emit : Transducer) (supports : Input → Prop)
    (implements : m.Realizes emit supports)
    (enough : 2 ≤ cap) (root : Input) (cache : Lengths cap rounds)
    (j : ℕ) (stack : List (Registers slots cap)) (fit : j+stack.length ≤ rounds)
    (r : Request cap) (valueFits : answerAt (tape emit root j) r < cap)
    (prior : ValidBelow cache emit root j)
    (supported : ∀ k < j, supports (tape emit root k))
    (ready : ∀ i, r = .bit i → (cache.at j (by omega)).val = (tape emit root j).length) :
    ∃ value : Fin cap, value.val = answerAt (tape emit root j) r ∧
      Reachable (step m enough root cache) ⟨j,.request r,stack,fit⟩ ⟨j,.answered value,stack,fit⟩ := by
  have jBound : j ≤ rounds := by omega
  by_cases outside : outOfBounds (cache.at j jBound) r = true
  · have zero : answerAt (tape emit root j) r = 0 := by
      cases r with
      | length => simp [outOfBounds] at outside
      | bit i =>
        simp [answerAt,Input.read,Nat.not_lt_of_ge (ready i rfl ▸ of_decide_eq_true outside)]
    exact ⟨zeroWord enough,zero.symm,.more (by simp [step,outside]) (.refl _)⟩
  have inside : ∀ i, r = .bit i → i.val < (tape emit root j).length := by
    intro i h
    subst r
    simpa [outOfBounds,ready i rfl,not_le] using outside
  revert stack r
  induction j with
  | zero =>
    intro stack fit r valueFits ready outside inside
    cases r with
    | length =>
      let v : Fin cap := ⟨root.length,valueFits⟩
      exact ⟨v,rfl,.more (by simp [step,outOfBounds,v,Nat.mod_eq_of_lt v.isLt]) (.refl _)⟩
    | bit i => exact ⟨boolWord enough (root.read i.val),rfl,.more (by simp [step,outside]) (.refl _)⟩
  | succ j ih =>
    intro stack fit r valueFits ready outside inside
    let prev := tape emit root j
    have jFit : j ≤ rounds := by omega
    obtain ⟨value,run,exactValue⟩ := implements prev (cache.at j jFit) r (prior j jFit (by omega)) (supported j (by omega)) valueFits inside
    refine ⟨value,exactValue,Reachable.more (b := ⟨j+1,.local (m.start (cache.at j jFit) r),stack,fit⟩)
      (by simp [step,outside]) ?_⟩
    apply liftLocalRuns m enough root cache prev j stack fit _ run
    intro i resume
    have childFit : j+(resume::stack).length ≤ rounds := by simp; omega
    have childValue : answerAt prev (.bit i) < cap := (Bool.toNat_le _).trans_lt (by omega)
    have childPrior : ValidBelow cache emit root j := fun k b h => prior k b (by omega)
    have childReady (u : Fin cap) (_ : Request.bit i = .bit u) :
        (cache.at j jFit).val = prev.length := prior j jFit (by omega)
    by_cases childOutside : outOfBounds (cache.at j jFit) (.bit i) = true
    · have off : prev.length ≤ i.val := by simpa [outOfBounds,childReady i rfl] using childOutside
      refine ⟨zeroWord enough,?_,.more (by simp [step,childOutside]) (.refl _)⟩
      simp [zeroWord,Input.read,Nat.not_lt_of_ge off]
    · have childInside (u : Fin cap) (same : Request.bit i = .bit u) : u.val < prev.length := by
        cases same
        simpa [outOfBounds,childReady i rfl,not_le] using childOutside
      exact ih childPrior (fun k h => supported k (by omega)) jFit (resume::stack) childFit (.bit i) childValue childReady childOutside childInside

/-- Commit one completed length request to the fixed cache array. Each
entry is written once, from the original tape upwards. -/
def storeLength (cache : Lengths cap rounds) (j : Fin (rounds+1)) (v : Fin cap) : Lengths cap rounds :=
  Function.update cache j v

/-- The coordinator's state is the same packet as the bit evaluator.
During initialization the top-level request is always a length query. -/
structure Bootstrap (slots cap rounds : ℕ) where
  cache : Lengths cap rounds
  pending : State slots cap rounds

def Bootstrap.initial (enough : 2 ≤ cap) : Bootstrap slots cap rounds :=
  ⟨fun _ => zeroWord enough, .initial 0 (Nat.zero_le _) .length⟩

/-- One step of the initialization driver. The `Except.ok` branch is the
write of the last cached length, leaving only the cache array. -/
def Bootstrap.step (m : LocalMachine slots cap) (enough : 2 ≤ cap) (root : Input)
    (s : Bootstrap slots cap rounds) : Option (Except (Bootstrap slots cap rounds) (Lengths cap rounds)) :=
  match VirtualOperand.step m enough root s.cache s.pending with
  | some p => some (.error ⟨s.cache,p⟩)
  | none =>
    match s.pending with
    | ⟨j,.answered v,[],fits⟩ =>
      let cache := storeLength s.cache ⟨j,by omega⟩ v
      if more : j < rounds then some (.error ⟨cache,.initial (j+1) (by omega) .length⟩)
      else some (.ok cache)
    | _ => none

/-- Finite execution of the initialization coordinator. A cache is
observable only upon finishing its prefix scan. -/
inductive Bootstrap.Finishes (next : Bootstrap slots cap rounds → Option
    (Except (Bootstrap slots cap rounds) (Lengths cap rounds))) :
    Bootstrap slots cap rounds → Lengths cap rounds → Prop where
  | last {s cache} : next s = some (.ok cache) → Finishes next s cache
  | more {s s' cache} : next s = some (.error s') → Finishes next s' cache → Finishes next s cache

theorem Bootstrap.Finishes.lift (m : LocalMachine slots cap) (enough : 2 ≤ cap) (root : Input)
    {cache out : Lengths cap rounds} {a b : State slots cap rounds}
    (trace : Reachable (VirtualOperand.step m enough root cache) a b)
    (tail : Bootstrap.Finishes (Bootstrap.step m enough root) ⟨cache,b⟩ out) :
    Bootstrap.Finishes (Bootstrap.step m enough root) ⟨cache,a⟩ out := by
  induction trace with
  | refl => exact tail
  | more first _ ih => exact .more (by simp [Bootstrap.step,first]) (ih tail)

/-- Starting with the zero cache computes the sizes of all virtual tapes.
Neither the exact cache nor a per-round witness enters the algorithm. -/
theorem Bootstrap.exact (m : LocalMachine slots cap) (emit : Transducer) (supports : Input → Prop)
    (implements : m.Realizes emit supports)
    (enough : 2 ≤ cap) (root : Input) (sizes : ∀ j ≤ rounds, (tape emit root j).length < cap)
    (supported : ∀ j < rounds, supports (tape emit root j)) :
    ∃ cache : Lengths cap rounds,
      Bootstrap.Finishes (Bootstrap.step m enough root) (Bootstrap.initial enough) cache ∧
      ValidBelow cache emit root (rounds+1) := by
  suffices next : ∀ (remain : ℕ) (j : ℕ) (bound : j ≤ rounds) (cache : Lengths cap rounds),
      rounds-j = remain → ValidBelow cache emit root j →
      ∃ output : Lengths cap rounds, Bootstrap.Finishes (Bootstrap.step m enough root)
        ⟨cache,State.initial j bound .length⟩ output ∧ ValidBelow output emit root (rounds+1) by
    exact next rounds 0 (Nat.zero_le _) _ (Nat.sub_zero _) (by intro k _ h; omega)
  intro remain
  induction remain with
  | zero =>
    intro j bound cache hj prior
    have last : j = rounds := by omega
    obtain ⟨v,value,trace⟩ := request_exact m emit supports implements enough root cache j [] (by simpa using bound)
      .length (sizes j bound) prior (fun k h => supported k (h.trans_le bound)) (by intro i h; cases h)
    let nextCache := storeLength cache ⟨j,Nat.lt_succ_of_le bound⟩ v
    refine ⟨nextCache,Bootstrap.Finishes.lift m enough root trace (.last ?_),?_⟩
    · simp [Bootstrap.step,VirtualOperand.step,nextCache,show ¬ j < rounds by omega]
    · intro k fit has
      by_cases same : k = j
      · subst k
        simpa [Lengths.at,nextCache,storeLength,answerAt] using value
      · simpa [Lengths.at,nextCache,storeLength,show (⟨k,Nat.lt_succ_of_le fit⟩ : Fin (rounds+1)) ≠
          ⟨j,Nat.lt_succ_of_le bound⟩ from fun h => same (congrArg Fin.val h)] using prior k fit (by omega)
  | succ remain ih =>
    intro j bound cache hj prior
    have more : j < rounds := by omega
    obtain ⟨v,value,trace⟩ := request_exact m emit supports implements enough root cache j [] (by simpa using bound)
      .length (sizes j bound) prior (fun k h => supported k (h.trans_le bound)) (by intro i h; cases h)
    let nextCache := storeLength cache ⟨j,Nat.lt_succ_of_le bound⟩ v
    have valid : ValidBelow nextCache emit root (j+1) := by
      intro k fit has
      by_cases same : k = j
      · subst k
        simpa [Lengths.at,nextCache,storeLength,answerAt] using value
      · simpa [Lengths.at,nextCache,storeLength,show (⟨k,Nat.lt_succ_of_le fit⟩ : Fin (rounds+1)) ≠
          ⟨j,Nat.lt_succ_of_le bound⟩ from fun h => same (congrArg Fin.val h)] using prior k fit (by omega)
    obtain ⟨out,finish,spec⟩ := ih (j+1) (by omega) nextCache (by omega) valid
    refine ⟨out,Bootstrap.Finishes.lift m enough root trace (.more ?_ finish),spec⟩
    simp [Bootstrap.step,VirtualOperand.step,nextCache,more]

/-- These fixed-machine stack reads implement the same nested operands
as the former denotational composition, pointwise in the round index. -/
theorem compactRoundEmitter_tape (seed : Transducer) (root : Input) (round : ℕ) :
    (TerminalMergeReceiver.compactRoundEmitter seed round).output root =
      tape (TerminalMergeReceiver.rawCompactMergeSuccessor 12) (seed.output root) round := by
  induction round with
  | zero => rfl
  | succ r ih => simp only [TerminalMergeReceiver.compactRoundEmitter,Transducer.comp_output,tape,ih]

/-- Each suspended caller contains only the bounded local registers.
`level + saved.length` also reconstructs the original caller level. -/
theorem State.saved_le (s : State slots cap rounds) : s.saved.length ≤ rounds := by
  have h := s.bounded
  omega

/-- A bounded physical representation. Cached lengths occupy `rounds+1`
words. The packet adds the active registers and one register frame per
suspended caller, plus a two-bit task tag and numeric payload. -/
structure Packet (slots cap rounds : ℕ) where
  level : BitVec (Nat.clog 2 (rounds+1))
  stackLength : BitVec (Nat.clog 2 (rounds+1))
  taskTag : BitVec 2
  payload : BitVec (Nat.clog 2 cap)
  active : Fin slots → BitVec (Nat.clog 2 cap)
  stack : Fin rounds → Fin slots → BitVec (Nat.clog 2 cap)
  lengths : Fin (rounds+1) → BitVec (Nat.clog 2 cap)

def Packet.bits (slots cap rounds : ℕ) : ℕ :=
  2*Nat.clog 2 (rounds+1) + 2 + ((slots+1)*(rounds+1)+1)*Nat.clog 2 cap

def State.encode (enough : 2 ≤ cap) (c : Lengths cap rounds) (s : State slots cap rounds) : Packet slots cap rounds where
  level := encodeWord (⟨s.level,by have h := s.bounded; omega⟩ : Fin (rounds+1))
  stackLength := encodeWord (⟨s.saved.length,by have h := s.saved_le; omega⟩ : Fin (rounds+1))
  taskTag := match s.task with
    | .request .length => 0
    | .request (.bit _) => 1
    | .local _ => 2
    | .answered _ => 3
  payload := encodeWord (match s.task with
    | .request (.bit v) | .answered v => v
    | _ => zeroWord enough)
  active i := encodeWord (match s.task with | .local regs => regs i | _ => zeroWord enough)
  stack j i := encodeWord ((s.saved[j.val]?.getD (fun _ => zeroWord enough)) i)
  lengths j := encodeWord (c j)

/-- The storage charge is affine in the number of passes at a common
word capacity. No polynomial in the composed query's syntax is charged. -/
theorem Packet.bits_le (slots cap rounds scale exponent : ℕ) (capFit : cap ≤ (scale+2)^exponent) :
    Packet.bits slots cap rounds ≤ 2*Nat.clog 2 (rounds+1) + 2 +
      ((slots+1)*(rounds+1)+1)*exponent*Nat.clog 2 (scale+2) := by
  have word : Nat.clog 2 cap ≤ exponent*Nat.clog 2 (scale+2) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm exponent, Nat.pow_mul]
    exact capFit.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Packet.bits,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ word) _

end DepthReduction.Uniform.VirtualOperand
