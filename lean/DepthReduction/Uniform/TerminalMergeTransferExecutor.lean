module

public import DepthReduction.Uniform.TerminalMergePaddedPrefix

/-! # Write-only execution of scalar transfer schedules -/

@[expose] public section

namespace DepthReduction.Uniform.TransferExecutor

open CircuitCode

inductive Instruction (S R : Type) where
  | done
  | continue (next : S)
  | emit (bit : Bool) (next : S)
  | writeNat (value : ℕ) (next : S)
  | ask (request : R) (resume : S)

inductive Call (Q : Type) where
  | continue (next : Q)
  | return (value : ℕ)
  | stuck

/-- A subroutine stores only its current state. The outer caller needs
one explicit return state and never stores a function or output tape. -/
structure Handler (R Q : Type) where
  start : R → Q
  step : Q → Call Q

inductive State (S Q : Type) where
  | ready (src : S)
  | writing (left : ℕ) (next : S)
  | waiting (resume : S) (callee : Q)

variable {S R Q : Type}

def tick (step : S → Instruction S R) (resume : S → ℕ → S) (handler : Handler R Q) :
    State S Q → Option (Option Bool × State S Q)
  | .ready s =>
    match step s with
    | .done => none
    | .continue next => some (none,.ready next)
    | .emit bit next => some (some bit,.ready next)
    | .writeNat value next => some (none,.writing value next)
    | .ask request next => some (none,.waiting next (handler.start request))
  | .writing 0 next => some (some false,.ready next)
  | .writing (n+1) next => some (some true,.writing n next)
  | .waiting s q =>
    match handler.step q with
    | .stuck => none
    | .continue next => some (none,.waiting s next)
    | .return value => some (none,.ready (resume s value))

/-- Lists label proofs of finite traces. No evaluator state holds the
previously emitted bits. -/
inductive Runs (next : State S Q → Option (Option Bool × State S Q)) :
    State S Q → List Bool → State S Q → Prop where
  | refl (s : State S Q) : Runs next s [] s
  | more {a b c : State S Q} {bit : Option Bool} {tail : List Bool} :
      next a = some (bit,b) → Runs next b tail c → Runs next a (bit.toList ++ tail) c

theorem Runs.trans {next : State S Q → Option (Option Bool × State S Q)}
    {a b c : State S Q} {u v : List Bool} (ab : Runs next a u b) (bc : Runs next b v c) :
    Runs next a (u++v) c := by
  induction ab with
  | refl => exact bc
  | more h _ tail => rw [List.append_assoc]; exact .more h (tail bc)

theorem Runs.final_unique {next : State S Q → Option (Option Bool × State S Q)}
    {a b c : State S Q} {u v : List Bool} (ab : Runs next a u b) (bc : Runs next a v c)
    (bDone : next b = none) (cDone : next c = none) : u = v ∧ b = c := by
  induction ab generalizing c v with
  | refl =>
    cases bc with
    | refl => exact ⟨rfl,rfl⟩
    | more h _ => rw [bDone] at h; contradiction
  | more hab _ ih =>
    cases bc with
    | refl => rw [cDone] at hab; contradiction
    | more hac rest =>
      have agree := Option.some.inj (hab.symm.trans hac)
      obtain ⟨bit,whereAt⟩ := Prod.mk.inj agree
      subst_vars
      obtain ⟨rfl,rfl⟩ := ih rest bDone cDone
      exact ⟨rfl,rfl⟩

inductive CallRuns (next : Q → Call Q) : Q → ℕ → Prop where
  | ret {q : Q} {value : ℕ} : next q = .return value → CallRuns next q value
  | more {q r : Q} {value : ℕ} : next q = .continue r → CallRuns next r value → CallRuns next q value

def Handler.Realizes (handler : Handler R Q) (answer : R → Option ℕ) : Prop :=
  ∀ r value, answer r = some value → CallRuns handler.step (handler.start r) value

/-- A macro execution can use its denotational query answers. The
lowering theorem replaces them by traces of the supplied small-step
handler and replaces each unary field by single-bit writes. -/
inductive SourceRuns (step : S → Instruction S R) (resume : S → ℕ → S) (answer : R → Option ℕ) :
    S → List Bool → Prop where
  | done {s : S} : step s = .done → SourceRuns step resume answer s []
  | continue {s next : S} {out : List Bool} :
      step s = .continue next → SourceRuns step resume answer next out → SourceRuns step resume answer s out
  | emit {s next : S} {bit : Bool} {out : List Bool} :
      step s = .emit bit next → SourceRuns step resume answer next out →
        SourceRuns step resume answer s (bit :: out)
  | writeNat {s next : S} {value : ℕ} {out : List Bool} :
      step s = .writeNat value next → SourceRuns step resume answer next out →
        SourceRuns step resume answer s (putNat value ++ out)
  | ask {s next : S} {r : R} {value : ℕ} {out : List Bool} :
      step s = .ask r next → answer r = some value → SourceRuns step resume answer (resume next value) out →
        SourceRuns step resume answer s out

private theorem run_write (step : S → Instruction S R) (resume : S → ℕ → S) (handler : Handler R Q)
    (s : S) (value : ℕ) :
    Runs (tick step resume handler) (.writing value s) (putNat value) (.ready s) := by
  induction value with
  | zero => exact .more (a := .writing 0 s) (bit := some false) rfl (.refl (.ready s))
  | succ value ih => exact .more (a := .writing (value+1) s) (bit := some true) rfl ih

private theorem run_call (step : S → Instruction S R) (resume : S → ℕ → S) (handler : Handler R Q)
    (s : S) {q : Q} {value : ℕ} (h : CallRuns handler.step q value) :
    Runs (tick step resume handler) (.waiting s q) [] (.ready (resume s value)) := by
  induction h with
  | @ret q value h =>
    exact .more (a := .waiting s q) (bit := none) (by simp only [tick,h]) (.refl (.ready (resume s value)))
  | @more q r value h _ ih =>
    exact .more (a := .waiting s q) (bit := none) (by simp only [tick,h]) ih

theorem SourceRuns.lower {step : S → Instruction S R} {resume : S → ℕ → S} {answer : R → Option ℕ}
    {handler : Handler R Q} (handlerExact : handler.Realizes answer) {s : S} {out : List Bool}
    (run : SourceRuns step resume answer s out) :
    ∃ last : S, step last = .done ∧ Runs (tick step resume handler) (.ready s) out (.ready last) := by
  induction run with
  | done h => exact ⟨_,h,.refl _⟩
  | @«continue» s next out h _ ih =>
    obtain ⟨last,hDone,tail⟩ := ih
    exact ⟨last,hDone,.more (a := .ready s) (bit := none) (by simp only [tick,h]) tail⟩
  | @emit s next bit out h _ ih =>
    obtain ⟨last,hDone,tail⟩ := ih
    exact ⟨last,hDone,.more (a := .ready s) (bit := some bit) (by simp only [tick,h]) tail⟩
  | @writeNat s next value out h _ ih =>
    obtain ⟨last,hDone,tail⟩ := ih
    exact ⟨last,hDone,.more (a := .ready s) (bit := none) (by simp only [tick,h])
      ((run_write step resume handler _ _).trans tail)⟩
  | @ask s next r value out h answer _ ih =>
    obtain ⟨last,hDone,tail⟩ := ih
    exact ⟨last,hDone,.more (a := .ready s) (bit := none) (by simp only [tick,h])
      ((run_call step resume handler _ (handlerExact _ _ answer)).trans tail)⟩

end DepthReduction.Uniform.TransferExecutor

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode
open TransferExecutor (Handler Call CallRuns)

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev WidthRequest := PreparationWidthField × ℕ

abbrev widthHandlerCode (C E : ℕ) (field : PreparationWidthField) :=
  paddedObserverCode field.query C E

abbrev WidthHandlerScan (C E j size : ℕ) (field : PreparationWidthField) :=
  WidthScan (paddedTableSlots (widthHandlerCode C E field))
    (paddedTableCapacity (widthHandlerCode C E field) size) j

/-- The field selects one of three fixed observer codes. Only the
selected observer state and its bounded prefix length are retained. -/
inductive WidthHandlerState (C E j size : ℕ) where
  | invalid
  | active (field : PreparationWidthField) (count : Fin (j+2)) (s : WidthHandlerScan C E j size field)

def widthHandlerPadding (C E : ℕ) (root : Input) (field : PreparationWidthField) :
    Fin (paddedTableCapacity (widthHandlerCode C E field) (paddedViewBound C E root.length)) :=
  ⟨paddingSize C E root.length, ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
    (le_max_right ..)).trans_lt (paddedTableSize_lt _ _)⟩

def widthHandlerScanNext (C E j : ℕ) (root : Input) (field : PreparationWidthField) (count : ℕ) :
    WidthHandlerScan C E j (paddedViewBound C E root.length) field →
      Option (WidthHandlerScan C E j (paddedViewBound C E root.length) field) :=
  let size := paddedViewBound C E root.length
  WidthScan.next (fun i => paddedObserverPlan field.query C E j i.val size (by omega))
    (paddedTableEnough (widthHandlerCode C E field) size) root (widthHandlerPadding C E root field) count

def widthHandler (C E j : ℕ) (root : Input) :
    Handler WidthRequest (WidthHandlerState C E j (paddedViewBound C E root.length)) where
  start r :=
    if h : r.2 ≤ j+1 then
      .active r.1 ⟨r.2,by omega⟩
        (WidthScan.start (paddedTableEnough (widthHandlerCode C E r.1) (paddedViewBound C E root.length)) r.2)
    else .invalid
  step
    | .invalid => .stuck
    | .active _ _ (.done total) => .return total.val
    | .active field count (.active i acc s) =>
      match widthHandlerScanNext C E j root field count.val (.active i acc s) with
      | none => .stuck
      | some next => .continue (.active field count next)

def widthAnswer (j : ℕ) (root : Input) (r : WidthRequest) : Option ℕ :=
  if r.2 ≤ j+1 then some (∑ i ∈ Finset.range r.2, r.1.query.eval (operandTapeAt root i) 0) else none

private theorem widthHandler_trace (C E j : ℕ) (root : Input) (field : PreparationWidthField) (count : Fin (j+2))
    {a b : WidthHandlerScan C E j (paddedViewBound C E root.length) field}
    (trace : WidthScan.Runs (widthHandlerScanNext C E j root field count.val) a b)
    {v : Fin ((j+2)*paddedTableCapacity (widthHandlerCode C E field) (paddedViewBound C E root.length))}
    (result : b = .done v) :
    CallRuns (widthHandler C E j root).step (.active field count a) v.val := by
  induction trace with
  | refl a => subst a; exact .ret rfl
  | @more a b c step _ tail =>
    cases a with
    | done => contradiction
    | active =>
      refine .more ?_ (tail result)
      simp only [widthHandler,step]

theorem widthHandler_realizes (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    (widthHandler C E j root).Realizes (widthAnswer j root) := by
  intro ⟨field,count⟩ value h
  by_cases valid : count ≤ j+1
  · simp only [widthAnswer,valid,ite_true,Option.some.injEq] at h
    let k : Fin (j+2) := ⟨count,by omega⟩
    let size := paddedViewBound C E root.length
    let plans := fun i : Fin (j+1) => paddedObserverPlan field.query C E j i.val size (by omega)
    let enough := paddedTableEnough (widthHandlerCode C E field) size
    let pad := widthHandlerPadding C E root field
    obtain ⟨v,computed,run⟩ := widthScan_exact plans enough root pad count valid
      (fun i => field.query.eval (operandTapeAt root i) 0)
      (fun i => paddedOperandObserver_exact field.query C E j i.val (by omega) root fits)
    have eq : v.val = value := computed.trans h
    rw [← eq]
    change CallRuns (widthHandler C E j root).step
      (if g : count ≤ j+1 then .active field ⟨count,by omega⟩ (WidthScan.start enough count) else .invalid) v.val
    rw [dite_eq_left valid]
    exact widthHandler_trace C E j root field k run rfl
  · simp [widthAnswer,valid] at h

def ordinaryWidthAnswer {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (j : ℕ) (r : WidthRequest) : Option ℕ :=
  if r.2 ≤ j+1 then some (∑ i, r.1.width (ordinaryPreparationSet p ord r.2 i)) else none

theorem ordinaryWidthAnswer_eq {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (j : ℕ) : widthAnswer j (Input.ofList (encode p).bits) = ordinaryWidthAnswer p ord j := by
  funext r
  by_cases valid : r.2 ≤ j+1
  · simp only [widthAnswer,ordinaryWidthAnswer,valid,ite_true,Option.some.injEq,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => r.1.eval_operand p ord i
  · simp [widthAnswer,ordinaryWidthAnswer,valid]

theorem ordinaryWidthHandler_realizes (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      (widthHandler C E j root).Realizes (ordinaryWidthAnswer p ord j) := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  rw [← ordinaryWidthAnswer_eq p ord j]
  exact widthHandler_realizes C E j root (paddedCompilerGraphFits_of_bound j C E root bound)

end

end DepthReduction.Uniform.TerminalMergeReceiver
