module

public import DepthReduction.Uniform.TerminalMergeVirtualOperand

/-! # Resumable local instruction combinators

A compiled local routine has a state type built from sums and products of
bounded word fields. Instruction code is static; a dynamic continuation
is represented by its branch tag and its bounded retained fields.
-/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

variable {cap : ℕ}

structure Layout (cap : ℕ) (A : Type) where
  slots : ℕ
  save : A → Registers slots cap
  load : Registers slots cap → A
  reload : ∀ a, load (save a) = a

namespace Layout

def word : Layout cap (Fin cap) where
  slots := 1
  save v := fun _ => v
  load s := s 0
  reload _ := rfl

def words (n : ℕ) : Layout cap (Registers n cap) where
  slots := n
  save := id
  load := id
  reload _ := rfl

def unit : Layout cap Unit where
  slots := 0
  save _ := Fin.elim0
  load _ := ()
  reload _ := rfl

def prod {A B : Type} (a : Layout cap A) (b : Layout cap B) : Layout cap (A × B) where
  slots := a.slots+b.slots
  save x := Fin.addCases (a.save x.1) (b.save x.2)
  load s := (a.load (s ∘ Fin.castAdd b.slots),b.load (s ∘ Fin.natAdd a.slots))
  reload x := by simp [Function.comp_def,a.reload,b.reload]

def sum {A B : Type} (enough : 2 ≤ cap) (a : Layout cap A) (b : Layout cap B) : Layout cap (A ⊕ B) where
  slots := a.slots+b.slots+1
  save x := Fin.cases (boolWord enough (match x with | .inl _ => false | .inr _ => true))
    (Fin.addCases (match x with | .inl v => a.save v | .inr _ => fun _ => zeroWord enough)
      (match x with | .inl _ => fun _ => zeroWord enough | .inr v => b.save v))
  load s := if (s 0).val = 0 then .inl (a.load (fun i => s (Fin.castAdd b.slots i).succ))
    else .inr (b.load (fun i => s (Fin.natAdd a.slots i).succ))
  reload x := by cases x <;> simp [boolWord,a.reload,b.reload]

end Layout

inductive Pulse (cap : ℕ) (State Out : Type) where
  | internal (s : State)
  | read (i : Fin cap) (s : State)
  | done (value : Out)

def Pulse.mapState {S T Out : Type} (f : S → T) : Pulse cap S Out → Pulse cap T Out
  | .internal s => .internal (f s)
  | .read i s => .read i (f s)
  | .done v => .done v

/-- `step` only carries bounded fields between instructions. The
operands of an arithmetic step use the corresponding bounded word data. -/
structure Routine (cap : ℕ) (In Out : Type) where
  State : Type
  layout : Layout cap State
  start : In → State
  step : State → Pulse cap State Out
  answer : State → Bool → State

namespace Routine

variable {A B C : Type}

inductive Runs (p : Routine cap A B) (t : Input) : p.State → B → Prop where
  | done {s v} : p.step s = .done v → Runs p t s v
  | internal {s a v} : p.step s = .internal a → Runs p t a v → Runs p t s v
  | read {s i a v} : p.step s = .read i a → Runs p t (p.answer a (t.read i.val)) v → Runs p t s v

/-- Read-free bounded operations return in one step. -/
def pure (a : Layout cap A) (f : A → B) : Routine cap A B where
  State := A
  layout := a
  start := id
  step s := .done (f s)
  answer s _ := s

theorem pure_runs (a : Layout cap A) (f : A → B) (t : Input) (x : A) :
    (pure a f).Runs t ((pure a f).start x) (f x) := .done rfl

def bit (enough : 2 ≤ cap) : Routine cap (Fin cap) (Fin cap) where
  State := Fin cap ⊕ Fin cap
  layout := .sum enough .word .word
  start := Sum.inl
  step
    | .inl i => .read i (.inr (zeroWord enough))
    | .inr v => .done v
  answer _ b := .inr (boolWord enough b)

theorem bit_runs (enough : 2 ≤ cap) (t : Input) (i : Fin cap) :
    (bit enough).Runs t ((bit enough).start i) (boolWord enough (t.read i.val)) :=
  .read rfl (.done rfl)

/-- Inline two fixed routines. Once the first has returned, only the
second's state is retained. -/
def seq (enough : 2 ≤ cap) (p : Routine cap A B) (q : Routine cap B C) : Routine cap A C where
  State := p.State ⊕ q.State
  layout := .sum enough p.layout q.layout
  start x := .inl (p.start x)
  step
    | .inl a => match p.step a with
      | .done b => .internal (.inr (q.start b))
      | .internal s => .internal (.inl s)
      | .read i s => .read i (.inl s)
    | .inr b => (q.step b).mapState Sum.inr
  answer s ans := s.map (fun a => p.answer a ans) (fun b => q.answer b ans)

private theorem seq_right (enough : 2 ≤ cap) (p : Routine cap A B) (q : Routine cap B C) (t : Input)
    {s : q.State} {v : C} (h : q.Runs t s v) : (seq enough p q).Runs t (.inr s) v := by
  induction h with
  | done h => exact .done (by simp [seq,h,Pulse.mapState])
  | internal h _ ih => exact .internal (by simp [seq,h,Pulse.mapState]) ih
  | @read s i a v h _ ih => exact Runs.read (p := seq enough p q) (i := i) (a := Sum.inr a) (by simp [seq,h,Pulse.mapState]) ih

theorem seq_runs (enough : 2 ≤ cap) (p : Routine cap A B) (q : Routine cap B C) (t : Input)
    {s : p.State} {b : B} {c : C} (hp : p.Runs t s b) (hq : q.Runs t (q.start b) c) :
    (seq enough p q).Runs t (.inl s) c := by
  induction hp with
  | done h => exact .internal (by simp [seq,h]) (seq_right enough p q t hq)
  | internal h _ ih => exact .internal (by simp [seq,h]) (ih hq)
  | @read s i a v h _ ih => exact Runs.read (p := seq enough p q) (i := i) (a := Sum.inl a) (by simp [seq,h]) (ih hq)

/-- Save an explicitly laid-out parameter during a routine invocation. -/
def carry (p : Routine cap A B) (c : Layout cap C) : Routine cap (A × C) (B × C) where
  State := p.State × C
  layout := .prod p.layout c
  start x := (p.start x.1,x.2)
  step s := match p.step s.1 with
    | .done v => .done (v,s.2)
    | .internal next => .internal (next,s.2)
    | .read i next => .read i (next,s.2)
  answer x b := (p.answer x.1 b,x.2)

theorem carry_runs (p : Routine cap A B) (c : Layout cap C) (t : Input)
    (saved : C) {s : p.State} {b : B} (h : p.Runs t s b) :
    (carry p c).Runs t (s,saved) (b,saved) := by
  induction h with
  | done h => exact .done (by simp [carry,h])
  | internal h _ ih => exact .internal (by simp [carry,h]) ih
  | @read s i a v h _ ih => exact Runs.read (p := carry p c) (i := i) (a := (a,saved)) (by simp [carry,h]) ih

def mapInput {D : Type} (p : Routine cap A B) (f : D → A) : Routine cap D B :=
  { State := p.State, layout := p.layout, start := p.start ∘ f, step := p.step, answer := p.answer }

theorem mapInput_runs {D : Type} (p : Routine cap A B) (f : D → A) (t : Input)
    {s : p.State} {b : B} (h : p.Runs t s b) : (mapInput p f).Runs t s b := by
  induction h with
  | done h => exact .done h
  | internal h _ ih => exact .internal h ih
  | read h _ ih => exact .read h ih

def PulseResult {X Y S : Type} (f : X → Y) : Pulse cap S X → Pulse cap S Y
  | .internal s => .internal s
  | .read i s => .read i s
  | .done v => .done (f v)

def mapOutput {D : Type} (p : Routine cap A B) (f : B → D) : Routine cap A D :=
  { State := p.State, layout := p.layout, start := p.start,
    step := fun s => PulseResult f (p.step s), answer := p.answer }

theorem mapOutput_runs {D : Type} (p : Routine cap A B) (f : B → D) (t : Input)
    {s : p.State} {b : B} (h : p.Runs t s b) : (mapOutput p f).Runs t s (f b) := by
  induction h with
  | done h => exact .done (by simp [mapOutput,PulseResult,h])
  | internal h _ ih => exact .internal (by simp [mapOutput,PulseResult,h]) ih
  | @read s i a v h _ ih =>
    exact Runs.read (p := mapOutput p f) (i := i) (a := a) (by simp [mapOutput,PulseResult,h]) ih

/-- The selected branch tag is fixed at entry. -/
def select (enough : 2 ≤ cap) (p q : Routine cap A B) : Routine cap (Bool × A) B where
  State := p.State ⊕ q.State
  layout := .sum enough p.layout q.layout
  start x := if x.1 then .inl (p.start x.2) else .inr (q.start x.2)
  step
    | .inl s => (p.step s).mapState Sum.inl
    | .inr s => (q.step s).mapState Sum.inr
  answer s b := s.map (fun x => p.answer x b) (fun x => q.answer x b)

theorem select_true_runs (enough : 2 ≤ cap) (p q : Routine cap A B) (t : Input)
    {s : p.State} {v : B} (h : p.Runs t s v) : (select enough p q).Runs t (.inl s) v := by
  induction h with
  | done h => exact .done (by simp [select,Pulse.mapState,h])
  | internal h _ ih => exact .internal (by simp [select,Pulse.mapState,h]) ih
  | @read s i a v h _ ih => exact Runs.read (p := select enough p q) (i := i) (a := Sum.inl a) (by simp [select,Pulse.mapState,h]) ih

theorem select_false_runs (enough : 2 ≤ cap) (p q : Routine cap A B) (t : Input)
    {s : q.State} {v : B} (h : q.Runs t s v) : (select enough p q).Runs t (.inr s) v := by
  induction h with
  | done h => exact .done (by simp [select,Pulse.mapState,h])
  | internal h _ ih => exact .internal (by simp [select,Pulse.mapState,h]) ih
  | @read s i a v h _ ih => exact Runs.read (p := select enough p q) (i := i) (a := Sum.inr a) (by simp [select,Pulse.mapState,h]) ih

/-- Set the bounded repetition count once. Starting the next iteration
reuses the current frame and retains no earlier result. -/
def loop (enough : 2 ≤ cap) (a : Layout cap A) (body : Routine cap A A) : Routine cap (Fin cap × A) A where
  State := (Fin cap × A) ⊕ (Fin cap × body.State)
  layout := .sum enough (.prod .word a) (.prod .word body.layout)
  start := Sum.inl
  step
    | .inl (n,x) => if pos : 0 < n.val then
        .internal (.inr (⟨n.val-1,by omega⟩,body.start x)) else .done x
    | .inr (n,s) => match body.step s with
      | .done y => .internal (.inl (n,y))
      | .internal u => .internal (.inr (n,u))
      | .read i u => .read i (.inr (n,u))
  answer s b := s.map id (fun x => (x.1,body.answer x.2 b))

private theorem repeat_body (enough : 2 ≤ cap) (a : Layout cap A) (body : Routine cap A A) (t : Input)
    (n : Fin cap) {s : body.State} {x y : A} (h : body.Runs t s x)
    (go : (loop enough a body).Runs t (.inl (n,x)) y) :
    (loop enough a body).Runs t (.inr (n,s)) y := by
  induction h with
  | done h => exact .internal (by simp [loop,h]) go
  | internal h _ ih => exact .internal (by simp [loop,h]) (ih go)
  | @read s i u v h _ ih => exact Runs.read (p := loop enough a body) (i := i) (a := Sum.inr (n,u)) (by simp [loop,h]) (ih go)

theorem repeat_runs {X : Type} (enough : 2 ≤ cap) (a : Layout cap A) (body : Routine cap A A) (t : Input)
    (embed : X → A) (f : X → X) (exactBody : ∀ x, body.Runs t (body.start (embed x)) (embed (f x)))
    (n : Fin cap) (x : X) :
    (loop enough a body).Runs t (.inl (n,embed x)) (embed (f^[n.val] x)) := by
  generalize eq : n.val = count
  induction count generalizing n x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact .done (by simp [loop,eq])
  | succ k ih =>
    let next : Fin cap := ⟨k,by have h := n.isLt; omega⟩
    rw [Function.iterate_succ_apply]
    exact Runs.internal (p := loop enough a body) (a := Sum.inr (next,body.start (embed x))) (by simp [loop,eq,next])
      (repeat_body enough a body t next (exactBody x) (ih next (f x) rfl))

/-- The state type has an exact word-level implementation in the stack
machine. The only resume information is the packet produced by `save`. -/
def toMachine (p : Routine cap (Fin cap × Request cap) (Fin cap)) : LocalMachine p.layout.slots cap where
  start n r := p.layout.save (p.start (n,r))
  step s := match p.step (p.layout.load s) with
    | .internal u => .internal (p.layout.save u)
    | .read i u => .read i (p.layout.save u)
    | .done v => .done v
  answer s b := p.layout.save (p.answer (p.layout.load s) b)

theorem toMachine_runs (p : Routine cap (Fin cap × Request cap) (Fin cap)) (t : Input)
    {s : p.State} {v : Fin cap} (h : p.Runs t s v) :
    LocalRuns p.toMachine t (p.layout.save s) v := by
  induction h with
  | done h => exact .done (by simp [toMachine,p.layout.reload,h])
  | internal h _ ih => exact .internal (by simp [toMachine,p.layout.reload,h]) ih
  | @read s i a v h _ ih =>
    refine LocalRuns.read (i := i) (resume := p.layout.save a) (by simp [toMachine,p.layout.reload,h]) ?_
    simpa [toMachine,p.layout.reload] using ih

end Routine

end DepthReduction.Uniform.VirtualOperand.Local
