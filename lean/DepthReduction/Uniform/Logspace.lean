module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Log

/-! # Space-bounded circuit description queries

The read-only tape is accessed by an index. A tape-head implementation
scans to the requested index using a bounded counter. The fixed code has
bounded registers and bounded loops. A transducer emits its length followed
by one bit query per position. The output cannot be read by the machine.
Composition uses a virtual read-only tape and reruns the inner query each
time that tape is read.
-/

@[expose] public section

namespace DepthReduction.Uniform

/-- A finite read-only bit tape. -/
structure Input where
  length : ℕ
  bit : Fin length → Bool

namespace Input

/-- Reads outside the tape return the end-marker value `false`. -/
def read (t : Input) (i : ℕ) : Bool :=
  if h : i < t.length then t.bit ⟨i, h⟩ else false

def ofList (bs : List Bool) : Input := ⟨bs.length, bs.get⟩

def toList (t : Input) : List Bool := List.ofFn t.bit

theorem eq_of_read {s t : Input} (h : s.length = t.length) (bits : ∀ i, s.read i = t.read i) :
    s = t := by
  cases s with
  | mk a f =>
    cases t with
    | mk b g =>
      change a = b at h
      subst b
      congr
      funext i
      simpa [read, i.isLt] using bits i.val

@[simp] theorem ofList_toList (t : Input) : ofList t.toList = t := by
  apply eq_of_read (by simp [ofList, toList])
  intro i
  by_cases h : i < t.length <;> simp [read, ofList, toList, h]

@[simp] theorem toList_ofList (bs : List Bool) : (ofList bs).toList = bs := by
  simp [ofList, toList, List.ofFn_get]

/-- Read the concatenation of two finite tapes. -/
def append (l r : Input) : Input :=
  ⟨l.length + r.length, fun i =>
    if h : i.val < l.length then l.bit ⟨i.val, h⟩
    else r.bit ⟨i.val-l.length, by have hi := i.isLt; omega⟩⟩

theorem read_append (l r : Input) (i : ℕ) :
    (l.append r).read i = if i < l.length then l.read i else r.read (i-l.length) := by
  by_cases hl : i < l.length
  · have ht : i < l.length + r.length := by omega
    simp [Input.read, Input.append, hl, ht]
  · by_cases ht : i < l.length + r.length
    · have hr : i - l.length < r.length := by omega
      simp [Input.read, Input.append, hl, ht, hr]
    · have hr : ¬ i - l.length < r.length := by omega
      simp [Input.read, Input.append, hl, ht, hr]

private theorem read_ofList (xs : List Bool) (i : ℕ) :
    (ofList xs).read i = xs[i]?.getD false := by
  by_cases h : i < xs.length <;> simp [Input.read, ofList, h]

@[simp] theorem append_ofList (xs ys : List Bool) :
    (ofList xs).append (ofList ys) = ofList (xs ++ ys) := by
  apply eq_of_read (by simp [append, ofList])
  intro i
  simp only [read_append, read_ofList, List.getElem?_append]
  change (if i < xs.length then xs[i]?.getD false else ys[i-xs.length]?.getD false) =
    (if i < xs.length then xs[i]? else ys[i-xs.length]?).getD false
  split <;> rfl

@[simp] theorem toList_append (l r : Input) :
    (l.append r).toList = l.toList ++ r.toList := by
  rw [← ofList_toList l, ← ofList_toList r, append_ofList]
  simp

end Input

/-- A bounded numerical work word has a binary representation using the
ceiling logarithm of its exclusive capacity. -/
def encodeWord {cap : ℕ} (v : Fin cap) : BitVec (Nat.clog 2 cap) :=
  BitVec.ofNat _ v.val

@[simp] theorem encodeWord_toNat {cap : ℕ} (v : Fin cap) :
    (encodeWord v).toNat = v.val := by
  exact Nat.mod_eq_of_lt (v.isLt.trans_le (Nat.le_pow_clog (by decide) _))

theorem encodeWord_injective {cap : ℕ} :
    Function.Injective (encodeWord (cap := cap)) := by
  intro x y h
  apply Fin.ext
  simpa only [encodeWord_toNat] using congrArg BitVec.toNat h

/-- Arithmetic operations on a fixed number of bounded words. Arithmetic
temporaries are bounded by a square of the word capacity. -/
inductive Arith where
  | add | sub | mul | div | mod | less
  deriving DecidableEq

def Arith.eval : Arith → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .less, a, b => if a < b then 1 else 0

theorem Arith.eval_lt_sq (op : Arith) {cap a b : ℕ}
    (hc : 2 ≤ cap) (ha : a < cap) (hb : b < cap) :
    op.eval a b < cap ^ 2 := by
  have mono : cap ≤ cap ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  cases op with
  | add =>
    change a + b < cap ^ 2
    have two : 2 * cap ≤ cap ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right cap hc
    omega
  | sub => exact (lt_of_le_of_lt (Nat.sub_le a b) ha).trans_le mono
  | mul =>
    change a * b < cap ^ 2
    rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega)
  | div => exact (lt_of_le_of_lt (Nat.div_le_self a b) ha).trans_le mono
  | mod => exact (lt_of_le_of_lt (Nat.mod_le a b) ha).trans_le mono
  | less => simp only [Arith.eval]; split <;> omega

/-- Expressions can read individual input bits, the tape length and the
current output position. All other data come from bounded registers. -/
inductive Expr (registers : ℕ) where
  | const (value : ℕ)
  | reg (r : Fin registers)
  | length
  | position
  | bit (index : Expr registers)
  | arith (op : Arith) (left right : Expr registers)

namespace Expr

/-- The semantic register file is finite and cannot retain a large value
even if an expression wraps modulo its capacity. -/
def eval {r cap : ℕ} (positive : 0 < cap) (t : Input) (position : ℕ)
    (regs : Fin r → Fin cap) : Expr r → Fin cap
  | .const n => ⟨n % cap, Nat.mod_lt _ positive⟩
  | .reg i => regs i
  | .length => ⟨t.length % cap, Nat.mod_lt _ positive⟩
  | .position => ⟨position % cap, Nat.mod_lt _ positive⟩
  | .bit e => ⟨(t.read (eval positive t position regs e).val).toNat % cap,
      Nat.mod_lt _ positive⟩
  | .arith op a b =>
      ⟨op.eval (eval positive t position regs a).val (eval positive t position regs b).val % cap,
        Nat.mod_lt _ positive⟩

/-- A coarse fixed bound on the expression's operand and arithmetic
scratch words, including intermediates of integer division. -/
def scratch {r : ℕ} : Expr r → ℕ
  | .bit e => e.scratch + 4
  | .arith _ a b => a.scratch + b.scratch + 6
  | _ => 2

end Expr

/-- A loop takes one bounded count and executes its body that many times.
The syntax is finite and contains no function from whole tapes to actions. -/
inductive Code (registers : ℕ) where
  | skip
  | set (r : Fin registers) (value : Expr registers)
  | seq (first second : Code registers)
  | branch (test : Expr registers) (nonzero zero : Code registers)
  | repeat (count : Expr registers) (body : Code registers)

namespace Code

def run {r cap : ℕ} (positive : 0 < cap) (t : Input) (position : ℕ) :
    Code r → (Fin r → Fin cap) → (Fin r → Fin cap)
  | .skip, regs => regs
  | .set i e, regs => Function.update regs i (e.eval positive t position regs)
  | .seq a b, regs => run positive t position b (run positive t position a regs)
  | .branch e a b, regs =>
      if (e.eval positive t position regs).val = 0 then run positive t position b regs
      else run positive t position a regs
  | .repeat e b, regs => (run positive t position b)^[((e.eval positive t position regs).val)] regs

/-- The fixed code gives a fixed bound on retained operand, loop and
control words. Registers are accounted for separately. -/
def scratch {r : ℕ} : Code r → ℕ
  | .skip => 1
  | .set _ e => e.scratch + 1
  | .seq a b => a.scratch + b.scratch + 1
  | .branch e a b => e.scratch + a.scratch + b.scratch + 1
  | .repeat e b => e.scratch + b.scratch + 2

end Code

/-- A fixed program for one length or bit query. Position is a read-only
argument, reduced modulo the capacity if presented out of range. The
transducer uses only positions below its polynomial output length. -/
structure CounterMachine where
  registerCount : ℕ
  exponent : ℕ
  program : Code (registerCount + 1)

namespace CounterMachine

def capacity (m : CounterMachine) (n : ℕ) : ℕ := (n + 2) ^ (m.exponent + 1)

theorem capacity_pos (m : CounterMachine) (n : ℕ) : 0 < m.capacity n := by
  unfold capacity
  exact Nat.pow_pos (by omega)

theorem capacity_ge_two (m : CounterMachine) (n : ℕ) : 2 ≤ m.capacity n := by
  unfold capacity
  rw [Nat.pow_succ]
  apply le_trans (show 2 ≤ n + 2 by omega)
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

def eval (m : CounterMachine) (t : Input) (i : ℕ) : ℕ :=
  (m.program.run (m.capacity_pos t.length) t i
    (fun _ => ⟨0, m.capacity_pos t.length⟩) 0).val

theorem eval_lt (m : CounterMachine) (t : Input) (i : ℕ) :
    m.eval t i < m.capacity t.length :=
  Fin.isLt _

end CounterMachine

/-- A fixed tree of bounded queries. In a pullback, the outer program
queries a virtual tape whose length and bits are each supplied by an inner
program on the original input. -/
inductive Query where
  | counter (machine : CounterMachine)
  | pullback (outer lengthQuery bitQuery : Query)
  | pullbackAt (degree : ℕ) (outer lengthQuery bitQuery : Query)
  | pullbackIndexed (requestDegree offsetDegree : ℕ) (outer lengthQuery bitQuery : Query)
  | reindex (outer index : Query)
  | arithAt (operation : Arith) (left right : Query)
  | addLengths (left right : Query)
  | appendBits (leftLength rightLength leftBit rightBit : Query)

namespace Query

/-- Polynomial degree bounding numerical query outputs. -/
def outputDegree : Query → ℕ
  | .counter m => m.exponent + 1
  | .pullback outer l _ => (l.outputDegree + 1) * outer.outputDegree
  | .pullbackAt _ outer l _ => (l.outputDegree + 1) * outer.outputDegree
  | .pullbackIndexed _ _ outer l _ => (l.outputDegree + 1) * outer.outputDegree
  | .reindex outer _ => outer.outputDegree
  | .arithAt _ l r => 2 * (max l.outputDegree r.outputDegree + 1)
  | .addLengths l r => max l.outputDegree r.outputDegree + 1
  | .appendBits _ _ a b => max a.outputDegree b.outputDegree

/-- Address a bit of a virtual tape selected by the incoming request.
The stride bounds all tape lengths regardless of the request. -/
def requestAddress (degree tapeDegree n request offset : ℕ) : ℕ :=
  (request % (n + 2) ^ degree) * (n + 2) ^ tapeDegree + offset

theorem requestAddress_lt {degree tapeDegree n request offset : ℕ}
    (h : offset < (n + 2) ^ tapeDegree) :
    requestAddress degree tapeDegree n request offset < (n + 2) ^ (degree + tapeDegree) := by
  have hr := Nat.mod_lt request (Nat.pow_pos (n := degree) (by omega : 0 < n + 2))
  unfold requestAddress
  rw [Nat.pow_add]
  calc
    _ < (request % (n + 2) ^ degree + 1) * (n + 2) ^ tapeDegree := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left h _
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem requestAddress_decode {degree tapeDegree n request offset : ℕ}
    (h : offset < (n + 2) ^ tapeDegree) :
    let a := requestAddress degree tapeDegree n request offset
    a / (n + 2) ^ tapeDegree = request % (n + 2) ^ degree ∧
      a % (n + 2) ^ tapeDegree = offset := by
  let stride := (n + 2) ^ tapeDegree
  have hp : 0 < stride := Nat.pow_pos (by omega)
  change (_ * stride + offset) / stride = _ ∧ (_ * stride + offset) % stride = offset
  rw [Nat.mul_comm, Nat.add_comm (stride * _), Nat.add_mul_div_left _ _ hp,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩

def eval : Query → Input → ℕ → ℕ
  | .counter m, t, i => m.eval t i
  | .pullback outer l b, t, i =>
      eval outer ⟨eval l t 0, fun j => (eval b t j.val).testBit 0⟩ i
  | .pullbackAt k outer l b, t, i =>
      eval outer ⟨eval l t (i % (t.length + 2) ^ k),
        fun j => (eval b t (requestAddress k l.outputDegree t.length i j.val)).testBit 0⟩ 0
  | .pullbackIndexed k d outer l b, t, i =>
      let stride := (t.length + 2) ^ d
      let request := (i % (t.length + 2) ^ (k+d)) / stride
      eval outer ⟨eval l t request,
        fun j => (eval b t (requestAddress k l.outputDegree t.length request j.val)).testBit 0⟩
        (i % stride)
  | .reindex outer index, t, i => eval outer t (eval index t i)
  | .arithAt op l r, t, i => op.eval (eval l t i) (eval r t i)
  | .addLengths l r, t, _ => eval l t 0 + eval r t 0
  | .appendBits l r a b, t, i =>
      let left := eval l t 0
      let right := eval r t 0
      if i < left + right then
        if i < left then eval a t i else eval b t (i - left)
      else 0

private theorem grow {n e m : ℕ} (hm : m < (n + 2) ^ e) :
    m + 2 ≤ (n + 2) ^ (e + 1) := by
  have hp : 0 < (n + 2) ^ e := Nat.pow_pos (by omega)
  rw [Nat.pow_succ, Nat.mul_add]
  omega

/-- Finite query outputs have a uniform polynomial envelope. This also
bounds the virtual tape length in a composition. -/
theorem eval_lt (q : Query) (t : Input) (i : ℕ) :
    q.eval t i < (t.length + 2) ^ q.outputDegree := by
  induction q generalizing t i with
  | counter m => exact m.eval_lt t i
  | pullback a l b ha hl _ =>
    let v : Input := ⟨l.eval t 0, fun j => (b.eval t j.val).testBit 0⟩
    have bound : v.length + 2 ≤ (t.length + 2) ^ (l.outputDegree + 1) := grow (hl t 0)
    change a.eval v i < (t.length + 2) ^ ((l.outputDegree + 1) * a.outputDegree)
    rw [Nat.pow_mul]
    exact (ha v i).trans_le (Nat.pow_le_pow_left bound _)
  | pullbackAt k a l b ha hl _ =>
    let v : Input := ⟨l.eval t (i % (t.length + 2) ^ k),
      fun j => (b.eval t (requestAddress k l.outputDegree t.length i j.val)).testBit 0⟩
    have bound : v.length + 2 ≤ (t.length + 2) ^ (l.outputDegree + 1) := grow (hl t _)
    change a.eval v 0 < (t.length + 2) ^ ((l.outputDegree + 1) * a.outputDegree)
    rw [Nat.pow_mul]
    exact (ha v 0).trans_le (Nat.pow_le_pow_left bound _)
  | pullbackIndexed k d a l b ha hl _ =>
    let r := (i % (t.length+2)^(k+d)) / (t.length+2)^d
    let v : Input := ⟨l.eval t r,
      fun j => (b.eval t (requestAddress k l.outputDegree t.length r j.val)).testBit 0⟩
    have bound : v.length+2 ≤ (t.length+2)^(l.outputDegree+1) := grow (hl t _)
    change a.eval v (i % (t.length+2)^d) < (t.length+2)^((l.outputDegree+1)*a.outputDegree)
    rw [Nat.pow_mul]
    exact (ha v _).trans_le (Nat.pow_le_pow_left bound _)
  | reindex a f ha _ => exact ha t (f.eval t i)
  | arithAt op l r hl hr =>
    let d := max l.outputDegree r.outputDegree + 1
    have powDegree : ((t.length + 2) ^ d) ^ 2 = (t.length + 2) ^ (2 * d) := by
      rw [← Nat.pow_mul, Nat.mul_comm d 2]
    change op.eval (l.eval t i) (r.eval t i) < (t.length + 2) ^ (2 * d)
    rw [← powDegree]
    exact op.eval_lt_sq
      ((show 2 ≤ t.length + 2 by omega).trans (Nat.le_self_pow (by simp) _))
      ((hl t i).trans_le (Nat.pow_le_pow_right (by omega) ((le_max_left ..).trans (Nat.le_succ _))))
      ((hr t i).trans_le (Nat.pow_le_pow_right (by omega) ((le_max_right ..).trans (Nat.le_succ _))))
  | addLengths l r hl hr =>
    let d := max l.outputDegree r.outputDegree
    let p := (t.length + 2) ^ d
    have l_lt : l.eval t 0 < p :=
      (hl t 0).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    have r_lt : r.eval t 0 < p :=
      (hr t 0).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    change l.eval t 0 + r.eval t 0 < (t.length + 2) ^ (d + 1)
    rw [Nat.pow_succ]
    have twice : 2 * p ≤ p * (t.length + 2) := by
      simpa only [Nat.mul_comm 2 p] using Nat.mul_le_mul_left p (show 2 ≤ t.length + 2 by omega)
    change l.eval t 0 + r.eval t 0 < p * (t.length+2)
    omega
  | appendBits l r a b _ _ ha hb =>
    simp only [eval, outputDegree]
    split
    · split
      · exact (ha t i).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left ..))
      · exact (hb t (i - l.eval t 0)).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    · exact Nat.pow_pos (by omega)

/-- Register magnitude uses a square of the primitive machine capacity
to include arithmetic temporaries. A pullback also retains the outer
machine while an inner machine answers a tape query. -/
def workDegree : Query → ℕ
  | .counter m => 2 * (m.exponent + 1)
  | .pullback a l b =>
      max ((l.outputDegree + 1) * a.workDegree) (max l.workDegree b.workDegree)
  | .pullbackAt k a l b =>
      max ((l.outputDegree + 1) * a.workDegree)
        (max (k + l.outputDegree + 1) (max l.workDegree b.workDegree))
  | .pullbackIndexed k d a l b =>
      max (d+k+1)
        (max ((l.outputDegree + 1) * a.workDegree)
          (max (k + l.outputDegree + 1) (max l.workDegree b.workDegree)))
  | .reindex a f => max a.workDegree f.workDegree
  | .arithAt _ l r => 2 * (max l.workDegree r.workDegree + 1)
  | .addLengths l r => max l.workDegree r.workDegree + 1
  | .appendBits l r a b => max (max l.workDegree r.workDegree + 1) (max a.workDegree b.workDegree)

def workWords : Query → ℕ
  | .counter m => m.registerCount + 1 + m.program.scratch + 6
  | .pullback a l b => a.workWords + l.workWords + b.workWords + 4
  | .pullbackAt _ a l b => a.workWords + l.workWords + b.workWords + 8
  | .pullbackIndexed _ _ a l b => a.workWords + l.workWords + b.workWords + 12
  | .reindex a f => a.workWords + f.workWords + 2
  | .arithAt _ l r => l.workWords + r.workWords + 4
  | .addLengths l r => l.workWords + r.workWords + 4
  | .appendBits l r a b => l.workWords + r.workWords + a.workWords + b.workWords + 6

def workspaceBits (q : Query) (n : ℕ) : ℕ :=
  q.workWords * Nat.clog 2 ((n + 2) ^ q.workDegree)

theorem outputDegree_le_workDegree (q : Query) : q.outputDegree ≤ q.workDegree := by
  induction q with
  | counter m => simp only [outputDegree, workDegree]; omega
  | pullback a l b ha _ _ =>
    exact (Nat.mul_le_mul_left _ ha).trans (le_max_left ..)
  | pullbackAt k a l b ha _ _ =>
    exact (Nat.mul_le_mul_left _ ha).trans (le_max_left ..)
  | pullbackIndexed k d a l b ha _ _ =>
    exact ((Nat.mul_le_mul_left _ ha).trans (le_max_left ..)).trans (le_max_right ..)
  | reindex a f ha _ => exact ha.trans (le_max_left ..)
  | arithAt op l r hl hr =>
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ
      (max_le (hl.trans (le_max_left ..)) (hr.trans (le_max_right ..))))
  | addLengths l r hl hr =>
    exact Nat.add_le_add_right (max_le (hl.trans (le_max_left ..)) (hr.trans (le_max_right ..))) 1
  | appendBits l r a b _ _ ha hb =>
    exact (max_le (ha.trans (le_max_left ..)) (hb.trans (le_max_right ..))).trans (le_max_right ..)

/-- The outer machine's word magnitude is covered at the original input
length, even if the intermediate tape is larger. -/
theorem pullback_outer_work_bound (a l b : Query) (t : Input) :
    (l.eval t 0 + 2) ^ a.workDegree ≤ (t.length + 2) ^ (.pullback a l b : Query).workDegree := by
  calc
    _ ≤ ((t.length + 2) ^ (l.outputDegree + 1)) ^ a.workDegree :=
      Nat.pow_le_pow_left (grow (l.eval_lt t 0)) _
    _ = (t.length + 2) ^ ((l.outputDegree + 1) * a.workDegree) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_left ..)

/-- There is room for the outer computation on its actual virtual tape
and both inner computations at the original input length. The sum also
covers the case where one child is evaluated while retaining outer
registers and loop counters. -/
theorem pullback_workspace_le (a l b : Query) (t : Input) :
    a.workspaceBits (l.eval t 0) + l.workspaceBits t.length + b.workspaceBits t.length ≤
      (.pullback a l b : Query).workspaceBits t.length := by
  let w := (.pullback a l b : Query).workDegree
  let logs := Nat.clog 2 ((t.length + 2) ^ w)
  have outer : a.workspaceBits (l.eval t 0) ≤ a.workWords * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (pullback_outer_work_bound a l b t))
  have innerLen : l.workspaceBits t.length ≤ l.workWords * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right
      (by omega) ((le_max_left _ _).trans (le_max_right _ _))))
  have innerBit : b.workspaceBits t.length ≤ b.workWords * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right
      (by omega) ((le_max_right _ _).trans (le_max_right _ _))))
  change _ ≤ (a.workWords + l.workWords + b.workWords + 4) * logs
  simp only [Nat.add_mul]
  exact (Nat.add_le_add (Nat.add_le_add outer innerLen) innerBit).trans (Nat.le_add_right ..)

private theorem workspace_le_degree (q : Query) (n d : ℕ) (h : q.workDegree ≤ d) :
    q.workspaceBits n ≤ q.workWords * Nat.clog 2 ((n + 2) ^ d) :=
  Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) h))

/-- A request-dependent pullback retains both original-tape queries and
the virtual-tape computation, with words for the bounded request, stride,
and packed bit address. Virtual tape bits are recomputed on demand. -/
theorem pullbackAt_workspace_le (k : ℕ) (a l b : Query) (t : Input) (i : ℕ) :
    a.workspaceBits (l.eval t (i % (t.length + 2) ^ k)) +
      l.workspaceBits t.length + b.workspaceBits t.length +
      8 * Nat.clog 2 ((t.length + 2) ^ (k + l.outputDegree + 1)) ≤
      (.pullbackAt k a l b : Query).workspaceBits t.length := by
  let d := (.pullbackAt k a l b : Query).workDegree
  let logs := Nat.clog 2 ((t.length + 2) ^ d)
  let len := l.eval t (i % (t.length + 2) ^ k)
  have ha : (len + 2) ^ a.workDegree ≤ (t.length + 2) ^ d := by
    calc
      _ ≤ ((t.length + 2) ^ (l.outputDegree + 1)) ^ a.workDegree :=
        Nat.pow_le_pow_left (grow (l.eval_lt t _)) _
      _ = (t.length + 2) ^ ((l.outputDegree + 1) * a.workDegree) := (Nat.pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have outer : a.workspaceBits len ≤ a.workWords * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ ha)
  have innerLen : l.workspaceBits t.length ≤ l.workWords * logs :=
    workspace_le_degree _ _ _ ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have innerBit : b.workspaceBits t.length ≤ b.workWords * logs :=
    workspace_le_degree _ _ _ ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have pack : 8 * Nat.clog 2 ((t.length + 2) ^ (k + l.outputDegree + 1)) ≤ 8 * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega)
      ((le_max_left ..).trans (le_max_right ..))))
  change a.workspaceBits len + l.workspaceBits t.length + b.workspaceBits t.length +
    8 * Nat.clog 2 ((t.length + 2) ^ (k + l.outputDegree + 1)) ≤
      (a.workWords + l.workWords + b.workWords + 8) * logs
  simpa only [Nat.add_mul] using
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add outer innerLen) innerBit) pack

/-- An indexed pullback splits the bounded incoming address into the
virtual-tape request and the starting position of the outer query. -/
theorem pullbackIndexed_workspace_le (k d : ℕ) (a l b : Query) (t : Input) (i : ℕ) :
    let offset := (t.length+2)^d
    a.workspaceBits (l.eval t ((i % (t.length+2)^(k+d)) / offset)) +
      l.workspaceBits t.length + b.workspaceBits t.length +
      8 * Nat.clog 2 ((t.length+2)^(k+l.outputDegree+1)) +
      4 * Nat.clog 2 ((t.length+2)^(d+k+1)) ≤
      (.pullbackIndexed k d a l b : Query).workspaceBits t.length := by
  let parent : Query := .pullbackIndexed k d a l b
  let sub : Query := .pullbackAt k a l b
  let logs := Nat.clog 2 ((t.length+2)^parent.workDegree)
  let req := (i % (t.length+2)^(k+d)) / (t.length+2)^d
  have bounded : req < (t.length+2)^k := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
    rw [← Nat.pow_add]
    exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have space := pullbackAt_workspace_le k a l b t req
  rw [Nat.mod_eq_of_lt bounded] at space
  have inner : sub.workspaceBits t.length ≤ sub.workWords * logs :=
    workspace_le_degree _ _ _ (le_max_right ..)
  have outer : 4 * Nat.clog 2 ((t.length+2)^(d+k+1)) ≤ 4*logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega)
      (le_max_left ..)))
  have combined := Nat.add_le_add (space.trans inner) outer
  change _ ≤ (sub.workWords + 4)*logs
  rw [Nat.add_mul]
  exact combined

theorem reindex_workspace_le (a f : Query) (n : ℕ) :
    a.workspaceBits n + f.workspaceBits n +
      2 * Nat.clog 2 ((n + 2) ^ f.outputDegree) ≤
      (.reindex a f : Query).workspaceBits n := by
  let d := (.reindex a f : Query).workDegree
  let logs := Nat.clog 2 ((n + 2) ^ d)
  have ha : a.workspaceBits n ≤ a.workWords * logs :=
    workspace_le_degree _ _ _ (le_max_left ..)
  have hf : f.workspaceBits n ≤ f.workWords * logs :=
    workspace_le_degree _ _ _ (le_max_right ..)
  have index : 2 * Nat.clog 2 ((n + 2) ^ f.outputDegree) ≤ 2 * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega)
      (f.outputDegree_le_workDegree.trans (le_max_right ..))))
  change _ ≤ (a.workWords + f.workWords + 2) * logs
  simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add ha hf) index

theorem arithAt_workspace_le (op : Arith) (l r : Query) (n : ℕ) :
    l.workspaceBits n + r.workspaceBits n +
      4 * Nat.clog 2 ((n + 2) ^ (.arithAt op l r : Query).outputDegree) ≤
      (.arithAt op l r : Query).workspaceBits n := by
  let q : Query := .arithAt op l r
  let logs := Nat.clog 2 ((n + 2) ^ q.workDegree)
  let m := max l.workDegree r.workDegree
  have degree : m ≤ q.workDegree := by change m ≤ 2 * (m+1); omega
  have hl : l.workspaceBits n ≤ l.workWords * logs :=
    workspace_le_degree _ _ _ ((le_max_left ..).trans degree)
  have hr : r.workspaceBits n ≤ r.workWords * logs :=
    workspace_le_degree _ _ _ ((le_max_right ..).trans degree)
  have operation : 4 * Nat.clog 2 ((n + 2) ^ q.outputDegree) ≤ 4 * logs :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega)
      q.outputDegree_le_workDegree))
  change _ ≤ (l.workWords + r.workWords + 4) * logs
  simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add hl hr) operation

/-- Summing output lengths retains room for both child queries and four
scheduler words, including the two intermediate lengths and their sum. -/
theorem addLengths_workspace_le (l r : Query) (n : ℕ) :
    l.workspaceBits n + r.workspaceBits n +
        4 * Nat.clog 2 ((n + 2) ^ (.addLengths l r : Query).outputDegree) ≤
      (.addLengths l r : Query).workspaceBits n := by
  let d := (.addLengths l r : Query).workDegree
  let logs := Nat.clog 2 ((n + 2) ^ d)
  have hl : l.workspaceBits n ≤ l.workWords * logs :=
    workspace_le_degree l n d ((le_max_left ..).trans (Nat.le_succ _))
  have hr : r.workspaceBits n ≤ r.workWords * logs :=
    workspace_le_degree r n d ((le_max_right ..).trans (Nat.le_succ _))
  have retained :
      Nat.clog 2 ((n + 2) ^ (.addLengths l r : Query).outputDegree) ≤ logs :=
    Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) ((.addLengths l r : Query).outputDegree_le_workDegree))
  change _ ≤ (l.workWords + r.workWords + 4) * logs
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add hl hr) (Nat.mul_le_mul_left _ retained)

/-- Routing a concatenated output bit fits all child work and the
scheduler words. The retained positions and lengths are bounded by the
degree of the summed length query. -/
theorem appendBits_workspace_le (l r a b : Query) (n : ℕ) :
    l.workspaceBits n + r.workspaceBits n + a.workspaceBits n + b.workspaceBits n +
        6 * Nat.clog 2 ((n + 2) ^ (.addLengths l r : Query).outputDegree) ≤
      (.appendBits l r a b : Query).workspaceBits n := by
  let d := (.appendBits l r a b : Query).workDegree
  let logs := Nat.clog 2 ((n + 2) ^ d)
  have hl : l.workspaceBits n ≤ l.workWords * logs :=
    workspace_le_degree l n d (((le_max_left ..).trans (Nat.le_succ _)).trans (le_max_left ..))
  have hr : r.workspaceBits n ≤ r.workWords * logs :=
    workspace_le_degree r n d (((le_max_right ..).trans (Nat.le_succ _)).trans (le_max_left ..))
  have ha : a.workspaceBits n ≤ a.workWords * logs :=
    workspace_le_degree a n d ((le_max_left ..).trans (le_max_right ..))
  have hb : b.workspaceBits n ≤ b.workWords * logs :=
    workspace_le_degree b n d ((le_max_right ..).trans (le_max_right ..))
  have deg : (.addLengths l r : Query).outputDegree ≤ d :=
    (.addLengths l r : Query).outputDegree_le_workDegree.trans (le_max_left ..)
  have retained :
      Nat.clog 2 ((n + 2) ^ (.addLengths l r : Query).outputDegree) ≤ logs :=
    Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) deg)
  change _ ≤ (l.workWords + r.workWords + a.workWords + b.workWords + 6) * logs
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl hr) ha) hb)
    (Nat.mul_le_mul_left _ retained)

/-- The packed output position and its within-right offset fit in the
scheduler's charged word even when the output is larger than the input. -/
theorem appendBits_positions_lt_word (l r : Query) (t : Input) (i : ℕ)
    (h : i < l.eval t 0 + r.eval t 0) :
    let logs := Nat.clog 2 ((t.length + 2) ^ (.addLengths l r : Query).outputDegree)
    i < 2 ^ logs ∧ i - l.eval t 0 < 2 ^ logs := by
  let bound := (t.length + 2) ^ (.addLengths l r : Query).outputDegree
  have hi : i < bound := h.trans (eval_lt (.addLengths l r) t 0)
  have bounded : i < 2 ^ Nat.clog 2 bound := hi.trans_le (Nat.le_pow_clog (by decide) bound)
  exact ⟨bounded, (Nat.sub_le ..).trans_lt bounded⟩

/-- Each fixed query has a logarithmic bit-space budget. -/
theorem workspaceBits_le (q : Query) (n : ℕ) :
    q.workspaceBits n ≤ (q.workWords * q.workDegree) * Nat.clog 2 (n + 2) := by
  unfold workspaceBits
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm q.workDegree, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end Query

/-- Output is streamed by running a length query once and then a bit
query at each output position. The specification may inspect the whole
result, but a running query never inspects the output prefix. -/
structure Transducer where
  lengthQuery : Query
  bitQuery : Query

namespace Transducer

def output (m : Transducer) (t : Input) : Input :=
  ⟨m.lengthQuery.eval t 0, fun j => (m.bitQuery.eval t j.val).testBit 0⟩

def compute (m : Transducer) (bs : List Bool) : List Bool :=
  (m.output (Input.ofList bs)).toList

def comp (outer inner : Transducer) : Transducer where
  lengthQuery := .pullback outer.lengthQuery inner.lengthQuery inner.bitQuery
  bitQuery := .pullback outer.bitQuery inner.lengthQuery inner.bitQuery

@[simp] theorem comp_output (outer inner : Transducer) (t : Input) :
    (outer.comp inner).output t = outer.output (inner.output t) := rfl

/-- Composition reruns the inner bit query as needed. No intermediate
output prefix is retained in work space. -/
@[simp] theorem comp_compute (outer inner : Transducer) (bs : List Bool) :
    (outer.comp inner).compute bs = outer.compute (inner.compute bs) := by
  simp [compute]

/-- Produce both outputs on the same read-only input. Their lengths
determine a single output stream and select the proper bit query. -/
def append (left right : Transducer) : Transducer where
  lengthQuery := .addLengths left.lengthQuery right.lengthQuery
  bitQuery := .appendBits left.lengthQuery right.lengthQuery left.bitQuery right.bitQuery

@[simp] theorem append_output (left right : Transducer) (t : Input) :
    (left.append right).output t = (left.output t).append (right.output t) := by
  apply Input.eq_of_read (by rfl)
  intro i
  rw [Input.read_append]
  let l := left.lengthQuery.eval t 0
  let r := right.lengthQuery.eval t 0
  change (if h : i < l + r then
      ((.appendBits left.lengthQuery right.lengthQuery left.bitQuery right.bitQuery : Query).eval t i).testBit 0
    else false) = (if i < l then (left.output t).read i else (right.output t).read (i-l))
  by_cases ht : i < l+r
  · have htotal : i < left.lengthQuery.eval t 0 + right.lengthQuery.eval t 0 := ht
    by_cases hl : i < l
    · have hleft : i < left.lengthQuery.eval t 0 := hl
      simp [ht, hl, Query.eval, htotal, hleft, Input.read, output]
    · have hleft : ¬ i < left.lengthQuery.eval t 0 := hl
      have hright : i - l < r := by omega
      have hright' : i - left.lengthQuery.eval t 0 < right.lengthQuery.eval t 0 := hright
      simp [l, r, Query.eval, htotal, hleft, Input.read, output, hright']
  · have hl : ¬ i < l := by omega
    have hr : ¬ i - l < r := by omega
    have hr' : ¬ i - l < right.lengthQuery.eval t 0 := hr
    simp [ht, hl, Input.read, output, hr']

@[simp] theorem append_compute (left right : Transducer) (bs : List Bool) :
    (left.append right).compute bs = left.compute bs ++ right.compute bs := by
  simp [compute]

theorem output_length_lt (m : Transducer) (t : Input) :
    (m.output t).length < (t.length + 2) ^ m.lengthQuery.outputDegree :=
  m.lengthQuery.eval_lt t 0

def workspaceBits (m : Transducer) (n : ℕ) : ℕ :=
  m.lengthQuery.workspaceBits n + m.bitQuery.workspaceBits n +
    Nat.clog 2 ((n + 2) ^ m.lengthQuery.outputDegree)

/-- The concatenation budget covers both transducer evaluations and
additional scheduler words at the summed length's capacity. -/
theorem append_workspace_le (left right : Transducer) (n : ℕ) :
    left.workspaceBits n + right.workspaceBits n +
        9 * Nat.clog 2 ((n + 2) ^ (left.append right).lengthQuery.outputDegree) ≤
      (left.append right).workspaceBits n := by
  let l := left.lengthQuery
  let r := right.lengthQuery
  let logs := Nat.clog 2 ((n + 2) ^ (.addLengths l r : Query).outputDegree)
  have hl : Nat.clog 2 ((n + 2) ^ l.outputDegree) ≤ logs :=
    Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) ((le_max_left ..).trans (Nat.le_succ _)))
  have hr : Nat.clog 2 ((n + 2) ^ r.outputDegree) ≤ logs :=
    Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) ((le_max_right ..).trans (Nat.le_succ _)))
  have len := Query.addLengths_workspace_le l r n
  have bit := Query.appendBits_workspace_le l r left.bitQuery right.bitQuery n
  simp only [append, workspaceBits]
  change (l.workspaceBits n + left.bitQuery.workspaceBits n +
      Nat.clog 2 ((n + 2) ^ l.outputDegree)) +
    (r.workspaceBits n + right.bitQuery.workspaceBits n +
      Nat.clog 2 ((n + 2) ^ r.outputDegree)) + 9 * logs ≤
    (.addLengths l r : Query).workspaceBits n +
      (.appendBits l r left.bitQuery right.bitQuery : Query).workspaceBits n + logs
  omega

/-- Include the output counter along with the two query bounds. -/
theorem workspaceBits_le (m : Transducer) (n : ℕ) :
    m.workspaceBits n ≤
      (m.lengthQuery.workWords * m.lengthQuery.workDegree +
        m.bitQuery.workWords * m.bitQuery.workDegree + m.lengthQuery.outputDegree) *
        Nat.clog 2 (n + 2) := by
  simp only [workspaceBits, Nat.add_mul]
  apply Nat.add_le_add
  · exact Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _)
  · apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm m.lengthQuery.outputDegree, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

/-- The output counter fits in the charged length word. -/
theorem output_position_lt_word (m : Transducer) (t : Input) (i : Fin (m.output t).length) :
    i.val < 2 ^ (Nat.clog 2 ((t.length + 2) ^ m.lengthQuery.outputDegree)) :=
  (i.isLt.trans (m.output_length_lt t)).trans_le (Nat.le_pow_clog (by decide) _)

end Transducer

/-- A bit-list function admits a fixed space-bounded transducer. -/
def LogspaceFn (f : List Bool → List Bool) : Prop := ∃ m : Transducer, m.compute = f

theorem LogspaceFn.comp {f g : List Bool → List Bool} (hf : LogspaceFn f) (hg : LogspaceFn g) :
    LogspaceFn (f ∘ g) := by
  obtain ⟨m, rfl⟩ := hf
  obtain ⟨n, rfl⟩ := hg
  exact ⟨m.comp n, funext fun bs => m.comp_compute n bs⟩

theorem LogspaceFn.append {f g : List Bool → List Bool} (hf : LogspaceFn f) (hg : LogspaceFn g) :
    LogspaceFn (fun bs => f bs ++ g bs) := by
  obtain ⟨m, rfl⟩ := hf
  obtain ⟨n, rfl⟩ := hg
  exact ⟨m.append n, funext fun bs => m.append_compute n bs⟩

end DepthReduction.Uniform
