module

public import DepthReduction.Uniform.SerializedScan

/-! # Counter queries for emitting unary circuit fields

A query scans and emits one field at a time. It maintains the output
offset and whether the requested position has received a true bit.
The emitted prefix occurs only in the specification.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedEmit

open CircuitCode

def writeUnary {r : ℕ} (output latched field : Fin r) : Code r :=
  .seq
    (.branch (.arith .less .position (.reg output)) .skip
      (.branch (.arith .less (.arith .sub .position (.reg output)) (.reg field))
        (.set latched (.const 1)) .skip))
    (.set output (.arith .add (.arith .add (.reg output) (.reg field)) (.const 1)))

theorem read_append_unary (front : List Bool) (n i : ℕ) :
    (Input.ofList (front ++ putNat n)).read i =
      if i < front.length then (Input.ofList front).read i else decide (i - front.length < n) := by
  by_cases h : i < front.length
  · have hfull : i < (front ++ putNat n).length := by simp; omega
    rw [ite_eq_left h]
    change (if j : i < (front ++ putNat n).length then (front ++ putNat n).get ⟨i, j⟩ else false) =
      (if j : i < front.length then front.get ⟨i, j⟩ else false)
    rw [dite_eq_left hfull, dite_eq_left h]
    exact List.getElem_append_left h
  · have hi : i = front.length + (i - front.length) := by omega
    have hj : (front ++ putNat n).length = front.length + n + 1 := by
      simp [putNat, Nat.add_assoc]
    by_cases j : i - front.length ≤ n
    · rw [ite_eq_right h]
      conv_lhs => rw [hi]
      simpa only [List.append_nil] using SerializedScan.read_unary_field front [] n (i-front.length) j
    · have hn : ¬ i < (front ++ putNat n).length := by omega
      rw [ite_eq_right h]
      change (if k : i < (front ++ putNat n).length then (front ++ putNat n).get ⟨i, k⟩ else false) =
        decide (i-front.length < n)
      rw [dite_eq_right hn, decide_eq_false (by omega)]

private theorem less_test {cap a b : ℕ} (one : 1 < cap) :
    (Arith.eval .less a b) % cap = if a < b then 1 else 0 := by
  by_cases h : a < b <;> simp [Arith.eval, h, Nat.mod_eq_of_lt one]

/-- Appending a unary field needs only a comparison, a bit latch, and
an output offset. It writes neither the actual prefix nor a register
whose size is proportional to the prefix. -/
theorem writeUnary_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (output latched field : Fin r) (hol : output ≠ latched)
    (hlf : latched ≠ field) (front : List Bool)
    (offset : (s output).val = front.length)
    (flag : (s latched).val = ((Input.ofList front).read position).toNat)
    (room : front.length + ((putNat (s field).val).length) < cap) :
    let t := (writeUnary output latched field).run (by omega : 0 < cap) input position s
    let emitted := front ++ putNat (s field).val
    (t output).val = emitted.length ∧
      (t latched).val = ((Input.ofList emitted).read position).toNat ∧
      ∀ k, k ≠ output → k ≠ latched → t k = s k := by
  have full : front.length + (s field).val + 1 < cap := by
    simpa [putNat, Nat.add_assoc] using room
  have sub := Nat.mod_eq_of_lt ((Nat.sub_le position front.length).trans_lt hp)
  have read := read_append_unary front (s field).val position
  let u : Fin r → Fin cap :=
    if position < front.length then s
    else if position - front.length < (s field).val then
      Function.update s latched ⟨1, hcap⟩ else s
  have block :
      (.branch (.arith .less .position (.reg output)) .skip
        (.branch (.arith .less (.arith .sub .position (.reg output)) (.reg field))
          (.set latched (.const 1)) .skip) : Code r).run (by omega : 0 < cap) input position s =
        u := by
    simp only [Code.run, Expr.eval, Nat.mod_eq_of_lt hp, Arith.eval, offset, sub]
    by_cases h : position < front.length <;>
      by_cases hn : position - front.length < (s field).val <;>
      simp [u, h, hn, Nat.mod_eq_of_lt hcap]
  have keep (k : Fin r) (hk : k ≠ latched) : u k = s k := by
    by_cases h : position < front.length <;>
      by_cases hn : position - front.length < (s field).val <;>
      simp [u, h, hn, Function.update_of_ne hk]
  have latch : (u latched).val =
      ((Input.ofList (front ++ putNat (s field).val)).read position).toNat := by
    rw [read]
    by_cases h : position < front.length
    · simpa [u, h] using flag
    · by_cases hn : position - front.length < (s field).val
      · simp [u, h, hn]
      · rw [ite_eq_right h]
        have old : (Input.ofList front).read position = false := by
          simp [Input.ofList, Input.read, h]
        simpa [u, h, hn, old] using flag
  have rawsum : (s output).val + (s field).val < cap := by omega
  have rawdone : (s output).val + (s field).val + 1 < cap := by omega
  have run : (writeUnary output latched field).run (by omega : 0 < cap) input position s =
      (.set output (.arith .add (.arith .add (.reg output) (.reg field)) (.const 1)) : Code r).run
        (by omega : 0 < cap) input position u :=
    congrArg (Code.run (by omega : 0 < cap) input position _) block
  simp only [run]
  simp only [Code.run, Expr.eval, Arith.eval, keep output hol,
    keep field hlf.symm, Nat.mod_eq_of_lt rawsum, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt rawdone]
  refine ⟨?_, ?_, ?_⟩
  · simp [putNat, offset, Nat.add_assoc]
  · simpa [Function.update_of_ne hol.symm] using latch
  · intro k ko kb
    simpa only [Function.update_of_ne ko] using keep k kb

/-- Emit one field whose value comes from a decoded right-bank wire.
The addition is charged to the same bounded field register. -/
def writeShiftedUnary {r : ℕ} (output latched field shift : Fin r) : Code r :=
  .seq (.set field (.arith .add (.reg shift) (.reg field))) (writeUnary output latched field)

theorem writeShiftedUnary_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (output latched field shift : Fin r) (hol : output ≠ latched) (hof : output ≠ field)
    (hlf : latched ≠ field) (front : List Bool)
    (offset : (s output).val = front.length)
    (flag : (s latched).val = ((Input.ofList front).read position).toNat)
    (room : front.length + (putNat ((s shift).val + (s field).val)).length < cap) :
    let t := (writeShiftedUnary output latched field shift).run (by omega : 0 < cap) input position s
    let emitted := front ++ putNat ((s shift).val + (s field).val)
    (t output).val = emitted.length ∧
      (t latched).val = ((Input.ofList emitted).read position).toNat ∧
      ∀ k, k ≠ output → k ≠ latched → k ≠ field → t k = s k := by
  have sumLt : (s shift).val + (s field).val < cap := by
    simp [putNat] at room
    omega
  let u := Function.update s field ⟨(s shift).val + (s field).val, sumLt⟩
  have hs := writeUnary_correct input position hcap hp u output latched field hol hlf front
    (by simpa [u, Function.update_of_ne hof] using offset)
    (by simpa [u, Function.update_of_ne hlf] using flag)
    (by simpa [u] using room)
  obtain ⟨a, b, unchanged⟩ := hs
  simp only [writeShiftedUnary, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt sumLt]
  refine ⟨?_, ?_, fun k ko kb kf => ?_⟩
  · simpa [u] using a
  · simpa [u] using b
  · exact (unchanged k ko kb).trans (Function.update_of_ne kf ..)

/-- Scan and emit a unary wire field, preserving its shift argument.
The input and output cursors advance by their respective record lengths. -/
def copyShiftedUnary {r : ℕ} (cursor field output latched shift : Fin r) : Code r :=
  .seq (SerializedScan.unary cursor field) (writeShiftedUnary output latched field shift)

theorem copyShiftedUnary_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (cursor field output latched shift : Fin r) (hcf : cursor ≠ field)
    (hoc : output ≠ cursor) (hof : output ≠ field) (hlc : latched ≠ cursor)
    (hlf : latched ≠ field) (hol : output ≠ latched) (hsc : shift ≠ cursor) (hsf : shift ≠ field)
    (before after emitted : List Bool) (n : ℕ)
    (tape : input = Input.ofList (before ++ putNat n ++ after))
    (fits : input.length < cap) (start : (s cursor).val = before.length)
    (offset : (s output).val = emitted.length)
    (flag : (s latched).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (putNat ((s shift).val + n)).length < cap) :
    let t := (copyShiftedUnary cursor field output latched shift).run (by omega : 0 < cap) input position s
    let written := emitted ++ putNat ((s shift).val + n)
    (t cursor).val = before.length + (putNat n).length ∧
      (t output).val = written.length ∧
      (t latched).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, k ≠ cursor → k ≠ field → k ≠ output → k ≠ latched → t k = s k := by
  let u := (SerializedScan.unary cursor field).run (by omega : 0 < cap) input position s
  obtain ⟨consumed, value, preserved⟩ :=
    SerializedScan.unary_correct input position hcap s cursor field hcf before after n tape fits start
  change (u cursor).val = _ at consumed
  change (u field).val = _ at value
  change ∀ k, k ≠ cursor → k ≠ field → u k = s k at preserved
  have left : u shift = s shift := preserved shift hsc hsf
  obtain ⟨written, bit, keep⟩ :=
    writeShiftedUnary_correct input position hcap hp u output latched field shift hol hof hlf emitted
      (by rwa [preserved output hoc hof])
      (by rwa [preserved latched hlc hlf])
      (by rwa [left, value])
  simp only [copyShiftedUnary, Code.run]
  refine ⟨?_, ?_, ?_, fun k kc kf ko kb => (keep k ko kb kf).trans (preserved k kc kf)⟩
  · exact (congrArg Fin.val (keep cursor hoc.symm hlc.symm hcf)).trans consumed
  · simpa only [left, value] using written
  · simpa only [left, value] using bit

/-- Read and emit an unchanged unary field such as an opcode or the
number of fanout targets. -/
def copyUnary {r : ℕ} (cursor field output latched : Fin r) : Code r :=
  .seq (SerializedScan.unary cursor field) (writeUnary output latched field)

theorem copyUnary_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (cursor field output latched : Fin r) (hcf : cursor ≠ field)
    (hoc : output ≠ cursor) (hof : output ≠ field) (hlc : latched ≠ cursor)
    (hlf : latched ≠ field) (hol : output ≠ latched)
    (before after emitted : List Bool) (n : ℕ)
    (tape : input = Input.ofList (before ++ putNat n ++ after))
    (fits : input.length < cap) (start : (s cursor).val = before.length)
    (offset : (s output).val = emitted.length)
    (flag : (s latched).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (putNat n).length < cap) :
    let t := (copyUnary cursor field output latched).run (by omega : 0 < cap) input position s
    let written := emitted ++ putNat n
    (t cursor).val = before.length + (putNat n).length ∧ (t field).val = n ∧
      (t output).val = written.length ∧
      (t latched).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, k ≠ cursor → k ≠ field → k ≠ output → k ≠ latched → t k = s k := by
  let u := (SerializedScan.unary cursor field).run (by omega : 0 < cap) input position s
  obtain ⟨consumed, value, preserved⟩ :=
    SerializedScan.unary_correct input position hcap s cursor field hcf before after n tape fits start
  change (u cursor).val = _ at consumed
  change (u field).val = _ at value
  change ∀ k, k ≠ cursor → k ≠ field → u k = s k at preserved
  obtain ⟨written, bit, keep⟩ :=
    writeUnary_correct input position hcap hp u output latched field hol hlf emitted
      (by rwa [preserved output hoc hof])
      (by rwa [preserved latched hlc hlf])
      (by rwa [value])
  simp only [copyUnary, Code.run]
  refine ⟨?_, ?_, ?_, ?_, fun k kc kf ko kb => (keep k ko kb).trans (preserved k kc kf)⟩
  · exact (congrArg Fin.val (keep cursor hoc.symm hlc.symm)).trans consumed
  · exact (congrArg Fin.val (keep field hof.symm hlf.symm)).trans value
  · simpa only [value] using written
  · simpa only [value] using bit

/-- The total width and the size of a merged gate row are sums. Keep
both source fields and write the sum via a fresh temporary. -/
def writeSum {r : ℕ} (output latched temp left right : Fin r) : Code r :=
  .seq (.set temp (.arith .add (.reg left) (.reg right))) (writeUnary output latched temp)

theorem writeSum_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (output latched temp left right : Fin r) (hol : output ≠ latched)
    (hot : output ≠ temp) (hlt : latched ≠ temp) (front : List Bool)
    (offset : (s output).val = front.length)
    (flag : (s latched).val = ((Input.ofList front).read position).toNat)
    (room : front.length + (putNat ((s left).val + (s right).val)).length < cap) :
    let t := (writeSum output latched temp left right).run (by omega : 0 < cap) input position s
    let emitted := front ++ putNat ((s left).val + (s right).val)
    (t output).val = emitted.length ∧
      (t latched).val = ((Input.ofList emitted).read position).toNat ∧
      ∀ k, k ≠ output → k ≠ latched → k ≠ temp → t k = s k := by
  have sumLt : (s left).val + (s right).val < cap := by
    simp [putNat] at room
    omega
  let u := Function.update s temp ⟨(s left).val + (s right).val, sumLt⟩
  obtain ⟨a, b, keep⟩ := writeUnary_correct input position hcap hp u output latched temp hol hlt
    front (by simpa [u, Function.update_of_ne hot] using offset)
    (by simpa [u, Function.update_of_ne hlt] using flag) (by simpa [u] using room)
  simp only [writeSum, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt sumLt]
  exact ⟨by simpa [u] using a, by simpa [u] using b,
    fun k ko kb kt => (keep k ko kb).trans (Function.update_of_ne kt ..)⟩

/-- A parallel clock count is a maximum. The right operand supplies
the field only when it is strictly larger than the left operand. -/
def writeMax {r : ℕ} (output latched left right : Fin r) : Code r :=
  .branch (.arith .less (.reg left) (.reg right)) (writeUnary output latched right)
    (writeUnary output latched left)

theorem writeMax_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin r → Fin cap)
    (output latched left right : Fin r) (hol : output ≠ latched)
    (hll : latched ≠ left) (hlr : latched ≠ right) (front : List Bool)
    (offset : (s output).val = front.length)
    (flag : (s latched).val = ((Input.ofList front).read position).toNat)
    (room : front.length + (putNat (max (s left).val (s right).val)).length < cap) :
    let t := (writeMax output latched left right).run (by omega : 0 < cap) input position s
    let emitted := front ++ putNat (max (s left).val (s right).val)
    (t output).val = emitted.length ∧
      (t latched).val = ((Input.ofList emitted).read position).toNat ∧
      ∀ k, k ≠ output → k ≠ latched → t k = s k := by
  by_cases h : (s left).val < (s right).val
  · have hm := max_eq_right h.le
    have terms := writeUnary_correct input position hcap hp s output latched right hol hlr
      front offset flag (by rwa [hm] at room)
    simpa [writeMax, Code.run, Expr.eval, less_test hcap, h, hm] using terms
  · have hm := max_eq_left (Nat.le_of_not_gt h)
    have terms := writeUnary_correct input position hcap hp s output latched left hol hll
      front offset flag (by rwa [hm] at room)
    simpa [writeMax, Code.run, Expr.eval, less_test hcap, h, hm] using terms

end DepthReduction.Uniform.SerializedEmit
