module

public import DepthReduction.Uniform.SerializedScan

/-! # Fixed-register output spans

Register 5 counts how many output positions have been traversed. Register
7 retains the bit requested by the current query. Lists in the invariants
are proof data and are not retained by the counter machine.
-/

@[expose] public section

namespace DepthReduction.Uniform.CounterEmission

open CircuitCode

/-- The requested bit is valid once the emitted prefix has reached it. -/
def Captured {cap : ℕ} (front : List Bool) (pos : ℕ) (s : Fin 12 → Fin cap) : Prop :=
  (s 5).val = front.length ∧
    (pos < front.length → (s 7).val = ((Input.ofList front).read pos).toNat)

private def latch (len value : Expr 12) : Code 12 :=
  .branch (.arith .less .position (.reg 5)) .skip
    (.branch (.arith .less (.arith .sub .position (.reg 5)) len) (.set 7 value) .skip)

/-- Emit a span of the given length. The value expression is queried
only when the requested bit lies in the span. The length expression
must remain valid after the bit register is updated. -/
@[no_expose] def emit (len value : Expr 12) : Code 12 :=
  .seq (latch len value) (.set 5 (.arith .add (.reg 5) len))

theorem read_append_left (front chunk : List Bool) (pos : ℕ) (hp : pos < front.length) :
    (Input.ofList (front++chunk)).read pos = (Input.ofList front).read pos := by
  have hfull : pos < (front++chunk).length := by simp; omega
  change (if h : pos < (front++chunk).length then (front++chunk).get ⟨pos,h⟩ else false) =
    (if h : pos < front.length then front.get ⟨pos,h⟩ else false)
  rw [dite_eq_left hfull,dite_eq_left hp]
  exact List.getElem_append_left hp

theorem read_append_span (front chunk : List Bool) (pos : ℕ) (lo : front.length ≤ pos)
    (hi : pos < front.length+chunk.length) :
    (Input.ofList (front++chunk)).read pos = (Input.ofList chunk).read (pos-front.length) := by
  have hp : pos < (front++chunk).length := by simpa using hi
  have hq : pos-front.length < chunk.length := by omega
  change (if h : pos < (front++chunk).length then (front++chunk).get ⟨pos,h⟩ else false) =
    (if h : pos-front.length < chunk.length then chunk.get ⟨pos-front.length,h⟩ else false)
  rw [dite_eq_left hp,dite_eq_left hq]
  exact List.getElem_append_right lo

/-- The executable span updates only the latch and total counter. The
ghost prefix advances by the specified chunk and preserves the requested
bit even when it was latched by an earlier span. -/
theorem emit_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (len value : Expr 12) (front chunk : List Bool)
    (captured : Captured front pos s)
    (room : front.length+chunk.length < cap)
    (length : (len.eval (by omega : 0 < cap) input pos s).val = chunk.length)
    (length_stable : ∀ a : Fin cap,
      len.eval (by omega : 0 < cap) input pos (Function.update s 7 a) =
        len.eval (by omega : 0 < cap) input pos s)
    (bit : front.length ≤ pos → pos < front.length+chunk.length →
      (value.eval (by omega : 0 < cap) input pos s).val =
        ((Input.ofList chunk).read (pos-front.length)).toNat) :
    let t := (emit len value).run (by omega : 0 < cap) input pos s
    Captured (front++chunk) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  obtain ⟨start,flag⟩ := captured
  let selected := value.eval (by omega : 0 < cap) input pos s
  let u : Fin 12 → Fin cap :=
    if pos < front.length then s
    else if pos-front.length < chunk.length then Function.update s 7 selected else s
  have sub : (pos-front.length) % cap = pos-front.length :=
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hp)
  have latched : (latch len value).run (by omega : 0 < cap) input pos s = u := by
    simp only [latch,Code.run,Expr.eval,Nat.mod_eq_of_lt hp,Arith.eval,
      sub,start,length]
    by_cases old : pos < front.length <;>
      by_cases hit : pos-front.length < chunk.length <;>
      simp [u,selected,old,hit,Nat.mod_eq_of_lt hcap]
  have keep (k : Fin 12) (hk : k ≠ 7) : u k = s k := by
    by_cases old : pos < front.length <;>
      by_cases hit : pos-front.length < chunk.length <;>
      simp [u,old,hit,Function.update_of_ne hk]
  have len_u : (len.eval (by omega : 0 < cap) input pos u).val = chunk.length := by
    by_cases old : pos < front.length <;>
      by_cases hit : pos-front.length < chunk.length <;>
      simp [u,old,hit,length_stable,length]
  have out (within : pos < (front++chunk).length) :
      (u 7).val = ((Input.ofList (front++chunk)).read pos).toNat := by
    by_cases old : pos < front.length
    · rw [read_append_left _ _ _ old]
      simpa [u,old] using flag old
    · have hi : pos < front.length+chunk.length := by simpa using within
      have lo : front.length ≤ pos := Nat.le_of_not_gt old
      have hit : pos-front.length < chunk.length := by omega
      rw [read_append_span _ _ _ lo hi]
      simpa [u,old,hit,selected] using bit lo hi
  change Captured (front++chunk) pos ((emit len value).run _ input pos s) ∧ _
  simp only [emit,Code.run,latched,Expr.eval,Arith.eval,keep 5 (by decide : (5 : Fin 12) ≠ 7),
    start,len_u,Nat.mod_eq_of_lt room]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp
  · simpa only [Function.update_of_ne (by decide : (7 : Fin 12) ≠ 5)] using out
  · intro k k5 k7
    exact (Function.update_of_ne k5 ..).trans (keep k k7)

/-- A unary register 10 field includes its terminating false bit. -/
def emitUnary : Code 12 :=
  emit (.arith .add (.reg 10) (.const 1))
    (.arith .less (.arith .sub .position (.reg 5)) (.reg 10))

theorem emitUnary_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (front : List Bool) (captured : Captured front pos s)
    (room : front.length+(putNat (s 10).val).length < cap) :
    let t := emitUnary.run (by omega : 0 < cap) input pos s
    Captured (front ++ putNat (s 10).val) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  have field : (s 10).val+1 < cap := by simp [putNat] at room; omega
  have sub : (pos-front.length) % cap = pos-front.length :=
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hp)
  refine emit_correct input pos hcap hp s _ _ front (putNat (s 10).val) captured room ?_ ?_ ?_
  · simp [Expr.eval,Arith.eval,putNat,Nat.mod_eq_of_lt hcap,Nat.mod_eq_of_lt field]
  · intro a
    simp only [Expr.eval,Function.update_of_ne (by decide : (10 : Fin 12) ≠ 7)]
  · intro lo hi
    have endBit : pos-front.length ≤ (s 10).val := by simp [putNat] at hi; omega
    have raw := SerializedScan.read_unary_field [] [] (s 10).val (pos-front.length) endBit
    have read : (Input.ofList (putNat (s 10).val)).read (pos-front.length) =
        decide (pos-front.length < (s 10).val) := by simpa using raw
    simp only [Expr.eval,Nat.mod_eq_of_lt hp,Arith.eval,sub,captured.1,read]
    by_cases hit : pos-front.length < (s 10).val <;> simp [hit,Nat.mod_eq_of_lt hcap]

/-- The program copies the raw input interval beginning at register 8
and ending immediately before register 0. -/
def emitRaw : Code 12 :=
  emit (.arith .sub (.reg 0) (.reg 8)) (.bit (.arith .add (.reg 8) (.arith .sub .position (.reg 5))))

/-- The interval selected by the raw copy program. -/
def rawChunk (input : Input) (lo hi : ℕ) : List Bool :=
  (input.toList.drop lo).take (hi-lo)

theorem rawChunk_length (input : Input) (lo hi : ℕ) (fit : hi ≤ input.length) :
    (rawChunk input lo hi).length = hi-lo := by
  simp [rawChunk, Input.toList, Nat.min_eq_left (Nat.sub_le_sub_right fit _)]

theorem rawChunk_read (input : Input) (lo hi j : ℕ) (fit : hi ≤ input.length)
    (hj : j < hi-lo) : (Input.ofList (rawChunk input lo hi)).read j = input.read (lo+j) := by
  have hraw : j < (rawChunk input lo hi).length := by rwa [rawChunk_length _ _ _ fit]
  have hinput : lo+j < input.length := by omega
  change (if h : j < (rawChunk input lo hi).length then (rawChunk input lo hi).get ⟨j,h⟩ else false) =
    (if h : lo+j < input.length then input.bit ⟨lo+j,h⟩ else false)
  rw [dite_eq_left hraw,dite_eq_left hinput]
  change (rawChunk input lo hi)[j] = _
  change j < (List.take (hi-lo) (List.drop lo input.toList)).length at hraw
  change (List.take (hi-lo) (List.drop lo input.toList))[j]'hraw = _
  rw [List.getElem_take,List.getElem_drop]
  simp [Input.toList]

theorem emitRaw_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (front : List Bool) (captured : Captured front pos s)
    (fit : (s 0).val ≤ input.length)
    (room : front.length+((s 0).val-(s 8).val) < cap) :
    let t := emitRaw.run (by omega : 0 < cap) input pos s
    Captured (front ++ rawChunk input (s 8).val (s 0).val) pos t ∧
      ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  have clen := rawChunk_length input (s 8).val (s 0).val fit
  have rawLen : (s 0).val-(s 8).val < cap := (Nat.sub_le _ _).trans_lt (s 0).isLt
  have sub : (pos-front.length) % cap = pos-front.length :=
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hp)
  refine emit_correct input pos hcap hp s _ _ front _ captured (by simpa only [clen] using room) ?_ ?_ ?_
  · simp [Expr.eval,Arith.eval,Nat.mod_eq_of_lt rawLen,clen]
  · intro a
    simp only [Expr.eval,Function.update_of_ne (by decide : (0 : Fin 12) ≠ 7),
      Function.update_of_ne (by decide : (8 : Fin 12) ≠ 7)]
  · intro lo hi
    have inside : pos-front.length < (s 0).val-(s 8).val := by rw [clen] at hi; omega
    have addr : (s 8).val+(pos-front.length) < cap := by
      have b := (s 0).isLt
      omega
    simp only [Expr.eval,Nat.mod_eq_of_lt hp,Arith.eval,sub,captured.1,Nat.mod_eq_of_lt addr]
    rw [rawChunk_read _ _ _ _ fit inside]
    cases input.read ((s 8).val+(pos-front.length)) <;> simp [Nat.mod_eq_of_lt hcap]

/-- When the input is already split at the cursor endpoints, the raw
copy is exactly the intervening record. -/
theorem emitRaw_correct_on_append {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (front before chunk after : List Bool)
    (tape : input = Input.ofList (before++chunk++after))
    (captured : Captured front pos s) (left : (s 8).val = before.length)
    (right : (s 0).val = before.length+chunk.length)
    (room : front.length+chunk.length < cap) :
    let t := emitRaw.run (by omega : 0 < cap) input pos s
    Captured (front ++ chunk) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  have fit : (s 0).val ≤ input.length := by simp [tape,Input.ofList,right]
  have len : (s 0).val-(s 8).val = chunk.length := by rw [left,right,Nat.add_sub_cancel_left]
  have raw : rawChunk input (s 8).val (s 0).val = chunk := by
    simp [rawChunk,tape,left,right,List.append_assoc]
  simpa only [raw] using emitRaw_correct input pos hcap hp s front captured fit (by rwa [len])

/-- A literal terminator or flag bit is a one-position output span. -/
def emitBit (b : Bool) : Code 12 := emit (.const 1) (.const b.toNat)

theorem emitBit_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (front : List Bool) (captured : Captured front pos s) (b : Bool)
    (room : front.length+1 < cap) :
    let t := (emitBit b).run (by omega : 0 < cap) input pos s
    Captured (front ++ [b]) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → t k = s k := by
  refine emit_correct input pos hcap hp s _ _ front [b] captured room ?_ ?_ ?_
  · simp [Expr.eval,Nat.mod_eq_of_lt hcap]
  · intro _
    rfl
  · intro lo hi
    have at0 : pos-front.length = 0 := by simp only [List.length_singleton] at hi; omega
    rw [at0]
    cases b <;> simp [Expr.eval,Input.read,Input.ofList,Nat.mod_eq_of_lt hcap]

end DepthReduction.Uniform.CounterEmission
