module

public import DepthReduction.Uniform.SerializedScan

/-! # Scanning the raw receiver occurrences

Each occurrence contains an owner and a destination, in the order
encountered in the symbolic banks. The scanner retains the two current
fields and skips all records preceding the requested one. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode SerializedScan

abbrev Event := ℕ × ℕ

def putEvent (e : Event) : List Bool := putNat e.1 ++ putNat e.2

def eventTape (events : List Event) : Input := Input.ofList (putList putEvent events)

def scanEvent : Code 4 := .seq (unary 0 2) (unary 0 3)

theorem scanEvent_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 4 → Fin cap) (e : Event) (pre tail : List Bool)
    (tape : input = Input.ofList (pre ++ putEvent e ++ tail))
    (fits : input.length < cap) (start : (s 0).val = pre.length) :
    let u := scanEvent.run (by omega : 0 < cap) input pos s
    (u 0).val = pre.length + (putEvent e).length ∧ (u 2).val = e.1 ∧ (u 3).val = e.2 := by
  let u := (unary 0 2).run (by omega : 0 < cap) input pos s
  have a : input = Input.ofList (pre ++ putNat e.1 ++ (putNat e.2 ++ tail)) := by
    simpa only [putEvent, List.append_assoc] using tape
  obtain ⟨cursor, val, _⟩ := unary_correct input pos hcap s 0 2 (by decide) pre
    (putNat e.2 ++ tail) e.1 a fits start
  have b : input = Input.ofList ((pre ++ putNat e.1) ++ putNat e.2 ++ tail) := by
    simpa only [List.append_assoc] using a
  obtain ⟨cursor', val', keep⟩ := unary_correct input pos hcap u 0 3 (by decide) (pre ++ putNat e.1)
    tail e.2 b fits (by simpa only [List.length_append] using cursor)
  simp only [scanEvent, Code.run]
  exact ⟨by simpa only [putEvent, List.length_append, Nat.add_assoc] using cursor',
    (congrArg Fin.val (keep 2 (by decide) (by decide))).trans val, val'⟩

def eventCount : Query := .counter ⟨3,2,.seq (unary 0 1) (.set 0 (.reg 1))⟩

def eventProbe (field : Fin 4) : Query :=
  .counter ⟨3,2,.seq (unary 0 1) (.seq (.repeat .position scanEvent) (.seq scanEvent (.set 0 (.reg field))))⟩

theorem eventTape_size (events : List Event) :
    events.length ≤ (eventTape events).length := by
  simp [eventTape, Input.ofList, putList, putNat]

theorem eventCount_eval (events : List Event) (pos : ℕ) :
    eventCount.eval (eventTape events) pos = events.length := by
  let t := eventTape events
  let cap := (t.length+2)^3
  have hp : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fit : t.length < cap := by
    have h : t.length+2 ≤ cap := by
      simpa only [Nat.pow_one] using
        (Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (3:ℕ)))
    omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  have h := unary_correct t pos hp s 0 1 (by decide) [] (events.flatMap putEvent)
    events.length (by simp [t, eventTape, putList]) fit rfl
  change (((unary 0 1).run (by omega) t pos s) 1).val = _
  exact h.2.1

set_option maxHeartbeats 500000 in
theorem eventProbe_eval (events : List Event) (i : Fin events.length) :
    (eventProbe 2).eval (eventTape events) i.val = events[i.val].1 ∧
      (eventProbe 3).eval (eventTape events) i.val = events[i.val].2 := by
  let t := eventTape events
  let cap := (t.length+2)^3
  have hp : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fit : t.length < cap := by
    have h : t.length+2 ≤ cap := by
      simpa only [Nat.pow_one] using
        (Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (3:ℕ)))
    omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (unary 0 1).run (by omega : 0 < cap) t i.val s
  let pre := events.take i.val
  let post := events.drop (i.val+1)
  let e := events[i.val]
  have shape : events = pre ++ e :: post := by
    have h := List.take_append_drop i.val events
    rw [List.drop_eq_getElem_cons i.isLt] at h
    exact h.symm
  have before : pre.length = i.val := by simp [pre]
  have h := unary_correct t i.val hp s 0 1 (by decide) [] (events.flatMap putEvent)
    events.length (by simp [t, eventTape, putList]) fit rfl
  let front := putNat events.length
  let b := (scanEvent.run (by omega : 0 < cap) t i.val)^[pre.length] a
  have atPre : t = Input.ofList (front ++ pre.flatMap putEvent ++ (putEvent e ++ post.flatMap putEvent)) := by
    have hc := congrArg (List.flatMap putEvent) shape
    simpa only [t, eventTape, front, putList, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      using congrArg (fun w => Input.ofList (putNat events.length ++ w)) hc
  have cursor : (b 0).val = front.length + (pre.flatMap putEvent).length :=
    (repeat_correct t i.val (by omega) scanEvent 0 (fun _ => False) putEvent
      (fun e pre tail s tape start => ⟨(scanEvent_correct t i.val hp s e pre tail tape fit start).1,
        fun _ h => h.elim⟩) pre front (putEvent e ++ post.flatMap putEvent) a atPre
      (by simpa only [List.length_nil, Nat.zero_add] using h.1)).1
  obtain ⟨_, owner, dest⟩ := scanEvent_correct t i.val hp b e (front ++ pre.flatMap putEvent)
    (post.flatMap putEvent) (by simpa only [List.append_assoc] using atPre) fit
    (by simpa only [List.length_append] using cursor)
  have fits : i.val < cap := (i.isLt.trans_le (eventTape_size events)).trans fit
  let finish := fun k : ℕ => scanEvent.run (by omega : 0 < cap) t i.val
    ((scanEvent.run (by omega : 0 < cap) t i.val)^[k] a)
  have matched : finish (i.val % cap) = finish pre.length := by
    apply congrArg finish
    exact (Nat.mod_eq_of_lt fits).trans before.symm
  simp only [eventProbe, Query.eval, CounterMachine.eval, CounterMachine.capacity, Code.run,
    Expr.eval, Function.update_self]
  change (finish (i.val % cap) 2).val = e.1 ∧ (finish (i.val % cap) 3).val = e.2
  rw [matched]
  exact ⟨owner, dest⟩

theorem eventField_bound (events : List Event) (e : Event) (mem : e ∈ events) :
    e.1 ≤ (eventTape events).length ∧ e.2 ≤ (eventTape events).length := by
  have inside : (putEvent e).length ≤ (events.flatMap putEvent).length := by
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
    simp [List.flatMap_append]
    omega
  simp [eventTape, Input.ofList, putList, putNat, putEvent] at inside ⊢
  omega

end DepthReduction.Uniform.TerminalMergeReceiver
