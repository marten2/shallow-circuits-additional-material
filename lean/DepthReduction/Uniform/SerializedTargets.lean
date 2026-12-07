module

public import DepthReduction.Uniform.SerializedScan

/-! # Individual target fields in a serialized fanout gate -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

/-- After reading a unary-list count, skip the requested number of
fields and read the selected one into `field`. -/
def natFieldAt {r : ℕ} (cursor count field : Fin r) (index : Expr r) : Code r :=
  .seq (unary cursor count) (.seq (.repeat index (unary cursor field)) (unary cursor field))

theorem natFieldAt_correct {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (cursor count field : Fin r) (hc : cursor ≠ count) (hf : cursor ≠ field)
    (index : Expr r) (before after : List ℕ) (x : ℕ) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putNat (before ++ x :: after) ++ suffix))
    (fits : input.length < cap) (start : (s cursor).val = front.length)
    (idx : ∀ u : Fin r → Fin cap,
      (index.eval (by omega : 0 < cap) input pos u).val = before.length) :
    let t := (natFieldAt cursor count field index).run (by omega : 0 < cap) input pos s
    (t field).val = x ∧
      (t cursor).val = front.length + (putNat (before ++ x :: after).length).length +
        (before.flatMap putNat).length + (putNat x).length := by
  let entries := before ++ x :: after
  let header := putNat entries.length
  let u := (unary cursor count).run (by omega : 0 < cap) input pos s
  have head : input = Input.ofList (front ++ header ++ (entries.flatMap putNat ++ suffix)) := by
    simpa only [entries, header, putList, List.append_assoc] using tape
  have uc : (u cursor).val = front.length + header.length :=
    (unary_correct input pos hcap s cursor count hc front (entries.flatMap putNat ++ suffix)
      entries.length head fits start).1
  have prior : input = Input.ofList
      ((front ++ header) ++ before.flatMap putNat ++ (putNat x ++ after.flatMap putNat ++ suffix)) := by
    simpa only [entries, List.flatMap_append, List.flatMap_cons, List.append_assoc] using head
  have done := repeat_correct input pos (by omega : 0 < cap) (unary cursor field) cursor
    (fun _ => False) putNat (fun val pre rest st eq begin_ =>
      ⟨(unary_correct input pos hcap st cursor field hf pre rest val eq fits begin_).1,
        fun _ bad => bad.elim⟩)
    before (front ++ header) (putNat x ++ after.flatMap putNat ++ suffix) u prior
    (by simpa only [List.length_append] using uc)
  have selected : input = Input.ofList
      (((front ++ header) ++ before.flatMap putNat) ++ putNat x ++ (after.flatMap putNat ++ suffix)) := by
    simpa only [List.append_assoc] using prior
  obtain ⟨tc, tx, _⟩ := unary_correct input pos hcap _ cursor field hf
    ((front ++ header) ++ before.flatMap putNat) (after.flatMap putNat ++ suffix) x selected fits
    (by simpa only [List.length_append] using done.1)
  simp only [natFieldAt, Code.run, idx]
  exact ⟨tx, by simpa only [header, entries, List.length_append] using tc⟩

/-- Read any in-range target from an isolated fanout record. The input
is the actual gate encoding, including its opcode, control and count. -/
def fanoutTargetQuery : Query :=
  .counter ⟨2, 2, .seq (unary 0 1) (.seq (unary 0 1)
    (.seq (natFieldAt 0 1 2 .position) (.set 0 (.reg 2))))⟩

theorem fanoutTargetQuery_eval_of_shape (control : ℕ) (before after : List ℕ) (target : ℕ) :
    fanoutTargetQuery.eval (Input.ofList (putGate (.fanout control (before ++ target :: after))))
      before.length = target := by
  let entries := before ++ target :: after
  let t := Input.ofList (putGate (.fanout control entries))
  let cap := (t.length+2)^3
  let pos := before.length
  have cap2 : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : t.length < cap := by
    have h : t.length + 2 ≤ cap := by
      dsimp [cap]
      simpa using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have beforeLt : before.length < t.length := by
    simp [t, entries, Input.ofList, putGate, putList, putNat]
    omega
  let init : Fin 3 → Fin cap := fun _ => ⟨0, by omega⟩
  let a := (unary 0 1).run (by omega : 0 < cap) t pos init
  let b := (unary 0 1).run (by omega : 0 < cap) t pos a
  have ac : (a 0).val = (putNat 4).length := by
    simpa only [List.length_nil, Nat.zero_add] using
      (unary_correct t pos cap2 init 0 1 (by decide) []
        (putNat control ++ putList putNat entries) 4 (by simp [t, putGate, List.append_assoc])
        fits rfl).1
  have bc : (b 0).val = (putNat 4 ++ putNat control).length := by
    simpa only [List.length_append] using
      (unary_correct t pos cap2 a 0 1 (by decide) (putNat 4) (putList putNat entries)
        control (by rfl) fits ac).1
  have tape : t = Input.ofList ((putNat 4 ++ putNat control) ++
      putList putNat (before ++ target :: after) ++ []) := by simp [t, entries, putGate]
  have h := natFieldAt_correct t pos cap2 b 0 1 2 (by decide) (by decide)
    .position before after target (putNat 4 ++ putNat control) [] tape fits bc
    (fun _ => Nat.mod_eq_of_lt (beforeLt.trans fits))
  simp only [fanoutTargetQuery, Query.eval, CounterMachine.eval, CounterMachine.capacity, Code.run,
    Expr.eval, Function.update_self]
  exact h.1

theorem fanoutTargetQuery_eval (control : ℕ) (targets : List ℕ) (index : Fin targets.length) :
    fanoutTargetQuery.eval (Input.ofList (putGate (.fanout control targets))) index.val =
      targets[index.val] := by
  have split := List.take_append_drop index.val targets
  rw [List.drop_eq_getElem_cons index.isLt] at split
  have h := fanoutTargetQuery_eval_of_shape control (targets.take index.val)
    (targets.drop (index.val+1)) targets[index.val]
  rw [split, List.length_take, Nat.min_eq_left index.isLt.le] at h
  exact h

end DepthReduction.Uniform.SerializedScan
