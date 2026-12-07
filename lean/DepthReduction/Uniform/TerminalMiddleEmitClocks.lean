module

public import DepthReduction.Uniform.TerminalMiddleEmitRow

/-! # Repeated native middle clock emission

The input is reread from its saved term cursor for each clock. The
output cursor and bit latch continue across all the row records.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open CircuitCode CounterEmission SerializedScan TerminalMiddleBank TerminalOriginTape

def shiftedRowBits (shift : ℕ) (row : List GateCode) : List Bool :=
  putList putGate (row.map (GateCode.mapWires (shift + ·)))

theorem bankRowBits_at (shift : ℕ) (bank : List (List ℕ)) (n : ℕ) (row : List GateCode)
    (atRow : (middleBankCode bank).clocks[n]? = some row) :
    bankRowBits shift bank n = shiftedRowBits shift row := by
  rw [bankRowBits_eq, show bankRow bank n = row by simp [bankRow, atRow], shiftedRowBits]

/-- Restart the bank cursor from register 8 and wire shift from register 4. -/
def emitNextRow : Code 12 :=
  .seq (.set 0 (.reg 8)) (.seq (.set 9 (.reg 4))
    (.seq emitBankRow (.set 2 (.arith .add (.reg 2) (.const 1)))))

theorem emitNextRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (count : (s 3).val = bank.length) (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 8).val = pre.length)
    (captured : Captured front pos s)
    (room : (front ++ bankRowBits (s 4).val bank clock.val).length < cap)
    (shiftFit : (s 4).val + wireOffset bank < cap) :
    let t := emitNextRow.run (by omega : 0 < cap) input pos s
    (t 2).val = clock.val + 1 ∧ t 3 = s 3 ∧ t 4 = s 4 ∧ t 8 = s 8 ∧
      Captured (front ++ bankRowBits (s 4).val bank clock.val) pos t := by
  let ok : 0 < cap := by omega
  let u := Function.update (Function.update s 0 (s 8)) 9 (s 4)
  let v := emitBankRow.run ok input pos u
  have uKeep (k : Fin 12) (h₀ : k ≠ 0) (h₉ : k ≠ 9) : u k = s k :=
    (Function.update_of_ne h₉ ..).trans (Function.update_of_ne h₀ ..)
  have u₀ : (u 0).val = pre.length := by
    simpa [u] using cursor
  have u₉ : u 9 = s 4 := by simp [u]
  have capU : Captured front pos u := by
    simpa only [Captured, uKeep 5 (by decide) (by decide), uKeep 7 (by decide) (by decide)]
      using captured
  obtain ⟨_, _, out, v₂, v₃, v₄, v₈⟩ := emitBankRow_correct input pos (by omega) hp u bank clock degree
    (by rwa [uKeep 2 (by decide) (by decide)]) (by rwa [uKeep 3 (by decide) (by decide)])
    pre post front tape fit u₀ capU (by simpa only [u₉] using room)
    (by simpa only [u₉] using shiftFit)
  have clockNext : (v 2).val + 1 < cap := by
    rw [show v 2 = u 2 from v₂, uKeep 2 (by decide) (by decide), atClock]
    have hc := clock.isLt
    omega
  have run : emitNextRow.run ok input pos s =
      Function.update v 2 ⟨(v 2).val + 1, clockNext⟩ := by
    simp [emitNextRow, Code.run, Expr.eval, Arith.eval, v, u,
      Nat.mod_eq_of_lt (by omega : 1 < cap)]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt clockNext)
  simp only [run]
  have clockVal : (v 2).val = clock.val := by
    rw [show v 2 = u 2 from v₂, uKeep 2 (by decide) (by decide), atClock]
  exact ⟨by simp [clockVal],
    (Function.update_of_ne (by decide : (3 : Fin 12) ≠ 2) ..).trans
      (v₃.trans (uKeep 3 (by decide) (by decide))),
    (Function.update_of_ne (by decide : (4 : Fin 12) ≠ 2) ..).trans
      (v₄.trans (uKeep 4 (by decide) (by decide))),
    (Function.update_of_ne (by decide : (8 : Fin 12) ≠ 2) ..).trans
      (v₈.trans (by simp [u])),
    by simpa only [Captured, u₉, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 2),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 2)] using out⟩

/-- The input count register is evaluated once, before the first row. -/
def emitMiddleClocks : Code 12 := .repeat (.reg 1) emitNextRow

theorem emitMiddleClocks_iterate {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) (count : (s 3).val = bank.length)
    (pre post front : List Bool) (before remaining : List (List GateCode))
    (split : (middleBankCode bank).clocks = before ++ remaining) (atClock : (s 2).val = before.length)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 8).val = pre.length)
    (captured : Captured front pos s)
    (room : (front ++ remaining.flatMap (shiftedRowBits (s 4).val)).length < cap)
    (shiftFit : (s 4).val + wireOffset bank < cap) :
    let t := (emitNextRow.run (by omega : 0 < cap) input pos)^[remaining.length] s
    (t 2).val = before.length + remaining.length ∧ t 3 = s 3 ∧ t 4 = s 4 ∧ t 8 = s 8 ∧
      Captured (front ++ remaining.flatMap (shiftedRowBits (s 4).val)) pos t := by
  induction remaining generalizing s front before with
  | nil => simpa [atClock] using captured
  | cons row rest ih =>
    have le := (middleBankCode_bounds bank degree).2.1
    rw [split, List.length_append, List.length_cons] at le
    let c : Fin 49 := ⟨before.length, by omega⟩
    have atRow : (middleBankCode bank).clocks[c.val]? = some row := by simp [c, split]
    have eq := bankRowBits_at (s 4).val bank c.val row atRow
    let u := emitNextRow.run (by omega : 0 < cap) input pos s
    obtain ⟨u₂, u₃, u₄, u₈, out⟩ := emitNextRow_correct input pos hcap hp s bank c degree atClock
      count pre post front tape fit cursor captured (by rw [eq]; simp at room ⊢; omega) shiftFit
    have split' : (middleBankCode bank).clocks = (before ++ [row]) ++ rest := by
      simpa only [List.append_assoc, List.singleton_append] using split
    have uClock : (u 2).val = (before ++ [row]).length := by simpa [c] using u₂
    have restFits : (front ++ shiftedRowBits (s 4).val row ++ rest.flatMap (shiftedRowBits (s 4).val)).length < cap := by
      simpa [List.append_assoc] using room
    obtain ⟨v₂, v₃, v₄, v₈, done⟩ := ih u (by rwa [show u 3 = s 3 from u₃])
      (front ++ shiftedRowBits (s 4).val row) (before ++ [row]) split' uClock (by rwa [show u 8 = s 8 from u₈])
      (by simpa only [eq] using out) (by simpa only [show u 4 = s 4 from u₄] using restFits)
      (by simpa only [show u 4 = s 4 from u₄] using shiftFit)
    simp only [List.length_cons, Function.iterate_succ_apply]
    exact ⟨by simpa [Nat.succ_add_eq_add_succ] using v₂, v₃.trans u₃, v₄.trans u₄, v₈.trans u₈,
      by simpa [show u 4 = s 4 from u₄, List.append_assoc] using done⟩

theorem emitMiddleClocks_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 49 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) (count : (s 3).val = bank.length)
    (pre post front : List Bool)
    (depth : (s 1).val = (middleBankCode bank).clocks.length) (atClock : (s 2).val = 0)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 8).val = pre.length)
    (captured : Captured front pos s)
    (room : (front ++ (middleBankCode bank).clocks.flatMap (shiftedRowBits (s 4).val)).length < cap)
    (shiftFit : (s 4).val + wireOffset bank < cap) :
    let t := emitMiddleClocks.run (by omega : 0 < cap) input pos s
    (t 2).val = (middleBankCode bank).clocks.length ∧ t 3 = s 3 ∧ t 4 = s 4 ∧ t 8 = s 8 ∧
      Captured (front ++ (middleBankCode bank).clocks.flatMap (shiftedRowBits (s 4).val)) pos t := by
  simpa only [emitMiddleClocks, Code.run, Expr.eval, depth, List.length_nil, Nat.zero_add] using
    emitMiddleClocks_iterate input pos hcap hp s bank degree count pre post front []
      (middleBankCode bank).clocks rfl atClock tape fit cursor captured room shiftFit

end DepthReduction.Uniform.TerminalMiddleEmit
