module

public import DepthReduction.Uniform.TerminalMiddleEmit

/-! # Emitting the routed gate payload of a middle clock

One bank traversal emits the individual term rows in order. The shift is
incremented by each term's full private width, including terms that emit
no gates in this clock.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open CircuitCode CounterEmission SerializedScan TerminalOrigins TerminalMiddle
  TerminalMiddleBank TerminalOriginTape

def bankRow (bank : List (List ℕ)) (clock : ℕ) : List GateCode :=
  ((middleBankCode bank).clocks[clock]?).getD []

theorem bankRow_cons (term : List ℕ) (bank : List (List ℕ)) (clock : ℕ) :
    bankRow (term :: bank) clock = termClockRow term clock ++
      (bankRow bank clock).map (GateCode.mapWires (blockWidth term + ·)) := by
  simp only [bankRow, middleBankCode_cons, parallelCode, parallelRows_lookup, termClockRow]
  rw [List.getElem?_map]
  cases h : (middleBankCode bank).clocks[clock]? <;> rfl

@[simp] theorem wireOffset_cons (term : List ℕ) (bank : List (List ℕ)) :
    wireOffset (term :: bank) = blockWidth term + wireOffset bank := rfl

theorem rowBits_append (shift : ℕ) (xs ys : List GateCode) :
    rowBits shift (xs ++ ys) = rowBits shift xs ++ rowBits shift ys := by
  simp [rowBits]

theorem rowBits_shift (shift offset : ℕ) (row : List GateCode) :
    rowBits shift (row.map (GateCode.mapWires (offset + ·))) =
      rowBits (shift + offset) row := by
  simp only [rowBits, List.flatMap_map]
  congr
  funext g
  cases g <;> simp [GateCode.mapWires, Nat.add_assoc, List.map_map, Function.comp_def]

/-- Advance register 9 by the private width of the term in register 1. -/
def advanceShift : Code 12 :=
  codeAt (.reg 1) (List.ofFn fun d : Fin 13 =>
    .set 9 (.arith .add (.reg 9) (.const ((monomialCode (List.replicate d.val ())).width))))

theorem advanceShift_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ)
    (degree : term.length ≤ 12) (arity : (s 1).val = term.length)
    (room : (s 9).val + blockWidth term < cap) :
    advanceShift.run (by omega : 0 < cap) input pos s =
      Function.update s 9 ⟨(s 9).val + blockWidth term, room⟩ := by
  rw [advanceShift, codeAt_ofFn_run input pos hcap s 1 _ ⟨term.length, by omega⟩ arity]
  have fit : blockWidth term < cap := by omega
  have width : (monomialCode (List.replicate term.length ())).width = blockWidth term := by
    rw [← monomialCode_arity term]
    rfl
  simp [Code.run, Expr.eval, Arith.eval, width, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt room]

def emitBankStep : Code 12 := .seq emitTermRow advanceShift

theorem emitBankStep_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (term : List ℕ) (clock : Fin 49)
    (degree : term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ putTerm term ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (captured : Captured front pos s)
    (room : front.length + (rowBits (s 9).val (termClockRow term clock.val)).length < cap)
    (shiftFit : (s 9).val + blockWidth term < cap) :
    let t := emitBankStep.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (putTerm term).length ∧
      (t 9).val = (s 9).val + blockWidth term ∧
      Captured (front ++ rowBits (s 9).val (termClockRow term clock.val)) pos t ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 11 → t k = s k := by
  let u := emitTermRow.run (by omega : 0 < cap) input pos s
  obtain ⟨uCursor, uArity, uOut, uFrame⟩ := emitTermRow_correct input pos hcap hp s term clock
    degree atClock pre post front tape fit cursor captured room
  have sameShift : u 9 = s 9 := uFrame 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have advance := advanceShift_run input pos hcap u term degree uArity
    (by simpa only [sameShift] using shiftFit)
  have run : emitBankStep.run (by omega : 0 < cap) input pos s =
      advanceShift.run (by omega : 0 < cap) input pos u := rfl
  simp only [run, advance]
  exact ⟨by simpa [Function.update_of_ne (by decide : (0 : Fin 12) ≠ 9)] using uCursor,
    by simp [sameShift],
    by simpa [Captured, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 9),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 9)] using uOut,
    fun k h₀ h₁ h₅ h₇ h₉ h₁₀ h₁₁ => (Function.update_of_ne h₉ ..).trans (uFrame k h₀ h₁ h₅ h₇ h₁₀ h₁₁)⟩

/-- Emit the current clock payload for the register 3 number of terms. -/
def emitBankPayload : Code 12 := .repeat (.reg 3) emitBankStep

theorem emitBankPayload_iterate {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (captured : Captured front pos s)
    (room : front.length + (rowBits (s 9).val (bankRow bank clock.val)).length < cap)
    (shiftFit : (s 9).val + wireOffset bank < cap) :
    let t := (emitBankStep.run (by omega : 0 < cap) input pos)^[bank.length] s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 9).val = (s 9).val + wireOffset bank ∧
      Captured (front ++ rowBits (s 9).val (bankRow bank clock.val)) pos t ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 11 → t k = s k := by
  induction bank generalizing s pre front with
  | nil =>
    have empty : bankRow [] clock.val = [] := by cases clock.val <;> rfl
    simp [empty, rowBits, cursor, wireOffset, captured]
  | cons term bank ih =>
    let u := emitBankStep.run (by omega : 0 < cap) input pos s
    have pieces : rowBits (s 9).val (bankRow (term :: bank) clock.val) =
        rowBits (s 9).val (termClockRow term clock.val) ++
          rowBits ((s 9).val + blockWidth term) (bankRow bank clock.val) := by
      rw [bankRow_cons, rowBits_append, rowBits_shift]
    rw [pieces, List.length_append] at room
    rw [wireOffset_cons] at shiftFit
    have head : input = Input.ofList (pre ++ putTerm term ++ (bank.flatMap putTerm ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨uCursor, uShift, uOut, uFrame⟩ := emitBankStep_correct input pos hcap hp s term clock
      (degree term (by simp)) atClock pre (bank.flatMap putTerm ++ post) front head fit cursor captured
      (by omega) (by omega)
    have uClock : (u 2).val = clock.val :=
      (congrArg Fin.val (uFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))).trans atClock
    have tail : input = Input.ofList ((pre ++ putTerm term) ++ bank.flatMap putTerm ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have uCursor' : (u 0).val = (pre ++ putTerm term).length := by
      simpa only [List.length_append] using uCursor
    have uShiftFit : (u 9).val + wireOffset bank < cap := by
      change (u 9).val = _ at uShift
      omega
    have uRoom : (front ++ rowBits (s 9).val (termClockRow term clock.val)).length +
        (rowBits (u 9).val (bankRow bank clock.val)).length < cap := by
      change (u 9).val = _ at uShift
      rw [uShift, List.length_append]
      omega
    obtain ⟨vCursor, vShift, vOut, vFrame⟩ := ih u (fun t mem => degree t (by simp [mem]))
      uClock (pre ++ putTerm term) (front ++ rowBits (s 9).val (termClockRow term clock.val))
      tail uCursor' uOut uRoom uShiftFit
    simp only [List.length_cons, Function.iterate_succ_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [List.flatMap_cons, Nat.add_assoc] using vCursor
    · change (u 9).val = _ at uShift
      simpa [uShift, Nat.add_assoc] using vShift
    · change (u 9).val = _ at uShift
      simpa [uShift, pieces, List.append_assoc] using vOut
    · exact fun k h₀ h₁ h₅ h₇ h₉ h₁₀ h₁₁ =>
        (vFrame k h₀ h₁ h₅ h₇ h₉ h₁₀ h₁₁).trans (uFrame k h₀ h₁ h₅ h₇ h₉ h₁₀ h₁₁)

theorem emitBankPayload_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (count : (s 3).val = bank.length) (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (captured : Captured front pos s)
    (room : front.length + (rowBits (s 9).val (bankRow bank clock.val)).length < cap)
    (shiftFit : (s 9).val + wireOffset bank < cap) :
    let t := emitBankPayload.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 9).val = (s 9).val + wireOffset bank ∧
      Captured (front ++ rowBits (s 9).val (bankRow bank clock.val)) pos t ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 11 → t k = s k := by
  simpa only [emitBankPayload, Code.run, Expr.eval, count] using emitBankPayload_iterate
    input pos hcap hp s bank clock degree atClock pre post front tape fit cursor captured room shiftFit

end DepthReduction.Uniform.TerminalMiddleEmit
