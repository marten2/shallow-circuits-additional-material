module

public import DepthReduction.Uniform.CounterEmission
public import DepthReduction.Uniform.TerminalMiddleBank
public import DepthReduction.Uniform.TerminalOriginTape

/-! # Emitting middle gate records

Private middle patterns depend only on monomial degree. Fixed tables
select code from those checked patterns. The selected code adds the
running private-wire origin to each wire field before unary emission;
gate tags and target counts are emitted without a shift.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open CircuitCode CounterEmission SerializedScan TerminalOrigins TerminalMiddle
  TerminalMiddleBank TerminalOriginTape

/-- The first field says whether the unary value is a wire number. -/
def gateFields : GateCode → List (Bool × ℕ)
  | .H q => [(false, 0), (true, q)]
  | .S q => [(false, 1), (true, q)]
  | .T q => [(false, 2), (true, q)]
  | .cnot q t => [(false, 3), (true, q), (true, t)]
  | .fanout q ts => [(false, 4), (true, q), (false, ts.length)] ++ ts.map (true, ·)

def fieldValue (shift : ℕ) (field : Bool × ℕ) : ℕ :=
  if field.1 then shift + field.2 else field.2

def fieldsBits (shift : ℕ) (fields : List (Bool × ℕ)) : List Bool :=
  fields.flatMap (fun f => putNat (fieldValue shift f))

theorem fieldsBits_gate (shift : ℕ) (gate : GateCode) :
    fieldsBits shift (gateFields gate) = putGate (gate.mapWires (shift + ·)) := by
  cases gate <;>
    simp [fieldsBits, gateFields, fieldValue, GateCode.mapWires, putGate, putList, List.flatMap_map,
      List.append_assoc]

/-- Gate payload only. The enclosing row header is emitted separately. -/
def rowBits (shift : ℕ) (row : List GateCode) : List Bool :=
  row.flatMap (fun g => putGate (g.mapWires (shift + ·)))

theorem fieldsBits_row (shift : ℕ) (row : List GateCode) :
    fieldsBits shift (row.flatMap gateFields) = rowBits shift row := by
  induction row with
  | nil => rfl
  | cons gate row ih =>
    simp only [List.flatMap_cons, fieldsBits, List.flatMap_append]
    exact congrArg₂ List.append (fieldsBits_gate shift gate) ih

/-- Register 9 supplies the wire shift. Register 10 is an emitter scratch. -/
def emitField (field : Bool × ℕ) : Code 12 :=
  .seq (.set 10 (if field.1 then .arith .add (.reg 9) (.const field.2) else .const field.2))
    emitUnary

theorem emitField_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (front : List Bool) (field : Bool × ℕ)
    (captured : Captured front pos s)
    (room : front.length + (putNat (fieldValue (s 9).val field)).length < cap) :
    let t := (emitField field).run (by omega : 0 < cap) input pos s
    Captured (front ++ putNat (fieldValue (s 9).val field)) pos t ∧
      ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have valFit : fieldValue (s 9).val field < cap := by simp [putNat] at room; omega
  let u := Function.update s 10 ⟨fieldValue (s 9).val field, valFit⟩
  have assign :
      (Code.set (10 : Fin 12)
        (if field.1 then .arith .add (.reg 9) (.const field.2) else .const field.2)).run
      (by omega : 0 < cap) input pos s = u := by
    rcases field with ⟨tag, value⟩
    cases tag
    · have constFit : value < cap := valFit
      simp [u, Code.run, Expr.eval, fieldValue, Nat.mod_eq_of_lt constFit]
    · have shiftFit : (s 9).val + value < cap := by simpa [fieldValue] using valFit
      have constFit : value < cap := by omega
      simp [u, Code.run, Expr.eval, Arith.eval, fieldValue, Nat.mod_eq_of_lt constFit,
        Nat.mod_eq_of_lt shiftFit]
  have capU : Captured front pos u := by
    simpa [Captured, u, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 10),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 10)] using captured
  have valU : (u 10).val = fieldValue (s 9).val field := by simp [u]
  obtain ⟨out, frame⟩ := emitUnary_correct input pos hcap hp u front capU (by simpa [valU] using room)
  have run : (emitField field).run (by omega : 0 < cap) input pos s =
      emitUnary.run (by omega : 0 < cap) input pos u := by
    change emitUnary.run (by omega : 0 < cap) input pos
      ((Code.set (10 : Fin 12)
        (if field.1 then .arith .add (.reg 9) (.const field.2) else .const field.2)).run
        (by omega : 0 < cap) input pos s) = _
    rw [assign]
  simp only [run]
  exact ⟨by simpa only [valU] using out,
    fun k h₅ h₇ h₁₀ => (frame k h₅ h₇).trans (Function.update_of_ne h₁₀ ..)⟩

def emitFields : List (Bool × ℕ) → Code 12
  | [] => .skip
  | f :: fs => .seq (emitField f) (emitFields fs)

theorem emitFields_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (front : List Bool) (fields : List (Bool × ℕ))
    (captured : Captured front pos s)
    (room : front.length + (fieldsBits (s 9).val fields).length < cap) :
    let t := (emitFields fields).run (by omega : 0 < cap) input pos s
    Captured (front ++ fieldsBits (s 9).val fields) pos t ∧
      ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  induction fields generalizing s front with
  | nil => simpa [emitFields, Code.run, fieldsBits] using captured
  | cons f fs ih =>
    let u := (emitField f).run (by omega : 0 < cap) input pos s
    have total : front.length + (putNat (fieldValue (s 9).val f)).length +
        (fieldsBits (s 9).val fs).length < cap := by
      simpa [fieldsBits, Nat.add_assoc] using room
    obtain ⟨uOut, uFrame⟩ := emitField_correct input pos hcap hp s front f captured (by omega)
    have sameShift : u 9 = s 9 := uFrame 9 (by decide) (by decide) (by decide)
    obtain ⟨tOut, tFrame⟩ := ih u (front ++ putNat (fieldValue (s 9).val f)) uOut
      (by simpa [sameShift] using total)
    simp only [emitFields, Code.run]
    exact ⟨by simpa [fieldsBits, sameShift, List.append_assoc] using tOut,
      fun k h₅ h₇ h₁₀ => (tFrame k h₅ h₇ h₁₀).trans (uFrame k h₅ h₇ h₁₀)⟩

/-- Degree is in register 1 and clock index is in register 2. -/
def emitTemplateRow : Code 12 :=
  codeAt (.reg 1) (List.ofFn fun d : Fin 13 =>
    codeAt (.reg 2) (List.ofFn fun c : Fin 49 =>
      emitFields ((termClockRow (List.replicate d.val ()) c.val).flatMap gateFields)))

theorem codeAt_ofFn_run {r cap n : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (idx : Fin r) (table : Fin n → Code r) (i : Fin n)
    (index : (s idx).val = i.val) :
    (codeAt (.reg idx) (List.ofFn table)).run (by omega : 0 < cap) input pos s =
      (table i).run (by omega : 0 < cap) input pos s := by
  rw [codeAt_run input pos hcap s (.reg idx) _ ⟨i.val, by simp⟩ index]
  simp

theorem emitTemplateRow_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ) (clock : Fin 49)
    (degree : term.length ≤ 12) (arity : (s 1).val = term.length)
    (atClock : (s 2).val = clock.val) :
    emitTemplateRow.run (by omega : 0 < cap) input pos s =
      (emitFields ((termClockRow term clock.val).flatMap gateFields)).run
        (by omega : 0 < cap) input pos s := by
  unfold emitTemplateRow
  rw [codeAt_ofFn_run input pos hcap s 1 _ ⟨term.length, by omega⟩ arity,
    codeAt_ofFn_run input pos hcap s 2 _ clock atClock]
  simp only [termClockRow]
  rw [← monomialCode_arity term]

/-- Visit a term on the raw tape, then emit its row at the selected clock.
The cursor advances over the literal fields, even for an empty row. -/
def emitTermRow : Code 12 := .seq (natFields 0 1 11) emitTemplateRow

theorem emitTermRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (term : List ℕ) (clock : Fin 49)
    (degree : term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ putTerm term ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (captured : Captured front pos s)
    (room : front.length + (rowBits (s 9).val (termClockRow term clock.val)).length < cap) :
    let t := emitTermRow.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (putTerm term).length ∧
      (t 1).val = term.length ∧
      Captured (front ++ rowBits (s 9).val (termClockRow term clock.val)) pos t ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 5 → k ≠ 7 → k ≠ 10 → k ≠ 11 → t k = s k := by
  let u := (natFields (0 : Fin 12) 1 11).run (by omega : 0 < cap) input pos s
  obtain ⟨uCursor, uArity, frame⟩ := natFields_correct input pos hcap s 0 1 11
    (by decide) (by decide) (by decide) pre post term tape fit cursor
  have atClockU : (u 2).val = clock.val := by
    exact (congrArg Fin.val (frame 2 (by decide) (by decide) (by decide))).trans atClock
  have shiftU : u 9 = s 9 := frame 9 (by decide) (by decide) (by decide)
  have capU : Captured front pos u := by
    simpa only [Captured, u, frame 5 (by decide) (by decide) (by decide),
      frame 7 (by decide) (by decide) (by decide)] using captured
  obtain ⟨out, keep⟩ := emitFields_correct input pos hcap hp u front
    ((termClockRow term clock.val).flatMap gateFields) capU
    (by simpa only [fieldsBits_row, shiftU] using room)
  simp only [emitTermRow, Code.run]
  rw [emitTemplateRow_run input pos hcap u term clock degree uArity atClockU]
  exact ⟨(congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans uCursor,
    (congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))).trans uArity,
    by simpa only [fieldsBits_row, shiftU] using out,
    fun k h₀ h₁ h₅ h₇ h₁₀ h₁₁ => (keep k h₅ h₇ h₁₀).trans (frame k h₀ h₁ h₁₁)⟩

end DepthReduction.Uniform.TerminalMiddleEmit
