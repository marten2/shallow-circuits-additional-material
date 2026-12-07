module

public import DepthReduction.Uniform.TerminalMiddleEmitBank

/-! # Complete serialized middle clock records

The first pass adds the row sizes with the raw term scanner. The second
passes the same term records to the payload emitter after the row count
has been emitted. Thus absent term rows do not change the gate count
or order.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open CircuitCode CounterEmission SerializedScan TerminalOrigins TerminalMiddle
  TerminalMiddleBank TerminalOriginTape

/-- Add this local row's gate count to register 6. -/
def addTemplateCount : Code 12 :=
  codeAt (.reg 1) (List.ofFn fun d : Fin 13 =>
    codeAt (.reg 2) (List.ofFn fun c : Fin 49 => .set 6 (.arith .add (.reg 6)
      (.const (termClockRow (List.replicate d.val ()) c.val).length))))

theorem addTemplateCount_run {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ) (clock : Fin 49) (degree : term.length ≤ 12)
    (arity : (s 1).val = term.length) (atClock : (s 2).val = clock.val)
    (room : (s 6).val + (termClockRow term clock.val).length < cap) :
    addTemplateCount.run (by omega : 0 < cap) input pos s =
      Function.update s 6 ⟨(s 6).val + (termClockRow term clock.val).length, room⟩ := by
  unfold addTemplateCount
  rw [codeAt_ofFn_run input pos hcap s 1 _ ⟨term.length, by omega⟩ arity,
    codeAt_ofFn_run input pos hcap s 2 _ clock atClock]
  have same : termClockRow (List.replicate term.length ()) clock.val = termClockRow term clock.val :=
    congrArg (fun c : CircuitCode => c.clocks[clock.val]?.getD []) (monomialCode_arity term).symm
  have fits : (termClockRow term clock.val).length < cap := by omega
  simp [same, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt room]

def countBankStep : Code 12 := .seq (natFields 0 1 11) addTemplateCount

theorem countBankStep_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (term : List ℕ) (clock : Fin 49) (degree : term.length ≤ 12)
    (atClock : (s 2).val = clock.val) (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ putTerm term ++ post)) (fit : input.length < cap)
    (cursor : (s 0).val = pre.length)
    (room : (s 6).val + (termClockRow term clock.val).length < cap) :
    let t := countBankStep.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (putTerm term).length ∧
      (t 6).val = (s 6).val + (termClockRow term clock.val).length ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 11 → t k = s k := by
  let u := (natFields (0 : Fin 12) 1 11).run (by omega : 0 < cap) input pos s
  obtain ⟨uc, arity, frame⟩ := natFields_correct input pos hcap s 0 1 11
    (by decide) (by decide) (by decide) pre post term tape fit cursor
  have sameCount : u 6 = s 6 := frame _ (by decide) (by decide) (by decide)
  have uClock : (u 2).val = clock.val :=
    (congrArg Fin.val (frame 2 (by decide) (by decide) (by decide))).trans atClock
  have run : countBankStep.run (by omega : 0 < cap) input pos s =
      addTemplateCount.run (by omega : 0 < cap) input pos u := rfl
  have addTo := addTemplateCount_run input pos hcap u term clock degree arity uClock
    (by simpa only [sameCount] using room)
  simp only [run, addTo]
  exact ⟨by simpa [u, putTerm, Function.update_of_ne (by decide : (0 : Fin 12) ≠ 6)] using uc,
    by simp [sameCount],
    fun k h₀ h₁ h₆ h₁₁ => (Function.update_of_ne h₆ ..).trans (frame k h₀ h₁ h₁₁)⟩

def countBankRow : Code 12 := .repeat (.reg 3) countBankStep

private theorem countBankRow_iterate {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (pre post : List Bool) (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (room : (s 6).val + gateOffset bank clock.val < cap) :
    let t := (countBankStep.run (by omega : 0 < cap) input pos)^[bank.length] s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 6).val = (s 6).val + gateOffset bank clock.val ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 11 → t k = s k := by
  induction bank generalizing s pre with
  | nil => simp [gateOffset, cursor]
  | cons term bank ih =>
    let u := countBankStep.run (by omega : 0 < cap) input pos s
    have total : (s 6).val + (termClockRow term clock.val).length + gateOffset bank clock.val < cap := by
      simpa [gateOffset, Nat.add_assoc] using room
    have head : input = Input.ofList (pre ++ putTerm term ++ (bank.flatMap putTerm ++ post)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨uCursor, uCount, uFrame⟩ := countBankStep_correct input pos hcap s term clock
      (degree term (by simp)) atClock pre (bank.flatMap putTerm ++ post) head fit cursor (by omega)
    have uCount' : (u 6).val = (s 6).val + (termClockRow term clock.val).length := uCount
    have uClock : (u 2).val = clock.val :=
      (congrArg Fin.val (uFrame 2 (by decide) (by decide) (by decide) (by decide))).trans atClock
    have tail : input = Input.ofList ((pre ++ putTerm term) ++ bank.flatMap putTerm ++ post) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨vCursor, vCount, vFrame⟩ := ih u (fun t mem => degree t (by simp [mem])) uClock
      (pre ++ putTerm term) tail (by simpa only [List.length_append] using uCursor)
      (by simpa only [uCount'] using total)
    simp only [List.length_cons, Function.iterate_succ_apply]
    exact ⟨by simpa [List.flatMap_cons, Nat.add_assoc] using vCursor,
      by simpa [uCount', gateOffset, Nat.add_assoc] using vCount,
      fun k h₀ h₁ h₆ h₁₁ => (vFrame k h₀ h₁ h₆ h₁₁).trans (uFrame k h₀ h₁ h₆ h₁₁)⟩

theorem countBankRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (count : (s 3).val = bank.length) (pre post : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (room : (s 6).val + gateOffset bank clock.val < cap) :
    let t := countBankRow.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 6).val = (s 6).val + gateOffset bank clock.val ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 11 → t k = s k := by
  simpa only [countBankRow, Code.run, Expr.eval, count] using countBankRow_iterate
    input pos hcap s bank clock degree atClock pre post tape fit cursor room

/-- Emit the gate count and the shifted payload. Register 8 holds the
starting input cursor during the count pass. -/
def emitBankRow : Code 12 :=
  .seq (.set 8 (.reg 0))
    (.seq (.set 6 (.const 0))
      (.seq countBankRow
        (.seq (.set 10 (.reg 6))
          (.seq emitUnary (.seq (.set 0 (.reg 8)) emitBankPayload)))))

def bankRowBits (shift : ℕ) (bank : List (List ℕ)) (clock : ℕ) : List Bool :=
  putNat (gateOffset bank clock) ++ rowBits shift (bankRow bank clock)

theorem bankRowBits_eq (shift : ℕ) (bank : List (List ℕ)) (clock : ℕ) :
    bankRowBits shift bank clock =
      putList putGate ((bankRow bank clock).map (GateCode.mapWires (shift + ·))) := by
  simp [bankRowBits, putList, rowBits, bankRow, middleBankCode_row_count, List.flatMap_map]

theorem emitBankRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (bank : List (List ℕ)) (clock : Fin 49)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (atClock : (s 2).val = clock.val)
    (count : (s 3).val = bank.length) (pre post front : List Bool)
    (tape : input = Input.ofList (pre ++ bank.flatMap putTerm ++ post))
    (fit : input.length < cap) (cursor : (s 0).val = pre.length)
    (captured : Captured front pos s)
    (room : (front ++ bankRowBits (s 9).val bank clock.val).length < cap)
    (shiftFit : (s 9).val + wireOffset bank < cap) :
    let t := emitBankRow.run (by omega : 0 < cap) input pos s
    (t 0).val = pre.length + (bank.flatMap putTerm).length ∧
      (t 9).val = (s 9).val + wireOffset bank ∧
      Captured (front ++ bankRowBits (s 9).val bank clock.val) pos t ∧
      t 2 = s 2 ∧ t 3 = s 3 ∧ t 4 = s 4 ∧ t 8 = s 0 := by
  let ok : 0 < cap := by omega
  let u := Function.update (Function.update s 8 (s 0)) 6 ⟨0, ok⟩
  let v := countBankRow.run ok input pos u
  let w := Function.update v 10 (v 6)
  let x := emitUnary.run ok input pos w
  let y := Function.update x 0 (x 8)
  have uKeep (k : Fin 12) (h₆ : k ≠ 6) (h₈ : k ≠ 8) : u k = s k :=
    (Function.update_of_ne h₆ ..).trans (Function.update_of_ne h₈ ..)
  have u₆ : (u 6).val = 0 := by simp [u]
  have u₈ : u 8 = s 0 := by simp [u]
  have total : front.length + (putNat (gateOffset bank clock.val)).length +
      (rowBits (s 9).val (bankRow bank clock.val)).length < cap := by
    simpa only [bankRowBits, List.length_append, Nat.add_assoc] using room
  have numberFit : gateOffset bank clock.val < cap := by
    simp [putNat] at total
    omega
  have countFit : (u 6).val + gateOffset bank clock.val < cap := by simpa only [u₆, Nat.zero_add]
  obtain ⟨_, vCount, vFrame⟩ := countBankRow_correct input pos hcap u bank clock degree
    (by rwa [uKeep 2 (by decide) (by decide)]) (by rwa [uKeep 3 (by decide) (by decide)])
    pre post tape fit (by rwa [uKeep 0 (by decide) (by decide)]) countFit
  have v₆ : (v 6).val = gateOffset bank clock.val := by simpa only [u₆, Nat.zero_add] using vCount
  have vKeep (k : Fin 12) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₆ : k ≠ 6) (h₈ : k ≠ 8)
      (h₁₁ : k ≠ 11) : v k = s k :=
    (vFrame k h₀ h₁ h₆ h₁₁).trans (uKeep k h₆ h₈)
  have v₈ : v 8 = s 0 := (vFrame 8 (by decide) (by decide) (by decide) (by decide)).trans u₈
  have w₁₀ : (w 10).val = gateOffset bank clock.val := by simpa [w] using v₆
  have capW : Captured front pos w := by
    simpa only [Captured, w, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 10),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 10),
      vKeep 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      vKeep 7 (by decide) (by decide) (by decide) (by decide) (by decide)] using captured
  obtain ⟨out, xFrame⟩ := emitUnary_correct input pos hcap hp w front capW
    (by rw [w₁₀]; omega)
  have x₈ : x 8 = s 0 := (xFrame 8 (by decide) (by decide)).trans
    ((Function.update_of_ne (by decide : (8 : Fin 12) ≠ 10) ..).trans v₈)
  have y₀ : (y 0).val = pre.length := by simp [y, x₈, cursor]
  have yKeep (k : Fin 12) (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₅ : k ≠ 5) (h₆ : k ≠ 6)
      (h₇ : k ≠ 7) (h₈ : k ≠ 8) (h₁₀ : k ≠ 10) (h₁₁ : k ≠ 11) : y k = s k :=
    (Function.update_of_ne h₀ ..).trans ((xFrame k h₅ h₇).trans
      ((Function.update_of_ne h₁₀ ..).trans (vKeep k h₀ h₁ h₆ h₈ h₁₁)))
  have y₂ : y 2 = s 2 := yKeep 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have y₃ : y 3 = s 3 := yKeep 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have y₄ : y 4 = s 4 := yKeep 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have y₉ : y 9 = s 9 := yKeep 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have capY : Captured (front ++ putNat (gateOffset bank clock.val)) pos y := by
    simpa only [Captured, y, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0), w₁₀] using out
  obtain ⟨endCursor, endShift, emitted, frame⟩ := emitBankPayload_correct input pos hcap hp y
    bank clock degree (by rwa [y₂]) (by rwa [y₃]) pre post _ tape fit y₀ capY
    (by simpa only [y₉, List.length_append] using total) (by simpa only [y₉] using shiftFit)
  have run : emitBankRow.run ok input pos s = emitBankPayload.run ok input pos y := by
    simp [emitBankRow, Code.run, Expr.eval, u, v, w, x, y]
  simp only [run]
  refine ⟨endCursor, by simpa only [y₉] using endShift, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [y₉, bankRowBits, List.append_assoc] using emitted
  · exact (frame 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans y₂
  · exact (frame 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans y₃
  · exact (frame 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans y₄

  · exact (frame 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ((Function.update_of_ne (by decide : (8 : Fin 12) ≠ 0) ..).trans x₈)

end DepthReduction.Uniform.TerminalMiddleEmit
