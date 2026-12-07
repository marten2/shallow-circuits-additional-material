module

public import DepthReduction.Uniform.SerializedParallelBounds
public import DepthReduction.Uniform.SerializedEmit
public import DepthReduction.Uniform.TerminalCompose

/-! # Selective relabeling of serialized terminal ticks

A wire below the shared-data width keeps its label. Every other wire
receives the same private offset, including individual targets of a
fanout. The unary grammar keeps tags and list lengths unmodified.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalChainRelabelEmit

open CircuitCode SerializedScan SerializedEmit TerminalCompose

/-- Input and output cursors and the exact requested-bit latch. -/
private def State {cap : ℕ} (pos : ℕ) (s : Fin 9 → Fin cap) (before front : List Bool) : Prop :=
  (s 0).val = before.length ∧ (s 4).val = front.length ∧
    (s 5).val = ((Input.ofList front).read pos).toNat

/-- The cutoff, private shift, and caller-owned registers are stable. -/
private def Frame {cap : ℕ} (t s : Fin 9 → Fin cap) : Prop :=
  ∀ k, 6 ≤ k.val → t k = s k

private def Relabel {cap : ℕ} (s : Fin 9 → Fin cap) : ℕ → ℕ :=
  shiftAfter (s 6).val (s 7).val

private theorem Frame.relabel {cap : ℕ} {t s : Fin 9 → Fin cap} (h : Frame t s) :
    Relabel t = Relabel s := by
  rw [Relabel, Relabel, h 6 (by decide), h 7 (by decide)]

private def Emits {cap : ℕ} (input : Input) (pos : ℕ) (hc : 0 < cap)
    (code : Code 9) (source : List Bool) (target : (ℕ → ℕ) → List Bool) : Prop :=
  ∀ (s : Fin 9 → Fin cap) (before after front : List Bool),
    input = Input.ofList (before ++ source ++ after) → State pos s before front →
    (front ++ target (Relabel s)).length < cap →
    let t := code.run hc input pos s
    State pos t (before ++ source) (front ++ target (Relabel s)) ∧ Frame t s

private theorem emits_repeat {α : Type} {cap : ℕ} {input : Input} {pos : ℕ} {hc : 0 < cap}
    {body : Code 9} {put : α → List Bool} {emit : α → (ℕ → ℕ) → List Bool}
    (works : ∀ a, Emits input pos hc body (put a) (emit a)) (xs : List α)
    (s : Fin 9 → Fin cap) (before after front : List Bool)
    (tape : input = Input.ofList (before ++ xs.flatMap put ++ after))
    (init : State pos s before front)
    (room : (front ++ xs.flatMap (fun x => emit x (Relabel s))).length < cap) :
    let t := (body.run hc input pos)^[xs.length] s
    State pos t (before ++ xs.flatMap put) (front ++ xs.flatMap (fun x => emit x (Relabel s))) ∧
      Frame t s := by
  induction xs generalizing s before front with
  | nil => simp [Frame, init]
  | cons a as ih =>
    let u := body.run hc input pos s
    have head : input = Input.ofList (before ++ put a ++ (as.flatMap put ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tail : input = Input.ofList ((before ++ put a) ++ as.flatMap put ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have firstFit : (front ++ emit a (Relabel s)).length < cap := by
      simp only [List.flatMap_cons, List.length_append] at room ⊢
      omega
    obtain ⟨h, keep⟩ := works a s before (as.flatMap put ++ after) front head init firstFit
    have same : Relabel u = Relabel s := keep.relabel
    obtain ⟨t, keep'⟩ := ih u (before ++ put a) (front ++ emit a (Relabel s)) tail h
      (by simpa only [same, List.flatMap_cons, List.append_assoc] using room)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    exact ⟨by simpa only [same, List.append_assoc] using t,
      fun k hk => (keep' k hk).trans (keep k hk)⟩

/-- Scratch register 2 holds the decoded wire. The original field and
private shift are both bounded by the input and output capacities. -/
def copyRelabeledWire : Code 9 :=
  .seq (unary 0 2)
    (.branch (.arith .less (.reg 2) (.reg 6))
      (writeUnary 4 5 2) (writeShiftedUnary 4 5 2 7))

private theorem emits_wire_full {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (fit : input.length < cap) (j : ℕ)
    (s : Fin 9 → Fin cap) (before after front : List Bool)
    (tape : input = Input.ofList (before ++ putNat j ++ after))
    (init : State pos s before front) (room : (front ++ putNat (Relabel s j)).length < cap) :
    let t := copyRelabeledWire.run (by omega : 0 < cap) input pos s
    State pos t (before ++ putNat j) (front ++ putNat (Relabel s j)) ∧
      Frame t s ∧ t 1 = s 1 := by
  let u := (unary (0 : Fin 9) 2).run (by omega : 0 < cap) input pos s
  obtain ⟨cursor, wire, keep⟩ := unary_correct input pos hcap s 0 2 (by decide)
    before after j tape fit init.1
  have uKeep (k : Fin 9) (hk : 6 ≤ k.val) : u k = s k := keep k
    (by intro e; subst k; simp at hk) (by intro e; subst k; simp at hk)
  have h4 : (u 4).val = front.length := (congrArg Fin.val (keep 4 (by decide) (by decide))).trans init.2.1
  have h5 : (u 5).val = ((Input.ofList front).read pos).toNat :=
    (congrArg Fin.val (keep 5 (by decide) (by decide))).trans init.2.2
  have u2 : (u 2).val = j := wire
  by_cases hl : j < (s 6).val
  · have name : Relabel s j = j := ite_eq_left hl
    have run : copyRelabeledWire.run (by omega : 0 < cap) input pos s =
        (writeUnary 4 5 2).run (by omega : 0 < cap) input pos u := by
      change (Code.branch (.arith .less (.reg 2) (.reg 6)) (writeUnary 4 5 2)
        (writeShiftedUnary 4 5 2 7)).run (by omega : 0 < cap) input pos u = _
      simp only [Code.run, Expr.eval, Arith.eval, u2, uKeep 6 (by decide), hl, ite_true,
        Nat.mod_eq_of_lt hcap, Nat.one_ne_zero, ite_false]
    obtain ⟨ha, hb, keep'⟩ := writeUnary_correct input pos hcap hp u 4 5 2 (by decide)
      (by decide) front h4 h5 (by rw [u2]; simpa only [name, List.length_append] using room)
    simp only [run, name]
    exact ⟨⟨(congrArg Fin.val (keep' 0 (by decide) (by decide))).trans (by simpa only [List.length_append] using cursor),
      by simpa only [u2] using ha, by simpa only [u2] using hb⟩,
      fun k hk => (keep' k (by intro e; subst k; simp at hk)
        (by intro e; subst k; simp at hk)).trans (uKeep k hk),
      (keep' 1 (by decide) (by decide)).trans (keep 1 (by decide) (by decide))⟩
  · have name : Relabel s j = j + (s 7).val := ite_eq_right hl
    have run : copyRelabeledWire.run (by omega : 0 < cap) input pos s =
        (writeShiftedUnary 4 5 2 7).run (by omega : 0 < cap) input pos u := by
      change (Code.branch (.arith .less (.reg 2) (.reg 6)) (writeUnary 4 5 2)
        (writeShiftedUnary 4 5 2 7)).run (by omega : 0 < cap) input pos u = _
      simp only [Code.run, Expr.eval, Arith.eval, u2, uKeep 6 (by decide), hl, ite_false,
        Nat.zero_mod, ite_true]
    obtain ⟨ha, hb, keep'⟩ := writeShiftedUnary_correct input pos hcap hp u 4 5 2 7
      (by decide) (by decide) (by decide) front h4 h5
      (by rw [u2, uKeep 7 (by decide), Nat.add_comm (s 7).val j]
          simpa only [name, List.length_append] using room)
    simp only [run, name]
    exact ⟨⟨(congrArg Fin.val (keep' 0 (by decide) (by decide) (by decide))).trans (by simpa only [List.length_append] using cursor),
      by simpa only [u2, uKeep 7 (by decide), Nat.add_comm (s 7).val j] using ha,
      by simpa only [u2, uKeep 7 (by decide), Nat.add_comm (s 7).val j] using hb⟩,
      fun k hk => (keep' k (by intro e; subst k; simp at hk)
        (by intro e; subst k; simp at hk) (by intro e; subst k; simp at hk)).trans (uKeep k hk),
      (keep' 1 (by decide) (by decide) (by decide)).trans (keep 1 (by decide) (by decide))⟩

private theorem emits_wire {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (fit : input.length < cap) (j : ℕ) :
    Emits input pos (by omega : 0 < cap) copyRelabeledWire (putNat j) (fun f => putNat (f j)) := by
  intro s before after front tape init room
  obtain ⟨out, frame, _⟩ := emits_wire_full input pos hcap hp fit j s before after front tape init room
  exact ⟨out, frame⟩

/-- An unshifted tag or length can control the next instruction. -/
private theorem emits_after_unary {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (fit : input.length < cap)
    (register : Fin 9) (hc : (0 : Fin 9) ≠ register) (ho : (4 : Fin 9) ≠ register)
    (hf : (5 : Fin 9) ≠ register) (low : register.val < 6) (value : ℕ)
    (body : Code 9) (src : List Bool) (dest : (ℕ → ℕ) → List Bool)
    (rest : ∀ (u : Fin 9 → Fin cap) (before after front : List Bool),
      (u register).val = value →
      input = Input.ofList (before ++ src ++ after) → State pos u before front →
      (front ++ dest (Relabel u)).length < cap →
      let t := body.run (by omega : 0 < cap) input pos u
      State pos t (before ++ src) (front ++ dest (Relabel u)) ∧ Frame t u) :
    Emits input pos (by omega : 0 < cap) (.seq (copyUnary 0 register 4 5) body)
      (putNat value ++ src) (fun f => putNat value ++ dest f) := by
  intro s before after front tape init room
  let u := (copyUnary 0 register 4 5).run (by omega : 0 < cap) input pos s
  have headTape : input = Input.ofList (before ++ putNat value ++ (src ++ after)) := by
    simpa only [List.append_assoc] using tape
  have headFit : front.length + (putNat value).length < cap := by
    simp only [List.length_append] at room
    omega
  obtain ⟨uc, uv, uo, ub, keep⟩ := copyUnary_correct input pos hcap hp s 0 register 4 5 hc
    (by decide) ho (by decide) hf (by decide) before (src ++ after) front value headTape fit
    init.1 init.2.1 init.2.2 headFit
  have frame : Frame u s := fun k hk => keep k
    (by intro e; subst k; simp at hk) (by intro e; subst k; omega)
    (by intro e; subst k; simp at hk) (by intro e; subst k; simp at hk)
  have tailTape : input = Input.ofList ((before ++ putNat value) ++ src ++ after) := by
    simpa only [List.append_assoc] using tape
  obtain ⟨out, tailKeep⟩ := rest u (before ++ putNat value) after (front ++ putNat value) uv tailTape
    ⟨by simpa only [List.length_append] using uc, uo, ub⟩
    (by simpa only [frame.relabel, List.append_assoc] using room)
  exact ⟨by simpa only [Code.run, frame.relabel, List.append_assoc] using out,
    fun k hk => (tailKeep k hk).trans (frame k hk)⟩

def copyRelabeledList (body : Code 9) : Code 9 :=
  .seq (copyUnary 0 3 4 5) (.repeat (.reg 3) body)

private theorem emits_list {α : Type} {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (fit : input.length < cap)
    (body : Code 9) (put : α → List Bool) (emit : α → (ℕ → ℕ) → List Bool)
    (works : ∀ a, Emits input pos (by omega : 0 < cap) body (put a) (emit a)) (xs : List α) :
    Emits input pos (by omega : 0 < cap) (copyRelabeledList body) (putList put xs)
      (fun f => putNat xs.length ++ xs.flatMap (fun x => emit x f)) := by
  apply emits_after_unary input pos hcap hp fit 3 (by decide) (by decide) (by decide) (by decide)
  intro u before after front count tape init room
  simpa only [Code.run, Expr.eval, count] using emits_repeat works xs u before after front tape init room

/-- The last part is empty for one-wire gate records and a list for fanout. -/
def copyRelabeledExtra : Code 9 :=
  .branch (.arith .less (.reg 1) (.const 3)) .skip
    (.branch (.arith .less (.reg 1) (.const 4)) copyRelabeledWire (copyRelabeledList copyRelabeledWire))

private theorem emits_extra {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 4 < cap) (hp : pos < cap) (fit : input.length < cap) (g : GateCode)
    (s : Fin 9 → Fin cap) (before after front : List Bool)
    (tag : (s 1).val = opcode g)
    (tape : input = Input.ofList (before ++ extra g ++ after))
    (init : State pos s before front)
    (room : (front ++ extra (g.mapWires (Relabel s))).length < cap) :
    let t := copyRelabeledExtra.run (by omega : 0 < cap) input pos s
    State pos t (before ++ extra g) (front ++ extra (g.mapWires (Relabel s))) ∧ Frame t s := by
  have cap₁ := Nat.mod_eq_of_lt (by omega : 1 < cap)
  have cap₃ := Nat.mod_eq_of_lt (by omega : 3 < cap)
  have cap₄ := Nat.mod_eq_of_lt hcap
  cases g with
  | H q | S q | T q =>
    simp [copyRelabeledExtra, Code.run, Expr.eval, Arith.eval, tag, opcode, cap₁, cap₃, extra,
      GateCode.mapWires, init, Frame]
  | cnot a b =>
    have run : copyRelabeledExtra.run (by omega : 0 < cap) input pos s =
        copyRelabeledWire.run (by omega : 0 < cap) input pos s := by
      simp [copyRelabeledExtra, Code.run, Expr.eval, Arith.eval, tag, opcode, cap₁, cap₃, cap₄]
    simpa only [run, extra, GateCode.mapWires] using
      emits_wire input pos (by omega) hp fit b s before after front tape init room
  | fanout a ts =>
    have run : copyRelabeledExtra.run (by omega : 0 < cap) input pos s =
        (copyRelabeledList copyRelabeledWire).run (by omega : 0 < cap) input pos s := by
      simp [copyRelabeledExtra, Code.run, Expr.eval, Arith.eval, tag, opcode, cap₃, cap₄]
    have out := emits_list input pos (by omega) hp fit copyRelabeledWire putNat
      (fun j f => putNat (f j)) (fun j => emits_wire input pos (by omega) hp fit j) ts
        s before after front tape init
        (by simpa only [extra, GateCode.mapWires, putList, List.length_map,
          List.flatMap_map, Function.comp_def] using room)
    simpa only [run, extra, GateCode.mapWires, putList, List.length_map,
      List.flatMap_map, Function.comp_def] using out

def copyRelabeledGate : Code 9 :=
  .seq (copyUnary 0 1 4 5) (.seq copyRelabeledWire copyRelabeledExtra)

private theorem putGate_relabel_fields (g : GateCode) (f : ℕ → ℕ) :
    putGate (g.mapWires f) = putNat (opcode g) ++ putNat (f (primary g)) ++ extra (g.mapWires f) := by
  rw [putGate_fields]
  cases g <;> rfl

private theorem emits_gate {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 4 < cap) (hp : pos < cap) (fit : input.length < cap) (g : GateCode) :
    Emits input pos (by omega : 0 < cap) copyRelabeledGate (putGate g) (fun f => putGate (g.mapWires f)) := by
  have src := putGate_fields g
  rw [src]
  simp only [copyRelabeledGate, putGate_relabel_fields, List.append_assoc]
  apply emits_after_unary input pos (by omega) hp fit 1 (by decide) (by decide) (by decide) (by decide)
  intro s before after front tag tape init room
  let a := copyRelabeledWire.run (by omega : 0 < cap) input pos s
  have head : input = Input.ofList
      (before ++ putNat (primary g) ++ (extra g ++ after)) := by
    simpa only [List.append_assoc] using tape
  have tail : input = Input.ofList ((before ++ putNat (primary g)) ++ extra g ++ after) := by
    simpa only [List.append_assoc] using tape
  have firstFit : (front ++ putNat (Relabel s (primary g))).length < cap := by
    simp only [List.length_append] at room ⊢
    omega
  obtain ⟨started, keep, sameTag⟩ := emits_wire_full input pos (by omega) hp fit (primary g)
    s before (extra g ++ after) front head init firstFit
  have keepTag : (a 1).val = opcode g := (congrArg Fin.val sameTag).trans tag
  have same : Relabel a = Relabel s := keep.relabel
  obtain ⟨done, finalKeep⟩ := emits_extra input pos hcap hp fit g a (before ++ putNat (primary g))
    after (front ++ putNat (Relabel s (primary g))) keepTag tail started
    (by simpa only [Code.run, same, List.append_assoc] using room)
  exact ⟨by simpa only [Code.run, same, List.append_assoc] using done,
    fun k hk => (finalKeep k hk).trans (keep k hk)⟩

def copyRelabeledRow : Code 9 := copyRelabeledList copyRelabeledGate

private theorem emits_row {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (hp : pos < cap) (fit : input.length < cap) (row : List GateCode) :
    Emits input pos (by omega : 0 < cap) copyRelabeledRow (putList putGate row)
      (fun f => putList putGate (row.map (GateCode.mapWires f))) := by
  simpa only [copyRelabeledRow, putList, List.length_map, List.flatMap_map, Function.comp_def] using
    emits_list input pos (by omega) hp fit copyRelabeledGate putGate
      (fun g f => putGate (g.mapWires f)) (emits_gate input pos hcap hp fit) row

def relabelInput (n offset : ℕ) (tick : CircuitCode) : Input :=
  Input.ofList (putNat n ++ putNat offset ++ tick.bits)

def relabelPayload (n offset : ℕ) (tick : CircuitCode) : List Bool :=
  tick.clocks.flatMap (fun row => putList putGate (row.map (GateCode.mapWires (shiftAfter n offset))))

def readRelabelHeader : Code 9 :=
  .seq (unary 0 6) (.seq (unary 0 7) (.seq (unary 0 2) (unary 0 8)))

def emitRelabelPayload : Code 9 :=
  .seq readRelabelHeader (.repeat (.reg 8) copyRelabeledRow)

def relabelPayloadSerializer : Transducer where
  lengthQuery := .counter ⟨8, 1, .seq emitRelabelPayload (.set 0 (.reg 4))⟩
  bitQuery := .counter ⟨8, 1, .seq emitRelabelPayload (.set 0 (.reg 5))⟩

private def tickPrefix (n offset : ℕ) (tick : CircuitCode) : List Bool :=
  putNat n ++ putNat offset ++ putNat tick.width ++ putNat tick.clocks.length

private theorem readRelabelHeader_correct {cap : ℕ} (n offset : ℕ) (tick : CircuitCode)
    (pos : ℕ) (hcap : 1 < cap) (s : Fin 9 → Fin cap) (start : (s 0).val = 0)
    (fit : (relabelInput n offset tick).length < cap) :
    let t := readRelabelHeader.run (by omega : 0 < cap) (relabelInput n offset tick) pos s
    (t 0).val = (tickPrefix n offset tick).length ∧
      (t 6).val = n ∧ (t 7).val = offset ∧ (t 8).val = tick.clocks.length ∧
      t 4 = s 4 ∧ t 5 = s 5 := by
  let input := relabelInput n offset tick
  let ok : 0 < cap := by omega
  let a := (unary (0 : Fin 9) 6).run ok input pos s
  let b := (unary (0 : Fin 9) 7).run ok input pos a
  let c := (unary (0 : Fin 9) 2).run ok input pos b
  let rows := tick.clocks.flatMap (putList putGate)
  have firstTape : input = Input.ofList ([] ++ putNat n ++ (putNat offset ++ tick.bits)) := by
    simp [input, relabelInput, List.append_assoc]
  obtain ⟨ac, an, af⟩ := unary_correct input pos hcap s 0 6 (by decide) []
    (putNat offset ++ tick.bits) n firstTape fit start
  obtain ⟨bc, bd, bf⟩ := unary_correct input pos hcap a 0 7 (by decide)
    (putNat n) tick.bits offset rfl fit (by simpa only [List.length_nil, Nat.zero_add] using ac)
  have thirdTape : input = Input.ofList
      ((putNat n ++ putNat offset) ++ putNat tick.width ++ (putNat tick.clocks.length ++ rows)) := by
    simp only [input, relabelInput, bits, putList, rows, List.append_assoc]
  obtain ⟨cc, _, cf⟩ := unary_correct input pos hcap b 0 2 (by decide)
    (putNat n ++ putNat offset) (putNat tick.clocks.length ++ rows) tick.width thirdTape fit
    (by simpa only [List.length_append] using bc)
  have lastTape : input = Input.ofList
      ((putNat n ++ putNat offset ++ putNat tick.width) ++ putNat tick.clocks.length ++ rows) := by
    simpa only [List.append_assoc] using thirdTape
  obtain ⟨dc, dn, df⟩ := unary_correct input pos hcap c 0 8 (by decide)
    (putNat n ++ putNat offset ++ putNat tick.width) rows tick.clocks.length lastTape fit
    (by simpa only [List.length_append] using cc)
  refine ⟨?_, ?_, ?_, dn, ?_, ?_⟩
  · simpa only [tickPrefix, List.length_append, readRelabelHeader, Code.run, input, a, b, c] using dc
  · exact (congrArg Fin.val (((df 6 (by decide) (by decide)).trans
      (cf 6 (by decide) (by decide))).trans (bf 6 (by decide) (by decide)))).trans an
  · exact (congrArg Fin.val ((df 7 (by decide) (by decide)).trans
      (cf 7 (by decide) (by decide)))).trans bd
  · exact (((df 4 (by decide) (by decide)).trans (cf 4 (by decide) (by decide))).trans
      (bf 4 (by decide) (by decide))).trans (af 4 (by decide) (by decide))
  · exact (((df 5 (by decide) (by decide)).trans (cf 5 (by decide) (by decide))).trans
      (bf 5 (by decide) (by decide))).trans (af 5 (by decide) (by decide))

theorem emitRelabelPayload_correct {cap : ℕ} (n offset : ℕ) (tick : CircuitCode) (pos : ℕ)
    (hcap : 4 < cap) (hp : pos < cap) (s : Fin 9 → Fin cap)
    (fit : (relabelInput n offset tick).length < cap)
    (room : (relabelPayload n offset tick).length < cap)
    (start : (s 0).val = 0) (length : (s 4).val = 0) (blank : (s 5).val = 0) :
    let t := emitRelabelPayload.run (by omega : 0 < cap) (relabelInput n offset tick) pos s
    (t 4).val = (relabelPayload n offset tick).length ∧
      (t 5).val = ((Input.ofList (relabelPayload n offset tick)).read pos).toNat := by
  let input := relabelInput n offset tick
  let ok : 0 < cap := by omega
  let u := readRelabelHeader.run ok input pos s
  obtain ⟨cursor, nVal, offsetVal, count, lenEq, flagEq⟩ :=
    readRelabelHeader_correct n offset tick pos (by omega) s start fit
  have shift : Relabel u = shiftAfter n offset := by
    have u6 : (u 6).val = n := nVal
    have u7 : (u 7).val = offset := offsetVal
    simp only [Relabel, u6, u7]
  have h8 : (u 8).val = tick.clocks.length := count
  have tape : input = Input.ofList (tickPrefix n offset tick ++
      tick.clocks.flatMap (putList putGate) ++ []) := by
    simp only [input, relabelInput, tickPrefix, bits, putList, List.append_nil, List.append_assoc]
  have init : State pos u (tickPrefix n offset tick) [] := by
    refine ⟨cursor, (congrArg Fin.val lenEq).trans length, ?_⟩
    simpa [Input.read, Input.ofList] using (congrArg Fin.val flagEq).trans blank
  obtain ⟨done, _⟩ := emits_repeat (emits_row input pos hcap hp fit) tick.clocks
    u (tickPrefix n offset tick) [] [] tape init
    (by simpa only [shift, List.nil_append, relabelPayload] using room)
  have run : emitRelabelPayload.run ok (relabelInput n offset tick) pos s =
      (copyRelabeledRow.run ok input pos)^[tick.clocks.length] u := by
    change (copyRelabeledRow.run ok input pos)^[(u 8).val] u = _
    rw [h8]
  simpa only [run, shift, List.nil_append, relabelPayload] using done.2

private theorem flatMap_length_le_of_le {α : Type} (xs : List α)
    (left right : α → List Bool) (le : ∀ x, (left x).length ≤ (right x).length) :
    (xs.flatMap left).length ≤ (xs.flatMap right).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa only [List.flatMap_cons, List.length_append] using Nat.add_le_add (le x) ih

private theorem flatMap_length_mul_le {α : Type} (xs : List α) (d : ℕ)
    (left right : α → List Bool) (le : ∀ x, (left x).length ≤ d*(right x).length) :
    (xs.flatMap left).length ≤ d*(xs.flatMap right).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.flatMap_cons, List.length_append, Nat.mul_add] using Nat.add_le_add (le x) ih

theorem putGate_relabel_length_le (n offset : ℕ) (g : GateCode) :
    (putGate (g.mapWires (shiftAfter n offset))).length ≤
      (putGate (g.mapWires (offset + ·))).length := by
  have leas (j : ℕ) : (putNat (shiftAfter n offset j)).length ≤ (putNat (offset+j)).length := by
    simp only [putNat, List.length_append, List.length_replicate, List.length_singleton]
    unfold shiftAfter
    split <;> omega
  cases g with
  | H q | S q | T q =>
    simp only [putGate, GateCode.mapWires, List.length_append]
    exact Nat.add_le_add_left (leas q) _
  | cnot q t =>
    simp only [putGate, GateCode.mapWires, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add_left (leas q) _) (leas t)
  | fanout q ts =>
    simp only [putGate, GateCode.mapWires, putList, List.length_map, List.flatMap_map,
      List.length_append]
    exact Nat.add_le_add (Nat.add_le_add_left (leas q) _)
      (Nat.add_le_add_left (flatMap_length_le_of_le ts _ _ leas) _)

private theorem row_relabel_length_le (n offset : ℕ) (row : List GateCode) :
    (putList putGate (row.map (GateCode.mapWires (shiftAfter n offset)))).length ≤
      (offset+1)*(putList putGate row).length := by
  have compare :
      (putList putGate (row.map (GateCode.mapWires (shiftAfter n offset)))).length ≤
      (putList putGate (row.map (GateCode.mapWires (offset + ·)))).length := by
    simp only [putList, List.length_map, List.flatMap_map, List.length_append]
    exact Nat.add_le_add_left (flatMap_length_le_of_le row _ _ (putGate_relabel_length_le n offset)) _
  exact compare.trans (putRow_shift_length_le offset row)

theorem relabelPayload_length_lt (n offset : ℕ) (tick : CircuitCode) :
    (relabelPayload n offset tick).length < ((relabelInput n offset tick).length+2)^2 := by
  let L := (relabelInput n offset tick).length
  have sub : (tick.clocks.flatMap (putList putGate)).length ≤ L := by
    simp only [L, relabelInput, Input.ofList, bits, putList, List.length_append]
    omega
  have off : offset+1 ≤ L := by
    simp only [L, relabelInput, Input.ofList, List.length_append, putNat, List.length_replicate,
      List.length_singleton]
    omega
  have bound := flatMap_length_mul_le tick.clocks (offset+1)
    (fun row => putList putGate (row.map (GateCode.mapWires (shiftAfter n offset))))
    (putList putGate) (row_relabel_length_le n offset)
  exact (bound.trans (Nat.mul_le_mul off sub)).trans_lt (by change L*L < (L+2)^2; nlinarith)

theorem relabelPayloadSerializer_run (n offset : ℕ) (tick : CircuitCode) :
    relabelPayloadSerializer.output (relabelInput n offset tick) =
      Input.ofList (relabelPayload n offset tick) := by
  let input := relabelInput n offset tick
  let out := Input.ofList (relabelPayload n offset tick)
  let cap := (input.length+2)^2
  have large : 4 < cap := by
    have pos : 0 < input.length := by simp [input, relabelInput, Input.ofList, putNat]
    exact (by decide : 4 < 3^2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  have fit : input.length < cap := by
    change input.length < (input.length+2)^2
    nlinarith [Nat.zero_le input.length]
  have room : out.length < cap := relabelPayload_length_lt n offset tick
  let ok : 0 < cap := by omega
  let s : Fin 9 → Fin cap := fun _ => ⟨0, ok⟩
  have value (pos : ℕ) (hp : pos < cap) :=
    emitRelabelPayload_correct n offset tick pos large hp s fit room rfl rfl rfl
  have len : (relabelPayloadSerializer.output input).length = out.length := by
    let t := emitRelabelPayload.run ok input 0 s
    change (Function.update t 0 (t 4) 0).val = _
    rw [Function.update_self]
    exact (value 0 ok).1
  apply Input.eq_of_read len
  intro pos
  by_cases valid : pos < out.length
  · have bit := (value pos (valid.trans room)).2
    have inOutput : pos < (relabelPayloadSerializer.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_left inOutput]
    change ((emitRelabelPayload.run ok input pos s) 5).val.testBit 0 = out.read pos
    rw [bit]
    cases out.read pos <;> rfl
  · have outside : ¬ pos < (relabelPayloadSerializer.output input).length := by
      simpa only [len] using valid
    simp only [Input.read, dite_eq_right valid, dite_eq_right outside]

theorem relabelPayloadSerializer_workspace :
    ∃ c : ℕ, ∀ len, relabelPayloadSerializer.workspaceBits len ≤ c * Nat.clog 2 (len+2) :=
  ⟨_, relabelPayloadSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalChainRelabelEmit
