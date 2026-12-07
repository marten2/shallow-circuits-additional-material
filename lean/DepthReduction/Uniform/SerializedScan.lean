module

public import DepthReduction.Uniform.Logspace
public import DepthReduction.Uniform.CircuitEncoding

/-! # Counter-machine scans of serialized native circuits

Every cursor points into the read-only tape or at its end. The scanner
retains the cursor, the current field and a fixed number of loop
counters. Its specification uses the encoder's actual terminating bits.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

def bump {r : ℕ} (i : Fin r) : Code r :=
  .set i (.arith .add (.reg i) (.const 1))

def unaryTick {r : ℕ} (cursor value : Fin r) : Code r :=
  .branch (.bit (.reg cursor)) (.seq (bump cursor) (bump value)) .skip

/-- Read a unary field beginning at the cursor. Leave its value in
`value` and advance past the terminating zero. -/
def unary {r : ℕ} (cursor value : Fin r) : Code r :=
  .seq (.set value (.const 0)) (.seq (.repeat .length (unaryTick cursor value)) (bump cursor))

theorem read_unary_field (front suffix : List Bool) (n j : ℕ) (hj : j ≤ n) :
    (Input.ofList (front ++ (putNat n ++ suffix))).read (front.length + j) = decide (j < n) := by
  have len : front.length + j < (front ++ (putNat n ++ suffix)).length := by
    simp [putNat]
    omega
  change (if h : front.length + j < (front ++ (putNat n ++ suffix)).length then
    (front ++ (putNat n ++ suffix)).get ⟨front.length + j, h⟩ else false) = _
  rw [dite_eq_left len]
  change (front ++ (putNat n ++ suffix))[front.length+j] = _
  rw [List.getElem_append_right (by omega : front.length ≤ front.length + j)]
  simp only [Nat.add_sub_cancel_left]
  have hn : j < (putNat n).length := by simp [putNat]; omega
  rw [List.getElem_append_left hn]
  by_cases hb : j < n
  · simp [hb, putNat, List.getElem_append_left (by simpa using hb : j < (List.replicate n true).length)]
  · have he : j = n := by omega
    subst j
    simp [putNat, List.getElem_append_right (by simp : (List.replicate n true).length ≤ n)]

private theorem bump_run {r cap : ℕ} (hcap : 1 < cap) (input : Input) (pos : ℕ)
    (s : Fin r → Fin cap) (q : Fin r) (hq : (s q).val + 1 < cap) :
    (bump q).run (by omega : 0 < cap) input pos s =
      Function.update s q ⟨(s q).val + 1, hq⟩ := by
  simp [bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt hq]

private theorem unaryTick_correct {r cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (s : Fin r → Fin cap) (c v : Fin r) (hcv : c ≠ v)
    (front suffix : List Bool) (n j : ℕ) (hj : j ≤ n)
    (tape : input = Input.ofList (front ++ putNat n ++ suffix))
    (fits : input.length < cap) (cursor : (s c).val = front.length + j) (val : (s v).val = j) :
    let t := (unaryTick c v).run (by omega : 0 < cap) input pos s
    (t c).val = front.length + min (j+1) n ∧ (t v).val = min (j+1) n ∧
    ∀ k, k ≠ c → k ≠ v → t k = s k := by
  have nfit : front.length + n + 1 ≤ input.length := by
    subst input
    simp [Input.ofList, putNat]
  have bit : input.read (s c).val = decide (j < n) := by
    simpa only [tape, cursor, List.append_assoc] using read_unary_field front suffix n j hj
  have test : ((Expr.bit (.reg c)).eval (by omega : 0 < cap) input pos s).val =
      (decide (j < n)).toNat := by
    change (input.read (s c).val).toNat % cap = _
    rw [bit]
    cases (decide (j < n)) <;> simp [Nat.mod_eq_of_lt hcap]
  simp only [unaryTick, Code.run, test]
  by_cases h : j < n
  · simp only [h, decide_true, Bool.toNat_true, Nat.one_ne_zero, ite_false]
    rw [bump_run hcap input pos s c (by omega)]
    rw [bump_run hcap input pos _ v (by simpa [Function.update_of_ne hcv.symm] using
      (show (s v).val + 1 < cap by omega))]
    simp [Function.update_of_ne hcv, Function.update_of_ne hcv.symm,
      cursor, val, Nat.min_eq_left (by omega : j+1 ≤ n), Nat.add_assoc]
    intro k hkc hkv
    simp [Function.update_of_ne hkc, Function.update_of_ne hkv]
  · have he : j = n := by omega
    simp [cursor, val, he]

/-- The unary scan has no overflow on any well-formed field in a tape
that fits its register capacity. Other registers are preserved. -/
theorem unary_correct {r cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (s : Fin r → Fin cap) (cursor value : Fin r) (hne : cursor ≠ value)
    (front suffix : List Bool) (n : ℕ)
    (tape : input = Input.ofList (front ++ putNat n ++ suffix))
    (fits : input.length < cap) (start : (s cursor).val = front.length) :
    let t := (unary cursor value).run (by omega : 0 < cap) input pos s
    (t cursor).val = front.length + (putNat n).length ∧ (t value).val = n ∧
    ∀ k, k ≠ cursor → k ≠ value → t k = s k := by
  let init := Function.update s value ⟨0, by omega⟩
  let tick := (unaryTick cursor value).run (by omega : 0 < cap) input pos
  have hlen : front.length + n + 1 ≤ input.length := by
    subst input
    simp [Input.ofList, putNat]
  have trace (j : ℕ) :
      let t := tick^[j] init
      (t cursor).val = front.length + min j n ∧ (t value).val = min j n ∧
        ∀ k, k ≠ cursor → k ≠ value → t k = s k := by
    induction j with
    | zero => simp [init, Function.update_of_ne hne, start]; grind
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hc, hv, hk⟩ := ih
      have step := unaryTick_correct input pos hcap (tick^[j] init) cursor value hne
        front suffix n (min j n) (Nat.min_le_right ..) tape fits hc hv
      have num : min (min j n + 1) n = min (j + 1) n := by omega
      obtain ⟨hc', hv', hk'⟩ := step
      rw [num] at hc' hv'
      exact ⟨hc', hv', fun k hkc hkv => (hk' k hkc hkv).trans (hk k hkc hkv)⟩
  obtain ⟨hcur, hval, hrest⟩ := trace input.length
  rw [Nat.min_eq_right (by omega : n ≤ input.length)] at hcur hval
  simp only [unary, Code.run, Expr.eval, Nat.zero_mod, Nat.mod_eq_of_lt fits]
  change let t := (bump cursor).run (by omega : 0 < cap) input pos (tick^[input.length] init)
    (t cursor).val = front.length + (putNat n).length ∧ (t value).val = n ∧
    ∀ k, k ≠ cursor → k ≠ value → t k = s k
  rw [bump_run hcap input pos _ _ (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · simp [putNat, hcur, Nat.add_assoc]
  · simpa [Function.update_of_ne hne.symm] using hval
  · intro k hkc hkv
    rw [Function.update_of_ne hkc]
    exact hrest k hkc hkv

/-- Looping over the serialized records consumes precisely their
concatenation. The body theorem can also specify a register frame that
must be preserved for an enclosing scan. -/
theorem repeat_correct {α : Type} {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 0 < cap)
    (body : Code r) (cursor : Fin r) (keep : Fin r → Prop) (emit : α → List Bool)
    (bodyOk : ∀ (a : α) (front suffix : List Bool) (s : Fin r → Fin cap),
      input = Input.ofList (front ++ emit a ++ suffix) → (s cursor).val = front.length →
      let t := body.run hcap input pos s
      (t cursor).val = front.length + (emit a).length ∧ ∀ k, keep k → t k = s k)
    (records : List α) (front suffix : List Bool) (s : Fin r → Fin cap)
    (tape : input = Input.ofList (front ++ records.flatMap emit ++ suffix))
    (start : (s cursor).val = front.length) :
    let t := (body.run hcap input pos)^[records.length] s
    (t cursor).val = front.length + (records.flatMap emit).length ∧ ∀ k, keep k → t k = s k := by
  induction records generalizing front s with
  | nil => simp [start]
  | cons a as ih =>
    let u := body.run hcap input pos s
    have head : input = Input.ofList (front ++ emit a ++ (as.flatMap emit ++ suffix)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨hu, huKeep⟩ := bodyOk a front (as.flatMap emit ++ suffix) s head start
    have tail : input = Input.ofList ((front ++ emit a) ++ as.flatMap emit ++ suffix) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨ht, htKeep⟩ := ih (front ++ emit a) u tail (by simpa using hu)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using ht,
      fun k hk => (htKeep k hk).trans (huKeep k hk)⟩

/-- Count and skip a list of unary fields, such as fanout targets. -/
def natFields {r : ℕ} (cursor count field : Fin r) : Code r :=
  .seq (unary cursor count) (.repeat (.reg count) (unary cursor field))

theorem natFields_correct {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (cursor count field : Fin r)
    (hc : cursor ≠ count) (hf : cursor ≠ field) (hcfield : count ≠ field)
    (front suffix : List Bool) (fields : List ℕ)
    (tape : input = Input.ofList (front ++ putList putNat fields ++ suffix))
    (fits : input.length < cap) (start : (s cursor).val = front.length) :
    let t := (natFields cursor count field).run (by omega : 0 < cap) input pos s
    (t cursor).val = front.length + (putList putNat fields).length ∧ (t count).val = fields.length ∧
    ∀ k, k ≠ cursor → k ≠ count → k ≠ field → t k = s k := by
  let u := (unary cursor count).run (by omega : 0 < cap) input pos s
  have head : input = Input.ofList
      (front ++ putNat fields.length ++ (fields.flatMap putNat ++ suffix)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, uh⟩ := unary_correct input pos hcap s cursor count hc front
    (fields.flatMap putNat ++ suffix) fields.length head fits start
  have tail : input = Input.ofList
      ((front ++ putNat fields.length) ++ fields.flatMap putNat ++ suffix) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨tc, th⟩ := repeat_correct input pos (by omega : 0 < cap) (unary cursor field) cursor
    (fun k => k ≠ cursor ∧ k ≠ field) putNat (fun a pre rest init eq start => by
      obtain ⟨done, _, unchanged⟩ := unary_correct input pos hcap init cursor field hf pre rest a
        eq fits start
      exact ⟨done, fun k hk => unchanged k hk.1 hk.2⟩)
    fields (front ++ putNat fields.length) suffix u tail (by simpa using uc)
  have un' : ((unary cursor count).run (by omega : 0 < cap) input pos s count).val =
      fields.length := un
  simp only [natFields, Code.run, Expr.eval, un']
  refine ⟨?_, ?_, ?_⟩
  · simpa only [putList, List.length_append, Nat.add_assoc] using tc
  · exact (congrArg Fin.val (th count ⟨hc.symm, hcfield⟩)).trans un
  · exact fun k hkc hkn hkf => (th k ⟨hkc, hkf⟩).trans (uh k hkc hkn)

/-- The operation and its primary wire are the first two fields. -/
def opcode : GateCode → ℕ
  | .H _ => 0
  | .S _ => 1
  | .T _ => 2
  | .cnot _ _ => 3
  | .fanout _ _ => 4

def primary : GateCode → ℕ
  | .H q | .S q | .T q | .cnot q _ | .fanout q _ => q

def extra : GateCode → List Bool
  | .cnot _ t => putNat t
  | .fanout _ ts => putList putNat ts
  | _ => []

theorem putGate_fields (g : GateCode) :
    putGate g = putNat (opcode g) ++ putNat (primary g) ++ extra g := by
  cases g <;> simp [putGate, opcode, primary, extra]

/-- Registers 0 through 4 are reserved for the cursor, operation,
primary wire, count and scratch field. The last three registers belong
to the caller. -/
def gateTail : Code 8 :=
  .branch (.arith .less (.reg 1) (.const 3)) .skip
    (.branch (.arith .less (.reg 1) (.const 4)) (unary 0 4) (natFields 0 3 4))

def gate : Code 8 := .seq (unary 0 1) (.seq (unary 0 2) gateTail)

private theorem lessConstant {r cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin r → Fin cap) (i : Fin r) (k : ℕ) (hk : k < cap) :
    ((Expr.arith .less (.reg i) (.const k)).eval (by omega : 0 < cap) input pos s).val =
      (if (s i).val < k then 1 else 0) := by
  change (Arith.eval .less (s i).val (k % cap)) % cap = _
  rw [Nat.mod_eq_of_lt hk]
  simp only [Arith.eval]
  split <;> simp [Nat.mod_eq_of_lt hcap]

theorem gateTail_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ extra g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) (tag : (s 1).val = opcode g) :
    let t := gateTail.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (extra g).length ∧ ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 4 → t k = s k := by
  have h3 := lessConstant input pos (by omega : 1 < cap) s 1 3 (by omega)
  have h4 := lessConstant input pos (by omega : 1 < cap) s 1 4 hcap
  cases g with
  | H q | S q | T q => simp [gateTail, Code.run, h3, tag, opcode, extra, start]
  | cnot q t =>
    have h := unary_correct input pos (by omega : 1 < cap) s 0 4 (by decide) front suffix t tape fits start
    obtain ⟨hc, _, hkeep⟩ := h
    simpa [gateTail, Code.run, h3, h4, tag, opcode, extra] using
      And.intro hc (fun k hk _ hk4 => hkeep k hk hk4)
  | fanout q ts =>
    obtain ⟨hc, _, hkeep⟩ := natFields_correct input pos (by omega : 1 < cap) s 0 3 4
      (by decide) (by decide) (by decide) front suffix ts tape fits start
    simpa [gateTail, Code.run, h3, h4, tag, opcode, extra] using And.intro hc hkeep

/-- Scan exactly one encoded gate. Both leading fields are retained,
and the target suffix is skipped by its encoded lengths. -/
theorem gate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) :
    let t := gate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putGate g).length ∧ (t 1).val = opcode g ∧ (t 2).val = primary g ∧
    ∀ k, 5 ≤ k.val → t k = s k := by
  let a := (unary 0 1).run (by omega : 0 < cap) input pos s
  let b := (unary 0 2).run (by omega : 0 < cap) input pos a
  have ta : input = Input.ofList
      (front ++ putNat (opcode g) ++ (putNat (primary g) ++ extra g ++ suffix)) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  obtain ⟨ac, atag, ak⟩ := unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide)
    front (putNat (primary g) ++ extra g ++ suffix) (opcode g) ta fits start
  have tb : input = Input.ofList
      ((front ++ putNat (opcode g)) ++ putNat (primary g) ++ (extra g ++ suffix)) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  obtain ⟨bc, bport, bk⟩ := unary_correct input pos (by omega : 1 < cap) a 0 2 (by decide)
    (front ++ putNat (opcode g)) (extra g ++ suffix) (primary g) tb fits (by simpa using ac)
  have tt : input = Input.ofList
      (((front ++ putNat (opcode g)) ++ putNat (primary g)) ++ extra g ++ suffix) := by
    simpa only [putGate_fields, List.append_assoc] using tape
  have btag : (b 1).val = opcode g := (congrArg Fin.val (bk 1 (by decide) (by decide))).trans atag
  obtain ⟨tc, tk⟩ := gateTail_correct input pos hcap b g
    ((front ++ putNat (opcode g)) ++ putNat (primary g)) suffix tt fits
    (by simpa only [List.length_append] using bc) btag
  simp only [gate, Code.run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [putGate_fields, List.length_append, Nat.add_assoc] using tc
  · exact (congrArg Fin.val (tk 1 (by decide) (by decide) (by decide))).trans btag
  · exact (congrArg Fin.val (tk 2 (by decide) (by decide) (by decide))).trans bport
  · intro k hk
    have h0 : k ≠ 0 := by intro h; subst k; contradiction
    have h1 : k ≠ 1 := by intro h; subst k; contradiction
    have h2 : k ≠ 2 := by intro h; subst k; contradiction
    have h3 : k ≠ 3 := by intro h; subst k; contradiction
    have h4 : k ≠ 4 := by intro h; subst k; contradiction
    exact (tk k h0 h3 h4).trans ((bk k h0 h2).trans (ak k h0 h1))

/-- Register 6 stores the gate count while skipping an encoded
clock row. Registers 5 and 7 are available to the enclosing scan. -/
def row : Code 8 := .seq (unary 0 6) (.repeat (.reg 6) gate)

theorem row_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) :
    let t := row.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧
    (t 6).val = gs.length ∧ t 5 = s 5 ∧ t 7 = s 7 := by
  let u := (unary 0 6).run (by omega : 0 < cap) input pos s
  have head : input = Input.ofList
      (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, uh⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length head fits start
  have tail : input = Input.ofList
      ((front ++ putNat gs.length) ++ gs.flatMap putGate ++ suffix) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨tc, th⟩ := repeat_correct input pos (by omega : 0 < cap) gate 0
    (fun k => 5 ≤ k.val) putGate (fun g pre rest init eq start => by
      obtain ⟨done, _, _, unchanged⟩ := gate_correct input pos hcap init g pre rest eq fits start
      exact ⟨done, unchanged⟩)
    gs (front ++ putNat gs.length) suffix u tail (by simpa only [List.length_append] using uc)
  have un' : ((unary 0 6).run (by omega : 0 < cap) input pos s 6).val = gs.length := un
  simp only [row, Code.run, Expr.eval, un']
  refine ⟨?_, (congrArg Fin.val (th 6 (by decide))).trans un, ?_, ?_⟩
  · simpa only [putList, List.length_append, Nat.add_assoc] using tc
  · exact (th 5 (by decide)).trans (uh 5 (by decide) (by decide))
  · exact (th 7 (by decide)).trans (uh 7 (by decide) (by decide))

/-- Scan successive rows, retaining the original wire and clock counts.
The cursor can start at a record embedded in a larger input. -/
def circuit : Code 8 := .seq (unary 0 7) (.seq (unary 0 5) (.repeat (.reg 5) row))

theorem circuit_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (c : CircuitCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ c.bits ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) :
    let t := circuit.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + c.bits.length ∧ (t 5).val = c.clocks.length ∧ (t 7).val = c.width := by
  let a := (unary 0 7).run (by omega : 0 < cap) input pos s
  let b := (unary 0 5).run (by omega : 0 < cap) input pos a
  have head : input = Input.ofList
      (front ++ putNat c.width ++ (putList (putList putGate) c.clocks ++ suffix)) := by
    simpa only [bits, List.append_assoc] using tape
  obtain ⟨ac, aw, _⟩ := unary_correct input pos (by omega : 1 < cap) s 0 7 (by decide)
    front (putList (putList putGate) c.clocks ++ suffix) c.width head fits start
  have count : input = Input.ofList ((front ++ putNat c.width) ++ putNat c.clocks.length ++
      (c.clocks.flatMap (putList putGate) ++ suffix)) := by
    simpa only [bits, putList, List.append_assoc] using tape
  obtain ⟨bc, bn, bk⟩ := unary_correct input pos (by omega : 1 < cap) a 0 5 (by decide)
    (front ++ putNat c.width) (c.clocks.flatMap (putList putGate) ++ suffix) c.clocks.length
    count fits (by simpa only [List.length_append] using ac)
  have tail : input = Input.ofList (((front ++ putNat c.width) ++ putNat c.clocks.length) ++
      c.clocks.flatMap (putList putGate) ++ suffix) := by
    simpa only [bits, putList, List.append_assoc] using tape
  obtain ⟨tc, tk⟩ := repeat_correct input pos (by omega : 0 < cap) row 0 (fun k => k = 5 ∨ k = 7)
    (putList putGate) (fun gs pre rest init eq start => by
      obtain ⟨done, _, u5, u7⟩ := row_correct input pos hcap init gs pre rest eq fits start
      exact ⟨done, fun k hk => hk.elim (fun h => h ▸ u5) (fun h => h ▸ u7)⟩)
    c.clocks ((front ++ putNat c.width) ++ putNat c.clocks.length) suffix b tail
    (by simpa only [List.length_append] using bc)
  have bn' : (b 5).val = c.clocks.length := bn
  simp only [circuit, Code.run, Expr.eval]
  change let t := (row.run (by omega : 0 < cap) input pos)^[((b 5).val)] b
         (t 0).val = front.length + c.bits.length ∧ (t 5).val = c.clocks.length ∧ (t 7).val = c.width
  rw [bn']
  refine ⟨?_, (congrArg Fin.val (tk 5 (Or.inl rfl))).trans bn, ?_⟩
  · simpa only [bits, putList, List.length_append, Nat.add_assoc] using tc
  · exact (congrArg Fin.val ((tk 7 (Or.inr rfl)).trans (bk 7 (by decide) (by decide)))).trans aw

def circuitQuery : Query := .counter ⟨7, 2, circuit⟩

theorem circuitQuery_eval (c : CircuitCode) (i : ℕ) :
    circuitQuery.eval (Input.ofList c.bits) i = c.bits.length := by
  let t := Input.ofList c.bits
  have ge : 4 < (t.length + 2)^3 := by
    have h : 2^3 ≤ (t.length + 2)^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : t.length < (t.length + 2)^3 := by
    have h : t.length + 2 ≤ (t.length + 2)^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have h := circuit_correct t i ge (fun _ => ⟨0, by omega⟩) c [] []
    (by simp [t]) fits rfl
  exact h.1.trans (Nat.zero_add _)

/-- Tape-relative positions pack a clock index and a within-clock
gate index in base one plus the input bit length. -/
def stride : Expr 8 := .arith .add .length (.const 1)

def clockIndex : Expr 8 := .arith .div .position stride

def slotIndex : Expr 8 := .arith .mod .position stride

def locate : Code 8 :=
  .seq (.repeat clockIndex row)
    (.seq (unary 0 6) (.seq (.repeat slotIndex gate) gate))

private theorem stride_eval {cap : ℕ} (t : Input) (i : ℕ) (hp : 0 < cap)
    (s : Fin 8 → Fin cap) (fits : t.length + 1 < cap) :
    (stride.eval hp t i s).val = t.length + 1 := by
  simp [stride, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show t.length < cap by omega), Nat.mod_eq_of_lt (show 1 < cap by omega)]

theorem packedIndices {cap : ℕ} (t : Input) (clock slot : ℕ) (hp : 0 < cap)
    (s : Fin 8 → Fin cap) (fits : t.length + 1 < cap) (slotBound : slot < t.length + 1)
    (indexBound : clock*(t.length+1)+slot < cap) :
    (clockIndex.eval hp t (clock*(t.length+1)+slot) s).val = clock ∧
    (slotIndex.eval hp t (clock*(t.length+1)+slot) s).val = slot := by
  let i := clock*(t.length+1)+slot
  have hs := stride_eval t i hp s fits
  have hi : i < cap := indexBound
  have cl : clock < cap := by
    have : clock ≤ i := calc
      clock = clock * 1 := by simp
      _ ≤ clock*(t.length+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ i := Nat.le_add_right ..
    omega
  have divEq : i / (t.length+1) = clock := by
    dsimp [i]
    rw [Nat.mul_comm clock _, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt slotBound, Nat.zero_add]
  have modEq : i % (t.length+1) = slot := by
    dsimp [i]
    rw [Nat.mul_comm clock _, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt slotBound]
  constructor
  · change ((i % cap) / (stride.eval hp t i s).val) % cap = _
    rw [hs, Nat.mod_eq_of_lt hi, divEq, Nat.mod_eq_of_lt cl]
  · change ((i % cap) % (stride.eval hp t i s).val) % cap = _
    rw [hs, Nat.mod_eq_of_lt hi, modEq, Nat.mod_eq_of_lt (slotBound.trans fits)]

/-- Given the start of the encoded rows, locate a chosen gate by
skipping complete rows and then complete gate records. -/
theorem locate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (priorRows : List (List GateCode)) (priorGates laterGates : List GateCode)
    (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ priorRows.flatMap (putList putGate) ++
      putList putGate (priorGates ++ g :: laterGates) ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (indices : ∀ u : Fin 8 → Fin cap,
      (clockIndex.eval (by omega : 0 < cap) input pos u).val = priorRows.length ∧
      (slotIndex.eval (by omega : 0 < cap) input pos u).val = priorGates.length) :
    let t := locate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (priorRows.flatMap (putList putGate)).length +
      (putNat (priorGates.length + 1 + laterGates.length)).length +
      (priorGates.flatMap putGate).length + (putGate g).length ∧
    (t 1).val = opcode g ∧ (t 2).val = primary g := by
  let rowBytes := priorRows.flatMap (putList putGate)
  let gateBytes := priorGates.flatMap putGate
  let selected := priorGates ++ g :: laterGates
  let a := (row.run (by omega : 0 < cap) input pos)^[priorRows.length] s
  let b := (unary 0 6).run (by omega : 0 < cap) input pos a
  let d := (gate.run (by omega : 0 < cap) input pos)^[priorGates.length] b
  have head : input = Input.ofList (front ++ rowBytes ++ (putList putGate selected ++ suffix)) := by
    simpa only [rowBytes, selected, List.append_assoc] using tape
  have ac : (a 0).val = front.length + rowBytes.length :=
    (repeat_correct input pos (by omega : 0 < cap) row 0 (fun _ => False) (putList putGate)
      (fun gs pre rest init eq begin_ => by
        obtain ⟨done, _, _, _⟩ := row_correct input pos hcap init gs pre rest eq fits begin_
        exact ⟨done, fun _ bad => bad.elim⟩)
      priorRows front (putList putGate selected ++ suffix) s head start).1
  have count : input = Input.ofList ((front ++ rowBytes) ++ putNat selected.length ++
      (selected.flatMap putGate ++ suffix)) := by
    simpa only [putList, List.append_assoc] using head
  have bc : (b 0).val = (front ++ rowBytes).length + (putNat selected.length).length :=
    (unary_correct input pos (by omega : 1 < cap) a 0 6 (by decide) (front ++ rowBytes)
      (selected.flatMap putGate ++ suffix) selected.length count fits
      (by simpa only [List.length_append] using ac)).1
  let before := (front ++ rowBytes) ++ putNat selected.length
  let after := putGate g ++ laterGates.flatMap putGate ++ suffix
  have body : input = Input.ofList (before ++ gateBytes ++ after) := by
    simpa only [selected, before, gateBytes, after, List.flatMap_append, List.flatMap_cons,
      List.append_assoc] using count
  have dc : (d 0).val = before.length + gateBytes.length :=
    (repeat_correct input pos (by omega : 0 < cap) gate 0 (fun _ => False) putGate
      (fun g pre rest init eq begin_ => by
        obtain ⟨done, _, _, _⟩ := gate_correct input pos hcap init g pre rest eq fits begin_
        exact ⟨done, fun _ bad => bad.elim⟩)
      priorGates before after b body (by simpa only [before, List.length_append] using bc)).1
  have last : input = Input.ofList ((before ++ gateBytes) ++ putGate g ++
      (laterGates.flatMap putGate ++ suffix)) := by
    simpa only [after, List.append_assoc] using body
  obtain ⟨tc, tcode, tport, _⟩ := gate_correct input pos hcap d g
    (before ++ gateBytes) (laterGates.flatMap putGate ++ suffix) last fits
    (by simpa only [List.length_append] using dc)
  simp only [locate, Code.run, (indices _).1, (indices _).2]
  refine ⟨?_, tcode, tport⟩
  have len : selected.length = priorGates.length + 1 + laterGates.length := by
    simp [selected]
    omega
  simpa only [before, rowBytes, gateBytes, len, List.length_append] using tc

def seekGate : Code 8 := .seq (unary 0 7) (.seq (unary 0 5) locate)

def gateQuery (field : Fin 8) : Query :=
  .counter ⟨7, 2, .seq seekGate (.set 0 (.reg field))⟩

def gatePosition (c : CircuitCode) (clock slot : ℕ) : ℕ :=
  clock*(c.bits.length+1)+slot

private theorem rowBound (c : CircuitCode) : c.clocks.length < c.bits.length := by
  simp [bits, putList, putNat]
  omega

private theorem gateBound (c : CircuitCode) (l : List GateCode) (hl : l ∈ c.clocks) :
    l.length < c.bits.length := by
  have bits_le : (putList putGate l).length ≤ (c.clocks.flatMap (putList putGate)).length := by
    let rows := c.clocks
    change l ∈ rows at hl
    change (putList putGate l).length ≤ (rows.flatMap (putList putGate)).length
    clear_value rows
    induction rows with
    | nil => simp at hl
    | cons row rows ih =>
      simp only [List.mem_cons] at hl
      simp only [List.flatMap_cons, List.length_append]
      rcases hl with rfl | hr
      · omega
      · exact (ih hr).trans (Nat.le_add_left ..)
  change _ < (putNat c.width ++ putList (putList putGate) c.clocks).length
  simp [putList, putNat] at bits_le ⊢
  omega

private theorem seekGate_result (c : CircuitCode) (priorRows laterRows : List (List GateCode))
    (priorGates laterGates : List GateCode) (g : GateCode)
    (shape : c.clocks = priorRows ++ (priorGates ++ g :: laterGates) :: laterRows) :
    let t := Input.ofList c.bits
    let pos := gatePosition c priorRows.length priorGates.length
    let cap := (t.length+2)^3
    let hcap : 0 < cap := by dsimp [cap]; positivity
    let out := seekGate.run hcap t pos (fun _ => ⟨0, hcap⟩)
    (out 1).val = opcode g ∧ (out 2).val = primary g := by
  let t := Input.ofList c.bits
  let pos := gatePosition c priorRows.length priorGates.length
  let cap := (t.length+2)^3
  have cap4 : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 0 < cap := by omega
  have fits : t.length + 1 < cap := by
    have h : t.length + 2 ≤ cap := by
      dsimp [cap]
      simpa using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have rowLt : priorRows.length < t.length + 1 := by
    have h := rowBound c
    rw [shape] at h
    simp only [List.length_append, List.length_cons] at h
    exact lt_of_le_of_lt (Nat.le_add_right ..) (h.trans_le (Nat.le_succ _))
  have slotLt : priorGates.length < t.length + 1 := by
    have h := gateBound c (priorGates ++ g :: laterGates) (by simp [shape])
    simp only [List.length_append, List.length_cons] at h
    exact lt_of_le_of_lt (Nat.le_add_right ..) (h.trans_le (Nat.le_succ _))
  have ibound : pos < cap := calc
    pos < priorRows.length*(t.length+1)+(t.length+1) :=
      Nat.add_lt_add_left slotLt _
    _ = (priorRows.length+1)*(t.length+1) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (t.length+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  let s : Fin 8 → Fin cap := fun _ => ⟨0, hcap⟩
  let a := (unary 0 7).run hcap t pos s
  let b := (unary 0 5).run hcap t pos a
  have aw : (a 0).val = (putNat c.width).length := by
    simpa only [List.length_nil, Nat.zero_add] using
      (unary_correct t pos (by omega : 1 < cap) s 0 7 (by decide) []
        (putList (putList putGate) c.clocks) c.width (by simp [t, bits]) (by omega) rfl).1
  have bc : (b 0).val = (putNat c.width ++ putNat c.clocks.length).length := by
    have code : t = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
        c.clocks.flatMap (putList putGate)) := by simp [t, bits, putList, List.append_assoc]
    simpa only [List.length_append] using
      (unary_correct t pos (by omega : 1 < cap) a 0 5 (by decide) (putNat c.width)
        (c.clocks.flatMap (putList putGate)) c.clocks.length code (by omega) aw).1
  have seek : t = Input.ofList ((putNat c.width ++ putNat c.clocks.length) ++
      priorRows.flatMap (putList putGate) ++ putList putGate (priorGates ++ g :: laterGates) ++
      laterRows.flatMap (putList putGate)) := by
    have rows :
        c.clocks.flatMap (putList putGate) = priorRows.flatMap (putList putGate) ++
          putList putGate (priorGates ++ g :: laterGates) ++ laterRows.flatMap (putList putGate) := by
      rw [shape, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    simp [t, bits, putList, rows, List.append_assoc]
  have h := locate_correct t pos cap4 b priorRows priorGates laterGates g
    (putNat c.width ++ putNat c.clocks.length) (laterRows.flatMap (putList putGate))
    seek (by omega) bc (fun u => packedIndices t _ _ hcap u fits slotLt ibound)
  exact h.2

theorem gateQuery_eval_of_shape (c : CircuitCode) (priorRows laterRows : List (List GateCode))
    (priorGates laterGates : List GateCode) (g : GateCode)
    (shape : c.clocks = priorRows ++ (priorGates ++ g :: laterGates) :: laterRows) :
    let i := gatePosition c priorRows.length priorGates.length
    (gateQuery 1).eval (Input.ofList c.bits) i = opcode g ∧
    (gateQuery 2).eval (Input.ofList c.bits) i = primary g := by
  obtain ⟨ht, hp⟩ := seekGate_result c priorRows laterRows priorGates laterGates g shape
  simp only [gateQuery, Query.eval, CounterMachine.eval, CounterMachine.capacity, Code.run,
    Expr.eval, Function.update_self]
  exact ⟨ht, hp⟩

/-- The actual query uses the encoded tape and locates the gate by
clock and gate slot, even when preceding gates have variable sizes. -/
theorem gateQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length)
    (slot : Fin (c.clocks[clock.val]).length) :
    let i := gatePosition c clock.val slot.val
    let g := c.clocks[clock.val][slot.val]
    (gateQuery 1).eval (Input.ofList c.bits) i = opcode g ∧
    (gateQuery 2).eval (Input.ofList c.bits) i = primary g := by
  have hr := List.take_append_drop clock.val c.clocks
  rw [List.drop_eq_getElem_cons clock.isLt] at hr
  have hg := List.take_append_drop slot.val c.clocks[clock.val]
  rw [List.drop_eq_getElem_cons slot.isLt] at hg
  have shape : c.clocks = c.clocks.take clock.val ++
      ((c.clocks[clock.val].take slot.val ++ c.clocks[clock.val][slot.val] ::
        c.clocks[clock.val].drop (slot.val+1)) :: c.clocks.drop (clock.val+1)) := by
    rw [hg, hr]
  have h := gateQuery_eval_of_shape c (c.clocks.take clock.val) (c.clocks.drop (clock.val+1))
    (c.clocks[clock.val].take slot.val) (c.clocks[clock.val].drop (slot.val+1))
    c.clocks[clock.val][slot.val] shape
  simpa only [List.length_take, Nat.min_eq_left clock.isLt.le, Nat.min_eq_left slot.isLt.le] using h

end DepthReduction.Uniform.SerializedScan
