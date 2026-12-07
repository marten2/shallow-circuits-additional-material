module

public import DepthReduction.Uniform.SerializedEmit

/-! # Shifted gate records in serialized parallel output

The cursor scans one gate at a time. Opcode and target counts are
copied unshifted. Every wire, including every fanout target, is
shifted before its unary field is emitted.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedEmit

open CircuitCode
open SerializedScan (opcode primary extra putGate_fields)

/-- Gates use registers 0 through 6 for the input cursor, opcode,
wire field, fanout count, output cursor, latch, and fixed shift. -/
def copyWire : Code 8 := copyShiftedUnary 0 2 4 5 6

private theorem copyWireList_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (targets : List ℕ) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ targets.flatMap putNat ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (targets.flatMap (fun j => putNat ((s 6).val + j))).length < cap) :
    let t := (copyWire.run (by omega : 0 < cap) input position)^[targets.length] s
    let written := emitted ++ targets.flatMap (fun j => putNat ((s 6).val + j))
    (t 0).val = before.length + (targets.flatMap putNat).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → t k = s k := by
  induction targets generalizing before after emitted s with
  | nil => simp [start, offset, flag]
  | cons n targets ih =>
    let u := copyWire.run (by omega : 0 < cap) input position s
    have headTape :
        input = Input.ofList (before ++ putNat n ++ (targets.flatMap putNat ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have headRoom : emitted.length + (putNat ((s 6).val+n)).length < cap := by
      simp only [List.flatMap_cons, List.length_append] at room
      omega
    obtain ⟨hStart, hOffset, hFlag, hKeep⟩ :=
      copyShiftedUnary_correct input position hcap hp s 0 2 4 5 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        before (targets.flatMap putNat ++ after) emitted n headTape fits start offset flag headRoom
    change (u 0).val = _ at hStart
    change (u 4).val = _ at hOffset
    change (u 5).val = _ at hFlag
    change ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → u k = s k at hKeep
    have shift := hKeep 6 (by decide) (by decide) (by decide) (by decide)
    have tailTape : input = Input.ofList ((before ++ putNat n) ++ targets.flatMap putNat ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tailRoom :
        (emitted ++ putNat ((s 6).val + n)).length +
          (targets.flatMap (fun j => putNat ((u 6).val + j))).length < cap := by
      simpa only [shift, List.length_append, List.flatMap_cons, Nat.add_assoc] using room
    obtain ⟨tStart, tOffset, tFlag, tKeep⟩ :=
      ih u (before ++ putNat n) after (emitted ++ putNat ((s 6).val+n)) tailTape
        (by simpa only [List.length_append] using hStart) hOffset hFlag tailRoom
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    refine ⟨?_, ?_, ?_, fun k kc kf ko kl =>
      (tKeep k kc kf ko kl).trans (hKeep k kc kf ko kl)⟩
    · simpa only [List.length_append, Nat.add_assoc] using tStart
    · simpa only [shift, List.append_assoc] using tOffset
    · simpa only [shift, List.append_assoc] using tFlag

/-- Emit the length and shifted entries of a fanout target list. -/
def copyTargets : Code 8 :=
  .seq (copyUnary 0 3 4 5) (.repeat (.reg 3) copyWire)

private theorem copyTargets_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (targets : List ℕ) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ putList putNat targets ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (putList putNat (targets.map ((s 6).val + ·))).length < cap) :
    let t := copyTargets.run (by omega : 0 < cap) input position s
    let written := emitted ++ putList putNat (targets.map ((s 6).val + ·))
    (t 0).val = before.length + (putList putNat targets).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → t k = s k := by
  let header := putNat targets.length
  let u := (copyUnary 0 3 4 5).run (by omega : 0 < cap) input position s
  have headTape : input = Input.ofList (before ++ header ++ (targets.flatMap putNat ++ after)) := by
    simpa only [header, putList, List.append_assoc] using tape
  have headRoom : emitted.length + header.length < cap := by
    simp only [header, putList, List.length_map, List.length_append] at room ⊢
    omega
  obtain ⟨hStart, hLen, hOffset, hFlag, hKeep⟩ :=
    copyUnary_correct input position hcap hp s 0 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) before
      (targets.flatMap putNat ++ after) emitted targets.length headTape fits start offset flag headRoom
  change (u 0).val = _ at hStart
  change (u 3).val = _ at hLen
  change (u 4).val = _ at hOffset
  change (u 5).val = _ at hFlag
  change ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 5 → u k = s k at hKeep
  have shift := hKeep 6 (by decide) (by decide) (by decide) (by decide)
  have tailTape : input = Input.ofList ((before ++ header) ++ targets.flatMap putNat ++ after) := by
    simpa only [header, putList, List.append_assoc] using tape
  have tailRoom : (emitted ++ header).length +
      (targets.flatMap (fun j => putNat ((u 6).val + j))).length < cap := by
    simpa only [shift, header, putList, List.length_append, List.length_map,
      List.flatMap_map, Function.comp_apply, Nat.add_assoc] using room
  obtain ⟨tStart, tOffset, tFlag, tKeep⟩ :=
    copyWireList_correct input position hcap hp u targets (before ++ header) after (emitted ++ header)
      tailTape fits (by simpa only [List.length_append] using hStart) hOffset hFlag tailRoom
  have stepped : copyTargets.run (by omega : 0 < cap) input position s =
      (copyWire.run (by omega : 0 < cap) input position)^[targets.length] u := by
    change (copyWire.run (by omega : 0 < cap) input position)^[(u 3).val] u = _
    rw [hLen]
  simp only [stepped]
  refine ⟨?_, ?_, ?_, fun k kc kw kn ko kl =>
    (tKeep k kc kw ko kl).trans (hKeep k kc kn ko kl)⟩
  · simpa only [header, putList, List.length_append, Nat.add_assoc] using tStart
  · simpa only [shift, header, putList, List.length_map, List.flatMap_map,
      Function.comp_apply, List.append_assoc] using tOffset
  · simpa only [shift, header, putList, List.length_map, List.flatMap_map,
      Function.comp_apply, List.append_assoc] using tFlag

def copyGateTail : Code 8 :=
  .branch (.arith .less (.reg 1) (.const 3)) .skip
    (.branch (.arith .less (.reg 1) (.const 4)) copyWire copyTargets)

def copyGate : Code 8 :=
  .seq (copyUnary 0 1 4 5) (.seq copyWire copyGateTail)

theorem putGate_shift_fields (g : GateCode) (d : ℕ) :
    putGate (g.mapWires (d + ·)) =
      putNat (opcode g) ++ putNat (d + primary g) ++ extra (g.mapWires (d + ·)) := by
  rw [putGate_fields]
  cases g <;> rfl

private theorem copyGateTail_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (g : GateCode) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ extra g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (tag : (s 1).val = opcode g)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (extra (g.mapWires ((s 6).val + ·))).length < cap) :
    let t := copyGateTail.run (by omega : 0 < cap) input position s
    let written := emitted ++ extra (g.mapWires ((s 6).val + ·))
    (t 0).val = before.length + (extra g).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → t k = s k := by
  have less3 : 3 % cap = 3 := Nat.mod_eq_of_lt (by omega)
  have one : 1 % cap = 1 := Nat.mod_eq_of_lt (by omega)
  cases g with
  | H j | S j | T j =>
    simp [copyGateTail, Code.run, Expr.eval, Arith.eval, tag, opcode, extra, GateCode.mapWires,
      less3, one, start, offset, flag]
  | cnot a b =>
    have step : copyGateTail.run (by omega : 0 < cap) input position s =
        copyWire.run (by omega : 0 < cap) input position s := by
      simp [copyGateTail, Code.run, Expr.eval, Arith.eval, tag, opcode, less3,
        Nat.mod_eq_of_lt hcap, one, show 3 < 4 by decide]
    obtain ⟨read, write, bit, keep⟩ :=
      copyShiftedUnary_correct input position (by omega) hp s 0 2 4 5 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        before after emitted b tape fits start offset flag room
    simpa only [step, copyWire, extra, GateCode.mapWires] using
      And.intro read (And.intro write (And.intro bit (fun k kc kw _ ko kl => keep k kc kw ko kl)))
  | fanout a ts =>
    have step : copyGateTail.run (by omega : 0 < cap) input position s =
        copyTargets.run (by omega : 0 < cap) input position s := by
      simp [copyGateTail, Code.run, Expr.eval, Arith.eval, tag, opcode, less3,
        Nat.mod_eq_of_lt hcap, show ¬ 4 < 3 by decide]
    simpa only [step, extra, GateCode.mapWires] using
      copyTargets_correct input position (by omega) hp s ts before after emitted tape fits
        start offset flag room

/-- A bounded counter program emits exactly the shifted gate record
from its original encoding at the current input cursor. This covers
variable-size fanout target lists and leaves both the shift and the
caller's register intact. -/
theorem copyGate_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (g : GateCode) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (putGate (g.mapWires ((s 6).val + ·))).length < cap) :
    let t := copyGate.run (by omega : 0 < cap) input position s
    let written := emitted ++ putGate (g.mapWires ((s 6).val + ·))
    (t 0).val = before.length + (putGate g).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, 6 ≤ k.val → t k = s k := by
  let head := putNat (opcode g)
  let wire := putNat (primary g)
  let shifted := putNat ((s 6).val + primary g)
  let a := (copyUnary 0 1 4 5).run (by omega : 0 < cap) input position s
  let b := copyWire.run (by omega : 0 < cap) input position a
  have headTape : input = Input.ofList (before ++ head ++ (wire ++ extra g ++ after)) := by
    simpa only [head, wire, putGate_fields, List.append_assoc] using tape
  have headRoom : emitted.length + head.length < cap := by
    rw [putGate_shift_fields] at room
    simp only [List.length_append, head] at room ⊢
    omega
  obtain ⟨aStart, aTag, aOffset, aFlag, aKeep⟩ :=
    copyUnary_correct input position (by omega) hp s 0 1 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) before
      (wire ++ extra g ++ after) emitted (opcode g) headTape fits start offset flag headRoom
  change (a 0).val = _ at aStart
  change (a 1).val = _ at aTag
  change (a 4).val = _ at aOffset
  change (a 5).val = _ at aFlag
  change ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 4 → k ≠ 5 → a k = s k at aKeep
  have aShift := aKeep 6 (by decide) (by decide) (by decide) (by decide)
  have wireTape : input = Input.ofList ((before ++ head) ++ wire ++ (extra g ++ after)) := by
    simpa only [head, wire, putGate_fields, List.append_assoc] using tape
  have wireRoom : (emitted ++ head).length + (putNat ((a 6).val + primary g)).length < cap := by
    rw [putGate_shift_fields] at room
    simp only [aShift, List.length_append, head] at room ⊢
    omega
  obtain ⟨bStart, bOffset, bFlag, bKeep⟩ :=
    copyShiftedUnary_correct input position (by omega) hp a 0 2 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (before ++ head) (extra g ++ after) (emitted ++ head) (primary g) wireTape fits
      (by simpa only [List.length_append] using aStart) aOffset aFlag wireRoom
  change (b 0).val = _ at bStart
  change (b 4).val = _ at bOffset
  change (b 5).val = _ at bFlag
  change ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → b k = a k at bKeep
  have bShift := (bKeep 6 (by decide) (by decide) (by decide) (by decide)).trans aShift
  have tailTape : input = Input.ofList ((before ++ head ++ wire) ++ extra g ++ after) := by
    simpa only [head, wire, putGate_fields, List.append_assoc] using tape
  have tailRoom : (emitted ++ head ++ shifted).length +
      (extra (g.mapWires ((b 6).val + ·))).length < cap := by
    simpa only [bShift, putGate_shift_fields, head, shifted, List.length_append, Nat.add_assoc] using room
  obtain ⟨tStart, tOffset, tFlag, tKeep⟩ := copyGateTail_correct input position hcap hp b g
    (before ++ head ++ wire) after (emitted ++ head ++ shifted) tailTape fits
    (by simpa only [List.length_append] using bStart)
    (by rw [bKeep 1 (by decide) (by decide) (by decide) (by decide)]; exact aTag)
    (by simpa only [aShift, shifted] using bOffset)
    (by simpa only [aShift, shifted] using bFlag) tailRoom
  have run : copyGate.run (by omega : 0 < cap) input position s =
      copyGateTail.run (by omega : 0 < cap) input position b := rfl
  simp only [run]
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · simpa only [putGate_fields, head, wire, List.length_append, Nat.add_assoc] using tStart
  · simpa only [putGate_shift_fields, head, shifted, bShift, List.append_assoc] using tOffset
  · simpa only [putGate_shift_fields, head, shifted, bShift, List.append_assoc] using tFlag
  · have h0 : k ≠ 0 := by intro h; subst k; omega
    have h1 : k ≠ 1 := by intro h; subst k; omega
    have h2 : k ≠ 2 := by intro h; subst k; omega
    have h3 : k ≠ 3 := by intro h; subst k; omega
    have h4 : k ≠ 4 := by intro h; subst k; omega
    have h5 : k ≠ 5 := by intro h; subst k; omega
    exact (tKeep k h0 h2 h3 h4 h5).trans ((bKeep k h0 h2 h4 h5).trans (aKeep k h0 h1 h4 h5))

/-- Copy the number of gates retained in caller register 7. Neither
the count nor the wire shift is altered by the loop. -/
def copyGates : Code 8 := .repeat (.reg 7) copyGate

private theorem copyGate_iterate_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (gates : List GateCode) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ gates.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (room : emitted.length + (gates.flatMap (fun g => putGate (g.mapWires ((s 6).val + ·)))).length < cap) :
    let t := (copyGate.run (by omega : 0 < cap) input position)^[gates.length] s
    let written := emitted ++ gates.flatMap (fun g => putGate (g.mapWires ((s 6).val + ·)))
    (t 0).val = before.length + (gates.flatMap putGate).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, 6 ≤ k.val → t k = s k := by
  induction gates generalizing before after emitted s with
  | nil => simp [start, offset, flag]
  | cons g gates ih =>
    let u := copyGate.run (by omega : 0 < cap) input position s
    let head := putGate (g.mapWires ((s 6).val + ·))
    have headTape : input = Input.ofList (before ++ putGate g ++ (gates.flatMap putGate ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have headRoom : emitted.length + head.length < cap := by
      simp only [head, List.flatMap_cons, List.length_append] at room ⊢
      omega
    obtain ⟨hStart, hOffset, hFlag, hKeep⟩ :=
      copyGate_correct input position hcap hp s g before (gates.flatMap putGate ++ after) emitted
        headTape fits start offset flag headRoom
    change ∀ k, 6 ≤ k.val → u k = s k at hKeep
    have shift := hKeep 6 (by decide)
    have tailTape : input = Input.ofList ((before ++ putGate g) ++ gates.flatMap putGate ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have tailRoom : (emitted ++ head).length +
        (gates.flatMap (fun g => putGate (g.mapWires ((u 6).val + ·)))).length < cap := by
      simpa only [head, shift, List.flatMap_cons, List.length_append, Nat.add_assoc] using room
    obtain ⟨tStart, tOffset, tFlag, tKeep⟩ :=
      ih u (before ++ putGate g) after (emitted ++ head) tailTape
        (by simpa only [List.length_append] using hStart) hOffset hFlag tailRoom
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using tStart,
      by simpa only [head, shift, List.append_assoc] using tOffset,
      by simpa only [head, shift, List.append_assoc] using tFlag,
      fun k hk => (tKeep k hk).trans (hKeep k hk)⟩

theorem copyGates_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 8 → Fin cap)
    (gates : List GateCode) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ gates.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (offset : (s 4).val = emitted.length)
    (flag : (s 5).val = ((Input.ofList emitted).read position).toNat)
    (count : (s 7).val = gates.length)
    (room : emitted.length + (gates.flatMap (fun g => putGate (g.mapWires ((s 6).val + ·)))).length < cap) :
    let t := copyGates.run (by omega : 0 < cap) input position s
    let written := emitted ++ gates.flatMap (fun g => putGate (g.mapWires ((s 6).val + ·)))
    (t 0).val = before.length + (gates.flatMap putGate).length ∧
      (t 4).val = written.length ∧
      (t 5).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, 6 ≤ k.val → t k = s k := by
  have run : copyGates.run (by omega : 0 < cap) input position s =
      (copyGate.run (by omega : 0 < cap) input position)^[gates.length] s := by
    simp only [copyGates, Code.run, Expr.eval, count]
  simp only [run]
  exact copyGate_iterate_correct input position hcap hp s gates before after emitted tape fits start
    offset flag room

end DepthReduction.Uniform.SerializedEmit
