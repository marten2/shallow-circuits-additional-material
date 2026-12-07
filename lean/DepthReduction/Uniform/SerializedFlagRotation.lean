module

public import DepthReduction.Uniform.SerializedFlagLayout

/-! # Selinger auxiliary rotations from the ordinary source tape

The source clock and canonical auxiliary slot are decoded from a packed
index. A raw row scan obtains the occupied-slot count. The live slots
receive the signed Selinger rotation pattern; unused slots receive
identity.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedFlagRotation

open Circuit CircuitCode Manuscript SerializedScan

def rotationCode : Seed.Rotation → ℕ
  | .identity => 0
  | .T => 1
  | .invT => 2

def auxCellPosition (input : Input) (clock slot port : ℕ) : ℕ :=
  4*(clock*(input.length+1)+slot)+port

private def auxOrdinal : Expr 1 := .arith .div .position (.const 4)
private def auxBase : Expr 1 := .arith .add .length (.const 1)
private def auxClock : Expr 1 := .arith .div auxOrdinal auxBase
private def auxSlot : Expr 1 := .arith .mod auxOrdinal auxBase
private def auxPort : Expr 1 := .arith .mod .position (.const 4)

private def indexQuery (expr : Expr 1) : Query := .counter ⟨0,3,.set 0 expr⟩

/-- Read the source row count at the packed clock index. Code 0 is
identity; codes 1 and 2 are the positive and inverse rotations. -/
@[no_expose] def flagAuxRotationQuery : Query :=
  .arithAt .mul
    (.arithAt .less (indexQuery auxSlot) (.reindex flagRowCountQuery (indexQuery auxClock)))
    (.arithAt .add (indexQuery (.const 1))
      (.arithAt .less (indexQuery auxPort) (indexQuery (.const 3))))

private theorem auxIndices {cap : ℕ} (input : Input) (clock slot port : ℕ)
    (hcap : 4 < cap) (s : Fin 1 → Fin cap) (fits : input.length+1 < cap)
    (clockFit : clock < input.length+1) (slotFit : slot < input.length+1) (portFit : port < 4)
    (posFit : auxCellPosition input clock slot port < cap) :
    let pos := auxCellPosition input clock slot port
    (auxClock.eval (by omega : 0 < cap) input pos s).val = clock ∧
      (auxSlot.eval (by omega : 0 < cap) input pos s).val = slot ∧
      (auxPort.eval (by omega : 0 < cap) input pos s).val = port := by
  let pos := auxCellPosition input clock slot port
  let pair := clock*(input.length+1)+slot
  have small₁ : 1 < cap := by omega
  have smallLength : input.length < cap := by omega
  have pairFit : pair < cap := by
    change 4*pair+port < cap at posFit
    omega
  have pairDiv : pair / (input.length+1) = clock := by
    unfold pair
    rw [Nat.mul_comm clock _, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt slotFit, Nat.zero_add]
  have pairMod : pair % (input.length+1) = slot := by
    unfold pair
    rw [Nat.mul_comm clock _, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt slotFit]
  have posDiv : auxCellPosition input clock slot port / 4 = pair := by
    change (4*pair+port) / 4 = _
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt portFit, Nat.zero_add]
  have posMod : auxCellPosition input clock slot port % 4 = port := by
    change (4*pair+port) % 4 = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt portFit]
  simp only [auxClock, auxSlot, auxPort, auxOrdinal, auxBase, Expr.eval, Arith.eval,
    Nat.mod_eq_of_lt posFit, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt smallLength,
    Nat.mod_eq_of_lt small₁, Nat.mod_eq_of_lt fits, posDiv, Nat.mod_eq_of_lt pairFit, pairDiv, pairMod,
    Nat.mod_eq_of_lt (clockFit.trans fits), Nat.mod_eq_of_lt (slotFit.trans fits), posMod,
    Nat.mod_eq_of_lt (portFit.trans hcap), and_self]

theorem flagAuxRotationQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length)
    (slot : ℕ) (port : Fin 4) (slotFit : slot ≤ c.bits.length) :
    flagAuxRotationQuery.eval (Input.ofList c.bits)
      (auxCellPosition (Input.ofList c.bits) clock.val slot port.val) =
      if slot < rowTCount c.clocks[clock.val] then (if port.val < 3 then 2 else 1) else 0 := by
  let input := Input.ofList c.bits
  let pos := auxCellPosition input clock.val slot port.val
  let cap := (input.length+2)^4
  have hcap : 4 < cap := (by decide : 4 < 2^4).trans_le (Nat.pow_le_pow_left (by omega) _)
  have fits : input.length+1 < cap := by
    have h : input.length+2 ≤ cap := by
      simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4 : ℕ))
    omega
  have hclock : clock.val < input.length+1 := by
    have room : c.clocks.length ≤ input.length := by
      simp only [input, Input.ofList, bits, putList, putNat, List.length_append,
        List.length_replicate, List.length_singleton]
      omega
    exact clock.isLt.trans_le (by omega)
  have hslot : slot < input.length+1 := by
    change slot ≤ input.length at slotFit
    omega
  have indexFit : pos < cap := calc
    pos < 4*(clock.val*(input.length+1)+slot+1) := by
      have h := port.isLt
      change 4*(clock.val*(input.length+1)+slot)+port.val < _
      omega
    _ ≤ 4*((clock.val+1)*(input.length+1)) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4*(input.length+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ cap := by
      change _ ≤ (input.length+2)^4
      rw [show 4 = 2+2 by decide, Nat.pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _))
  let s : Fin 1 → Fin cap := fun _ => ⟨0,by omega⟩
  have indices := auxIndices input clock.val slot port.val hcap s fits hclock hslot port.isLt indexFit
  have clockVal : (indexQuery auxClock).eval input pos = clock.val := indices.1
  have slotVal : (indexQuery auxSlot).eval input pos = slot := indices.2.1
  have portVal : (indexQuery auxPort).eval input pos = port.val := indices.2.2
  have one : (indexQuery (.const 1)).eval input pos = 1 := by
    exact Nat.mod_eq_of_lt (by omega : 1 < cap)
  have three : (indexQuery (.const 3)).eval input pos = 3 := by
    exact Nat.mod_eq_of_lt (by omega : 3 < cap)
  have count : flagRowCountQuery.eval input clock.val = rowTCount c.clocks[clock.val] :=
    flagRowCountQuery_eval c clock
  change flagAuxRotationQuery.eval input pos = _
  simp only [flagAuxRotationQuery, Query.eval, slotVal, clockVal, portVal, one, three, count, Arith.eval]
  by_cases h : slot < rowTCount c.clocks[clock.val] <;> by_cases k : port.val < 3 <;>
    simp [h,k]

theorem canonicalSlot_live {w : ℕ} (p : Program (Fin w)) (clock : Fin (ofOrdinary p).tDepth)
    (slot : Fin (ofOrdinary p).tMax) :
    (∃ q : Flag.Rotated (ofOrdinary p) clock,
      Flag.slot (ofOrdinary p) clock q = slotPermutation p clock slot) ↔
      slot.val < (ofOrdinary p).tCount clock.val := by
  constructor
  · rintro ⟨q, hq⟩
    have hp := slotPermutation_live p clock q
    have same := (slotPermutation p clock).injective (hp.trans hq)
    rw [← same]
    exact (localFlagNumbering p clock q).isLt
  · intro h
    let q := (localFlagNumbering p clock).symm ⟨slot.val,h⟩
    have rank : (localFlagNumbering p clock q).val = slot.val := by simp [q]
    have cast : Fin.castLE ((ofOrdinary p).tCount_le_tMax clock) (localFlagNumbering p clock q) = slot :=
      Fin.ext rank
    exact ⟨q, (slotPermutation_live p clock q).symm.trans (congrArg (slotPermutation p clock) cast)⟩

theorem patternAux_rotationCode {w : ℕ} (p : Program (Fin w)) (clock : Fin (ofOrdinary p).tDepth)
    (slot : Fin (ofOrdinary p).tMax) (port : Fin 4) :
    rotationCode (Flag.patternRot (ofOrdinary p) clock
      (Flag.aux (ofOrdinary p) (slotPermutation p clock slot) port)) =
      if slot.val < (ofOrdinary p).tCount clock.val then (if port.val < 3 then 2 else 1) else 0 := by
  simp only [Flag.patternRot, Flag.aux, canonicalSlot_live]
  by_cases live : slot.val < (ofOrdinary p).tCount clock.val
  · fin_cases port <;> simp [live, Toffoli.pattern, rotationCode, Fin.natAdd]
  · simp [live, rotationCode]

theorem flagAuxRotationQuery_decoded {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) (clock : Fin (ofOrdinary p).tDepth)
    (slot : Fin (ofOrdinary p).tMax) (port : Fin 4) :
    flagAuxRotationQuery.eval (Input.ofList c.bits)
      (auxCellPosition (Input.ofList c.bits) clock.val slot.val port.val) =
      rotationCode (Flag.patternRot (ofOrdinary p) clock
        (Flag.aux (ofOrdinary p) (slotPermutation p clock slot) port)) := by
  have counts := decoded_rowTCounts ok
  have sameLen : c.clocks.length = p.length := by simpa only [List.length_map] using congrArg List.length counts
  have cp : clock.val < p.length := by simpa only [ofOrdinary_tDepth] using clock.isLt
  have cc : clock.val < c.clocks.length := by simpa only [sameLen] using cp
  have count := congrArg (fun rows : List ℕ => rows[clock.val]?) counts
  simp only [List.getElem?_map, List.getElem?_eq_getElem cp, List.getElem?_eq_getElem cc,
    Option.map_some, Option.some.injEq] at count
  have small : slot.val ≤ c.bits.length := by
    have w := (ofOrdinary p).tMax_le
    have len : c.width ≤ c.bits.length := by simp [bits, putNat]
    exact slot.isLt.le.trans (w.trans len)
  rw [flagAuxRotationQuery_eval c ⟨clock.val,cc⟩ slot.val port small, patternAux_rotationCode]
  simp only [count, ordinary_stage_tCount p clock]

/-- The occupied auxiliary slots and signs are computed directly from
any accepted native source description, including noncanonical fanout
target lists. -/
theorem flagAuxRotationQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin (ofOrdinary src.2).tDepth)
    (slot : Fin (ofOrdinary src.2).tMax) (port : Fin 4) :
    flagAuxRotationQuery.eval (Input.ofList bs)
      (auxCellPosition (Input.ofList bs) clock.val slot.val port.val) =
      rotationCode (Flag.patternRot (ofOrdinary src.2) clock
        (Flag.aux (ofOrdinary src.2) (slotPermutation src.2 clock slot) port)) := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at ok
    | some p =>
      have e : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using ok
      subst src
      rw [parse_consumes hp]
      exact flagAuxRotationQuery_decoded hd clock slot port

end DepthReduction.Uniform.SerializedFlagRotation
