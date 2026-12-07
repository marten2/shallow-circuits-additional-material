module

public import DepthReduction.Uniform.SerializedFlagRotation
public import DepthReduction.Uniform.SerializedTBit

/-! # Ordinary T occupancy for the other flagged wire classes -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedFlagRotation

open Circuit CircuitCode Manuscript SerializedScan

private theorem any_tWire_decode {w : ℕ} (q : Fin w) (gs : List GateCode) (as : List (Gate (Fin w)))
    (ok : gs.mapM (GateCode.decode w) = some as) :
    (gs.any (fun g => g.tWire == some q.val)) = (as.any (fun g => FlagEncoding.tWire g == some q)) := by
  induction gs generalizing as with
  | nil => simp at ok; subst as; rfl
  | cons gate gs ih =>
    cases hg : gate.decode w with
    | none => simp [hg] at ok
    | some g =>
      cases ht : gs.mapM (GateCode.decode w) with
      | none => simp [hg,ht] at ok
      | some rest =>
        simp [hg,ht] at ok
        subst as
        simp only [List.any_cons, ih rest ht, decode_tWire hg]
        cases h : FlagEncoding.tWire g with
        | none => rfl
        | some a => simp [Bool.beq_eq_decide_eq, Fin.ext_iff]

private theorem any_tWire_clock {w : ℕ} (q : Fin w) (gs : List GateCode) (x : Layer (Fin w))
    (ok : decodeClock w gs = some x) :
    (gs.any (fun g => g.tWire == some q.val)) =
      (x.gates.any (fun g => FlagEncoding.tWire g == some q)) := by
  cases hm : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock,hm] at ok
  | some as =>
    simp [decodeClock,hm] at ok
    obtain ⟨_, rfl⟩ := ok
    exact any_tWire_decode q gs as hm

private theorem decodedTBits {w : ℕ} (q : Fin w) (raw : List (List GateCode))
    (p : Program (Fin w)) (ok : raw.mapM (decodeClock w) = some p) :
    raw.map (fun row => row.any (fun g => g.tWire == some q.val)) =
      p.map (fun row => row.gates.any (fun g => FlagEncoding.tWire g == some q)) := by
  induction raw generalizing p with
  | nil => simp at ok; subst p; rfl
  | cons row raw ih =>
    cases h : decodeClock w row with
    | none => simp [h] at ok
    | some l =>
      cases ht : raw.mapM (decodeClock w) with
      | none => simp [h,ht] at ok
      | some rest =>
        simp [h,ht] at ok
        subst p
        simp [any_tWire_clock q row l h, ih rest ht]

theorem tBitQuery_decoded {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) (clock : Fin (ofOrdinary p).tDepth) (q : Fin c.width) :
    tBitQuery.eval (Input.ofList c.bits) (gatePosition c clock.val q.val) =
      (decide (((ofOrdinary p).stage clock).rot q = .T)).toNat := by
  have onRaw := decodedTBits q c.clocks p ok
  have onCanonical := decodedTBits q (encode p).clocks p (decode_encode p)
  have exact : c.clocks.map (fun row => row.any (fun g => g.tWire == some q.val)) =
      (encode p).clocks.map (fun row => row.any (fun g => g.tWire == some q.val)) :=
    onRaw.trans onCanonical.symm
  have hLen : c.clocks.length = p.length :=
    by simpa only [List.length_map, encode] using congrArg List.length exact
  have hOrigin : clock.val < p.length := by simpa only [ofOrdinary_tDepth] using clock.isLt
  have hClock : clock.val < c.clocks.length := by rwa [hLen]
  have canon : clock.val < (encode p).clocks.length := by simpa [encode] using hOrigin
  have bitEq := congrArg (fun (rows : List Bool) => rows[clock.val]?) exact
  simp only [List.getElem?_map, List.getElem?_eq_getElem hClock, List.getElem?_eq_getElem canon,
    Option.map_some, Option.some.injEq] at bitEq
  have w : c.width ≤ c.bits.length := by simp [bits,putNat]
  rw [tBitQuery_eval c ⟨clock.val,hClock⟩ q.val (q.isLt.le.trans w)]
  change (c.ordinaryTBit clock.val q.val).toNat = _
  simp only [CircuitCode.ordinaryTBit, List.getElem?_eq_getElem hClock, Option.getD_some, bitEq]
  have bit := CircuitCode.ordinaryTBit_encode p ⟨clock.val,hOrigin⟩ q
  simp only [CircuitCode.ordinaryTBit, List.getElem?_eq_getElem canon, Option.getD_some] at bit
  exact congrArg Bool.toNat bit

/-- The T occupancy query also works when read accepts a noncanonical
serialization of the Clifford fanout fields. -/
theorem tBitQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin (ofOrdinary src.2).tDepth) (q : Fin src.1) :
    tBitQuery.eval (Input.ofList bs) (clock.val*(bs.length+1)+q.val) =
      (decide (((ofOrdinary src.2).stage clock).rot q = .T)).toNat := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at ok
    | some p =>
      have e : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using ok
      subst src
      rw [parse_consumes hp]
      exact tBitQuery_decoded hd clock q

theorem ordinaryRot_not_invT {w : ℕ} (p : Program (Fin w))
    (clock : Fin (ofOrdinary p).tDepth) (q : Fin w) :
    ((ofOrdinary p).stage clock).rot q ≠ .invT := by
  rw [stageLayer_rot]
  simp only [Seed.ofPhysical]
  split <;> decide

theorem flagDataRotationQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin (ofOrdinary src.2).tDepth) (q : Fin src.1) :
    tBitQuery.eval (Input.ofList bs) (clock.val*(bs.length+1)+q.val) =
      rotationCode (Flag.patternRot (ofOrdinary src.2) clock (Flag.data (ofOrdinary src.2) q)) := by
  rw [tBitQuery_accepted ok clock q]
  have no := ordinaryRot_not_invT src.2 clock q
  cases h : ((ofOrdinary src.2).stage clock).rot q <;> simp_all [Flag.patternRot,Flag.data,rotationCode]

theorem flagPatternRotation_live (S : Source w) (clock : Fin S.tDepth) (q : Flag.Rotated S clock) :
    Flag.patternRot S clock (Flag.flag S ⟨clock,q⟩) = .T ∧
      Flag.patternRot S clock (Flag.scratch S ⟨clock,q⟩) = .T := by
  simp [Flag.patternRot, Flag.flag, Flag.scratch]

theorem flagScratchRotationQuery_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin (ofOrdinary src.2).tDepth)
    (q : Flag.Rotated (ofOrdinary src.2) clock) :
    tBitQuery.eval (Input.ofList bs) (clock.val*(bs.length+1)+q.val.val) =
      rotationCode (Flag.tRot (ofOrdinary src.2) clock (Flag.scratch (ofOrdinary src.2) ⟨clock,q⟩)) := by
  rw [tBitQuery_accepted ok clock q.val]
  have no := ordinaryRot_not_invT src.2 clock q.val
  cases h : ((ofOrdinary src.2).stage clock).rot q.val <;>
    simp_all [Flag.tRot, Flag.scratch, rotationCode]

end DepthReduction.Uniform.SerializedFlagRotation
