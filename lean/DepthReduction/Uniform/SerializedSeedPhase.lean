module

public import DepthReduction.Uniform.SerializedSeedNames
public import DepthReduction.Uniform.SerializedFlagTBit

/-! # Querying the local phase factors of a relayed seed bank

The phase factor of a coordinate uses one write literal, followed by
eight ordered Bell pairs exactly when its X coordinate rotates. The
coordinate, stage and source width are the outputs of bounded queries;
the phase-table and within-monomial addresses have constant ranges.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedSeedPhase

open Seed Bank SerializedSeedNames SerializedFlagRotation

def returning (x : ℕ) : Bool := decide (4 ≤ x)
def leftRail (x : ℕ) : Bool := decide (2 ≤ x%4)
def rightRail (x : ℕ) : Bool := decide (x%2 = 1)

def switchTerm {n : ℕ} (j : ℕ) (q : Fin n) (k : Fin 8) : List (Wire n) :=
  [.bell j q (returning k.val) true (leftRail k.val),
    .bell j q (returning k.val) false (rightRail k.val)]

theorem switchPhase_chart {n : ℕ} (j : ℕ) (q : Fin n) :
    switchPhase j q = List.ofFn (switchTerm j q) := by rfl

theorem phase_length {n : ℕ} (l : Layer n) (j : ℕ) (q : Fin n) (axis : Axis) :
    (phase l j (q,axis)).length =
      if axis = .X ∧ l.rotation q ≠ .identity then 9 else 1 := by
  simp only [phase, switchPhase_chart, lit, List.length_append, List.length_singleton]
  split <;> simp

private def small (v : ℕ) : Query := .counter ⟨0,3,.set 0 (.const v)⟩

private theorem small_eval (v : ℕ) (t : Input) (pos : ℕ) (smallV : v < 16) :
    (small v).eval t pos = v := by
  have h : 16 ≤ (t.length+2)^4 := Nat.pow_le_pow_left (by omega : 2 ≤ t.length+2) 4
  exact Nat.mod_eq_of_lt (smallV.trans_le h)

/-- Read the exact phase-factor term count from the signed rotation
query. T and T† have the same Bell terms. -/
@[no_expose] def phaseCountQuery (rotation : Query) (axis : Axis) : Query :=
  match axis with
  | .X => .arithAt .add (small 1) (.arithAt .mul (small 8) (.arithAt .less (small 0) rotation))
  | .Z => small 1

theorem phaseCountQuery_correct {n : ℕ} (l : Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (rotation : Query) (t : Input) (pos : ℕ)
    (rot : rotation.eval t pos = rotationCode (l.rotation q)) :
    (phaseCountQuery rotation axis).eval t pos = (phase l j (q,axis)).length := by
  rw [phase_length]
  cases axis <;> cases h : l.rotation q <;>
    simp [phaseCountQuery, Query.eval, Arith.eval, small_eval, rot, h, rotationCode]

/-- Return the numeric wire in a present phase-factor record. Unused
slots are discarded by the phase count and the fixed arity (one or two). -/
@[no_expose] def phaseWireQuery (width stage wire : Query) (axis : Axis)
    (term : Fin 9) (literal : Fin 2) : Query :=
  if term.val = 0 then frameNameQuery width stage (coordFieldQuery width wire axis true)
  else frameNameQuery width stage (bellFieldQuery width wire (returning (term.val-1))
    (decide (literal.val = 0))
    (if literal.val = 0 then leftRail (term.val-1) else rightRail (term.val-1)))

private theorem phaseWire_at {n : ℕ} (l : Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 9) (literal : Fin 2) (v : Wire n)
    (valid : ((phase l j (q,axis))[term.val]?.getD [])[literal.val]? = some v) :
    v =
      if term.val = 0 then .write j (q,axis)
      else .bell j q (returning (term.val-1)) (decide (literal.val = 0))
        (if literal.val = 0 then leftRail (term.val-1) else rightRail (term.val-1)) := by
  rcases term with ⟨k, hk⟩
  cases k with
  | zero =>
    fin_cases literal <;> simp [phase, lit] at valid ⊢
    exact valid.symm
  | succ k =>
    have sk : k < 8 := by omega
    have shape : phase l j (q,axis) =
        [[.write j (q,axis)]] ++ (if axis = .X ∧ l.rotation q ≠ .identity then
          List.ofFn (switchTerm j q) else []) := by rw [phase, switchPhase_chart]; rfl
    rw [shape] at valid
    by_cases live : axis = .X ∧ l.rotation q ≠ .identity
    · interval_cases k <;> fin_cases literal <;>
        simp [live, switchTerm] at valid ⊢ <;> exact valid.symm
    · simp [live] at valid

theorem phaseWireQuery_correct {n : ℕ} (l : Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 9) (literal : Fin 2) (v : Wire n)
    (valid : ((phase l j (q,axis))[term.val]?.getD [])[literal.val]? = some v)
    (width stage wire : Query) (t : Input) (pos : ℕ)
    (widthVal : width.eval t pos = n) (stageVal : stage.eval t pos = j)
    (wireVal : wire.eval t pos = q.val) :
    (phaseWireQuery width stage wire axis term literal).eval t pos = wireName v := by
  rw [phaseWire_at l j q axis term literal v valid]
  by_cases h : term.val = 0
  · simp [phaseWireQuery, h, frameNameQuery_eval, coordFieldQuery_eval, widthVal, stageVal,
      wireVal, wireName, coordCode]
  · simp [phaseWireQuery, h, frameNameQuery_eval, bellFieldQuery_eval, widthVal, stageVal,
      wireVal, wireName, bellCode]

open Circuit CircuitCode Manuscript SerializedScan in
/-- Direct instantiation for the exact ordinary-source block at an
accepted clock. It does not require the transfer row to generate the
phase factor. -/
theorem phaseCountQuery_ordinary_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) (clock : Fin (ofOrdinary src.2).tDepth)
    (q : Fin src.1) (axis : Axis) :
    (phaseCountQuery tBitQuery axis).eval (Input.ofList bs) (clock.val*(bs.length+1)+q.val) =
      (Seed.phase ((ofOrdinary src.2).blocks[clock.val]'(by
        rw [(ofOrdinary src.2).blocks_length]; exact clock.isLt.trans (Nat.lt_succ_self _)))
        clock.val (q,axis)).length := by
  let S := ofOrdinary src.2
  let l : Seed.Layer src.1 := ⟨(S.stage clock).rot, Seed.Native.Spread.transfers (S.stage clock).clifford⟩
  have clockFit : clock.val < S.stages.length := clock.isLt
  have layer : S.blocks[clock.val]'(by rw [S.blocks_length]; exact clock.isLt.trans (Nat.lt_succ_self _)) = l := by
    unfold Source.blocks
    rw [List.getElem_append_left (by simpa only [List.length_map] using clockFit), List.getElem_map]
    rfl
  rw [show (ofOrdinary src.2).blocks[clock.val]'(by
    rw [(ofOrdinary src.2).blocks_length]; exact clock.isLt.trans (Nat.lt_succ_self _)) = l from layer]
  apply phaseCountQuery_correct
  rw [tBitQuery_accepted ok clock q]
  have no : (S.stage clock).rot q ≠ .invT := ordinaryRot_not_invT src.2 clock q
  change (decide ((S.stage clock).rot q = .T)).toNat = rotationCode ((S.stage clock).rot q)
  cases h : (S.stage clock).rot q <;> simp_all [rotationCode]

end DepthReduction.Uniform.SerializedSeedPhase
