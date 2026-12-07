module

public import DepthReduction.Uniform.SerializedSeedPhase

/-! # Querying a relayed seed's outgoing frame

Live X and Z coordinates have small fixed frame tables. A nonrotating
coordinate keeps only its write term. The wire names are computed by
the same arithmetic queries used for phase factors.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedSeedFrame

open Seed Bank SerializedSeedNames SerializedFlagRotation

inductive Role where
  | write (axis : Axis)
  | bell (returning inputSide rail : Bool)
  deriving DecidableEq, Repr

def Role.wire {n : ℕ} (stage : ℕ) (q : Fin n) : Role → Wire n
  | .write axis => .write stage (q,axis)
  | .bell r s rail => .bell stage q r s rail

def activeFrame : Axis → List (List Role)
  | .X => [[.write .X], [.bell false false false], [.write .X, .bell false false false],
      [.write .X, .bell false false true], [.bell true false false]]
  | .Z => [[.write .Z], [.bell false true false], [.write .X, .bell false false true],
      [.bell true true false], [.write .X, .bell true true false], [.write .X, .bell true true true]]

theorem frame_chart {n : ℕ} (l : Layer n) (stage : ℕ) (q : Fin n) (axis : Axis) :
    Seed.frame l stage (q,axis) =
      (if l.rotation q = .identity then [[Role.write axis]] else activeFrame axis).map
        (List.map (Role.wire stage q)) := by
  cases axis <;> cases rot : l.rotation q <;>
    simp [Seed.frame, rot, activeFrame, Role.wire, Bank.seedFrame, Bank.select, Bank.mul, Bank.lit]

theorem frame_length {n : ℕ} (l : Layer n) (stage : ℕ) (q : Fin n) (axis : Axis) :
    (Seed.frame l stage (q,axis)).length =
      if l.rotation q = .identity then 1 else if axis = .X then 5 else 6 := by
  rw [frame_chart, List.length_map]
  cases axis <;> split <;> simp [activeFrame]

private def small (v : ℕ) : Query := .counter ⟨0,3,.set 0 (.const v)⟩

private theorem small_eval (v : ℕ) (t : Input) (pos : ℕ) (smallV : v < 16) :
    (small v).eval t pos = v := by
  have h : 16 ≤ (t.length+2)^4 := Nat.pow_le_pow_left (by omega : 2 ≤ t.length+2) 4
  exact Nat.mod_eq_of_lt (smallV.trans_le h)

@[no_expose] def frameCountQuery (rot : Query) (axis : Axis) : Query :=
  .arithAt .add (small 1) (.arithAt .mul (small (if axis = .X then 4 else 5)) (.arithAt .less (small 0) rot))

theorem frameCountQuery_correct {n : ℕ} (l : Layer n) (stage : ℕ) (q : Fin n) (axis : Axis)
    (rot : Query) (t : Input) (pos : ℕ) (value : rot.eval t pos = rotationCode (l.rotation q)) :
    (frameCountQuery rot axis).eval t pos = (Seed.frame l stage (q,axis)).length := by
  rw [frame_length]
  cases axis <;> cases h : l.rotation q <;>
    simp [frameCountQuery, Query.eval, Arith.eval, small_eval, value, h, rotationCode]

def frameRole (axis : Axis) (term : Fin 6) (literal : Fin 2) : Role :=
  (((activeFrame axis)[term.val]?).getD [])[literal.val]?.getD (Role.write axis)

private theorem frameRole_correct {n : ℕ} (l : Layer n) (stage : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 6) (literal : Fin 2) (v : Wire n)
    (valid : ((Seed.frame l stage (q,axis))[term.val]?.getD [])[literal.val]? = some v) :
    (frameRole axis term literal).wire stage q = v := by
  rw [frame_chart] at valid
  by_cases rotation : l.rotation q = .identity
  · cases axis <;> fin_cases term <;> fin_cases literal <;>
      simp [rotation, frameRole, activeFrame, Role.wire] at valid ⊢ <;> exact valid
  · have roles :
        (((activeFrame axis)[term.val]?).getD [])[literal.val]?.map (Role.wire stage q) = some v := by
      rw [ite_eq_right rotation, List.getElem?_map] at valid
      cases h : (activeFrame axis)[term.val]? with
      | none => simp [h] at valid
      | some row => simpa [h, List.getElem?_map] using valid
    unfold frameRole
    cases eq : (((activeFrame axis)[term.val]?).getD [])[literal.val]? with
    | none => simp [eq] at roles
    | some port => simpa [eq] using roles

@[no_expose] def frameWireQuery (width stage wire : Query) (axis : Axis)
    (term : Fin 6) (literal : Fin 2) : Query :=
  match frameRole axis term literal with
  | .write ax => frameNameQuery width stage (coordFieldQuery width wire ax true)
  | .bell r s rail => frameNameQuery width stage (bellFieldQuery width wire r s rail)

theorem frameWireQuery_correct {n : ℕ} (l : Layer n) (j : ℕ) (q : Fin n) (axis : Axis)
    (term : Fin 6) (literal : Fin 2) (v : Wire n)
    (valid : ((Seed.frame l j (q,axis))[term.val]?.getD [])[literal.val]? = some v)
    (width stage wire : Query) (t : Input) (pos : ℕ)
    (widthVal : width.eval t pos = n) (stageVal : stage.eval t pos = j)
    (wireVal : wire.eval t pos = q.val) :
    (frameWireQuery width stage wire axis term literal).eval t pos = wireName v := by
  rw [← frameRole_correct l j q axis term literal v valid]
  cases hp : frameRole axis term literal <;>
    simp [frameWireQuery, hp, frameNameQuery_eval, coordFieldQuery_eval, bellFieldQuery_eval,
      widthVal, stageVal, wireVal, wireName, Role.wire, coordCode, bellCode]

end DepthReduction.Uniform.SerializedSeedFrame
