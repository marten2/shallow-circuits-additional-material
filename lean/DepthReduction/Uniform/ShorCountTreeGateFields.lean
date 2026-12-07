module

public import DepthReduction.Uniform.NativeTransferScan

/-! # Exact gate fields for a dynamic site and wire placement -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open CircuitCode SerializedScan TerminalOrigins TerminalSeedSerialize
open NativeTransferScan SerializedNativeGateRows

/-- Gate records in stream order, with structural lengths distinguished
from wire ordinals by the native opcode. -/
def nativeGateFields (g : GateCode) : List ℕ := opcode g :: primary g :: extraFields g

theorem nativeGateFields_bytes (g : GateCode) : (nativeGateFields g).flatMap putNat = putGate g := by
  rw [nativeGateFields,List.flatMap_cons,List.flatMap_cons,extraFields_bytes,putGate_fields]
  simp [List.append_assoc]

private def k := smallQuery

private def br (a b yes no : Query) := chooseQuery (lessQuery a b) yes no

private theorem br_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (br a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [br,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

@[no_expose] def nativeGateLengthAt (clock slot : Query) : Query :=
  let opcode := gateAt 1 clock slot
  br opcode (k 3) (k 2) (br opcode (k 4) (k 3)
    (.arithAt .add (k 3) (extraFieldQuery clock slot (k 0))))

@[no_expose] def nativeGateFieldAt (clock slot field : Query) : Query :=
  br field (k 1) (gateAt 1 clock slot)
    (br field (k 2) (gateAt 2 clock slot)
      (extraFieldQuery clock slot (.arithAt .sub field (k 2))))

theorem nativeGateLengthAt_eval (c : CircuitCode) (r : Fin c.clocks.length)
    (g : Fin c.clocks[r.val].length) (clock slot : Query) (i : ℕ)
    (hr : clock.eval (Input.ofList c.bits) i = r.val)
    (hg : slot.eval (Input.ofList c.bits) i = g.val) :
    (nativeGateLengthAt clock slot).eval (Input.ofList c.bits) i =
      (nativeGateFields c.clocks[r.val][g.val]).length := by
  let code := c.clocks[r.val][g.val]
  have tag : (gateAt 1 clock slot).eval (Input.ofList c.bits) i = opcode code :=
    (gateAt_eval c r g clock slot i hr hg).1
  change _ = (nativeGateFields code).length
  rw [nativeGateLengthAt,br_eval,tag]
  cases h : code with
  | H q | S q | T q => simp [h,opcode,nativeGateFields,extraFields,k,smallQuery_eval]
  | cnot q z => simp [h,opcode,nativeGateFields,extraFields,k,smallQuery_eval,br_eval,tag]
  | fanout q xs =>
    have inside : 0 < (extraFields c.clocks[r.val][g.val]).length := by
      change 0 < (extraFields code).length
      simp [h,extraFields]
    have tail := extraFieldQuery_eval r g ⟨0,inside⟩ clock slot (k 0) i hr hg (smallQuery_eval ..)
    change _ = (extraFields code)[0] at tail
    simp [h,opcode,nativeGateFields,extraFields,k,smallQuery_eval,br_eval,tag] at tail ⊢
    change (smallQuery 3).eval (Input.ofList c.bits) i +
      (extraFieldQuery clock slot (smallQuery 0)).eval (Input.ofList c.bits) i = _
    rw [tail,smallQuery_eval]
    omega

theorem nativeGateFieldAt_eval (c : CircuitCode) (r : Fin c.clocks.length)
    (g : Fin c.clocks[r.val].length) (clock slot field : Query) (i : ℕ)
    (hr : clock.eval (Input.ofList c.bits) i = r.val)
    (hg : slot.eval (Input.ofList c.bits) i = g.val)
    (f : Fin (nativeGateFields c.clocks[r.val][g.val]).length)
    (hf : field.eval (Input.ofList c.bits) i = f.val) :
    (nativeGateFieldAt clock slot field).eval (Input.ofList c.bits) i =
      (nativeGateFields c.clocks[r.val][g.val])[f.val] := by
  have both := gateAt_eval c r g clock slot i hr hg
  rw [nativeGateFieldAt,br_eval,hf]
  by_cases zero : f.val < 1
  · have z : f.val = 0 := by omega
    simpa [k,smallQuery_eval,zero,z,nativeGateFields] using both.1
  rw [ite_eq_right (by simpa [k,smallQuery_eval] using zero),br_eval,hf]
  by_cases one : f.val < 2
  · have o : f.val = 1 := by omega
    rw [ite_eq_left (by simpa [k,smallQuery_eval] using one)]
    simpa [o,nativeGateFields] using both.2
  rw [ite_eq_right (by simpa [k,smallQuery_eval] using one)]
  have fit : f.val-2 < (extraFields c.clocks[r.val][g.val]).length := by
    have h := f.isLt
    simp only [nativeGateFields,List.length_cons] at h
    omega
  have e := extraFieldQuery_eval r g ⟨f.val-2,fit⟩ clock slot
    (.arithAt .sub field (k 2)) i hr hg (by simp [hf,k,Query.eval,Arith.eval,smallQuery_eval])
  rw [e]
  let code := c.clocks[r.val][g.val]
  change (extraFields code)[f.val-2] = (opcode code :: primary code :: extraFields code)[f.val]
  rw [List.getElem_cons,dite_eq_right (by omega : f.val ≠ 0),List.getElem_cons,
    dite_eq_right (by omega : f.val-1 ≠ 0)]
  exact getElem_congr_idx (c := extraFields code) (by omega)

/-- Which record fields are physically relocated. In particular a
fanout target count stays in the record unchanged. -/
def isWireField (tag field : ℕ) : Prop :=
  field = 1 ∨ (3 ≤ tag ∧ (tag = 3 ∨ 3 ≤ field) ∧ 2 ≤ field)

instance (tag field : ℕ) : Decidable (isWireField tag field) := inferInstanceAs
  (Decidable (_ ∨ (_ ∧ (_ ∨ _) ∧ _)))

end DepthReduction.Uniform.ShorCountTree
