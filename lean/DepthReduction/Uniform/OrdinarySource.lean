module

public import DepthReduction.Uniform.CircuitEncoding
public import DepthReduction.Manuscript.Source

/-! # Ordinary source queries on validated circuit descriptions

These record-level operations specify stage inputs to a future tape
scanner. They preserve clock order and the relative order of Clifford
gates within each clock. A stage is retained even if its T part is empty.
-/

@[expose] public section

namespace DepthReduction.Uniform

open Circuit Manuscript

def GateCode.tWire : GateCode → Option ℕ
  | .T i => some i
  | _ => none

def CircuitCode.ordinaryClifford (c : CircuitCode) : CircuitCode :=
  ⟨c.width, c.clocks.map (List.filter fun g => g.tWire.isNone)⟩

def CircuitCode.ordinaryTBit (c : CircuitCode) (clock wire : ℕ) : Bool :=
  ((c.clocks[clock]?).getD []).any (fun g => g.tWire == some wire)

private theorem filter_clifford_encode {w : ℕ} (gs : List (Gate (Fin w))) :
    (gs.map GateCode.encode).filter (fun g => g.tWire.isNone) =
      (gs.filter (FlagEncoding.keep (fun _ => false))).map GateCode.encode := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro g _
  cases g <;> rfl

theorem CircuitCode.ordinaryClifford_encode {w : ℕ} (p : Program (Fin w)) :
    (encode p).ordinaryClifford =
      encode ((ofOrdinary p).stages.flatMap Stage.clifford) := by
  simp [ordinaryClifford, encode, ofOrdinary, ordinaryStage, FlagEncoding.selected,
    filter_clifford_encode, List.map_map, Function.comp_def, List.flatMap_map]
  induction p with
  | nil => rfl
  | cons l p ih => simp [ih]

theorem CircuitCode.ordinaryTBit_encode {w : ℕ} (p : Program (Fin w))
    (j : Fin p.length) (i : Fin w) :
    (encode p).ordinaryTBit j.val i.val =
      decide (((ofOrdinary p).stage ⟨j.val,
        by simp [ofOrdinary_tDepth]⟩).rot i = .T) := by
  have rot :
      ((ofOrdinary p).stage ⟨j.val, by simp [ofOrdinary_tDepth]⟩).rot i =
      (Seed.ofPhysical p[j.val]).rotation i := by
    change ((p.map ordinaryStage)[j.val]'(by simp [j.isLt])).rot i = _
    rw [List.getElem_map]
    rfl
  rw [rot]
  have test (g : Gate (Fin w)) :
      ((GateCode.encode g).tWire == some i.val) =
        (match g with | .T q => i == q | _ => false) := by
    cases g <;> simp [GateCode.encode, GateCode.tWire, Fin.ext_iff, eq_comm]
  simp [ordinaryTBit, encode, j.isLt, Seed.ofPhysical, Function.comp_def, test]
  simp only [← List.any_eq_true, Bool.decide_coe]
  rfl

end DepthReduction.Uniform
