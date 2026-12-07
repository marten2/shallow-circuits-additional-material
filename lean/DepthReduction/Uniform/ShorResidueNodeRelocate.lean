module

public import DepthReduction.Uniform.ShorResidueNodePort
public import DepthReduction.Uniform.ShorResidueNodeFields

/-! # Exact relocation of a source count-node gate field -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorUniform ShorCountTree ShorCountCombine
open TerminalSeedSerialize TerminalOrigins SerializedScan SerializedNativeGateRows

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem nodeGateFields_length_map (gate : GateCode) (addr : ℕ → ℕ) :
    (nativeGateFields (gate.mapWires addr)).length = (nativeGateFields gate).length := by
  cases gate <;> simp [nativeGateFields,GateCode.mapWires,extraFields]

theorem nodeGateFields_map (gate : GateCode) (addr : ℕ → ℕ) (j : ℕ)
    (hj : j < (nativeGateFields gate).length) :
    (nativeGateFields (gate.mapWires addr))[j]'(by rw [nodeGateFields_length_map]; exact hj) =
      if isWireField (opcode gate) j then addr (nativeGateFields gate)[j] else (nativeGateFields gate)[j] := by
  cases gate with
  | H q | S q | T q =>
    have small : j < 2 := hj
    interval_cases j <;> simp [nativeGateFields,GateCode.mapWires,extraFields,opcode,primary,isWireField]
  | cnot q w =>
    have small : j < 3 := hj
    interval_cases j <;> simp [nativeGateFields,GateCode.mapWires,extraFields,opcode,primary,isWireField]
  | fanout q xs =>
    by_cases small : j < 3
    · interval_cases j <;> simp [nativeGateFields,GateCode.mapWires,extraFields,opcode,primary,isWireField]
    · have h : isWireField 4 j := by simp [isWireField]; omega
      have jFit : j < (4 :: q :: xs.length :: xs).length := hj
      have jFit' : j < (4 :: addr q :: (xs.map addr).length :: xs.map addr).length := by simpa using jFit
      change (4 :: addr q :: (xs.map addr).length :: xs.map addr)[j]'jFit' =
        if isWireField 4 j then addr ((4 :: q :: xs.length :: xs)[j]'jFit) else _
      rw [ite_eq_left h]
      simp only [List.getElem_cons,dite_eq_right (by omega : j ≠ 0),
        dite_eq_right (by omega : j-1 ≠ 0),dite_eq_right (by omega : j-1-1 ≠ 0),List.getElem_map]

private def k := smallQuery

private def br (a b yes no : Query) := chooseQuery (lessQuery a b) yes no

private theorem br_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (br a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [br,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

@[no_expose] def placedField (tag field value wire : Query) : Query :=
  br field (k 1) value (br field (k 2) wire
    (br tag (k 3) value (br tag (k 4) wire (br field (k 3) value wire))))

theorem placedField_eval (tag field value wire : Query) (t : Input) (i : ℕ) :
    (placedField tag field value wire).eval t i =
      if isWireField (tag.eval t i) (field.eval t i) then wire.eval t i else value.eval t i := by
  let f := field.eval t i
  let op := tag.eval t i
  simp only [placedField,br_eval,k,smallQuery_eval]
  change (if f < 1 then _ else if f < 2 then _ else if op < 3 then _
    else if op < 4 then _ else if f < 3 then _ else _) = _
  change _ = (if isWireField op f then _ else _)
  by_cases z : f < 1
  · have no : ¬ isWireField op f := by unfold isWireField; omega
    rw [ite_eq_left z,ite_eq_right no]
  rw [ite_eq_right z]
  by_cases one : f < 2
  · have yes : isWireField op f := by unfold isWireField; omega
    rw [ite_eq_left one,ite_eq_left yes]
  rw [ite_eq_right one]
  by_cases mono : op < 3
  · have no : ¬ isWireField op f := by unfold isWireField; omega
    rw [ite_eq_left mono,ite_eq_right no]
  rw [ite_eq_right mono]
  by_cases cnot : op < 4
  · have yes : isWireField op f := by unfold isWireField; omega
    rw [ite_eq_left cnot,ite_eq_left yes]
  rw [ite_eq_right cnot]
  by_cases len : f < 3
  · have no : ¬ isWireField op f := by unfold isWireField; omega
    rw [ite_eq_left len,ite_eq_right no]
  · have yes : isWireField op f := by unfold isWireField; omega
    rw [ite_eq_right len,ite_eq_left yes]

/-- Read and number live wire fields of the actual node circuit directly
from the same source tape. Opcode and fanout lengths are preserved. -/
@[no_expose] def sourceNodePlacedField (degree : ℕ) (d p site rank clock gate field : Query) : Query :=
  let tag := sourceNodeFieldValue d clock gate (k 0)
  let value := sourceNodeFieldValue d clock gate field
  placedField tag field value (sourcePlacedNodeWire degree d p site rank value)

theorem sourceNodePlacedField_eval (src : Source) (degree : ℕ)
    (d p site rank clock gate field : Query) (i h : ℕ)
    (hd : d.eval src.tape i = h) (lim : h < (src.tape.length+2)^3)
    (fit : i < (src.tape.length+2)^degree) (level : (h+1)+p.eval src.tape i ≤ siteHeight src)
    (rankFit : rank.eval src.tape i < 2^p.eval src.tape i)
    (r : Fin (encode (numberedNode (size h) (size h))).clocks.length)
    (j : Fin (encode (numberedNode (size h) (size h))).clocks[r.val].length)
    (k' : Fin (nativeGateFields (encode (numberedNode (size h) (size h))).clocks[r.val][j.val]).length)
    (hr : clock.eval src.tape i = r.val) (hj : gate.eval src.tape i = j.val) (hk : field.eval src.tape i = k'.val)
    (ri : r.val < (encode (numberedNode (size h) (size h))).bits.length+1)
    (ji : j.val < (encode (numberedNode (size h) (size h))).bits.length+1)
    (ki : k'.val < (encode (numberedNode (size h) (size h))).bits.length+1) :
    let raw := (encode (numberedNode (size h) (size h))).clocks[r.val][j.val]
    let addr := fun q => siteBankAddress src (site.eval src.tape i)
      (src.exponentWidth+lookupColumns src+(subtreeBase (h+1) (p.eval src.tape i) (rank.eval src.tape i)+nodeOffset h q))
    (sourceNodePlacedField degree d p site rank clock gate field).eval src.tape i =
      (nativeGateFields (raw.mapWires addr))[k'.val]'(by rw [nodeGateFields_length_map]; exact k'.isLt) := by
  let raw := (encode (numberedNode (size h) (size h))).clocks[r.val][j.val]
  let addr := fun q => siteBankAddress src (site.eval src.tape i)
    (src.exponentWidth+lookupColumns src+(subtreeBase (h+1) (p.eval src.tape i) (rank.eval src.tape i)+nodeOffset h q))
  have small : h ≤ siteHeight src := by omega
  have z : 0 < (nativeGateFields raw).length := by simp [nativeGateFields]
  have zfit : 0 < (encode (numberedNode (size h) (size h))).bits.length+1 := by omega
  have tag : (sourceNodeFieldValue d clock gate (k 0)).eval src.tape i = opcode raw :=
    sourceNodeFieldValue_eval src d clock gate (k 0) i h small lim hd r j ⟨0,z⟩
      hr hj (smallQuery_eval ..) ri ji zfit
  have val : (sourceNodeFieldValue d clock gate field).eval src.tape i = (nativeGateFields raw)[k'.val] :=
    sourceNodeFieldValue_eval src d clock gate field i h small lim hd r j k' hr hj hk ri ji ki
  have ht : (d.eval src.tape i+1)+p.eval src.tape i ≤ siteHeight src := by rwa [hd]
  rw [sourceNodePlacedField,placedField_eval,tag,hk,val,sourcePlacedNodeWire_eval _ _ _ _ _ _ _ _ fit ht rankFit,
    hd,val]
  exact (nodeGateFields_map raw addr k'.val k'.isLt).symm

end DepthReduction.Uniform.ShorResidueSource
