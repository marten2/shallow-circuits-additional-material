module

public import DepthReduction.Uniform.ShorResidueNodeRelocate

/-! # Bounds for the checked native row payload and relocated ports -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorCountTree ShorCountCombine ShorUniform
open SerializedScan SerializedNativeGateRows

private theorem component_le {α β : Type} (f : α → List β) (xs : List α) (a : α) (ha : a ∈ xs) :
    (f a).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Nat.le_add_right _ _
    · exact (ih ha).trans (Nat.le_add_left _ _)

private theorem flatMap_unary_length (xs : List ℕ) : xs.length ≤ (xs.flatMap putNat).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,putNat,List.length_replicate,
      List.length_nil]
    omega

theorem nodeClockIndex_fit (c : CircuitCode) (j : Fin c.clocks.length) : j.val < c.bits.length+1 := by
  have fit := j.isLt
  simp only [CircuitCode.bits,putList,putNat,List.length_append,List.length_cons,List.length_replicate,
    List.length_nil]
  omega

theorem nodeGateIndex_fit (c : CircuitCode) (j : Fin c.clocks.length) (g : Fin c.clocks[j.val].length) :
    g.val < c.bits.length+1 := by
  have bound := component_le (putList putGate) c.clocks c.clocks[j.val] (List.getElem_mem j.isLt)
  have size := g.isLt
  simp only [putList,putNat,List.length_append,List.length_cons,List.length_replicate,List.length_nil] at bound
  simp only [CircuitCode.bits,putList,List.length_append]
  omega

theorem nodeGatePayload_le (c : CircuitCode) (j : Fin c.clocks.length) (g : Fin c.clocks[j.val].length) :
    (putGate c.clocks[j.val][g.val]).length ≤ c.bits.length := by
  have bound := component_le (putList putGate) c.clocks c.clocks[j.val] (List.getElem_mem j.isLt)
  have gbound := component_le putGate c.clocks[j.val] c.clocks[j.val][g.val] (List.getElem_mem g.isLt)
  simp only [putList,List.length_append] at bound
  simp only [CircuitCode.bits,putList,List.length_append]
  omega

theorem nodeFieldsCount_le (c : CircuitCode) (j : Fin c.clocks.length) (g : Fin c.clocks[j.val].length) :
    (nativeGateFields c.clocks[j.val][g.val]).length ≤ c.bits.length := by
  have b := flatMap_unary_length (nativeGateFields c.clocks[j.val][g.val])
  rw [nativeGateFields_bytes] at b
  exact b.trans (nodeGatePayload_le _ _ _)

theorem nodeRawField_le (c : CircuitCode) (j : Fin c.clocks.length) (g : Fin c.clocks[j.val].length)
    (u : Fin (nativeGateFields c.clocks[j.val][g.val]).length) :
    (nativeGateFields c.clocks[j.val][g.val])[u.val] < c.bits.length := by
  have b := component_le putNat _ _ (List.getElem_mem u.isLt)
  rw [nativeGateFields_bytes] at b
  have large := nodeGatePayload_le c j g
  simp only [putNat,List.length_append,List.length_cons,List.length_replicate,List.length_nil] at b
  omega

theorem encodedNodeWire_fit {w : ℕ} (g : Gate (Fin w))
    (j : ℕ) (valid : j < (nativeGateFields (GateCode.encode g)).length)
    (wire : isWireField (opcode (GateCode.encode g)) j) :
    (nativeGateFields (GateCode.encode g))[j] < w := by
  cases g with
  | H q | S q | T q =>
    have one : j = 1 := by simpa [isWireField,opcode,GateCode.encode] using wire
    simp [nativeGateFields,extraFields,primary,GateCode.encode,one]
  | cnot q t apart =>
    have room : j < 3 := valid
    interval_cases j
    · simp [isWireField,opcode,GateCode.encode] at wire
    · exact q.isLt
    · exact t.isLt
  | fanout q xs apart =>
    by_cases one : j = 1
    · simp [nativeGateFields,extraFields,primary,GateCode.encode,one]
    have other : 3 ≤ j := (show 3 ≤ j ∧ 2 ≤ j by simpa [isWireField,opcode,GateCode.encode,one] using wire).1
    let targets := ((List.finRange w).filter (· ∈ xs)).map Fin.val
    have h : j < (4 :: q.val :: targets.length :: targets).length := valid
    change (4 :: q.val :: targets.length :: targets)[j]'h < w
    rw [List.getElem_cons,dite_eq_right (by omega : j ≠ 0),List.getElem_cons,
      dite_eq_right (by omega : j-1 ≠ 0),List.getElem_cons,dite_eq_right (by omega : j-1-1 ≠ 0)]
    dsimp only [targets]
    rw [List.getElem_map]
    exact Fin.isLt _

noncomputable section

theorem numbering_cast (d h : ℕ) (eq : d = h) (w : ShorCountTree.Wires d) :
    (numbering h (cast (congrArg ShorCountTree.Wires eq) w)).val = (numbering d w).val := by
  subst h
  rfl

/-- Numerical placement agrees with the actual dependent wire map
when the node level belongs to the selected source's padded tree. -/
theorem sourceNodeAddress_lt (src : Source) (d p : ℕ) (eq : (d+1)+p = siteHeight src)
    (site : SiteIndex src) (j : ℕ) (q : Fin (phaseWidth (size d) (size d))) :
    siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
      (subtreeBase (d+1) p j+nodeOffset d q.val)) < residueNumberedWidth src := by
  let node := subtreePort (d+1) p j (emittedNodePort d q)
  let tree : ShorCountTree.Wires (siteHeight src) := cast (congrArg ShorCountTree.Wires eq) node
  have pos : (numbering (siteHeight src) tree).val =
      subtreeBase (d+1) p j+nodeOffset d q.val := by
    rw [numbering_cast _ _ eq node]
    exact placedNode_number _ _ _ _
  have fit := Fin.isLt (residueBankNumbering src (bankPlace src ⟨site,siteTreePorts src tree⟩))
  rw [siteBankAddress_number] at fit
  change siteBankAddress src site.val
    (src.exponentWidth+lookupColumns src+(numbering (siteHeight src) tree).val) <
      residueNumberedWidth src at fit
  rwa [pos] at fit

end

end DepthReduction.Uniform.ShorResidueSource
