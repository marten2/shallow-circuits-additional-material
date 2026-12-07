module

public import DepthReduction.Uniform.TerminalSeedSerializeGrid
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Concatenate indexed serializers on the original read-only tape

Each record has a polynomial length envelope from its length query.
Rectangular addressing embeds the records in disjoint virtual rows,
and counting compaction discards each row's unused suffix. The rows
are never stored. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSeedSerialize

open ShorProductCoefficientStream ShorProductExtensionPacking
open CircuitCode TerminalSerializedChain

private def recordStride (m : Transducer) : Query :=
  packAddress m.lengthQuery.outputDegree (smallQuery 1) (smallQuery 0)

private theorem recordStride_eval (m : Transducer) (t : Input) (i : ℕ) :
    (recordStride m).eval t i = (t.length+2)^m.lengthQuery.outputDegree := by
  simp [recordStride, packAddress_eval, addressOf]

private def rawLength (count : Query) (m : Transducer) : Query :=
  .arithAt .mul count (recordStride m)

private def rectanglePosition (degree : ℕ) : Query :=
  .counter ⟨0,degree,.set 0 .position⟩

private theorem rectanglePosition_eval (d : ℕ) (t : Input) (i : ℕ)
    (h : i < (t.length+2)^d) : (rectanglePosition d).eval t i = i := by
  change i%(t.length+2)^(d+1) = i
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

private def recordIndex (count : Query) (m : Transducer) : Query :=
  .arithAt .div (rectanglePosition (rawLength count m).outputDegree) (recordStride m)

private def recordOffset (count : Query) (m : Transducer) : Query :=
  .arithAt .mod (rectanglePosition (rawLength count m).outputDegree) (recordStride m)

private def rawMask (count : Query) (m : Transducer) : Query :=
  .arithAt .less (recordOffset count m) (.reindex m.lengthQuery (recordIndex count m))

private def rawValue (count : Query) (m : Transducer) : Query :=
  .reindex m.bitQuery
    (packAddress m.lengthQuery.outputDegree (recordIndex count m) (recordOffset count m))

/-- Concatenate a source-dependent number of independently addressed
records and write the unary record count before them. -/
@[no_expose] def indexedRecordList (count : Query) (m : Transducer) : Transducer :=
  (unaryStream count).append (indexedCompact 0 (rawLength count m)
    (rawMask count m) (rawValue count m))

private theorem output_zero (m : Transducer) (t : Input) :
    indexedOutput 0 m t 0 = m.output t := by
  simp only [indexedOutput, Transducer.output, Query.requestAddress, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add]

private theorem record_toList_length (m : Transducer) (t : Input) (k j : ℕ)
    (h : j < (t.length+2)^k) :
    (indexedOutput k m t j).toList.length = m.lengthQuery.eval t j := by
  simp [Input.toList, indexedOutput, Nat.mod_eq_of_lt h]

private theorem record_getElem (m : Transducer) (t : Input) (k j b : ℕ)
    (hj : j < (t.length+2)^k)
    (hb : b < (indexedOutput k m t j).toList.length) :
    (indexedOutput k m t j).toList[b] =
      (m.bitQuery.eval t (addressOf t m.lengthQuery.outputDegree j b)).testBit 0 := by
  simp only [Input.toList, List.getElem_ofFn, indexedOutput, Query.requestAddress,
    Nat.mod_eq_of_lt hj, addressOf]
  rfl

private theorem filter_range_le (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun j => decide (j < k)) = List.range k := by
  conv_lhs => rw [show n = k+(n-k) by omega, List.range_add, List.filter_append]
  have pre : (List.range k).filter (fun j => decide (j < k)) = List.range k :=
    List.filter_eq_self.mpr fun j hj => decide_eq_true (List.mem_range.mp hj)
  rw [pre, List.filter_map]
  suffices (List.range (n-k)).filter ((fun j => decide (j < k)) ∘ (k+·)) = [] by simp [this]
  apply List.filter_eq_nil_iff.mpr
  intro j _
  simp

private theorem compactRectangle (n s : ℕ) (positive : 0 < s) (bs : ℕ → List Bool)
    (fits : ∀ j < n, (bs j).length ≤ s) :
    (((List.range (n*s)).filter (fun p => decide (p%s < (bs (p/s)).length))).map
      (fun p => (bs (p/s))[p%s]?.getD false)) = (List.range n).flatMap bs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.map_append, List.range_succ,
      List.flatMap_append, ih (fun j hj => fits j (by omega))]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map, List.map_map]
    have route (j : ℕ) (hj : j < s) :
        (n*s+j) / s = n ∧ (n*s+j) % s = j := by
      rw [Nat.mul_comm, Nat.add_comm (s*n), Nat.add_mul_div_left _ _ positive,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.zero_add]
      exact ⟨rfl,rfl⟩
    rw [show (List.range s).filter ((fun p => decide (p%s < (bs (p/s)).length)) ∘ (n*s+·)) =
        (List.range s).filter (fun j => decide (j < (bs n).length)) by
      apply List.filter_congr
      intro j hj
      simp [route j (List.mem_range.mp hj)]]
    have room := fits n (by omega)
    rw [filter_range_le _ _ room]
    calc
      _ = (List.range (bs n).length).map (fun j => (bs n)[j]?.getD false) := by
        apply List.map_congr_left
        intro j hj
        simp [route j ((List.mem_range.mp hj).trans_le room)]
      _ = bs n := by
        apply List.ext_getElem (by simp)
        intro j h₁ h₂
        simp [List.getElem?_eq_getElem h₂]

/-- Every source position is bounded by the fixed count query, and each
record is reread at its own indexed address when its bits are emitted. -/
theorem indexedRecordList_output (count : Query) (m : Transducer) (t : Input) :
    (indexedRecordList count m).output t =
      Input.ofList (putNat (count.eval t 0) ++ (List.range (count.eval t 0)).flatMap
        (fun j => (indexedOutput count.outputDegree m t j).toList)) := by
  let len := rawLength count m
  let mask := rawMask count m
  let value := rawValue count m
  let N := count.eval t 0
  let S := (t.length+2)^m.lengthQuery.outputDegree
  let k := count.outputDegree
  let bs := fun j => (indexedOutput k m t j).toList
  let tape := indexedOutput 0 ⟨len,mask⟩ t 0
  have posS : 0 < S := Nat.pow_pos (by omega)
  have hN : N < (t.length+2)^k := count.eval_lt t 0
  have lenVal : len.eval t 0 = N*S := by
    change N*(recordStride m).eval t 0 = _
    rw [recordStride_eval]
  have lenTape : tape.length = N*S := by simpa [tape, indexedOutput] using lenVal
  have pBound (p : ℕ) (hp : p < N*S) : p < (t.length+2)^len.outputDegree :=
    hp.trans (lenVal ▸ len.eval_lt t 0)
  have row (p : ℕ) (hp : p < N*S) : p/S < N := (Nat.div_lt_iff_lt_mul posS).2 hp
  have loc (p : ℕ) (hp : p < N*S) :
      (recordIndex count m).eval t p = p/S ∧ (recordOffset count m).eval t p = p%S := by
    change (rectanglePosition len.outputDegree).eval t p / (recordStride m).eval t p = _ ∧
      (rectanglePosition len.outputDegree).eval t p % (recordStride m).eval t p = _
    rw [rectanglePosition_eval _ _ _ (pBound p hp), recordStride_eval]
    exact ⟨rfl,rfl⟩
  have keep (p : ℕ) (hp : p ∈ List.range (N*S)) :
      tape.read p = decide (p%S < (bs (p/S)).length) := by
    have small := List.mem_range.mp hp
    rw [Input.read, dite_eq_left (by rwa [lenTape])]
    change (mask.eval t (Query.requestAddress 0 len.outputDegree t.length 0 p)).testBit 0 = _
    rw [show Query.requestAddress 0 len.outputDegree t.length 0 p = p by
      simp [Query.requestAddress]]
    change (if (recordOffset count m).eval t p <
        m.lengthQuery.eval t ((recordIndex count m).eval t p) then 1 else 0 : ℕ).testBit 0 = _
    rw [(loc p small).1, (loc p small).2, record_toList_length m t k _ ((row p small).trans hN)]
    split <;> simp_all
  have payload (p : ℕ)
      (hp : p ∈ (List.range (N*S)).filter (fun p => decide (p%S < (bs (p/S)).length))) :
      (value.eval t (addressOf t len.outputDegree 0 p)).testBit 0 =
        (bs (p/S))[p%S]?.getD false := by
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hp
    have small := List.mem_range.mp hr
    have atBit : p%S < (bs (p/S)).length := of_decide_eq_true hb
    change (m.bitQuery.eval t ((packAddress m.lengthQuery.outputDegree
      (recordIndex count m) (recordOffset count m)).eval t (addressOf t len.outputDegree 0 p))).testBit 0 = _
    rw [show addressOf t len.outputDegree 0 p = p by simp [addressOf], packAddress_eval,
      (loc p small).1, (loc p small).2,
      List.getElem?_eq_getElem atBit, Option.getD_some]
    exact (record_getElem m t k _ _ ((row p small).trans hN) atBit).symm
  rw [indexedRecordList, Transducer.append_output, unaryStream_output, ← output_zero,
    indexedCompact_output _ _ _ _ _ _ (by simp)]
  change (Input.ofList (putNat N)).append
    (Input.ofList ((selected tape tape.length).map
      (fun p => (value.eval t (addressOf t len.outputDegree 0 p)).testBit 0))) = _
  rw [Input.append_ofList, selected, lenTape, List.filter_congr keep, List.map_congr_left payload]
  rw [compactRectangle N S posS bs (fun j hj => by
    rw [record_toList_length m t k j (hj.trans hN)]
    exact (m.lengthQuery.eval_lt t j).le)]

end DepthReduction.Uniform.TerminalSeedSerialize
