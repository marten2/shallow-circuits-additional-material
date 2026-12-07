module

public import DepthReduction.Uniform.TerminalMergeExteriorGates

/-! # Emit variable-length exterior clock lists with exact clock headers -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNameFlatten
  SerializedScan TerminalMergeRecords
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

set_option backward.isDefEq.respectTransparency false

private def exteriorEmptySlots : Transducer := ⟨smallQuery 0,smallQuery 0⟩

/-- Each selected source site contributes exactly two Bell clocks or
three swap clocks. Emit the real number of clocks as the list header. -/
@[no_expose] def selectedExteriorClockList (count flag : Query) (clocks : ℕ) (rows : Transducer) : Transducer :=
  let slots := indexedRecordList count (indexedVariableChoice count.outputDegree flag rows exteriorEmptySlots)
  let realCount := .arithAt .mul (allocationSum count flag) (numeral clocks)
  (unaryStream realCount).append ((suffixSerializer (unary 0 1)).comp slots)

private theorem indexedOutput_emptyStream (k : ℕ) (t : Input) (i : ℕ) :
    indexedOutput k exteriorEmptySlots t i = Input.ofList [] := by
  have empty : (indexedOutput k exteriorEmptySlots t i).length = 0 := smallQuery_eval _ _ _
  apply Input.eq_of_read (show (indexedOutput k exteriorEmptySlots t i).length = (Input.ofList []).length from empty)
  intro j
  rw [Input.read,dite_eq_right (by rw [empty]; omega)]
  rfl

set_option maxHeartbeats 550000 in
theorem selectedExteriorClockList_output (count flag : Query) (clocks : ℕ) (rows : Transducer)
    (t : Input) (payload : Fin (count.eval t 0) → List (List GateCode))
    (flagExact : ∀ i, flag.eval t i.val = (decide ((payload i).length ≠ 0)).toNat)
    (payloadLength : ∀ i, (payload i).length = 0 ∨ (payload i).length = clocks)
    (rowExact : ∀ i, (payload i).length ≠ 0 →
      indexedOutput count.outputDegree rows t i.val = Input.ofList ((payload i).flatMap (putList putGate))) :
    (selectedExteriorClockList count flag clocks rows).output t =
      Input.ofList (putList (putList putGate) ((List.finRange (count.eval t 0)).flatMap payload)) := by
  let n := count.eval t 0
  let d := count.outputDegree
  let row := fun j : Fin n => indexedVariableChoice d flag rows exteriorEmptySlots
  have one (j : Fin n) : (indexedOutput d (row j) t j.val).toList = (payload j).flatMap (putList putGate) := by
    have room := j.isLt.trans (count.eval_lt t 0)
    by_cases nonempty : (payload j).length ≠ 0
    · have choose : flag.eval t j.val = true.toNat := by rw [flagExact j,decide_eq_true nonempty]
      dsimp only [row]
      rw [indexedVariableChoice_output _ _ _ _ _ _ room true choose,ite_eq_left rfl,
        rowExact j nonempty,Input.toList_ofList]
    · have choose : flag.eval t j.val = false.toNat := by rw [flagExact j,decide_eq_false nonempty]
      have empty := List.length_eq_zero_iff.mp (not_ne_iff.mp nonempty)
      dsimp only [row]
      rw [indexedVariableChoice_output _ _ _ _ _ _ room false choose,ite_eq_right (by decide),
        indexedOutput_emptyStream,Input.toList_ofList,empty,List.flatMap_nil]
  have frame : (indexedRecordList count (indexedVariableChoice d flag rows exteriorEmptySlots)).output t =
      Input.ofList (putNat n ++ ((List.finRange n).flatMap payload).flatMap (putList putGate)) := by
    rw [indexedRecordList_output]
    apply congrArg (fun body => Input.ofList (putNat n ++ body))
    rw [List.flatMap_assoc,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    exact List.flatMap_congr (fun j _ => one j)
  have length : (Query.arithAt .mul (allocationSum count flag) (numeral clocks)).eval t 0 =
      ((List.finRange n).flatMap payload).length := by
    change (allocationSum count flag).eval t 0 * (numeral clocks).eval t 0 = _
    rw [allocationSum_eval,numeral_eval,← Fin.sum_univ_eq_sum_range,Finset.sum_mul,List.length_flatMap]
    change (∑ j : Fin n, flag.eval t j.val * clocks) = ((List.finRange n).map fun j => (payload j).length).sum
    rw [← List.toFinset_finRange n,List.sum_toFinset _ (List.nodup_finRange _)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [flagExact j]
    rcases payloadLength j with off | full
    · simp [off]
    · rw [full]
      by_cases zero : clocks = 0 <;> simp [zero]
  change ((unaryStream _).append ((suffixSerializer (unary 0 1)).comp
    (indexedRecordList count (indexedVariableChoice d flag rows exteriorEmptySlots)))).output t = _
  rw [Transducer.append_output,unaryStream_output,length,Transducer.comp_output,frame,stripUnary_output,
    Input.append_ofList]
  rfl

end DepthReduction.Uniform.TerminalMergeReceiver
