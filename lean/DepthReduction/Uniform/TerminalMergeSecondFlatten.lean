module

public import DepthReduction.Uniform.TerminalMergeSecondProduct
public import DepthReduction.Uniform.TerminalMergeAllocationSum

/-! # Flatten counted term banks while preserving occurrence order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank CircuitCode SerializedScan TerminalNameFlatten TerminalSeedSerialize
  TerminalSerializedChain TerminalMergeBanks TerminalMergeReceiver TerminalOrdinaryElimination
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

/-- Count actual terms, then drop each local count before concatenating
the bank bodies. This also handles empty local banks. -/
@[no_expose] def flattenCountedBanks : Transducer :=
  let count := logicalWidthQuery
  let k := count.outputDegree
  let bank := TerminalMergeBanks.indexedBank k
  let total := allocationSum count (indexedTermCount k bank)
  let frames := indexedRecordList count (indexedComp k termPayload bank)
  (unaryStream total).append ((suffixSerializer (unary 0 1)).comp frames)

theorem flattenCountedBanks_output (rows : List (List (List ℕ))) :
    flattenCountedBanks.output (nestedNameTape rows) = Input.ofList (putBank rows.flatten) := by
  let t := nestedNameTape rows
  let count := logicalWidthQuery
  let k := count.outputDegree
  let bank := TerminalMergeBanks.indexedBank k
  let total := allocationSum count (indexedTermCount k bank)
  let frames := indexedRecordList count (indexedComp k termPayload bank)
  have length : count.eval t 0 = rows.length :=
    unaryHeader_eval rows.length (rows.flatMap putBank)
  have bytes (j : ℕ) (fits : j < rows.length) :
      indexedOutput k bank t j = Input.ofList (putBank rows[j]) := by
    have room := fits.trans (length ▸ count.eval_lt t 0)
    rw [indexedBank_output _ _ _ room,List.getElem?_eq_getElem fits,Option.map_some,Option.getD_some]
  have contributions (j : ℕ) (fits : j < rows.length) :
      (indexedTermCount k bank).eval t j = (rows[j]).length := by
    change logicalWidthQuery.eval (indexedOutput k bank t j) 0 = _
    rw [bytes j fits]
    exact unaryHeader_eval (rows[j]).length ((rows[j]).flatMap putTerm)
  have payload (j : ℕ) (hj : j ∈ List.range rows.length) :
      (indexedOutput k (indexedComp k termPayload bank) t j).toList =
        (rows[j]'(List.mem_range.mp hj)).flatMap putTerm := by
    have fits := List.mem_range.mp hj
    have room := fits.trans (length ▸ count.eval_lt t 0)
    rw [indexedComp_output _ _ _ _ _ room,bytes j fits]
    simpa only [termPayload,putBank,putList,Input.toList_ofList] using
      congrArg Input.toList (stripUnary_output (rows[j]).length ((rows[j]).flatMap putTerm))
  have canonical : (List.range rows.length).map (fun i => (rows[i]?).getD []) = rows := by
    apply List.ext_getElem (by simp)
    intro i _ h
    simp [List.getElem?_eq_getElem h]
  have body : frames.output t =
      Input.ofList (putNat rows.length ++ rows.flatten.flatMap putTerm) := by
    dsimp only [frames]
    rw [indexedRecordList_output,length]
    apply congrArg (fun bs => Input.ofList (putNat rows.length ++ bs))
    conv_rhs => rw [← canonical]
    rw [List.flatten_eq_flatMap,List.flatMap_map,List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    have h := List.mem_range.mp hi
    rw [payload i hi,List.getElem?_eq_getElem h,Option.getD_some]
    rfl
  have countValue : total.eval t 0 = rows.flatten.length := by
    rw [allocationSum_eval,length,List.length_flatten,← List.toFinset_range,
      List.sum_toFinset _ List.nodup_range]
    apply congrArg List.sum
    conv_rhs => rw [← canonical]
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have fit := List.mem_range.mp hi
    rw [Function.comp_apply,List.getElem?_eq_getElem fit,Option.getD_some,contributions i fit]
  change ((unaryStream total).append ((suffixSerializer (unary 0 1)).comp frames)).output t = _
  rw [Transducer.append_output,unaryStream_output,countValue,Transducer.comp_output,body,
    stripUnary_output,Input.append_ofList]
  rfl

/-- Choose between variable-sized records on the same input without
padding the selected output. -/
@[no_expose] def indexedVariableChoice (k : ℕ) (flag : Query) (yes no : Transducer) : Transducer :=
  let width := chooseQuery flag yes.lengthQuery no.lengthQuery
  indexedChoice k width flag
    (indexedWindow k yes (smallQuery 0) width) (indexedWindow k no (smallQuery 0) width)

theorem indexedVariableChoice_output (k : ℕ) (flag : Query) (yes no : Transducer)
    (t : Input) (r : ℕ) (room : r < (t.length+2)^k) (select : Bool)
    (decision : flag.eval t r = select.toNat) :
    indexedOutput k (indexedVariableChoice k flag yes no) t r =
      if select then indexedOutput k yes t r else indexedOutput k no t r := by
  let width := chooseQuery flag yes.lengthQuery no.lengthQuery
  have fit : flag.eval t r ≤ 1 := decision ▸ Bool.toNat_le _
  have actual : width.eval t r =
      (if select then indexedOutput k yes t r else indexedOutput k no t r).length := by
    rw [show width.eval t r = _ from chooseQuery_eval _ _ _ _ _ fit,decision]
    cases select <;> simp [indexedOutput,Nat.mod_eq_of_lt room]
  let w := fun m => indexedWindow k m (smallQuery 0) width
  have bounds (m : Transducer) : (indexedOutput k (w m) t r).length = width.eval t r := by
    rw [indexedWindow_output _ _ _ _ _ _ room]
  rw [indexedVariableChoice,indexedChoice_output _ _ _ _ _ _ _ room select decision
    (bounds yes) (bounds no)]
  have lhs (m : Transducer) (h : width.eval t r = (indexedOutput k m t r).length) :
      indexedOutput k (w m) t r = indexedOutput k m t r := by
    rw [indexedWindow_output _ _ _ _ _ _ room,smallQuery_eval]
    simp only [Nat.zero_add]
    refine Input.eq_of_read h ?_
    intro i
    by_cases atBit : i < width.eval t r
    · rw [Input.read,dite_eq_left atBit]
    · rw [Input.read,dite_eq_right atBit,Input.read,dite_eq_right (h ▸ atBit)]
  cases select <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,w]


end DepthReduction.Uniform.TerminalMergeSchedule
