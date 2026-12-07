module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutRead
public import DepthReduction.Uniform.TerminalSeedSerializeGrid

/-! # Rewrite old cut names without changing the ordered row

The unary header records the original row length. Each original name
is read at the runtime ordinal and tagged as an old wire.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript SerializedScan TerminalNameFlatten TerminalNamedCut
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalSerializedChain TerminalSeedSerialize SerializedSeedNames
  TerminalMergeRecords TerminalMergeReceiver ShorProductCoefficientStream ShorProductExtensionPacking
  ShorProductCandidateTape ShorWideStream

def oldRowFields : Query := .arithAt .add logicalWidthQuery (smallQuery 1)

def oldRowField : Query :=
  let slot := packedOffset 0 oldRowFields.outputDegree
  let offset := Query.arithAt .sub slot (smallQuery 1)
  let view := TerminalMergeBanks.indexedLiteral offset.outputDegree
  let name : Query := .reindex (.pullbackAt offset.outputDegree logicalWidthQuery
    view.lengthQuery view.bitQuery) offset
  chooseQuery (eqQuery slot (smallQuery 0)) logicalWidthQuery (pairQuery (smallQuery 0) name)

def rewriteOldRow : Transducer :=
  maskedUnaryBank 0 oldRowFields (packAddress oldRowField.outputDegree (smallQuery 1) (smallQuery 0))
    (smallQuery 1) oldRowField

private theorem oldRowFields_eval (names : List ℕ) :
    oldRowFields.eval (Input.ofList (putTerm names)) 0 = names.length+1 := by
  have count := unaryHeader_eval names.length (names.flatMap putNat)
  change logicalWidthQuery.eval (Input.ofList (putTerm names)) 0 + (smallQuery 1).eval _ 0 = _
  rw [smallQuery_eval]
  exact congrArg (·+1) count

private theorem oldRowField_eval (names : List ℕ) (i : ℕ) (iFit : i < names.length+1) :
    let t := Input.ofList (putTerm names)
    oldRowField.eval t (addressOf t oldRowFields.outputDegree 0 i) =
      if h : i = 0 then names.length else Nat.pair 0 (names[i-1]'(by omega)) := by
  let t := Input.ofList (putTerm names)
  let d := oldRowFields.outputDegree
  let pos := addressOf t d 0 i
  let slot := packedOffset 0 d
  let offset := Query.arithAt .sub slot (smallQuery 1)
  let view := TerminalMergeBanks.indexedLiteral offset.outputDegree
  let name : Query := .reindex (.pullbackAt offset.outputDegree logicalWidthQuery
    view.lengthQuery view.bitQuery) offset
  have fits : i < (t.length+2)^d := (iFit.trans ((oldRowFields_eval names) ▸ oldRowFields.eval_lt t 0))
  have slotValue : slot.eval t pos = i := (packedSplit_eval 0 d t 0 i (by simp) fits).2
  have offsetValue : offset.eval t pos = i-1 := by
    change slot.eval t pos - (smallQuery 1).eval t pos = _
    rw [slotValue,smallQuery_eval]
  have test : (eqQuery slot (smallQuery 0)).eval t pos = (decide (i = 0)).toNat := by
    simp only [eqQuery_eval,slotValue,smallQuery_eval]
  change (chooseQuery (eqQuery slot (smallQuery 0)) logicalWidthQuery
    (pairQuery (smallQuery 0) name)).eval t pos = _
  rw [chooseQuery_eval _ _ _ _ _ (test ▸ Bool.toNat_le _),test]
  by_cases first : i = 0
  · simp only [first,decide_true,Bool.toNat_true,ite_true,dite_true,pos,addressOf,Nat.zero_mul,Nat.zero_add]
    exact unaryHeader_eval names.length (names.flatMap putNat)
  · have inNames : i-1 < names.length := by omega
    have offsetFit : i-1 < (t.length+2)^offset.outputDegree :=
      offsetValue ▸ offset.eval_lt t pos
    simp only [first,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,dite_false,
      pairQuery_eval,smallQuery_eval]
    congr 1
    change logicalWidthQuery.eval (indexedOutput offset.outputDegree view t (offset.eval t pos)) 0 = _
    dsimp only [view]
    rw [offsetValue,TerminalMergeBanks.indexedLiteral_output _ _ _ offsetFit,
      List.getElem?_eq_getElem inNames,Option.map_some,Option.getD_some]
    simpa only [List.append_nil] using unaryHeader_eval names[i-1] []

theorem rewriteOldRow_output (names : List ℕ) :
    indexedOutput 0 rewriteOldRow (Input.ofList (putTerm names)) 0 =
      Input.ofList (putTerm (names.map (Nat.pair 0))) := by
  let t := Input.ofList (putTerm names)
  let stride := packAddress oldRowField.outputDegree (smallQuery 1) (smallQuery 0)
  have strideValue : stride.eval t 0 = (t.length+2)^oldRowField.outputDegree := by
    simp [stride,packAddress_eval,addressOf]
  rw [rewriteOldRow,maskedUnaryBank_output 0 oldRowFields stride (smallQuery 1) oldRowField
    t 0 (by simp) (by rw [strideValue]; exact Nat.pow_pos (by omega))
    (fun i _ _ => by rw [strideValue]; exact oldRowField.eval_lt _ _),oldRowFields_eval]
  apply congrArg Input.ofList
  rw [List.range_succ_eq_map]
  simp only [List.flatMap_cons,List.flatMap_map,smallQuery_eval,zero_lt_one,ite_true]
  rw [oldRowField_eval names 0 (Nat.zero_lt_succ _)]
  simp only [dite_true,putTerm,putList,List.length_map,List.flatMap_map,List.append_cancel_left_eq]
  have bytes (i : ℕ) (hi : i ∈ List.range names.length) :
      putNat (oldRowField.eval t (addressOf t oldRowFields.outputDegree 0 (i+1))) =
        putNat (Nat.pair 0 (names[i]'(List.mem_range.mp hi))) := by
    rw [oldRowField_eval names (i+1) (Nat.succ_lt_succ (List.mem_range.mp hi))]
    simp
  have rows : (List.range names.length).map
      (fun i => putNat (oldRowField.eval t (addressOf t oldRowFields.outputDegree 0 (i+1)))) =
      names.map (fun a => putNat (Nat.pair 0 a)) := by
    apply List.ext_getElem (by simp)
    intro i ha hb
    simp only [List.getElem_map,List.getElem_range]
    exact bytes i (List.mem_range.mpr (by simpa only [List.length_map] using hb))
  exact congrArg List.flatten rows

theorem rewriteOldRow_run (names : List ℕ) :
    rewriteOldRow.output (Input.ofList (putTerm names)) =
      Input.ofList (putTerm (names.map (Nat.pair 0))) := by
  have same (m : Transducer) (t : Input) : indexedOutput 0 m t 0 = m.output t := by
    have size : (indexedOutput 0 m t 0).length = (m.output t).length := by
      simp [indexedOutput,Transducer.output]
    apply Input.eq_of_read size
    intro i
    by_cases hi : i < (m.output t).length
    · have before : i < (indexedOutput 0 m t 0).length := size ▸ hi
      rw [Input.read,dite_eq_left before,Input.read,dite_eq_left hi]
      simp [indexedOutput,Transducer.output,Query.requestAddress]
    · rw [Input.read,dite_eq_right (by rwa [size]),Input.read,dite_eq_right hi]
  rw [← same]
  exact rewriteOldRow_output names

def ordinaryRenamedOldCutTape (degree : ℕ) : Transducer :=
  indexedComp degree rewriteOldRow (ordinaryOldCutTape degree)

theorem ordinaryRenamedOldCutTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (b : Fin ((tapeRelayBanks p).length+1))
    (fits : b.val < ((encode p).bits.length+2)^degree) :
    let cuts := sourceCuts true n (numericSeedBanks (tapeRelayBanks p))
    indexedOutput degree (ordinaryRenamedOldCutTape degree) (Input.ofList (encode p).bits) b.val =
      Input.ofList (putTerm ((cuts[b.val]'(by
        dsimp only [cuts]
        simpa only [sourceCuts_length,numericSeedBanks,List.length_map,Bool.toNat_true] using b.isLt)).map
          (Nat.pair 0))) := by
  dsimp only
  rw [ordinaryRenamedOldCutTape,indexedComp_output _ _ _ _ _ fits,
    ordinaryOldCutTape_output p ordinary degree b fits,rewriteOldRow_run]

end DepthReduction.Uniform.TerminalOrdinaryElimination
