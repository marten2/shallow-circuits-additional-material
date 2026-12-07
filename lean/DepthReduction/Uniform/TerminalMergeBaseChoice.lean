module

public import DepthReduction.Uniform.TerminalMergeBase

/-! # Dispatch on the actual raw operand's tick count -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalSerializedChain TerminalNamedCut

/-- Select both output queries by a single test of the read-only input.
The output-position request never changes the selected branch. -/
@[no_expose] def chooseTape (test : Query) (yes no : Transducer) : Transducer :=
  let check := Query.reindex test (smallQuery 0)
  ⟨chooseQuery check yes.lengthQuery no.lengthQuery,chooseQuery check yes.bitQuery no.bitQuery⟩

theorem chooseTape_output (test : Query) (yes no : Transducer) (t : Input)
    (flag : test.eval t 0 ≤ 1) :
    (chooseTape test yes no).output t =
      if test.eval t 0 = 1 then yes.output t else no.output t := by
  let check := Query.reindex test (smallQuery 0)
  have checkAt (i : ℕ) : check.eval t i = test.eval t 0 := by
    change test.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  have bounded (i : ℕ) : check.eval t i ≤ 1 := (checkAt i).trans_le flag
  have length : (chooseTape test yes no).lengthQuery.eval t 0 =
      if test.eval t 0 = 1 then yes.lengthQuery.eval t 0 else no.lengthQuery.eval t 0 := by
    change (chooseQuery check yes.lengthQuery no.lengthQuery).eval t 0 = _
    rw [chooseQuery_eval _ _ _ _ _ (bounded 0),checkAt]
  have bit (i : ℕ) : (chooseTape test yes no).bitQuery.eval t i =
      if test.eval t 0 = 1 then yes.bitQuery.eval t i else no.bitQuery.eval t i := by
    change (chooseQuery check yes.bitQuery no.bitQuery).eval t i = _
    rw [chooseQuery_eval _ _ _ _ _ (bounded i),checkAt]
  by_cases on : test.eval t 0 = 1
  · rw [ite_eq_left on]
    have same : ((chooseTape test yes no).output t).length = (yes.output t).length :=
      length.trans (ite_eq_left on)
    apply Input.eq_of_read same
    intro i
    by_cases inside : i < (yes.output t).length
    · have fit : i < ((chooseTape test yes no).output t).length := same.symm ▸ inside
      rw [Input.read,Input.read,dite_eq_left fit,dite_eq_left inside]
      change ((chooseTape test yes no).bitQuery.eval t i).testBit 0 = (yes.bitQuery.eval t i).testBit 0
      rw [bit,ite_eq_left on]
    · have fit : ¬ i < ((chooseTape test yes no).output t).length := same.symm ▸ inside
      rw [Input.read,Input.read,dite_eq_right fit,dite_eq_right inside]
  · rw [ite_eq_right on]
    have same : ((chooseTape test yes no).output t).length = (no.output t).length :=
      length.trans (ite_eq_right on)
    apply Input.eq_of_read same
    intro i
    by_cases inside : i < (no.output t).length
    · have fit : i < ((chooseTape test yes no).output t).length := same.symm ▸ inside
      rw [Input.read,Input.read,dite_eq_left fit,dite_eq_left inside]
      change ((chooseTape test yes no).bitQuery.eval t i).testBit 0 = (no.bitQuery.eval t i).testBit 0
      rw [bit,ite_eq_right on]
    · have fit : ¬ i < ((chooseTape test yes no).output t).length := same.symm ▸ inside
      rw [Input.read,Input.read,dite_eq_right fit,dite_eq_right inside]

/-- The outer record count includes one cut table, so its values below
six are exactly the terminal regime of at most four bank ticks. -/
@[no_expose] def rawTerminalTest : Query := lessQuery logicalWidthQuery (smallQuery 6)

theorem rawTerminalTest_eval (cuts : List (List ℕ)) (banks : NamedBanks) :
    rawTerminalTest.eval (mergeTape cuts banks) 0 = (decide (banks.length ≤ 4)).toNat := by
  have count : logicalWidthQuery.eval (mergeTape cuts banks) 0 = banks.length+1 := by
    exact readFirstUnary _ _
  rw [rawTerminalTest,lessQuery_eval,count,smallQuery_eval]
  have sel : banks.length + 1 < 6 ↔ banks.length ≤ 4 := by omega
  simp only [sel]

/-- On larger raw operands, delegate to the supplied recursive-stage
machine. The test itself needs no extra tape fields. -/
@[no_expose] def rawTerminalOrMerge (oldWidth : Query) (stage : Transducer) : Transducer :=
  chooseTape rawTerminalTest (rawNativeTerminal oldWidth) stage

theorem rawTerminalOrMerge_output (oldWidth : Query) (stage : Transducer)
    (cuts : List (List ℕ)) (banks : NamedBanks) :
    let t := mergeTape cuts banks
    (rawTerminalOrMerge oldWidth stage).output t =
      if banks.length ≤ 4 then (rawNativeTerminal oldWidth).output t else stage.output t := by
  let t := mergeTape cuts banks
  have test := rawTerminalTest_eval cuts banks
  have fit : rawTerminalTest.eval t 0 ≤ 1 := test.trans_le (Bool.toNat_le _)
  change (rawTerminalOrMerge oldWidth stage).output t = _
  rw [rawTerminalOrMerge,chooseTape_output _ _ _ _ fit,test]
  by_cases len : banks.length ≤ 4 <;> simp [len,t]

end DepthReduction.Uniform.TerminalMergeReceiver
