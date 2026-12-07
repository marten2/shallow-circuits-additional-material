module

public import DepthReduction.Uniform.TerminalMergeChildElimination
public import DepthReduction.Uniform.TerminalMergeAllocationSum

/-! # Resolve an exterior wire's name from its compact physical rank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode Manuscript TerminalInput TerminalMergeRecords TerminalNameFlatten TerminalNameRank
  TerminalNamedCut TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalSourceNamedFrame
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Read the old banks after the leading cut table without altering
literal order or eliminating repeated names. -/
def exteriorInputBanks : Transducer :=
  let count := TerminalMergeChildElimination.count
  indexedRecordList count (TerminalMergeChildElimination.bankTape count.outputDegree
    (positionQuery count.outputDegree))

theorem exteriorInputBanks_output (cuts : List (List ℕ)) (banks : NamedBanks) :
    exteriorInputBanks.output (mergeTape cuts banks) = nestedNameTape banks := by
  let t := mergeTape cuts banks
  let count := TerminalMergeChildElimination.count
  let d := count.outputDegree
  have size := TerminalMergeChildElimination.count_eval cuts banks
  have one (i : ℕ) (live : i < banks.length) :
      (indexedOutput d (TerminalMergeChildElimination.bankTape d (positionQuery d)) t i).toList =
        putBank banks[i] := by
    have room : i < (t.length+2)^d := live.trans (size ▸ count.eval_lt t 0)
    rw [TerminalMergeChildElimination.bankTape_output _ _ _ _ _ i room (positionQuery_eval _ _ _ room),
      List.getElem?_eq_getElem live,Option.map_some,Option.getD_some,Input.toList_ofList]
  rw [exteriorInputBanks,indexedRecordList_output,size]
  conv_rhs => unfold nestedNameTape
  simp only [putList]
  apply congrArg (fun bits => Input.ofList (putNat banks.length ++ bits))
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_range]
  exact one j (by simpa only [List.length_map] using hj')

private def namesCount (stream : Transducer) : Query := queryThrough logicalWidthQuery stream

private def compactRankMatch (k : ℕ) (stream : Transducer) (target : Query) : Query :=
  let d := (namesCount stream).outputDegree
  eqQuery (.reindex (queryThrough nameRankQuery stream) (packedOffset k d))
    (.reindex target (packedRequest k d))

private def compactRankNameAt (k : ℕ) (stream : Transducer) : Query :=
  .reindex (queryThrough ordinalField stream)
    (.arithAt .add (packedOffset k (namesCount stream).outputDegree) (smallQuery 1))

/-- Scan the emitted list for the requested rank. Every matching
occurrence has the same name, even when the name occurs many times. -/
@[no_expose] def compactRankNameQuery (k : ℕ) (stream : Transducer) (target : Query) : Query :=
  let count := namesCount stream
  let matchRank := compactRankMatch k stream target
  .arithAt .div (indexedAllocationSum k count (.arithAt .mul matchRank (compactRankNameAt k stream)))
    (indexedAllocationSum k count matchRank)

set_option maxHeartbeats 450000 in
theorem compactRankNameQuery_eval (k : ℕ) (stream : Transducer) (target : Query)
    (t : Input) (r : ℕ) (room : r < (t.length+2)^k) (names : List ℕ)
    (tape : stream.output t = nameTape names) (i : Fin names.dedup.length)
    (rank : target.eval t r = i.val) :
    (compactRankNameQuery k stream target).eval t r = names.dedup[i.val] := by
  let count := namesCount stream
  let d := count.outputDegree
  let keepRank := compactRankMatch k stream target
  let value := compactRankNameAt k stream
  let wanted := names.dedup[i.val]
  let hit (j : Fin names.length) := (decide (names[j.val] = wanted)).toNat
  have size : count.eval t r = names.length := by
    change logicalWidthQuery.eval (stream.output t) r = _
    rw [tape]
    exact readFirstUnary _ _
  have get (j : Fin names.length) : (names.dedup.idxOf names[j.val] = i.val) ↔ names[j.val] = wanted := by
    constructor
    · intro same
      have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem
        (List.mem_dedup.mpr (List.getElem_mem j.isLt)))
      simpa only [wanted,same] using h.symm
    · intro same
      rw [same]
      exact (List.nodup_dedup _).idxOf_getElem _ i.isLt
  have bound (j : Fin names.length) : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
  have field (j : Fin names.length) : keepRank.eval t (addressOf t d r j.val) = hit j := by
    obtain ⟨parent,slot⟩ := packedSplit_eval k d t r j.val room (bound j)
    dsimp only [keepRank,compactRankMatch]
    rw [eqQuery_eval]
    change (decide (nameRankQuery.eval (stream.output t)
      ((packedOffset k d).eval t (addressOf t d r j.val)) =
      target.eval t ((packedRequest k d).eval t (addressOf t d r j.val)))).toNat = _
    rw [slot,parent,rank,tape,nameRankQuery_eval names j]
    exact congrArg Bool.toNat (decide_eq_decide.mpr (get j))
  have each (j : Fin names.length) : value.eval t (addressOf t d r j.val) = names[j.val] := by
    obtain ⟨_,slot⟩ := packedSplit_eval k d t r j.val room (bound j)
    change ordinalField.eval (stream.output t)
      ((packedOffset k d).eval t (addressOf t d r j.val)+(smallQuery 1).eval t _) = _
    rw [slot,tape,smallQuery_eval]
    let p : Fin (names.length :: names).length := ⟨j.val+1,by simp [Nat.add_lt_add_right j.isLt 1]⟩
    change ordinalField.eval (Input.ofList ((names.length::names).flatMap putNat)) p.val = _
    rw [ordinalField_eval]
    rfl
  have numerator : (indexedAllocationSum k count (.arithAt .mul keepRank value)).eval t r =
      ∑ j : Fin names.length, hit j * wanted := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    change keepRank.eval t (addressOf t d r j.val)*value.eval t (addressOf t d r j.val) = _
    rw [field j,each j]
    by_cases same : names[j.val] = wanted <;> simp [same,hit]
  have denominator : (indexedAllocationSum k count keepRank).eval t r = ∑ j : Fin names.length, hit j := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => field j
  have positive : 0 < ∑ j : Fin names.length, hit j := by
    obtain ⟨j,hj⟩ := List.get_of_mem (List.mem_dedup.mp (List.getElem_mem i.isLt))
    have yes : hit j = 1 := by
      change (decide (names[j.val] = wanted)).toNat = 1
      simp only [show names[j.val] = wanted from hj,decide_true,Bool.toNat_true]
    have lower := Finset.single_le_sum (f := hit) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [yes] at lower
    exact lower
  change (indexedAllocationSum k count (.arithAt .mul keepRank value)).eval t r /
    (indexedAllocationSum k count keepRank).eval t r = wanted
  rw [numerator,denominator,← Finset.sum_mul,Nat.mul_div_cancel_left _ positive]

/-- The compact old-wire names agree with the incoming physical chart. -/
theorem compactRankOldName_eval (k : ℕ) (target : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (i : Fin (activeNames c).length) (rank : target.eval (mergeTape cuts (encodedBanks c name)) r = i.val) :
    (compactRankNameQuery k (flattenNameTape.comp exteriorInputBanks) target).eval
      (mergeTape cuts (encodedBanks c name)) r = name ((activeDepthLayout c).symm i).val := by
  let ns := flatNames (encodedBanks c name)
  have stream : (flattenNameTape.comp exteriorInputBanks).output (mergeTape cuts (encodedBanks c name)) =
      nameTape ns := by
    rw [Transducer.comp_output,exteriorInputBanks_output,flattenNameTape_run]
  have order : ns.dedup = (activeNames c).map name := by
    rw [show ns = flatNames (encodedBanks c name) from rfl,flatNames_encodedBanks,
      List.dedup_map_of_injective inj]
    rfl
  have live : i.val < ns.dedup.length := by rw [order,List.length_map]; exact i.isLt
  rw [compactRankNameQuery_eval k _ target _ r room ns stream ⟨i.val,live⟩ rank]
  simp only [order,List.getElem_map,activeDepthLayout_symm,List.get_eq_getElem]

def exteriorOldNames : Transducer := flattenNameTape.comp exteriorInputBanks

def exteriorOldCount : Query := queryThrough nameCountQuery exteriorOldNames

theorem exteriorOldCount_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) :
    exteriorOldCount.eval (mergeTape cuts (encodedBanks c name)) 0 = (activeNames c).length := by
  change nameCountQuery.eval (exteriorOldNames.output (mergeTape cuts (encodedBanks c name))) 0 = _
  rw [exteriorOldNames,Transducer.comp_output,exteriorInputBanks_output,flattenNameTape_run,nameCountQuery_eval,
    flatNames_encodedBanks,List.dedup_map_of_injective inj,List.length_map]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
