module

public import DepthReduction.Uniform.TerminalMergeRetireRoster
public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Manuscript.MergePassAux0
public import Mathlib.Data.List.Nodup

/-! # Read the active retire mask from literal occurrences -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalNamedCut TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries TerminalMergeSchedule TerminalSerializedChain
  CircuitCode

noncomputable section

open scoped Classical

private def activeRetReadCount (banks : Transducer) : Query :=
  queryThrough logicalWidthQuery (mergeTagNames true 0 banks)

private def activeRetMatched (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let d := (activeRetReadCount banks).outputDegree
  let offsetQuery := packedOffset k d
  let rank := Query.reindex (queryThrough nameRankQuery (mergeTagNames true 0 banks)) offsetQuery
  let name := Query.reindex (queryThrough ordinalField (mergeTagNames true 0 banks))
    (.arithAt .add offsetQuery (smallQuery 1))
  andQuery (eqQuery rank (.reindex target (packedRequest k d))) (eqQuery (firstAt name) (smallQuery 3))

/-- Select an active physical rank if a terminal target occurs at that rank. -/
@[no_expose] def activeRetireAtQuery (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  lessQuery (smallQuery 0) (indexedAllocationSum k (activeRetReadCount banks) (activeRetMatched k banks target))

def retireRankAt (names : List ℕ) (j : ℕ) : Bool :=
  ((names.dedup[j]?).map (hasMergeTag false 3)).getD false

private theorem retireRankAt_true (names : List ℕ) (j : ℕ) :
    retireRankAt names j = true ↔ ∃ i : Fin names.length,
      names.dedup.idxOf (names.get i) = j ∧ hasMergeTag false 3 (names.get i) = true := by
  constructor
  · intro test
    unfold retireRankAt at test
    cases found : names.dedup[j]? with
    | none => simp [found] at test
    | some a =>
      have tag : hasMergeTag false 3 a = true := by simpa [found] using test
      have inside := List.mem_dedup.mp (List.mem_of_getElem? found)
      obtain ⟨i,hi⟩ := List.get_of_mem inside
      obtain ⟨jFit,key⟩ := List.getElem?_eq_some_iff.mp found
      have atRank := List.get_idxOf (List.nodup_dedup names) ⟨j,jFit⟩
      change names.dedup.idxOf names.dedup[j] = j at atRank
      exact ⟨i,by rw [hi,← key]; exact atRank,hi ▸ tag⟩
  · rintro ⟨i,rfl,yes⟩
    rw [retireRankAt,List.getElem?_idxOf (List.mem_dedup.mpr (List.get_mem _ _))]
    exact yes

set_option maxHeartbeats 450000 in
theorem activeRetireAtQuery_eval (k : ℕ) (banks : Transducer) (target : Query)
    (t : Input) (values : NamedBanks) (bankExact : banks.output t = nestedNameTape values)
    (r : ℕ) (room : r < (t.length+2)^k) :
    (activeRetireAtQuery k banks target).eval t r =
      (retireRankAt ((flatNames values).filter (hasMergeTag true 0)) (target.eval t r)).toNat := by
  let names := (flatNames values).filter (hasMergeTag true 0)
  let count := activeRetReadCount banks
  let d := count.outputDegree
  let keep := activeRetMatched k banks target
  let pred := fun j : Fin names.length =>
    (names.dedup.idxOf (names.get j) = target.eval t r ∧ hasMergeTag false 3 (names.get j) = true)
  have tape := mergeTagNames_output true 0 banks t values bankExact
  have size : count.eval t r = names.length := by
    change logicalWidthQuery.eval ((mergeTagNames true 0 banks).output t) r = _
    rw [tape]
    exact readFirstUnary _ _
  have fit (j : Fin names.length) : j.val < (t.length+2)^d := j.isLt.trans (size ▸ count.eval_lt t r)
  have chart (j : Fin names.length) :
      keep.eval t (addressOf t d r j.val) = (decide (pred j)).toNat := by
    let a := addressOf t d r j.val
    let offsetQuery := packedOffset k d
    let rank := Query.reindex (queryThrough nameRankQuery (mergeTagNames true 0 banks)) offsetQuery
    let name := Query.reindex (queryThrough ordinalField (mergeTagNames true 0 banks))
      (.arithAt .add offsetQuery (smallQuery 1))
    obtain ⟨request,pos⟩ := packedSplit_eval k d t r j.val room (fit j)
    have rankVal : rank.eval t a = names.dedup.idxOf (names.get j) := by
      change nameRankQuery.eval ((mergeTagNames true 0 banks).output t) (offsetQuery.eval t a) = _
      rw [tape,show offsetQuery.eval t a = j.val from pos,nameRankQuery_eval names j]
    have nameVal : name.eval t a = names.get j := by
      change ordinalField.eval ((mergeTagNames true 0 banks).output t)
        (offsetQuery.eval t a + (smallQuery 1).eval t a) = _
      rw [tape,show offsetQuery.eval t a = j.val from pos,smallQuery_eval]
      let b : Fin (names.length :: names).length := ⟨j.val+1,by simp [Nat.add_lt_add_right j.isLt 1]⟩
      change ordinalField.eval (Input.ofList ((names.length :: names).flatMap putNat)) b.val = _
      rw [ordinalField_eval]
      rfl
    have ranked : (eqQuery rank (.reindex target (packedRequest k d))).eval t a =
        (decide (names.dedup.idxOf (names.get j) = target.eval t r)).toNat := by
      rw [eqQuery_eval,rankVal]
      change (decide (_ = target.eval t ((packedRequest k d).eval t a))).toNat = _
      rw [request]
    have tagged : (eqQuery (firstAt name) (smallQuery 3)).eval t a = (hasMergeTag false 3 (names.get j)).toNat := by
      simp only [eqQuery_eval,firstAt_eval,nameVal,smallQuery_eval,hasMergeTag,Bool.false_eq_true,ite_false]
    change (andQuery (eqQuery rank (.reindex target (packedRequest k d)))
      (eqQuery (firstAt name) (smallQuery 3))).eval t a = _
    rw [andQuery_eval ranked tagged]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,pred]
  have total : (indexedAllocationSum k count keep).eval t r =
      ∑ j : Fin names.length, (decide (pred j)).toNat := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => chart j
  change (lessQuery (smallQuery 0) (indexedAllocationSum k count keep)).eval t r = _
  rw [lessQuery_eval,smallQuery_eval,total]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,retireRankAt_true]
  constructor
  · intro positive
    by_contra absent
    have no (i : Fin names.length) : (decide (pred i)).toNat = 0 := by
      have deny : ¬ pred i := fun yes => absent ⟨i,yes⟩
      rw [decide_eq_false deny]
      rfl
    simp only [no,Finset.sum_const_zero,Nat.lt_irrefl] at positive
  · rintro ⟨i,yes⟩
    have h := Finset.single_le_sum (f := fun j : Fin names.length => (decide (pred j)).toNat)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [decide_eq_true (show pred i from yes)] at h
    exact h

theorem factorPositionCode_isRet {c : ActiveChain} (old : c.Register → ℕ) (w : Res c) :
    hasMergeTag false 3 (factorPositionCode old (.inr w)) = isRetRes c w := by
  rcases w with p | ⟨p,j⟩ | b | x <;> simp [factorPositionCode,isRetRes,hasMergeTag]

private theorem filterDedup (f : ℕ → Bool) (xs : List ℕ) :
    (xs.filter f).dedup = xs.dedup.filter f := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : f x = true <;> by_cases hx : x ∈ t <;> simp [List.mem_filter,h,hx,ih]

theorem activeRetireCount_eval {c : ActiveChain} (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (banks : Transducer) (t : Input)
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old))) :
    (mergeTagCount false 3 banks).eval t 0 = ((retireRoster rows).filter (isRetRes c)).length := by
  rw [mergeTagCount_eval _ _ banks t _ bankExact]
  let src := flatNames (encodedBanks (factorChildChain rows) (factorPositionCode old))
  let f := hasMergeTag false 3
  have fresh (x : ℕ) : f x = true → hasMergeTag true 0 x = true := by
    simp [f,hasMergeTag]
    omega
  have same : src.filter f = (src.filter (hasMergeTag true 0)).filter f := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : f x = true
    · simp [h,fresh x h]
    · have off : f x = false := Bool.eq_false_iff.mpr h
      simp [off]
  change ((src.filter f).dedup).length = _
  rw [same,filterDedup,retireRoster_codes rows old inj,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  exact factorPositionCode_isRet old w

end

end DepthReduction.Uniform.TerminalMergeReceiver
