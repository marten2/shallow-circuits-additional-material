module

public import DepthReduction.Uniform.TerminalMergeSecondSchedule

/-! # Count selected second-stage literal occurrences on the source tape

Equal names are counted separately at each selected literal position.
The original pair-cut tests give the two native multiplicities used
by the second-stage inner factors. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalSeedSerialize

def sumQueries (f : ℕ → Query) : ℕ → Query
  | 0 => smallQuery 0
  | n+1 => .arithAt .add (sumQueries f n) (f n)

theorem sumQueries_eval (f : ℕ → Query) (n : ℕ) (t : Input) (i : ℕ) :
    (sumQueries f n).eval t i = ∑ j ∈ Finset.range n, (f j).eval t i := by
  induction n with
  | zero => simp [sumQueries]
  | succ n ih => simp only [sumQueries,Query.eval,Arith.eval,ih,Finset.sum_range_succ]

private theorem paddedIndicatorSum (n b : ℕ) (p : Fin n → Prop) [DecidablePred p] (h : n ≤ b) :
    (∑ i ∈ Finset.range b, if hi : i < n then (if p ⟨i,hi⟩ then 1 else 0) else 0 : ℕ) =
      (Finset.univ.filter p).card := by
  let f := fun i => if hi : i < n then (if p ⟨i,hi⟩ then (1:ℕ) else 0) else 0
  change (∑ i ∈ Finset.range b, f i) = _
  have same : (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range b, f i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr h)
    intro j _ outside
    have bad : ¬ j < n := fun hj => outside (Finset.mem_range.mpr hj)
    simp [f,bad]
  rw [← same,← Fin.sum_univ_eq_sum_range]
  rw [Finset.card_eq_sum_ite (Finset.filter_subset p (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl
  intro j _
  simp [f,Finset.mem_filter]

private def rightMatches (bound degree : ℕ) (pair mono subset target : Query) (j : ℕ) : Query :=
  let pos := smallQuery j
  andQuery (maskBitQuery bound subset pos) (eqQuery (secondMergeLiteralQuery degree pair mono pos) target)

@[no_expose] def rightOccurrencesQuery (bound degree : ℕ) (pair mono subset target : Query) : Query :=
  sumQueries (rightMatches bound degree pair mono subset target) bound

theorem rightOccurrencesQuery_source (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val) :
    (rightOccurrencesQuery bound degree pair mono subset target).eval t i =
      (S.val.filter fun j => (pairData c J).wire2 m j = a).card := by
  let n := (pairData c J).k2 m
  let p : Fin n → Prop := fun j => j ∈ S.val ∧ (pairData c J).wire2 m j = a
  have filter : Finset.univ.filter p = S.val.filter (fun j => (pairData c J).wire2 m j = a) := by
    ext j
    simp [p]
  rw [rightOccurrencesQuery,sumQueries_eval,← filter,← paddedIndicatorSum n bound p boundArity]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  by_cases inside : j < n
  · let pos : Fin n := ⟨j,inside⟩
    have source := secondMergeLiteralQuery_source degree pair mono (smallQuery j) c name cuts hd hro
      J m pos t i raw room jVal mVal (smallQuery_eval _ _ _)
    have equalName : (eqQuery (secondMergeLiteralQuery degree pair mono (smallQuery j)) target).eval t i =
        (decide ((pairData c J).wire2 m pos = a)).toNat := by
      simp only [eqQuery_eval,source,aVal,inj.eq_iff,Subtype.ext_iff]
    have bit := maskBitQuery_subset_eval bound subset (smallQuery j) t i S pos sVal
      (smallQuery_eval _ _ _) h.le
    unfold rightMatches
    rw [andQuery_eval bit equalName, dite_eq_left inside]
    by_cases h₁ : pos ∈ S.val <;> by_cases h₂ : (pairData c J).wire2 m pos = a <;>
      simp [p,pos,h₁,h₂]
  · have off : (subsetName S).testBit j = false := Nat.testBit_lt_two_pow
      ((subsetName_lt S).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
    have bit : (maskBitQuery bound subset (smallQuery j)).eval t i = 0 := by
      rw [maskBitQuery_eval _ _ _ _ _ (by simpa using h.le),sVal,smallQuery_eval,off]
      rfl
    rw [dite_eq_right inside]
    change (maskBitQuery bound subset (smallQuery j)).eval t i *
      (eqQuery (secondMergeLiteralQuery degree pair mono (smallQuery j)) target).eval t i = _
    rw [bit,Nat.zero_mul]

private def middleCutQuery (j w : Query) : Query :=
  .reindex (atPairRow true false 1) (clockWireAddress j w)

private theorem middleCutQuery_eval (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (j w : Query) (p : ℕ)
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : j.eval t p = J.val) (wVal : w.eval t p = name a.val.val) :
    (middleCutQuery j w).eval t p = (c.cut (2*J.val+1) a.val.val).toNat := by
  have value := atPairRow_eval cuts (encodedBanks c name) true false 1 J.val (name a.val.val)
    (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a.val) (by decide)
  rw [middleCutQuery,Query.eval,clockWireAddress_eval,jVal,wVal]
  change (atPairRow true false 1).eval t (mergePosition t J.val (name a.val.val)) = _
  rw [raw,value,show pairRowIndex false 1 J.val = 2*J.val+1 from by simp [pairRowIndex],
    table _ a.val]
  rfl

/-- Choose the Y₁ side (false) or Y₂ side (true) from the raw cut rows. -/
@[no_expose] def secondSideQuery (y2 : Bool) (j w : Query) : Query :=
  andQuery (notQuery (firstLabelRouteQuery j w))
    (if y2 then notQuery (middleCutQuery j w) else middleCutQuery j w)

theorem secondSideQuery_eval (y2 : Bool) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (j w : Query) (p : ℕ)
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : j.eval t p = J.val) (wVal : w.eval t p = name a.val.val) :
    (secondSideQuery y2 j w).eval t p = (decide (ySide c J a = if y2 then .y2 else .y1)).toNat := by
  have left := firstLabelRouteQuery_eval c name cuts table J a j w p t raw jVal wVal
  have mid := middleCutQuery_eval c name cuts table J a j w p t raw jVal wVal
  have leftCut : (firstLabelRouteQuery j w).eval t p = (c.cut (2*J.val) a.val.val).toNat := by
    rw [left]
    simp only [ySide_y0]
    cases c.cut (2*J.val) a.val.val <;> rfl
  cases y2
  · rw [secondSideQuery,ite_eq_right (by decide : false ≠ true),
      andQuery_eval (notQuery_eval leftCut) mid]
    simp only [Bool.false_eq_true,ite_false,ySide_y1]
    cases c.cut (2*J.val) a.val.val <;> cases c.cut (2*J.val+1) a.val.val <;> rfl
  · rw [secondSideQuery,ite_eq_left (by decide : true = true),
      andQuery_eval (notQuery_eval leftCut) (notQuery_eval mid)]
    simp only [ite_true,ySide_y2]
    cases c.cut (2*J.val) a.val.val <;> cases c.cut (2*J.val+1) a.val.val <;> rfl

def nativeMultiplicityQuery (y2 : Bool) (bound degree : ℕ) (pair mono subset target : Query) : Query :=
  .arithAt .mul (secondSideQuery y2 pair target) (rightOccurrencesQuery bound degree pair mono subset target)

theorem nativeMultiplicityQuery_eval (y2 : Bool) (bound degree : ℕ) (pair mono subset target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : ActiveY c J) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundArity : (pairData c J).k2 m ≤ bound)
    (jVal : pair.eval t i = J.val) (mVal : mono.eval t i = m.val.val)
    (sVal : subset.eval t i = subsetName S) (aVal : target.eval t i = name a.val.val) :
    (nativeMultiplicityQuery y2 bound degree pair mono subset target).eval t i =
      if y2 then (pairData c J).s2 m S a else (pairData c J).s1 m S a := by
  let side : Side := if y2 then .y2 else .y1
  have h := rightOccurrencesQuery_source bound degree pair mono subset target c name inj cuts hd hro
    J m S a t i raw room boundArity jVal mVal sVal aVal
  have test := secondSideQuery_eval y2 c name cuts table J a pair target i t raw jVal aVal
  change (secondSideQuery y2 pair target).eval t i *
    (rightOccurrencesQuery bound degree pair mono subset target).eval t i = _
  rw [h,test]
  change (decide ((pairData c J).side a = side)).toNat * _ = _
  have splitCount :
    (S.val.filter (fun p => (pairData c J).side ((pairData c J).wire2 m p) = side ∧
      (pairData c J).wire2 m p = a)).card =
      (decide ((pairData c J).side a = side)).toNat *
        (S.val.filter fun p => (pairData c J).wire2 m p = a).card := by
    by_cases yes : (pairData c J).side a = side
    · have filters : S.val.filter (fun p => (pairData c J).side ((pairData c J).wire2 m p) = side ∧
          (pairData c J).wire2 m p = a) = S.val.filter (fun p => (pairData c J).wire2 m p = a) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm,_,hw⟩
          exact ⟨hm,hw⟩
        · rintro ⟨hm,hw⟩
          exact ⟨hm,by rw [hw]; exact yes,hw⟩
      rw [filters]
      have yes' : ySide c J a = side := yes
      simp [yes']
    · have empty : S.val.filter (fun p => (pairData c J).side ((pairData c J).wire2 m p) = side ∧
          (pairData c J).wire2 m p = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨_,hs,eq⟩ := Finset.mem_filter.mp h
        rw [eq] at hs
        exact yes hs
      rw [empty]
      simp [yes]
  rw [← splitCount]
  cases y2 <;> rfl

end DepthReduction.Uniform.TerminalMergeSchedule
