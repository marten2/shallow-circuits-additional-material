module

public import DepthReduction.Uniform.TerminalMergeSecondMultiplicity

/-! # Cross-bank multiplicity of a first-stage piece in an inner shift -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalSeedSerialize

/-- Sum the right-hand native count once per selected left-hand literal. -/
theorem mult_eq_sum_native (P : PairData) (m : P.T2)
    (S : CatalystSplitting.Subsets (P.k2 m)) (a : P.T1) (T : CatalystSplitting.Subsets (P.k1 a)) :
    P.mult m S a T = ∑ q ∈ T.val, P.s1 m S (P.wire1 a q) := by
  unfold PairData.mult
  rw [Finset.card_eq_sum_ite (Finset.filter_subset _ _), Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [PairData.s1,Finset.card_eq_sum_ite (Finset.filter_subset _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  simp [Finset.mem_filter,Finset.mem_product,hp,hq]

private def oneCross (bound degree : ℕ) (pair left leftSubset right rightSubset : Query)
    (q : ℕ) : Query :=
  let pos := smallQuery q
  let w := mergeLiteralQuery degree pair left pos
  .arithAt .mul (maskBitQuery bound leftSubset pos)
    (nativeMultiplicityQuery false bound degree pair right rightSubset w)

@[no_expose] def crossMultiplicityQuery (bound degree : ℕ) (pair left leftSubset right rightSubset : Query) :
    Query :=
  sumQueries (oneCross bound degree pair left leftSubset right rightSubset) bound

theorem crossMultiplicityQuery_eval (bound degree : ℕ) (pair left leftSubset right rightSubset : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (S : CatalystSplitting.Subsets ((pairData c J).k2 m))
    (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (room : i < (t.length+2)^degree) (boundRight : (pairData c J).k2 m ≤ bound)
    (boundLeft : (pairData c J).k1 a ≤ bound)
    (jVal : pair.eval t i = J.val) (rVal : right.eval t i = m.val.val)
    (sVal : rightSubset.eval t i = subsetName S) (lVal : left.eval t i = a.val.val)
    (tVal : leftSubset.eval t i = subsetName T) :
    (crossMultiplicityQuery bound degree pair left leftSubset right rightSubset).eval t i =
      (pairData c J).mult m S a T := by
  let P := pairData c J
  let k := P.k1 a
  let f := oneCross bound degree pair left leftSubset right rightSubset
  have one (q : Fin k) :
      (f q.val).eval t i = if q ∈ T.val then P.s1 m S (P.wire1 a q) else 0 := by
    let w := mergeLiteralQuery degree pair left (smallQuery q.val)
    have wVal : w.eval t i = name (P.wire1 a q).val.val :=
      mergeLiteralQuery_firstSource_eval degree pair left (smallQuery q.val) c name cuts hd hro J a q
        t i raw room jVal lVal (smallQuery_eval _ _ _)
    have selected := maskBitQuery_subset_eval bound leftSubset (smallQuery q.val) t i T q tVal
      (smallQuery_eval _ _ _) (q.isLt.le.trans boundLeft)
    have native := nativeMultiplicityQuery_eval false bound degree pair right rightSubset w
      c name inj cuts table hd hro J m S (P.wire1 a q) t i raw room boundRight jVal rVal sVal wVal
    change (maskBitQuery bound leftSubset (smallQuery q.val)).eval t i *
      (nativeMultiplicityQuery false bound degree pair right rightSubset w).eval t i = _
    rw [selected,native]
    by_cases h : q ∈ T.val <;> simp [h,P]
  have skip : (∑ q ∈ Finset.range k, (f q).eval t i) =
      ∑ q ∈ Finset.range bound, (f q).eval t i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr boundLeft)
    intro q h absent
    have hq := Finset.mem_range.mp h
    have off : (subsetName T).testBit q = false := Nat.testBit_lt_two_pow
      ((subsetName_lt T).trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_not_gt (fun inside => absent (Finset.mem_range.mpr inside)))))
    have bit : (maskBitQuery bound leftSubset (smallQuery q)).eval t i = 0 := by
      rw [maskBitQuery_eval _ _ _ _ _ (by simpa using hq.le),tVal,smallQuery_eval,off]
      rfl
    change (maskBitQuery bound leftSubset (smallQuery q)).eval t i *
      (nativeMultiplicityQuery false bound degree pair right rightSubset
        (mergeLiteralQuery degree pair left (smallQuery q))).eval t i = _
    rw [bit,Nat.zero_mul]
  rw [crossMultiplicityQuery,sumQueries_eval]
  change (∑ q ∈ Finset.range bound, (f q).eval t i) = P.mult m S a T
  rw [← skip,← Fin.sum_univ_eq_sum_range,mult_eq_sum_native]
  simp_rw [one,← Finset.sum_filter]
  apply Finset.sum_congr
  · ext x
    simp
  · intro q _
    rfl

end DepthReduction.Uniform.TerminalMergeSchedule
