module

public import DepthReduction.Uniform.TerminalMergeAllocationSum
public import DepthReduction.Uniform.TerminalMergeFreshSources

/-! # Check an arbitrary position descriptor against the emitted banks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  ShorProductCoefficientStream ShorProductExtensionPacking

set_option backward.isDefEq.respectTransparency false

/-- Decide membership of an addressed descriptor in the emitted literal
stream. The match count includes repeated reads and tests for positivity. -/
@[no_expose] def mergeNameOccursQuery (k : ℕ) (banks : Transducer) (target : Query) : Query :=
  let count := mergeNameCount banks
  let want := Query.reindex target (packedRequest k count.outputDegree)
  lessQuery (smallQuery 0) (indexedAllocationSum k count (eqQuery (mergeNameAt k banks) want))

theorem mergeNameOccursQuery_eval (k : ℕ) (banks : Transducer) (target : Query)
    (t : Input) (actual : NamedBanks) (bankExact : banks.output t = nestedNameTape actual)
    (r : ℕ) (room : r < (t.length+2)^k) :
    (mergeNameOccursQuery k banks target).eval t r =
      (decide (target.eval t r ∈ flatNames actual)).toNat := by
  let names := flatNames actual
  let count := mergeNameCount banks
  let want := Query.reindex target (packedRequest k count.outputDegree)
  let test := eqQuery (mergeNameAt k banks) want
  let key := target.eval t r
  have size := mergeNameCount_eval banks t actual bankExact r
  have tally : (indexedAllocationSum k count test).eval t r =
      ∑ j : Fin names.length, (decide (names.get j = key)).toNat := by
    rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have fits : j.val < (t.length+2)^count.outputDegree := j.isLt.trans (size ▸ count.eval_lt t r)
    rw [eqQuery_eval,mergeNameAt_eval k banks t actual bankExact r j.val room j.isLt]
    change (decide (names.get j = target.eval t ((packedRequest k count.outputDegree).eval t
      (addressOf t count.outputDegree r j.val)))).toNat = _
    rw [(packedSplit_eval k count.outputDegree t r j.val room fits).1]
  change (lessQuery (smallQuery 0) (indexedAllocationSum k count test)).eval t r = _
  rw [lessQuery_eval,smallQuery_eval,tally]
  by_cases mem : key ∈ names
  · obtain ⟨j,hj⟩ := List.get_of_mem mem
    have bound := Finset.single_le_sum (f := fun j : Fin names.length => (decide (names.get j = key)).toNat)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ j)
    have one : (decide (names.get j = key)).toNat = 1 := by rw [decide_eq_true hj]; rfl
    rw [one] at bound
    rw [decide_eq_true (show 0 < ∑ j : Fin names.length, (decide (names.get j = key)).toNat from bound),
      decide_eq_true mem]
  · have zero : ∑ j : Fin names.length, (decide (names.get j = key)).toNat = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have ne : names.get j ≠ key := fun eq => mem (eq ▸ List.get_mem names j)
      rw [decide_eq_false ne]
      rfl
    rw [zero,decide_eq_false mem]
    rfl

end DepthReduction.Uniform.TerminalMergeReceiver
