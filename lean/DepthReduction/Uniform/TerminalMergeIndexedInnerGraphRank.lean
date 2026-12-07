module

public import DepthReduction.Uniform.TerminalMergeInnerGraphRaw

/-! # Count inner graph-edge descriptors at a packed raw source request -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Merge Manuscript.Pair PairData TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Count the actual inner graph edges below the descriptor addr an external
source position. The local pair scan carries that position as a packed
request. -/
@[no_expose] def indexedInnerGraphCountBefore (k bound : ℕ) (target : Query) : Query :=
  let d := mergePairCount.outputDegree
  indexedAllocationSum k mergePairCount (innerPairGraphCountBefore (k+d) bound
    (packedOffset k d) (.reindex target (packedRequest k d)))

theorem indexedInnerGraphCountBefore_eval (k bound : ℕ) (target : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (bounded : DegreeLE c bound) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    (indexedInnerGraphCountBefore k bound target).eval t r =
      ∑ J : Fin (nPairs c), ∑ x : (pairData c J).InnerIdx,
        innerGraphCountSpec c (fun a : c.Register => name a.val) J x (target.eval t r) := by
  let t := mergeTape cuts (encodedBanks c name)
  let d := mergePairCount.outputDegree
  let pair := packedOffset k d
  let focus := Query.reindex target (packedRequest k d)
  let one := innerPairGraphCountBefore (k+d) bound pair focus
  have size : mergePairCount.eval t r = nPairs c := by
    have read : mergePairCount.eval (mergeTape cuts (encodedBanks c name)) 0 = nPairs c := by
      rw [mergePairCount_eval]
      simp [encodedBanks,nPairs]
    exact read
  have room' : r < (t.length+2)^k := room
  change (indexedAllocationSum k mergePairCount one).eval t r = _
  rw [indexedAllocationSum_eval _ _ _ _ _ room,size,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro J _
  let addr := addressOf t d r J.val
  have fit : J.val < (t.length+2)^d := J.isLt.trans (size ▸ mergePairCount.eval_lt t r)
  have both : addr < (t.length+2)^(k+d) := by
    simpa only [addr,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room'] using
      Query.requestAddress_lt (degree := k) (request := r) fit
  have values := packedSplit_eval k d t r J.val room fit
  have v : pair.eval t addr = J.val := values.2
  have f : focus.eval t addr = target.eval t r := by
    change target.eval t ((packedRequest k d).eval t addr) = _
    rw [values.1]
  change one.eval t addr = _
  rw [show one.eval t addr = _ from innerPairGraphCountBefore_eval (k+d) bound pair focus
    c name inj cuts table hd hro J t addr rfl both (Width.k1_le bounded J.val) (Width.k2_le bounded J.val) v,f]

theorem indexedInnerGraphCountBefore_workspace (k bound : ℕ) (target : Query) :
    ∃ C, ∀ n, (indexedInnerGraphCountBefore k bound target).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(indexedInnerGraphCountBefore k bound target).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
