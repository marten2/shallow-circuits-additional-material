module

public import DepthReduction.Uniform.TerminalMergeBanksNames
public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # Read label routing and retirement from the raw bank and cut tape

The two fields are recomputed at bounded addresses. Label copies use
the left cut of the pair. Retirement uses the full route tests, including
whether the successor bank reads a two-step output.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalSeedSerialize

def firstLabelRouteQuery (j w : Query) : Query :=
  .reindex (atPairRow true false 0) (clockWireAddress j w)

def firstRetiredRouteQuery (r : Ret) (j w : Query) : Query :=
  .reindex (retiredFieldQuery r) (clockWireAddress j w)

theorem firstLabelRouteQuery_eval (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (j w : Query) (p : ℕ)
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : j.eval t p = J.val) (wVal : w.eval t p = name a.val.val) :
    (firstLabelRouteQuery j w).eval t p = (decide (ySide c J a = .y0)).toNat := by
  have value := atPairRow_eval cuts (encodedBanks c name) true false 0 J.val (name a.val.val)
    (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a.val) (by decide)
  rw [firstLabelRouteQuery, Query.eval,clockWireAddress_eval,jVal,wVal]
  change (atPairRow true false 0).eval t (mergePosition t J.val (name a.val.val)) = _
  rw [raw,value,show pairRowIndex false 0 J.val = 2*J.val from by simp [pairRowIndex],
    table _ a.val]
  simp only [ySide_y0]
  cases c.cut (2*J.val) a.val.val <;> rfl

theorem firstRetiredRouteQuery_eval (c : ActiveChain) (name : c.Name → ℕ)
    (injective : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (r : Ret) (j w : Query) (p : ℕ)
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : j.eval t p = J.val) (wVal : w.eval t p = name a.val.val) :
    (firstRetiredRouteQuery r j w).eval t p = (retActive c J r a).toNat := by
  rw [firstRetiredRouteQuery,Query.eval,clockWireAddress_eval,jVal,wVal]
  change (retiredFieldQuery r).eval t (mergePosition t J.val (name a.val.val)) = _
  rw [raw]
  exact retiredFieldQuery_encoded c name injective cuts table J a r

end DepthReduction.Uniform.TerminalMergeBanks
