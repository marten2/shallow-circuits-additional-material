module

public import DepthReduction.Uniform.TerminalMergeSecondFactorReceiver
public import DepthReduction.Uniform.TerminalMergeSecondFactorChart
public import DepthReduction.Uniform.TerminalMergeBanksRouting

/-! # Name the physical inputs of an inner switch -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalMergeReceiver
  TerminalSeedSerialize

def copiedSwitchQuery (pair receiver wire : Query) : Query :=
  pairQuery (smallQuery 3) (pairQuery (pairQuery pair wire) receiver)

def directSwitchQuery (pair wire : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair wire)

def dataPositionQuery (pair wire : Query) : Query :=
  let two := Query.reindex twoSidedQuery (clockWireAddress pair wire)
  let prev := Query.arithAt .sub pair (smallQuery 1)
  chooseQuery two (directSwitchQuery prev (pairQuery (smallQuery 2) wire))
    (pairQuery (smallQuery 0) wire)

theorem twoSidedField_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (J : Fin (nPairs c)) (a : c.Register)
    (pair wire : Query) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : pair.eval t i = J.val) (wVal : wire.eval t i = name a.val) :
    (Query.reindex twoSidedQuery (clockWireAddress pair wire)).eval t i = (isTwoSided c J a.val).toNat := by
  have h := (pairFieldQueries_eval cuts (encodedBanks c name) J.val (name a.val)
    (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a)).2.1
  have cut (k : ℕ) : rawCut cuts k (name a.val) = c.cut k a.val := table k a
  rw [Query.eval,clockWireAddress_eval,jVal,wVal]
  change twoSidedQuery.eval t (mergePosition t J.val (name a.val)) = _
  rw [raw,h]
  simp only [rawTwoSided,cut,rawUse_encoded c name inj,isTwoSided]

theorem dataPositionName (c : ActiveChain) (old : c.Register → ℕ) (J : Fin (nPairs c))
    (a : ActiveY c J) :
    factorSymbolicName old (dataPosN c J J.isLt a) =
      if isTwoSided c J a.val.val then Nat.pair 1 (Nat.pair (J.val-1) (Nat.pair 2 (old a.val)))
      else Nat.pair 0 (old a.val) := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => rfl
  | succ j =>
    change factorSymbolicName old (dataPosN c (j+1) hj a) =
      if isTwoSided c (j+1) a.val.val = true then Nat.pair 1 (Nat.pair (j+1-1) (Nat.pair 2 (old a.val)))
      else Nat.pair 0 (old a.val)
    change factorSymbolicName old
      (if h : isTwoSided c (j+1) a.val.val = true then
        .wire ⟨⟨j,by omega⟩,⟨PairWire.work (P := pairData c j) (prevY a h),rfl⟩⟩
      else .old a.val) = _
    by_cases two : isTwoSided c (j+1) a.val.val = true
    · rw [dite_eq_left two,ite_eq_left two]
      rfl
    · rw [dite_eq_right two,ite_eq_right two]
      rfl

theorem dataPositionQuery_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (J : Fin (nPairs c)) (a : ActiveY c J)
    (pair wire : Query) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : pair.eval t i = J.val) (wVal : wire.eval t i = name a.val.val) :
    (dataPositionQuery pair wire).eval t i =
      factorSymbolicName (fun b : c.Register => name b.val) (dataPosN c J J.isLt a) := by
  let two := Query.reindex twoSidedQuery (clockWireAddress pair wire)
  have h : two.eval t i = (isTwoSided c J a.val.val).toNat :=
    twoSidedField_eval c name inj cuts table J a.val pair wire t i raw jVal wVal
  change (chooseQuery two
    (directSwitchQuery (.arithAt .sub pair (smallQuery 1)) (pairQuery (smallQuery 2) wire))
    (pairQuery (smallQuery 0) wire)).eval t i = _
  rw [chooseQuery_eval _ _ _ _ _ (h ▸ Bool.toNat_le _),h,dataPositionName]
  cases isTwoSided c J a.val.val <;>
    simp [directSwitchQuery,pairQuery_eval,Query.eval,Arith.eval,smallQuery_eval,jVal,wVal]

theorem recvOr_data_eq (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c) (a : ActiveY c J) :
    recvOr c J d (.data a) = dataPosN c J J.isLt a := rfl

def portPositionQuery (pair wire : Query) : Query :=
  directSwitchQuery pair (pairQuery (smallQuery 1) wire)

theorem portPositionQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (d : Receiver c) (pair wire : Query)
    (t : Input) (i : ℕ) (jVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (portPositionQuery pair wire).eval t i = factorSymbolicName old (recvOr c J d (.port a)) := by
  simp only [portPositionQuery,directSwitchQuery,pairQuery_eval,smallQuery_eval,jVal,wVal]
  rfl

def prePositionQuery (pair receiver wire : Query) : Query :=
  copiedSwitchQuery pair receiver (pairQuery (smallQuery 3) wire)

theorem prePositionQuery_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : {a : ActiveY c J // (pairData c J).side a = .y1}) (d : Receiver c)
    (pair receiver wire : Query) (t : Input) (i : ℕ)
    (jVal : pair.eval t i = J.val) (dVal : receiver.eval t i = receiverName old d)
    (wVal : wire.eval t i = old a.val.val) :
    (prePositionQuery pair receiver wire).eval t i = factorSymbolicName old (recvOr c J d (.pre a)) := by
  simp only [prePositionQuery,copiedSwitchQuery,pairQuery_eval,smallQuery_eval,jVal,dVal,wVal]
  rfl

def switchLabelQuery (pair receiver wire : Query) : Query :=
  chooseQuery (firstLabelRouteQuery pair wire)
    (copiedSwitchQuery pair receiver (pairQuery (smallQuery 4) wire))
    (portPositionQuery pair wire)

theorem switchLabelQuery_eval (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (J : Fin (nPairs c))
    (a : (pairData c J).T1) (p : Fin ((pairData c J).k1 a)) (d : Receiver c)
    (pair receiver wire : Query) (t : Input) (i : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (jVal : pair.eval t i = J.val)
    (dVal : receiver.eval t i = receiverName (fun b : c.Register => name b.val) d)
    (wVal : wire.eval t i = name ((pairData c J).wire1 a p).val.val) :
    (switchLabelQuery pair receiver wire).eval t i =
      factorSymbolicName (fun b : c.Register => name b.val) (recvOr c J d ((pairData c J).labelLit1 a p)) := by
  have flag := firstLabelRouteQuery_eval c name cuts table J ((pairData c J).wire1 a p)
    pair wire i t raw jVal wVal
  unfold switchLabelQuery
  rw [chooseQuery_eval _ _ _ _ _ (flag ▸ Bool.toNat_le _), flag]
  by_cases lab : (pairData c J).side ((pairData c J).wire1 a p) = .y0
  · rw [decide_eq_true lab]
    change (copiedSwitchQuery pair receiver (pairQuery (smallQuery 4) wire)).eval t i = _
    have label : (pairData c J).labelLit1 a p = .lab ⟨_,lab⟩ := by
      unfold labelLit1
      split
      · rfl
      · rename_i bad
        exact (bad lab).elim
    rw [label]
    simp only [copiedSwitchQuery,pairQuery_eval,smallQuery_eval,jVal,dVal,wVal]
    rfl
  · rw [decide_eq_false lab]
    change (portPositionQuery pair wire).eval t i = _
    have label : (pairData c J).labelLit1 a p = .port ((pairData c J).wire1 a p) := by
      unfold labelLit1
      split
      · rename_i bad
        exact (lab bad).elim
      · rfl
    rw [label]
    exact portPositionQuery_eval c (fun b => name b.val) J _ d pair wire t i jVal wVal

def switchOuter1Query (pair receiver mono subset coordinate : Query) : Query :=
  copiedSwitchQuery pair receiver (pairQuery (smallQuery 5) (pairQuery mono (pairQuery subset coordinate)))

theorem switchOuter1Query_eval (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : (pairData c J).T1) (T : CatalystSplitting.Subsets ((pairData c J).k1 a))
    (u : ZMod (2^((pairData c J).k1 a))) (d : Receiver c)
    (pair receiver mono subset coordinate : Query) (t : Input) (i : ℕ)
    (jVal : pair.eval t i = J.val) (dVal : receiver.eval t i = receiverName old d)
    (mVal : mono.eval t i = a.val.val) (sVal : subset.eval t i = subsetName T) (uVal : coordinate.eval t i = u.val) :
    (switchOuter1Query pair receiver mono subset coordinate).eval t i =
      factorSymbolicName old (recvOr c J d ((pairData c J).k1coord a T u)) := by
  simp only [switchOuter1Query,copiedSwitchQuery,pairQuery_eval,smallQuery_eval,jVal,dVal,mVal,sVal,uVal]
  rfl

end DepthReduction.Uniform.TerminalMergeSchedule
