module

public import DepthReduction.Uniform.TerminalMergeExtractionRetireScan
public import DepthReduction.Uniform.TerminalMergePortPrepFirst

/-! # Resolve the actual Bell-frame endpoint axes from the source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut TerminalMergeBanks
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem extractionAmbient_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (work : Bool) :
    extractionAmbient s h rows order old inj (.inr (endpointRes s.chain J a work)) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a work)) := by
  let r := endpointRes s.chain J a work
  have off : ¬ (isRetRes s.chain r = true ∧ (Sum.inr r : Pos s.chain) ∉ (mergeChain s.chain).wires) := by
    rw [endpointRes_isRet]
    simp
  have offHead : ¬ (isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows) := by
    rw [resourceRelabel_endpointRes]
    cases work <;> simp [endpointRes,isCutPairHead,PairWire.readSet]
  change finSumFinEquiv (.inr (extractionFreshNumbering h rows order old inj r)) = _
  rw [extractionFreshNumbering,extractionRetireNumbering_fixed _ _ _ _ _ _ off,
    prepHeadNumbering_fixed h rows order old inj r offHead]
  exact cutHeadAmbient_endpoint s h rows order old inj J a work

@[no_expose] def extractionUsesPrevious (pair wire : Query) : Query :=
  .reindex twoSidedQuery (clockWireAddress pair wire)

@[no_expose] def extractionPreviousPair (pair : Query) : Query := .arithAt .sub pair (smallQuery 1)

/-- The Bell bit lives on the previous work wire for a two-sided input and
on the owning pair's work wire for an input coming from the left boundary. -/
@[no_expose] def extractionBetaCode (pair wire : Query) : Query :=
  exteriorWorkCode (chooseQuery (extractionUsesPrevious pair wire) (extractionPreviousPair pair) pair) wire

theorem extractionUsesPrevious_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val.val) :
    (extractionUsesPrevious pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      (isTwoSided c J a.val.val).toNat :=
  twoSidedField_eval c name inj cuts table J a.val pair wire _ i rfl pVal wVal

theorem extractionPreviousPair_eval (pair : Query) (t : Input) (i : ℕ) :
    (extractionPreviousPair pair).eval t i = pair.eval t i - 1 := by
  simp only [extractionPreviousPair,Query.eval,Arith.eval,smallQuery_eval]

theorem extractionBetaCode_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val.val) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun w : c.Register => name w.val
    ∃ (K : Fin (nPairs c)) (b : ActiveY c K),
      betaRes J a = endpointRes c K b true ∧
        (extractionBetaCode pair wire).eval t i = factorPositionCode old (.inr (endpointRes c K b true)) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun w : c.Register => name w.val
  let two := extractionUsesPrevious pair wire
  let host := chooseQuery two (extractionPreviousPair pair) pair
  have read := extractionUsesPrevious_eval pair wire c name inj cuts table J a i pVal wVal
  have pick : host.eval t i = if isTwoSided c J a.val.val then J.val-1 else J.val := by
    change (chooseQuery two (extractionPreviousPair pair) pair).eval t i = _
    rw [chooseQuery_eval _ _ _ _ _ (by rw [read]; exact Bool.toNat_le _),read,extractionPreviousPair_eval,pVal]
    cases isTwoSided c J a.val.val <;> rfl
  change ∃ (K : Fin (nPairs c)) (b : ActiveY c K),
    betaRes J a = endpointRes c K b true ∧
      (exteriorWorkCode host wire).eval t i = factorPositionCode old (.inr (endpointRes c K b true))
  rcases J with ⟨j,hj⟩
  cases j with
  | zero =>
    exact ⟨⟨0,hj⟩,a,rfl,exteriorWorkCode_eval host wire c old ⟨0,hj⟩ a t i pick wVal⟩
  | succ j =>
    by_cases h : isTwoSided c (j+1) a.val.val = true
    · let K : Fin (nPairs c) := ⟨j,by omega⟩
      let b := prevY a h
      have route : betaRes ⟨j+1,hj⟩ a = endpointRes c K b true := by
        unfold betaRes
        dsimp only [Fin.val_mk]
        rw [dataPosN,dite_eq_left h]
        rfl
      have kVal : host.eval t i = K.val := by
        rw [pick]
        change (if isTwoSided c (j+1) a.val.val = true then j+1-1 else j+1) = j
        rw [ite_eq_left h,Nat.add_sub_cancel]
      exact ⟨K,b,route,exteriorWorkCode_eval host wire c old K b t i kVal wVal⟩
    · have route : betaRes ⟨j+1,hj⟩ a = endpointRes c ⟨j+1,hj⟩ a true := by
        unfold betaRes
        dsimp only [Fin.val_mk]
        rw [dataPosN,dite_eq_right h]
        rfl
      have kVal : host.eval t i = j+1 := by
        rw [pick]
        exact ite_eq_right h
      exact ⟨⟨j+1,hj⟩,a,route,exteriorWorkCode_eval host wire c old ⟨j+1,hj⟩ a t i kVal wVal⟩

theorem extractionPrecedingCode_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val.val)
    (two : isTwoSided c J.val a.val.val = true) :
    let t := mergeTape cuts (encodedBanks c name)
    let old := fun w : c.Register => name w.val
    ∃ (K : Fin (nPairs c)) (b : ActiveY c K),
      cInPorts J.val J.isLt a = [endpointRes c K b false] ∧
        (exteriorPortCode (extractionPreviousPair pair) wire).eval t i =
          factorPositionCode old (.inr (endpointRes c K b false)) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun w : c.Register => name w.val
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => contradiction
  | succ j =>
    let K : Fin (nPairs c) := ⟨j,by omega⟩
    let b := prevY a two
    have oldPair : (extractionPreviousPair pair).eval t i = K.val := by
      rw [extractionPreviousPair_eval,pVal]
      exact Nat.add_sub_cancel j 1
    have route : cInPorts (j+1) hj a = [endpointRes c K b false] := by
      rw [cInPorts,dite_eq_left two]
      rfl
    exact ⟨K,b,route,exteriorPortCode_eval _ wire c old K b t i oldPair wVal⟩

theorem extractionPreceding_off {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J)
    (one : isTwoSided c J.val a.val.val = false) : cInPorts J.val J.isLt a = [] := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => rfl
  | succ j => simp [cInPorts,one]

end

end DepthReduction.Uniform.TerminalMergeReceiver
