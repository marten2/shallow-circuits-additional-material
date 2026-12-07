module

public import DepthReduction.Uniform.TerminalMergeExteriorNames
public import DepthReduction.Uniform.TerminalMergeSecondSwitchRouting
public import DepthReduction.Uniform.TerminalMergeRetiredRecord

/-! # Source predicates for exterior Hadamards on fresh wire names -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeBanks TerminalSeedSerialize
  TerminalMergeSchedule TerminalNameFlatten PairingQueries ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The factor-coded work wire of a source pair and source literal name. -/
def exteriorWorkCode (pair wire : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair (pairQuery (smallQuery 2) wire))

/-- The factor-coded Bell port of a source pair and source literal name. -/
def exteriorPortCode (pair wire : Query) : Query :=
  pairQuery (smallQuery 1) (pairQuery pair (pairQuery (smallQuery 1) wire))

theorem exteriorWorkCode_eval (pair wire : Query) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (t : Input) (i : ℕ)
    (pVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (exteriorWorkCode pair wire).eval t i = factorPositionCode old (workPos J a) := by
  simp only [exteriorWorkCode,pairQuery_eval,smallQuery_eval,pVal,wVal]
  rfl

theorem exteriorPortCode_eval (pair wire : Query) (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) (t : Input) (i : ℕ)
    (pVal : pair.eval t i = J.val) (wVal : wire.eval t i = old a.val) :
    (exteriorPortCode pair wire).eval t i = factorPositionCode old (portPos J a) := by
  simp only [exteriorPortCode,pairQuery_eval,smallQuery_eval,pVal,wVal]
  rfl

/-- Cut-but-unused positions are identified by their physical factor tag. -/
def exteriorCutCode (code : Query) : Query :=
  let tag := firstAt code
  let pairKind := firstAt (secondAt (secondAt code))
  orQuery (orQuery (eqQuery tag (smallQuery 2)) (eqQuery tag (smallQuery 3)))
    (andQuery (eqQuery tag (smallQuery 1)) (lessQuery (smallQuery 2) pairKind))

private theorem cutWireTag {P : PairData} (old : P.Y → ℕ) (w : PairWire P) :
    (decide (2 < (Nat.unpair (factorWireName old w)).1)).toNat = w.readSet.toNat := by
  cases w <;> simp [factorWireName,pairWireName,PairWire.readSet]

theorem exteriorCutCode_eval {c : ActiveChain} (old : c.Register → ℕ) (code : Query)
    (w : Res c) (t : Input) (i : ℕ) (value : code.eval t i = factorPositionCode old (.inr w)) :
    (exteriorCutCode code).eval t i = (isCutRes c w).toNat := by
  rcases w with w | ⟨w,j⟩ | b | x <;>
    simp [exteriorCutCode,orQuery,andQuery,Query.eval,Arith.eval,eqQuery_eval,lessQuery_eval,
      firstAt_eval,secondAt_eval,smallQuery_eval,numeral_eval,value,factorPositionCode,factorPairName,isCutRes,cutWireTag]
  cases w.2.val.readSet <;> rfl

private def workTag (code : Query) : Query :=
  andQuery (eqQuery (firstAt code) (smallQuery 1))
    (eqQuery (firstAt (secondAt (secondAt code))) (smallQuery 2))

private def workRequest (code : Query) : Query :=
  clockWireAddress (firstAt (secondAt code)) (secondAt (secondAt (secondAt code)))

/-- For a work wire, `C_in` selects a right-hand cut continued by the
next pair. `C_out` instead selects a retiring right-hand cut. -/
@[no_expose] def exteriorWorkRouting (outgoing : Bool) (code : Query) : Query :=
  let route := if outgoing then retiredFieldQuery .w2X else
    andQuery (atPairRow true false 2) (atPairRow false false 2)
  andQuery (workTag code) (.reindex route (workRequest code))

theorem exteriorWorkRouting_eval (outgoing : Bool) (code : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (w : Res c) (i : ℕ)
    (value : code.eval (mergeTape cuts (encodedBanks c name)) i =
      factorPositionCode (fun a : c.Register => name a.val) (.inr w)) :
    (exteriorWorkRouting outgoing code).eval (mergeTape cuts (encodedBanks c name)) i =
      (if outgoing then retiringW2 c (.inr w) else cInHadamard c (.inr w)).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun a => name a.val
  rcases w with ⟨J,⟨w,hData⟩⟩ | ⟨w,j⟩ | b | x
  case inr.inl => cases outgoing <;> simp [exteriorWorkRouting,workTag,andQuery,Query.eval,Arith.eval,
    eqQuery_eval,firstAt_eval,smallQuery_eval,value,factorPositionCode,retiringW2,cInHadamard]
  case inr.inr.inl => cases outgoing <;> simp [exteriorWorkRouting,workTag,andQuery,Query.eval,Arith.eval,
    eqQuery_eval,firstAt_eval,smallQuery_eval,value,factorPositionCode,retiringW2,cInHadamard]
  case inr.inr.inr => cases outgoing <;> simp [exteriorWorkRouting,workTag,andQuery,Query.eval,Arith.eval,
    eqQuery_eval,firstAt_eval,smallQuery_eval,value,factorPositionCode,retiringW2,cInHadamard]
  case inl =>
    cases w
    case work a =>
      let x : ActiveY c J := a
      let pos := mergePosition t J.val (name x.val.val)
      have nameVal : code.eval t i = Nat.pair 1 (Nat.pair J.val (Nat.pair 2 (name x.val.val))) := value
      have guard : (workTag code).eval t i = true.toNat := by
        simp [workTag,andQuery,Query.eval,Arith.eval,eqQuery_eval,firstAt_eval,secondAt_eval,smallQuery_eval,nameVal]
      have whereAt : (workRequest code).eval t i = pos := by
        simp only [workRequest,clockWireAddress_eval,firstAt_eval,secondAt_eval,nameVal,Nat.unpair_pair]
        rfl
      have cap := encodedPairIndex_fits c name cuts J
      have fit := encodedName_fits c name cuts x.val
      have cut : (atPairRow true false 2).eval t pos = (c.cut (2*J.val+2) x.val.val).toNat := by
        have q := atPairRow_eval cuts (encodedBanks c name) true false 2 J.val (name x.val.val) cap fit (by decide)
        simpa [t,pos,pairRowIndex,table _ x.val] using q
      have use : (atPairRow false false 2).eval t pos = (uses c (2*J.val+2) x.val.val).toNat := by
        have q := atPairRow_eval cuts (encodedBanks c name) false false 2 J.val (name x.val.val) cap fit (by decide)
        simpa [t,pos,pairRowIndex,rawUse_encoded c name inj] using q
      cases outgoing
      · have side : c.cut (2*J.val+2) x.val.val = true ↔ ySide c J x = .y2 := by
          rw [ySide_y2]
          constructor
          · intro h
            refine ⟨?_,?_⟩ <;> apply Bool.eq_false_iff.mpr <;> intro on
            · have same := hd.unique x.val.val _ _ on h; omega
            · have same := hd.unique x.val.val _ _ on h; omega
          · rintro ⟨h0,h1⟩
            have live := x.property
            simpa [inPair,h0,h1] using (Bool.and_eq_true_iff.mp (by simpa [inPair,h0,h1] using live)).1
        have route := andQuery_eval cut use
        have routed : (.reindex (andQuery (atPairRow true false 2) (atPairRow false false 2))
            (workRequest code) : Query).eval t i =
            (cInHadamard c (workPos J x)).toNat := by
          change (andQuery (atPairRow true false 2) (atPairRow false false 2)).eval t ((workRequest code).eval t i) = _
          rw [whereAt,route]
          simp only [cInHadamard,workPos,headPos]
          rw [show c.cut (2*J.val+2) x.val.val = decide (ySide c J x = .y2) from
            Bool.eq_iff_iff.mpr (side.trans decide_eq_true_iff.symm)]
        have checked := andQuery_eval guard routed
        simpa only [exteriorWorkRouting,Bool.false_eq_true,ite_false,ite_true,Bool.true_and,t,workPos,headPos,x] using checked
      · have routed : (.reindex (retiredFieldQuery .w2X) (workRequest code) : Query).eval t i =
          (retiringW2 c (workPos J x)).toNat := by
          change (retiredFieldQuery .w2X).eval t ((workRequest code).eval t i) = _
          rw [whereAt]
          exact retiredFieldQuery_encoded c name inj cuts table J x .w2X
        have checked := andQuery_eval guard routed
        simpa only [exteriorWorkRouting,ite_true,Bool.true_and,t,workPos,headPos,x] using checked
    all_goals
      cases outgoing <;> simp [exteriorWorkRouting,workTag,andQuery,Query.eval,Arith.eval,
        eqQuery_eval,firstAt_eval,secondAt_eval,smallQuery_eval,value,factorPositionCode,factorPairName,
        factorWireName,pairWireName,retiringW2,cInHadamard]

end

end DepthReduction.Uniform.TerminalMergeReceiver
