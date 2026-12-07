module

public import DepthReduction.Uniform.TerminalMergeGraphKeyBound
public import DepthReduction.Uniform.TerminalMergeGraphUnusedScan
public import DepthReduction.Uniform.TerminalMergeExtractionRetireLayout

/-! # Exact raw-source addresses for live and unused graph controls -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def simplePrepHeadLimit : Query :=
  pairQuery (smallQuery 1) (pairQuery strideValue (pairQuery (smallQuery 5) strideValue))

@[no_expose] def inactivePrepHeadCountQuery (banks : Transducer) : Query :=
  inactivePrepHeadRankQuery 0 banks simplePrepHeadLimit

theorem inactivePrepHeadCountQuery_eval (banks : Transducer) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (rows : List (Poly (Pos c)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks c name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : c.Register => name x.val)))) :
    (inactivePrepHeadCountQuery banks).eval (mergeTape cuts (encodedBanks c name)) 0 =
      Fintype.card (InactivePrepHead rows) := by
  let t := mergeTape cuts (encodedBanks c name)
  let old := fun x : c.Register => name x.val
  have ceiling : simplePrepHeadLimit.eval t 0 = Nat.pair 1 (Nat.pair (t.length+1) (Nat.pair 5 (t.length+1))) := by
    simp only [simplePrepHeadLimit,pairQuery_eval,smallQuery_eval,strideValue_eval]
  have below (q : InactivePrepHead rows) : prepHeadDescriptor old q < simplePrepHeadLimit.eval t 0 := by
    rcases q with ⟨⟨⟨J,⟨w,physical⟩⟩ | b | x | z, cut, unused⟩, simple⟩
    · have ji : J.val < t.length+1 := Nat.lt_succ_of_le (encodedPairIndex_fits c name cuts J)
      have go (tag : ℕ) (tagBelow : tag < 5) (a : ActiveY c J) :
          Nat.pair 1 (Nat.pair J.val (Nat.pair tag (old a.val))) < simplePrepHeadLimit.eval t 0 := by
        rw [ceiling]
        refine Nat.pair_lt_pair_right _ ((Nat.pair_lt_pair_left _ ji).trans (Nat.pair_lt_pair_right _ ?_))
        exact (Nat.pair_lt_pair_left _ tagBelow).trans (Nat.pair_lt_pair_right _ (encodedName_fits c name cuts a.val))
      cases w <;> try contradiction
      case pre a => exact go 3 (by decide) a.val
      case lab a => exact go 4 (by decide) a.val
    all_goals contradiction
  rw [inactivePrepHeadCountQuery,inactivePrepHeadRankQuery_eval 0 banks simplePrepHeadLimit c name inj cuts table rows
    bankExact 0 (by simp),Finset.filter_true_of_mem (fun q _ => below q),Finset.card_univ]

private def rawUnusedGraphControlAddress (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query) : Query :=
  let start := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let headCount := inactivePrepHeadCountQuery banks
  let target := graphControlKey second edge
  .arithAt .add (.reindex (.addLengths start headCount) (smallQuery 0))
    (unusedGraphCountBefore k bound banks (graphKeyLimitQuery bound) target)

/-- Source-only lookup on both branches. A used endpoint is numbered by
its active descriptor, and an unused endpoint by its cut-block position. -/
@[no_expose] def rawGraphControlPositionQuery (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query) : Query :=
  let target := graphControlKey second edge
  chooseQuery (mergeNameOccursQuery k banks target)
    (mergeFactorDescriptorPositionQuery k banks oldWidth target)
    (rawUnusedGraphControlAddress second k bound banks oldWidth retiredWidth edge)

theorem rawGraphControlPositionQuery_eval (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (p : GraphPort s.chain)
    (code : edge.eval (mergeTape cuts (encodedBanks s.chain name)) r =
      graphPortKey (fun x : s.chain.Register => name x.val) p) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    (rawGraphControlPositionQuery second k bound banks oldWidth retiredWidth edge).eval t r =
      (alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective) (.inr (.inl (graphControlHead second p)))).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun x : s.chain.Register => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let target := graphControlKey second edge
  let w : Res s.chain := .inl (graphControlHead second p)
  let start := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let simple := inactivePrepHeadCountQuery banks
  let actual := encodedBanks (factorChildChain rows) (factorPositionCode old)
  have targetCode : target.eval t r = factorPositionCode old (.inr w) :=
    graphControlKey_eval second edge t r s.chain old p code
  have guard : (mergeNameOccursQuery k banks target).eval t r = (decide (w ∈ retireRoster rows)).toNat := by
    rw [mergeNameOccursQuery_eval k banks target t actual bankExact r room,targetCode,
      decide_eq_decide.mpr (prepHeadBank_mem rows old oldInj w)]
  dsimp only
  rw [rawGraphControlPositionQuery,chooseQuery_eval _ _ _ _ _ (guard ▸ Bool.toNat_le _),guard]
  by_cases live : w ∈ retireRoster rows
  · rw [decide_eq_true live,Bool.toNat_true,ite_eq_left rfl]
    exact graphLiveControlPosition_eval second k edge s old oldInj h rows order banks oldWidth t r room bankExact oldExact p live code
  · rw [decide_eq_false live,Bool.toNat_false,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    let q : InactiveCatalystHead rows := inactiveGraphControl second p live
    have startExact : start.eval t 0 = oldWidth.eval t 0 + graphTail h rows :=
      exteriorGraphTailQuery_eval bound banks oldWidth retiredWidth s.chain name inj cuts table hd hro bounded h rows bankExact retExact
    have simpleExact : simple.eval t 0 = Fintype.card (InactivePrepHead rows) :=
      inactivePrepHeadCountQuery_eval banks s.chain name inj cuts table rows bankExact
    have exactRank := unusedGraphCountBefore_eval k bound banks (graphKeyLimitQuery bound) target s.chain name inj cuts table
      hd hro bounded rows bankExact r room (graphKeyLimitQuery_covers bound s.chain name cuts hd hro bounded r)
    have desc : target.eval t r = inactiveCatalystHeadDescriptor old q := targetCode
    change (start.eval t ((smallQuery 0).eval t r) + simple.eval t ((smallQuery 0).eval t r)) +
      (unusedGraphCountBefore k bound banks (graphKeyLimitQuery bound) target).eval t r =
      ((activeNames s.chain).length + Fintype.card s.spectators.Wire) +
        (prepHeadNumbering h rows order old oldInj ((resourceRelabel h).symm q.val.val)).val
    rw [smallQuery_eval,startExact,simpleExact,oldExact,exactRank,desc,← inactiveCatalystHeadRank_from_graph rows old oldInj q,
      prepHeadNumbering_catalyst h rows order old oldInj q]
    simp only [Nat.add_assoc]

/-- Transporting a graph control from the aligned chart into the common
after-extraction chart leaves its numerical address fixed. -/
theorem extractionAmbient_alignedGraphControl (second : Bool) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (p : GraphPort s.chain) :
    extractionAmbient s h rows order old inj (.inr ((resourceRelabel h).symm (.inl (graphControlHead second p)))) =
      alignedPrepAmbient s h rows order old inj (.inr (.inl (graphControlHead second p))) := by
  let w : Res s.chain := (resourceRelabel h).symm (.inl (graphControlHead second p))
  have off : isRetRes s.chain w = false := by
    rw [← resourceRelabel_isRet h w,Equiv.apply_symm_apply]
    rfl
  change finSumFinEquiv (.inr (extractionFreshNumbering h rows order old inj w)) =
    finSumFinEquiv (.inr (prepHeadNumbering h rows order old inj w))
  rw [extractionFreshNumbering,extractionRetireNumbering_fixed _ _ _ _ _ _ (by simp [off])]

theorem rawGraphControlPositionQuery_workspace (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query) :
    ∃ C, ∀ n, (rawGraphControlPositionQuery second k bound banks oldWidth retiredWidth edge).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawGraphControlPositionQuery second k bound banks oldWidth retiredWidth edge).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
