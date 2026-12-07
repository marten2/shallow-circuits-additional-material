module

public import DepthReduction.Uniform.TerminalMergeExtractionPhysical
public import DepthReduction.Uniform.TerminalMergeLabelPrepAt
public import DepthReduction.Uniform.TerminalMergePortPrepPre

/-! # Exact raw extraction rows on the preparation-aligned receiver chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair PairData Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNameFlatten
  TerminalMergeBanks TerminalNamedCut SerializedScan ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Merge.decRes

/-- The selected frame uses the same receiver head as the pair preparation. -/
def selectedExtractionAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :=
  (Equiv.sumCongr (Equiv.refl _) (resourceRelabel h).symm).trans (extractionAmbient s h rows order old inj)

/-- Look up a selected head on the emitted chart, including the inactive-head interval. -/
@[no_expose] def selectedExtractionHeadQuery (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) (k : ℕ) (pre : Bool) (pair wire : Query) : Query :=
  rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth
    (if pre then exteriorPreCode pair wire else exteriorLabelPrepCode pair wire)

private theorem selectedExtractionAmbient_pair (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (w : PairRes s.chain) :
    selectedExtractionAmbient s h rows order old inj (.inr (.inl w)) =
      alignedPrepAmbient s h rows order old inj (.inr (.inl w)) := by
  let r := (resourceRelabel h).symm (.inl w)
  have noRet : isRetRes s.chain r = false := by
    rw [← resourceRelabel_isRet h r]
    change isRetRes s.chain (resourceRelabel h ((resourceRelabel h).symm _)) = false
    rw [Equiv.apply_symm_apply]
    rfl
  change finSumFinEquiv (.inr (extractionFreshNumbering h rows order old inj r)) = _
  rw [extractionFreshNumbering,extractionRetireNumbering_fixed _ _ _ _ _ _ (by simp [noRet])]
  rfl

/-- Serialized extraction on the receiver chart aligned with the actual pair preparation. -/
theorem rawSelectedExtractionClockList_output (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (rawExtractionClockList banks oldWidth retiredWidth (selectedExtractionHeadQuery bound banks oldWidth retiredWidth)).output
      (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate)
        (numberedExtractionClocks
          (show Wl s.chain s.spectators.Wire ≃ _ from selectedExtractionAmbient s h rows order
            (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective))
          ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))) := by
  apply rawExtractionClockList_relabel_output banks oldWidth retiredWidth _ s name inj cuts table hd h rows order
    bankExact oldExact retExact (resourceRelabel h).symm
  · intro J a work
    exact (Equiv.symm_apply_eq _).mpr (resourceRelabel_endpointRes h J a work).symm
  · intros
    rfl
  dsimp only
  intro k pair wire i room J a pv wv pre legal
  let old := fun a : s.chain.Register => name a.val
  let t := mergeTape cuts (encodedBanks s.chain name)
  let e := selectedExtractionAmbient s h rows order old (inj.comp Subtype.val_injective)
  cases pre
  · change ySide s.chain J a = .y0 at legal
    change (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorLabelPrepCode pair wire)).eval t i =
      (e (.inr (extractionFrameResource J a .lab))).val
    rw [extractionFrameResource,dite_eq_left legal]
    let w : PairRes s.chain := ⟨J,⟨.lab ⟨a,legal⟩,rfl⟩⟩
    change _ = (selectedExtractionAmbient s h rows order old _ (.inr (.inl w))).val
    rw [selectedExtractionAmbient_pair]
    exact rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth _ s name inj cuts table hd hro degree h
      rows order bankExact oldExact retExact i room w (by rfl)
      (exteriorLabelPrepCode_eval pair wire s.chain old J a legal t i pv wv)
  · change ySide s.chain J a = .y1 at legal
    change (rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode pair wire)).eval t i =
      (e (.inr (extractionFrameResource J a .pre))).val
    rw [extractionFrameResource,dite_eq_left legal]
    let w : PairRes s.chain := ⟨J,⟨.pre ⟨a,legal⟩,rfl⟩⟩
    change _ = (selectedExtractionAmbient s h rows order old _ (.inr (.inl w))).val
    rw [selectedExtractionAmbient_pair]
    exact rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth _ s name inj cuts table hd hro degree h
      rows order bankExact oldExact retExact i room w (by rfl)
      (exteriorPreCode_eval pair wire s.chain old J a legal t i pv wv)

end

end DepthReduction.Uniform.TerminalMergeReceiver
