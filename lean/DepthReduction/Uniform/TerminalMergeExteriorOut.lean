module

public import DepthReduction.Uniform.TerminalMergeExteriorOffsets
public import DepthReduction.Uniform.TerminalMergeExteriorW2
public import DepthReduction.Uniform.TerminalMergeCutHeadCount

/-! # Emit all components of the output Hadamard row on allocated intervals -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSourceNamedFrame TerminalMergeSchedule TerminalSeedSerialize
  ShorProductCoefficientStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def intervalMask (k : ℕ) (lo hi : Query) : Query :=
  andQuery (notQuery (lessQuery (positionQuery k) (.reindex lo (smallQuery 0))))
    (lessQuery (positionQuery k) (.reindex hi (smallQuery 0)))

private theorem intervalMask_eval (k : ℕ) (lo hi : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    (intervalMask k lo hi).eval t i = (decide (lo.eval t 0 ≤ i ∧ i < hi.eval t 0)).toNat := by
  have atZero (q : Query) : (.reindex q (smallQuery 0) : Query).eval t i = q.eval t 0 := by
    change q.eval t ((smallQuery 0).eval t i) = _
    rw [smallQuery_eval]
  have low : (lessQuery (positionQuery k) (.reindex lo (smallQuery 0))).eval t i =
      (decide (i < lo.eval t 0)).toNat := by rw [lessQuery_eval,positionQuery_eval _ _ _ room,atZero]
  have high : (lessQuery (positionQuery k) (.reindex hi (smallQuery 0))).eval t i =
      (decide (i < hi.eval t 0)).toNat := by rw [lessQuery_eval,positionQuery_eval _ _ _ room,atZero]
  rw [intervalMask,andQuery_eval (notQuery_eval low) high,Bool.decide_and]
  by_cases below : i < lo.eval t 0
  · rw [decide_eq_true below,decide_eq_false (by omega : ¬lo.eval t 0 ≤ i)]
    rfl
  · rw [decide_eq_false below,decide_eq_true (by omega : lo.eval t 0 ≤ i)]
    rfl

/-- On the resulting physical layout, the two inactive cut groups are
contiguous intervals. The remaining selection is the retiring W₂ flag. -/
def physicalOutputIntervalCut (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (i : Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain))) : Bool :=
  let old := (activeNames s.chain).length + Fintype.card s.spectators.Wire
  let retireLo := old + (retireRoster rows).length
  let cutLo := old + graphTail h rows
  let cutCount := Fintype.card {r : Res s.chain // isCutPairHead r = true} -
    ((retireRoster rows).filter isCutPairHead).length
  decide (retireLo ≤ i.val ∧ i.val < old + workspacePrefix rows) ||
    (decide (cutLo ≤ i.val ∧ i.val < cutLo + cutCount) || physicalRetiringW2Cut s h rows name inj i)

/-- Serialize the selected output H gates as one native layer. -/
@[no_expose] def outputIntervalRow (bound : ℕ) (banks : Transducer)
    (oldWidth freshWidth retiredWidth : Query) : Transducer :=
  let width := Query.addLengths oldWidth freshWidth
  let k := width.outputDegree
  let retireLo := Query.addLengths oldWidth (mergeTagCount true 0 banks)
  let retireHi := exteriorRetireTailQuery banks oldWidth retiredWidth
  let cutLo := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let cutHi := Query.addLengths cutLo (inactiveCutPairHeadCount bound banks)
  let w2 := freshWorkRoutingMask true k (fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key)
  exteriorMaskRowSerializer width (orQuery (intervalMask k retireLo retireHi) (orQuery (intervalMask k cutLo cutHi) w2))

set_option maxHeartbeats 650000 in
theorem outputIntervalRow_output (bound : ℕ) (banks : Transducer) (oldWidth freshWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (freshExact : freshWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (Res s.chain))
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (outputIntervalRow bound banks oldWidth freshWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (sortedBoundaryRow
        (physicalOutputIntervalCut s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let width := Query.addLengths oldWidth freshWidth
  let k := width.outputDegree
  let e := endpointAmbient s h rows old oldInj
  let place : Res s.chain ↪ _ := Function.Embedding.inr.trans e.toEmbedding
  let resolve := fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  have size : width.eval t 0 = (activeNames c).length + Fintype.card s.spectators.Wire + Fintype.card (Res c) := by
    change oldWidth.eval t 0 + freshWidth.eval t 0 = _
    rw [oldExact,freshExact]
  apply exteriorMaskRowSerializer_output _ _ _ _ size
  intro i
  have room := i.isLt.trans (size ▸ width.eval_lt t 0)
  have active : (mergeTagCount true 0 banks).eval t 0 = (retireRoster rows).length := by
    rw [mergeTagCount_eval _ _ banks t _ bankExact,retireRoster_codes rows old oldInj,List.length_map]
  have ret := exteriorRetireTailQuery_eval rows old oldInj banks oldWidth retiredWidth t bankExact retExact
  have graph := exteriorGraphTailQuery_eval bound banks oldWidth retiredWidth c name inj cuts table hd hro degree h rows
    bankExact retExact
  have count := inactiveCutPairHeadCount_eval bound c name inj cuts table hd hro degree rows banks bankExact
  let retireLo := Query.addLengths oldWidth (mergeTagCount true 0 banks)
  let retireHi := exteriorRetireTailQuery banks oldWidth retiredWidth
  let cutLo := exteriorGraphTailQuery bound banks oldWidth retiredWidth
  let cutHi := Query.addLengths cutLo (inactiveCutPairHeadCount bound banks)
  have workFlag : (freshWorkRoutingMask true k resolve).eval t i.val =
      (physicalRetiringW2Cut s h rows old oldInj i).toNat := by
    rw [freshWorkRoutingMask_eval true _ _ resolve c name inj cuts table hd place i.val room
      (fun J a r room key => exteriorEndpointPositionQuery_eval _ banks oldWidth retiredWidth _
        s name inj cuts table h rows bankExact oldExact retExact r room J a true key)]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change (∃ w, (e (.inr w)).val = i.val ∧ retiringW2 c (.inr w) = true) ↔
      (match e.symm i with | .inl _ => false | .inr w => retiringW2 c (.inr w)) = true
    constructor
    · rintro ⟨w,eq,on⟩
      rw [← show e (.inr w) = i from Fin.ext eq,Equiv.symm_apply_apply]
      exact on
    · intro on
      cases pos : e.symm i with
      | inl v => rw [pos] at on; contradiction
      | inr w =>
        exact ⟨w,congrArg Fin.val (show e (.inr w) = i from pos ▸ e.apply_symm_apply i),by simpa only [pos] using on⟩
  have p := intervalMask_eval k retireLo retireHi t i.val room
  have q := intervalMask_eval k cutLo cutHi t i.val room
  change (orQuery (intervalMask k retireLo retireHi) (orQuery (intervalMask k cutLo cutHi)
    (freshWorkRoutingMask true k resolve))).eval t i.val = _
  rw [orQuery_eval p (orQuery_eval q workFlag)]
  change (decide (oldWidth.eval t 0 + (mergeTagCount true 0 banks).eval t 0 ≤ i.val ∧
    i.val < (exteriorRetireTailQuery banks oldWidth retiredWidth).eval t 0) ||
      (decide ((exteriorGraphTailQuery bound banks oldWidth retiredWidth).eval t 0 ≤ i.val ∧
        i.val < (exteriorGraphTailQuery bound banks oldWidth retiredWidth).eval t 0 +
          (inactiveCutPairHeadCount bound banks).eval t 0) || _)).toNat = _
  rw [active,ret,show (exteriorGraphTailQuery bound banks oldWidth retiredWidth).eval t 0 = _ from graph,
    show (inactiveCutPairHeadCount bound banks).eval t 0 = _ from count,oldExact]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
