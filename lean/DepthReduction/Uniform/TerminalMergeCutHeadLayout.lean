module

public import DepthReduction.Uniform.TerminalMergeCutHeadCount
public import DepthReduction.Uniform.TerminalMergeGraphEdgeTail

/-! # A contiguous block for unused cut heads -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev InactiveCutHead {c : ActiveChain} (rows : List (Poly (Pos c))) :=
  {r : Res c // isCutPairHead r = true ∧ r ∉ retireRoster rows}

private theorem cutHead_card_parts {c : ActiveChain} (rows : List (Poly (Pos c))) :
    Fintype.card {r : Res c // isCutPairHead r = true} =
      ((retireRoster rows).filter isCutPairHead).length + Fintype.card (InactiveCutHead rows) := by
  let P := {r : Res c // isCutPairHead r = true}
  let Yes := {r : P // r.val ∈ retireRoster rows}
  let No := {r : P // r.val ∉ retireRoster rows}
  have split : Fintype.card P = Fintype.card Yes + Fintype.card No := by
    simpa only [Fintype.card_sum] using
      (Fintype.card_congr (Equiv.sumCompl (fun r : P => r.val ∈ retireRoster rows))).symm
  let good : Yes ≃ {r : Res c // r ∈ (retireRoster rows).filter isCutPairHead} :=
    { toFun := fun r => ⟨r.val.val,List.mem_filter.mpr ⟨r.property,r.val.property⟩⟩
      invFun := fun r => ⟨⟨r.val,(List.mem_filter.mp r.property).2⟩,(List.mem_filter.mp r.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rest : No ≃ InactiveCutHead rows :=
    { toFun := fun r => ⟨r.val.val,r.val.property,r.property⟩
      invFun := fun r => ⟨⟨r.val,r.property.1⟩,r.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have exactGood : Fintype.card Yes = ((retireRoster rows).filter isCutPairHead).length := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (good.trans (((retireRoster_nodup rows).filter _).getEquiv _).symm)
  exact split.trans (congrArg₂ Nat.add exactGood (Fintype.card_congr rest))

theorem inactiveCutHead_card {c : ActiveChain} (rows : List (Poly (Pos c))) :
    Fintype.card (InactiveCutHead rows) =
      Fintype.card {r : Res c // isCutPairHead r = true} - ((retireRoster rows).filter isCutPairHead).length := by
  rw [cutHead_card_parts rows,Nat.add_sub_cancel_left]

private theorem cutHeadLate_of_off {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (cut : isCutPairHead (resourceRelabel h r) = true) (off : resourceRelabel h r ∉ retireRoster rows) :
    graphTail h rows ≤ (graphFreshNumbering h rows old inj r).val := by
  have notRet : isRetRes c r = false := by
    rcases r with r | b | x | x <;> try rfl
    case inr.inr.inl => change false = true at cut; contradiction
  have notEndpoint : isEndpointRes c r = false := by
    rcases r with ⟨J,⟨w,physical⟩⟩ | b | x | x <;> try rfl
    cases w <;> try rfl
    case port a =>
      rw [show resourceRelabel h (.inl ⟨J,⟨.port a,physical⟩⟩) = _ from resourceRelabel_endpointRes h J a false] at cut
      contradiction
    case work a =>
      rw [show resourceRelabel h (.inl ⟨J,⟨.work a,physical⟩⟩) = _ from resourceRelabel_endpointRes h J a true] at cut
      contradiction
  refine graphFreshNumbering_tail h rows order old inj r
    (endpointFreshNumbering_tail h rows old inj r off notRet notEndpoint) ?_
  rintro ⟨J,p⟩ rfl
  contradiction

private theorem cutHeadOff_of_late {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (after : graphTail h rows ≤ (graphFreshNumbering h rows old inj r).val) :
    resourceRelabel h r ∉ retireRoster rows := by
  intro live
  have early : (endpointFreshNumbering h rows old inj r).val < endpointTail h rows := by
    rw [endpointFreshNumbering_active h rows old inj r live, retireFreshNumbering_active h rows r live]
    letI : DecidableEq (Res c) := Merge.decRes c
    letI : BEq (Res c) := @instBEqOfDecidableEq _ (Merge.decRes c)
    exact (List.idxOf_lt_length_of_mem live).trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  rw [graphFreshNumbering_prefix h rows old inj r early] at after
  exact Nat.not_lt_of_ge (le_trans (Nat.le_add_right ..) after) early

abbrev FreshCutSuffix {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (old : c.Register → ℕ) (inj : Function.Injective old) :=
  SelectedSuffix (graphFreshNumbering h rows old inj) (graphTail h rows) (isCutPairHead ∘ resourceRelabel h)

/-- The selected cells are exactly the unused cut heads in the emitted name chart. -/
@[no_expose] def cutHeadChart {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    FreshCutSuffix h rows old inj ≃ InactiveCutHead rows where
  toFun r := ⟨resourceRelabel h r.val.val,r.property,cutHeadOff_of_late h rows old inj _ r.val.property⟩
  invFun r := by
    let a := (resourceRelabel h).symm r.val
    have rel : resourceRelabel h a = r.val := (resourceRelabel h).apply_symm_apply _
    have cut : isCutPairHead (resourceRelabel h a) = true := rel ▸ r.property.1
    have off : resourceRelabel h a ∉ retireRoster rows := rel ▸ r.property.2
    exact ⟨⟨a,cutHeadLate_of_off h rows order old inj a cut off⟩,cut⟩
  left_inv r := Subtype.ext (Subtype.ext ((resourceRelabel h).symm_apply_apply _))
  right_inv r := Subtype.ext ((resourceRelabel h).apply_symm_apply _)

private def cutHeadKey {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    {old : c.Register → ℕ} {inj : Function.Injective old} (r : FreshCutSuffix h rows old inj) : ℕ :=
  factorPositionCode old (.inr (resourceRelabel h r.val.val))

private theorem cutHeadKey_injective {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    {h : List.Forall₂ List.Perm bs (symBanks c)} {rows : List (Poly (Pos c))}
    {old : c.Register → ℕ} {inj : Function.Injective old} :
    Function.Injective (cutHeadKey (h := h) (rows := rows) (old := old) (inj := inj)) := by
  intro a b eq
  exact Subtype.ext (Subtype.ext ((resourceRelabel h).injective
    (Sum.inr_injective (factorPositionCode_injective old inj eq))))

/-- Earlier physical assignments stay fixed; the unused cut heads use the next interval. -/
@[no_expose] def cutHeadNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  refineNumberedSuffix (graphFreshNumbering h rows old inj) (graphTail h rows)
    (graphTail_fits h rows order old inj) (isCutPairHead ∘ resourceRelabel h) cutHeadKey cutHeadKey_injective

theorem cutHeadNumbering_fits {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    graphTail h rows + Fintype.card (InactiveCutHead rows) ≤ Fintype.card (Res c) := by
  rw [← Fintype.card_congr (cutHeadChart h rows order old inj)]
  exact refineNumberedSuffix_tailFits _ _ (graphTail_fits h rows order old inj)
    (isCutPairHead ∘ resourceRelabel h) cutHeadKey cutHeadKey_injective

theorem cutHeadNumbering_prefix {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (early : (graphFreshNumbering h rows old inj r).val < graphTail h rows) :
    cutHeadNumbering h rows order old inj r = graphFreshNumbering h rows old inj r :=
  refineNumberedSuffix_prefix _ _ _ _ _ _ r early

theorem cutHeadNumbering_cover {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c) :
    (graphTail h rows ≤ (cutHeadNumbering h rows order old inj r).val ∧
      (cutHeadNumbering h rows order old inj r).val < graphTail h rows + Fintype.card (InactiveCutHead rows)) ↔
    isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows := by
  let G := graphFreshNumbering h rows old inj
  let T := graphTail h rows
  let sel := isCutPairHead ∘ resourceRelabel h
  let fit := graphTail_fits h rows order old inj
  have cards := Fintype.card_congr (cutHeadChart h rows order old inj)
  have selected (r' : FreshCutSuffix h rows old inj) :
      (cutHeadNumbering h rows order old inj r'.val.val).val =
        T + (descriptorRank cutHeadKey cutHeadKey_injective r').val :=
    refineNumberedSuffix_selected G T fit sel cutHeadKey cutHeadKey_injective r'
  constructor
  · intro ⟨low,high⟩
    have late : T ≤ (G r).val := by
      by_contra ht
      have early := Nat.lt_of_not_ge ht
      rw [cutHeadNumbering_prefix h rows order old inj r early] at low
      exact Nat.not_lt_of_ge low early
    have cut : sel r = true := by
      by_contra no
      have after := refineNumberedSuffix_after G T fit sel cutHeadKey cutHeadKey_injective ⟨r,late⟩ no
      change T + Fintype.card (FreshCutSuffix h rows old inj) ≤ (cutHeadNumbering h rows order old inj r).val at after
      rw [cards] at after
      exact Nat.not_lt_of_ge after high
    exact ⟨cut,cutHeadOff_of_late h rows old inj r late⟩
  · intro ⟨cut,off⟩
    let r' : FreshCutSuffix h rows old inj := ⟨⟨r,cutHeadLate_of_off h rows order old inj r cut off⟩,cut⟩
    have hi := (descriptorRank cutHeadKey cutHeadKey_injective r').isLt.trans_le (Nat.le_of_eq cards)
    have addr := selected r'
    change (cutHeadNumbering h rows order old inj r).val = _ at addr
    omega

def cutHeadAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (cutHeadNumbering h rows order old inj)).trans finSumFinEquiv

theorem cutHeadAmbient_prefix (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (early : (graphFreshNumbering h rows old inj r).val < graphTail h rows) :
    cutHeadAmbient s h rows order old inj (.inr r) = graphAmbient s h rows old inj (.inr r) := by
  change finSumFinEquiv (.inr (cutHeadNumbering h rows order old inj r)) =
    finSumFinEquiv (.inr (graphFreshNumbering h rows old inj r))
  rw [cutHeadNumbering_prefix h rows order old inj r early]

end

end DepthReduction.Uniform.TerminalMergeReceiver
