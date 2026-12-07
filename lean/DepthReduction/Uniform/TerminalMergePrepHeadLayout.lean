module

public import DepthReduction.Uniform.TerminalMergeCutHeadStability
public import DepthReduction.Uniform.TerminalMergePortPrepPre

/-! # Exact inactive slots for simple preparation heads

Only the unused cut-head interval is reordered. Inactive shared-port pre wires
and label heads have a source-descriptor order within that interval; all
active, endpoint, graph-port and retire addresses are retained.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def isSimplePrepHead {c : ActiveChain} : Res c → Bool
  | .inl ⟨_,⟨.pre _,_⟩⟩ | .inl ⟨_,⟨.lab _,_⟩⟩ => true
  | _ => false

theorem isCutPairHead_of_simple {c : ActiveChain} {r : Res c}
    (h : isSimplePrepHead r = true) : isCutPairHead r = true := by
  rcases r with ⟨J,⟨w,physical⟩⟩ | r | r | r
  · cases w <;> first | exact rfl | contradiction
  all_goals contradiction

abbrev InactivePrepHead {c : ActiveChain} (rows : List (Poly (Pos c))) :=
  {r : InactiveCutHead rows // isSimplePrepHead r.val = true}

def prepHeadDescriptor {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (r : InactivePrepHead rows) : ℕ :=
  factorPositionCode old (.inr r.val.val)

private theorem prepHeadDescriptor_injective {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (prepHeadDescriptor (rows := rows) old) :=
  (factorPositionCode_injective old inj).comp
    (Sum.inr_injective.comp (Subtype.val_injective.comp Subtype.val_injective))

abbrev InactiveCatalystHead {c : ActiveChain} (rows : List (Poly (Pos c))) :=
  {r : InactiveCutHead rows // ¬ isSimplePrepHead r.val = true}

def inactiveCatalystHeadDescriptor {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (x : InactiveCatalystHead rows) : ℕ :=
  factorPositionCode old (.inr x.val.val)

theorem inactiveCatalystHeadDescriptor_injective {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (inactiveCatalystHeadDescriptor (rows := rows) old) :=
  (factorPositionCode_injective old inj).comp
    (Sum.inr_injective.comp (Subtype.val_injective.comp Subtype.val_injective))

abbrev cutHeadInterval {n : ℕ} (start count : ℕ) (i : Fin n) : Prop :=
  start ≤ i.val ∧ i.val < start + count

private def intervalRebase {n : ℕ} (start count : ℕ) (fit : start + count ≤ n) :
    {i : Fin n // cutHeadInterval start count i} ≃ Fin count where
  toFun i := ⟨i.val.val - start, by
    have := i.property.1
    have := i.property.2
    omega⟩
  invFun i := ⟨⟨start+i.val,by omega⟩,
    show start ≤ start+i.val ∧ start+i.val < start+count from ⟨by omega,by omega⟩⟩
  left_inv i := Subtype.ext (Fin.ext (by
    change start+(i.val.val-start) = i.val.val
    have := i.property.1
    omega))
  right_inv i := Fin.ext (by simp)

abbrev inCutHeadInterval {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c))) (i : Fin (Fintype.card (Res c))) :
    Prop := cutHeadInterval (graphTail h rows) (Fintype.card (InactiveCutHead rows)) i

private def oldCutRank {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    InactiveCutHead rows ≃ {i : Fin (Fintype.card (Res c)) // inCutHeadInterval h rows i} := by
  let e := (resourceRelabel h).symm.trans (cutHeadNumbering h rows order old inj)
  refine e.subtypeEquiv ?_
  intro r
  have law := cutHeadNumbering_cover h rows order old inj ((resourceRelabel h).symm r)
  rw [(resourceRelabel h).apply_symm_apply] at law
  exact law.symm

private def prepCutOrder {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    InactiveCutHead rows ≃ Fin (Fintype.card (InactiveCutHead rows)) := by
  classical
  let e := Equiv.sumCompl (fun r : InactiveCutHead rows => isSimplePrepHead r.val = true)
  let rank := descriptorRank (prepHeadDescriptor (rows := rows) old) (prepHeadDescriptor_injective old inj)
  let other := descriptorRank (inactiveCatalystHeadDescriptor (rows := rows) old)
    (inactiveCatalystHeadDescriptor_injective old inj)
  let p := (Equiv.sumCongr rank other).trans finSumFinEquiv
  have count := Fintype.card_congr (p.symm.trans e)
  rw [Fintype.card_fin] at count
  exact e.symm.trans (p.trans (finCongr count))

private theorem prepCutOrder_val {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (r : InactivePrepHead rows) :
    (prepCutOrder old inj r.val).val =
      (Finset.univ.filter fun q : InactivePrepHead rows =>
        prepHeadDescriptor old q < prepHeadDescriptor old r).card := by
  classical
  have first : (Equiv.sumCompl (fun q : InactiveCutHead rows => isSimplePrepHead q.val = true)).symm r.val = .inl r :=
    Equiv.sumCompl_symm_apply_of_pos (a := r.val) r.property
  unfold prepCutOrder
  simp only [Equiv.trans_apply,first,Equiv.sumCongr_apply,Sum.map_inl,
    finCongr_apply,Fin.val_cast,finSumFinEquiv_apply_left,Fin.val_castAdd]
  exact descriptorRank_val _ (prepHeadDescriptor_injective old inj) r

/-- The suffix of the cut block follows the source order of inactive
catalyst controls. The simple preparation heads retain their prefix. -/
private theorem prepCutOrder_catalyst_val {c : ActiveChain} {rows : List (Poly (Pos c))}
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (r : InactiveCatalystHead rows) :
    (prepCutOrder old inj r.val).val = Fintype.card (InactivePrepHead rows) +
      (descriptorRank (inactiveCatalystHeadDescriptor old) (inactiveCatalystHeadDescriptor_injective old inj) r).val := by
  classical
  have second : (Equiv.sumCompl (fun q : InactiveCutHead rows => isSimplePrepHead q.val = true)).symm r.val = .inr r :=
    Equiv.sumCompl_symm_apply_of_neg (a := r.val) r.property
  unfold prepCutOrder
  simp only [Equiv.trans_apply,second,Equiv.sumCongr_apply,Sum.map_inr,
    finCongr_apply,Fin.val_cast,finSumFinEquiv_apply_right,Fin.val_natAdd]

@[no_expose] def prepHeadPermutation {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Equiv.Perm (Fin (Fintype.card (Res c))) :=
  let rebased := intervalRebase (graphTail h rows) (Fintype.card (InactiveCutHead rows))
    (cutHeadNumbering_fits h rows order old inj)
  let oldChart := oldCutRank h rows order old inj
  Equiv.Perm.extendDomain ((rebased.symm.trans oldChart.symm).trans (prepCutOrder old inj)) rebased.symm

/-- Only indices in the existing inactive cut-head interval change. -/
def prepHeadNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  (cutHeadNumbering h rows order old inj).trans (prepHeadPermutation h rows order old inj)

theorem prepHeadNumbering_fixed {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (off : ¬ (isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows)) :
    prepHeadNumbering h rows order old inj r = cutHeadNumbering h rows order old inj r := by
  have outside : ¬ inCutHeadInterval h rows (cutHeadNumbering h rows order old inj r) :=
    fun p => off ((cutHeadNumbering_cover h rows order old inj r).mp p)
  unfold prepHeadNumbering
  rw [Equiv.trans_apply,prepHeadPermutation,Equiv.Perm.extendDomain_apply_not_subtype _ _ outside]

theorem prepHeadNumbering_inactive {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (r : InactivePrepHead rows) :
    (prepHeadNumbering h rows order old inj ((resourceRelabel h).symm r.val.val)).val =
      graphTail h rows + (Finset.univ.filter fun q : InactivePrepHead rows =>
        prepHeadDescriptor old q < prepHeadDescriptor old r).card := by
  let rebased := intervalRebase (graphTail h rows) (Fintype.card (InactiveCutHead rows))
    (cutHeadNumbering_fits h rows order old inj)
  let oldChart := oldCutRank h rows order old inj
  let p := (rebased.symm.trans oldChart.symm).trans (prepCutOrder old inj)
  have before : cutHeadNumbering h rows order old inj ((resourceRelabel h).symm r.val.val) =
      (rebased.symm (rebased (oldChart r.val))).val := by
    rw [Equiv.symm_apply_apply]
    rfl
  rw [prepHeadNumbering,Equiv.trans_apply,prepHeadPermutation]
  change (Equiv.Perm.extendDomain p rebased.symm (cutHeadNumbering h rows order old inj
    ((resourceRelabel h).symm r.val.val))).val = _
  rw [before,Equiv.Perm.extendDomain_apply_image]
  change graphTail h rows + (prepCutOrder old inj (oldChart.symm (rebased.symm (rebased (oldChart r.val))))).val = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,prepCutOrder_val]

theorem prepHeadNumbering_catalyst {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old)
    (r : InactiveCatalystHead rows) :
    (prepHeadNumbering h rows order old inj ((resourceRelabel h).symm r.val.val)).val =
      graphTail h rows + (Fintype.card (InactivePrepHead rows) +
        (descriptorRank (inactiveCatalystHeadDescriptor old) (inactiveCatalystHeadDescriptor_injective old inj) r).val) := by
  let rebased := intervalRebase (graphTail h rows) (Fintype.card (InactiveCutHead rows))
    (cutHeadNumbering_fits h rows order old inj)
  let oldChart := oldCutRank h rows order old inj
  let p := (rebased.symm.trans oldChart.symm).trans (prepCutOrder old inj)
  have before : cutHeadNumbering h rows order old inj ((resourceRelabel h).symm r.val.val) =
      (rebased.symm (rebased (oldChart r.val))).val := by
    rw [Equiv.symm_apply_apply]
    rfl
  rw [prepHeadNumbering,Equiv.trans_apply,prepHeadPermutation]
  change (Equiv.Perm.extendDomain p rebased.symm (cutHeadNumbering h rows order old inj
    ((resourceRelabel h).symm r.val.val))).val = _
  rw [before,Equiv.Perm.extendDomain_apply_image]
  change graphTail h rows + (prepCutOrder old inj (oldChart.symm (rebased.symm (rebased (oldChart r.val))))).val = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,prepCutOrder_catalyst_val]

theorem prepHeadNumbering_cover {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c) :
    inCutHeadInterval h rows (prepHeadNumbering h rows order old inj r) ↔
      isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows := by
  let a := cutHeadNumbering h rows order old inj r
  by_cases inside : inCutHeadInterval h rows a
  · have right := (cutHeadNumbering_cover h rows order old inj r).mp inside
    constructor
    · exact fun _ => right
    · intro _
      unfold prepHeadNumbering
      rw [Equiv.trans_apply,prepHeadPermutation, Equiv.Perm.extendDomain_apply_subtype _ _ inside]
      exact Subtype.property _
  · have right : ¬ (isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows) :=
      fun p => inside ((cutHeadNumbering_cover h rows order old inj r).mpr p)
    rw [prepHeadNumbering_fixed h rows order old inj r right]
    exact cutHeadNumbering_cover h rows order old inj r

def prepHeadAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (prepHeadNumbering h rows order old inj)).trans finSumFinEquiv

theorem prepHeadAmbient_active (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    prepHeadAmbient s h rows order old inj (.inr r) = retireAmbient s h rows (.inr r) := by
  change finSumFinEquiv (.inr (prepHeadNumbering h rows order old inj r)) = _
  rw [prepHeadNumbering_fixed h rows order old inj r (fun h => h.2 live)]
  exact cutHeadAmbient_active s h rows order old inj r live

end

end DepthReduction.Uniform.TerminalMergeReceiver
