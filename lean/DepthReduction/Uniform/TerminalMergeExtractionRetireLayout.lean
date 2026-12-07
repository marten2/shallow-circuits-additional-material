module

public import DepthReduction.Uniform.TerminalMergeExteriorOutAction
public import DepthReduction.Uniform.TerminalMergePrepHeadLayout

/-! # Source-descriptor order inside the unused retirement interval -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev InactiveExtractRetire (c : ActiveChain) :=
  {r : Res c // isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires}

def extractRetireKey {c : ActiveChain} (old : c.Register → ℕ) (r : InactiveExtractRetire c) : ℕ :=
  factorPositionCode old (.inr r.val)

private theorem extractRetireKey_injective {c : ActiveChain}
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Function.Injective (extractRetireKey old) :=
  (factorPositionCode_injective old inj).comp (Sum.inr_injective.comp Subtype.val_injective)

abbrev retireInterval {c : ActiveChain} (rows : List (Poly (Pos c))) (i : Fin (Fintype.card (Res c))) :
    Prop := (retireRoster rows).length ≤ i.val ∧ i.val < workspacePrefix rows

private def retireRebase {c : ActiveChain} (rows : List (Poly (Pos c))) :
    {i : Fin (Fintype.card (Res c)) // retireInterval rows i} ≃
      Fin (workspacePrefix rows - (retireRoster rows).length) where
  toFun i := ⟨i.val.val - (retireRoster rows).length, by
    have := i.property.1
    have := i.property.2
    omega⟩
  invFun i := ⟨⟨(retireRoster rows).length+i.val,by
    have := retireFreshPrefixFits rows
    change workspacePrefix rows ≤ _ at this
    omega⟩,show (retireRoster rows).length ≤ (retireRoster rows).length+i.val ∧
      (retireRoster rows).length+i.val < workspacePrefix rows from ⟨by omega,by omega⟩⟩
  left_inv i := Subtype.ext (Fin.ext (by
    change (retireRoster rows).length+(i.val.val-(retireRoster rows).length) = i.val.val
    have := i.property.1
    omega))
  right_inv i := Fin.ext (by simp)

private def extractRetireRank {c : ActiveChain} (rows : List (Poly (Pos c)))
    (e : Res c ≃ Fin (Fintype.card (Res c)))
    (cover : ∀ r, retireInterval rows (e r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires) :
    InactiveExtractRetire c ≃ {i : Fin (Fintype.card (Res c)) // retireInterval rows i} :=
  e.subtypeEquiv (fun r => (cover r).symm)

@[no_expose] def extractRetirePermutation {c : ActiveChain} (rows : List (Poly (Pos c)))
    (e : Res c ≃ Fin (Fintype.card (Res c)))
    (cover : ∀ r, retireInterval rows (e r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires)
    (old : c.Register → ℕ) (inj : Function.Injective old) :
    Equiv.Perm (Fin (Fintype.card (Res c))) :=
  let rebased := retireRebase rows
  let oldChart := extractRetireRank rows e cover
  let count := Fintype.card_congr (oldChart.trans rebased)
  let rank := (descriptorRank (extractRetireKey old) (extractRetireKey_injective old inj)).trans
    (finCongr (count.trans (Fintype.card_fin _)))
  Equiv.Perm.extendDomain ((rebased.symm.trans oldChart.symm).trans rank) rebased.symm

/-- Reorder only the unused retire wires, leaving the active, endpoint, graph
and preparation-head coordinates in the given chart fixed. -/
def extractionRetireNumbering {c : ActiveChain} (rows : List (Poly (Pos c)))
    (e : Res c ≃ Fin (Fintype.card (Res c)))
    (cover : ∀ r, retireInterval rows (e r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires)
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  e.trans (extractRetirePermutation rows e cover old inj)

theorem extractionRetireNumbering_fixed {c : ActiveChain} (rows : List (Poly (Pos c)))
    (e : Res c ≃ Fin (Fintype.card (Res c)))
    (cover : ∀ r, retireInterval rows (e r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires)
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c)
    (off : ¬ (isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires)) :
    extractionRetireNumbering rows e cover old inj r = e r := by
  have outside : ¬ retireInterval rows (e r) := fun h => off ((cover r).mp h)
  rw [extractionRetireNumbering,Equiv.trans_apply,extractRetirePermutation,
    Equiv.Perm.extendDomain_apply_not_subtype _ _ outside]

theorem extractionRetireNumbering_rank {c : ActiveChain} (rows : List (Poly (Pos c)))
    (e : Res c ≃ Fin (Fintype.card (Res c)))
    (cover : ∀ r, retireInterval rows (e r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires)
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : InactiveExtractRetire c) :
    (extractionRetireNumbering rows e cover old inj r.val).val =
      (retireRoster rows).length + (Finset.univ.filter fun q : InactiveExtractRetire c =>
        extractRetireKey old q < extractRetireKey old r).card := by
  let rebased := retireRebase rows
  let oldChart := extractRetireRank rows e cover
  let count := Fintype.card_congr (oldChart.trans rebased)
  let rank := (descriptorRank (extractRetireKey old) (extractRetireKey_injective old inj)).trans
    (finCongr (count.trans (Fintype.card_fin _)))
  have before : e r.val = (rebased.symm (rebased (oldChart r))).val := by
    rw [Equiv.symm_apply_apply]
    rfl
  rw [extractionRetireNumbering,Equiv.trans_apply,extractRetirePermutation]
  change (Equiv.Perm.extendDomain ((rebased.symm.trans oldChart.symm).trans rank)
    rebased.symm (e r.val)).val = _
  rw [before,Equiv.Perm.extendDomain_apply_image]
  change (retireRoster rows).length + (rank (oldChart.symm (rebased.symm (rebased
    (oldChart r))))).val = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp only [rank,Equiv.trans_apply,finCongr_apply,Fin.val_cast]
  rw [descriptorRank_val]

/-- The cut-head placement has the required interval before it is refined. -/
def extractionCutRetireNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  extractionRetireNumbering rows (cutHeadNumbering h rows order old inj)
    (retireBlock_cover h rows order old inj) old inj


theorem prepRetireInterval_cover {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (r : Res c) :
    retireInterval rows (prepHeadNumbering h rows order old inj r) ↔
      isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires := by
  by_cases on : isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows
  · have a := (prepHeadNumbering_cover h rows order old inj r).mpr on
    have b := (cutHeadNumbering_cover h rows order old inj r).mpr on
    have early : workspacePrefix rows ≤ graphTail h rows :=
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have h₁ : ¬ retireInterval rows (prepHeadNumbering h rows order old inj r) :=
      fun x => (Nat.not_lt_of_ge (early.trans a.1)) x.2
    have h₂ : ¬ retireInterval rows (cutHeadNumbering h rows order old inj r) :=
      fun x => (Nat.not_lt_of_ge (early.trans b.1)) x.2
    rw [← retireBlock_cover h rows order old inj r]
    exact iff_of_false h₁ h₂
  · rw [prepHeadNumbering_fixed h rows order old inj r on]
    exact retireBlock_cover h rows order old inj r

/-- Common fresh numbering that includes both independently ranked unused
intervals. Each refinement leaves every address in the other interval fixed. -/
def extractionFreshNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) : Res c ≃ Fin (Fintype.card (Res c)) :=
  extractionRetireNumbering rows (prepHeadNumbering h rows order old inj)
    (prepRetireInterval_cover h rows order old inj) old inj

def extractionAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (extractionFreshNumbering h rows order old inj)).trans finSumFinEquiv

theorem extractionAmbient_active (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain)
    (live : resourceRelabel h r ∈ retireRoster rows) :
    extractionAmbient s h rows order old inj (.inr r) = retireAmbient s h rows (.inr r) := by
  change finSumFinEquiv (.inr (extractionFreshNumbering h rows order old inj r)) = _
  unfold extractionFreshNumbering
  rw [extractionRetireNumbering_fixed _ _ _ _ _ _ (fun q =>
    q.2 ((retireRoster_mem_of_transport h rows order r).mp live))]
  exact prepHeadAmbient_active s h rows order old inj r live

end

end DepthReduction.Uniform.TerminalMergeReceiver
