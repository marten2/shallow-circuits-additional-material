module

public import DepthReduction.Uniform.TerminalMergeRetireRoster
public import DepthReduction.Manuscript.MergePassAux0

/-! # Physical numbering for retire initialization

The active numbering stays in the source bank order. The inactive
retire wires form a contiguous block immediately after the active prefix.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [Fintype A] [DecidableEq A]

private abbrev Off (ws : List A) := {w : A // w ∉ ws}
private abbrev OffOn (ws : List A) (select : A → Bool) := {w : Off ws // select w.val = true}
private abbrev OffOff (ws : List A) (select : A → Bool) := {w : Off ws // ¬ select w.val = true}

private def offCount (ws : List A) (select : A → Bool) : ℕ := Fintype.card (OffOn ws select)

private def refinedPrefixChart (ws : List A) (nd : ws.Nodup) (select : A → Bool) :
    A ≃ Fin ws.length ⊕ Fin (offCount ws select) ⊕ Fin (Fintype.card (OffOff ws select)) :=
  (Equiv.sumCompl (fun a => a ∈ ws)).symm.trans
    (Equiv.sumCongr (nd.getEquiv _).symm
      ((Equiv.sumCompl (fun a : Off ws => select a.val = true)).symm.trans
        (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))))

private theorem refinedPrefixCard (ws : List A) (nd : ws.Nodup) (select : A → Bool) :
    ws.length + (offCount ws select + Fintype.card (OffOff ws select)) = Fintype.card A := by
  have := (Fintype.card_congr (refinedPrefixChart ws nd select)).symm
  simpa only [Fintype.card_sum,Fintype.card_fin] using this

private def refinedPrefix (ws : List A) (nd : ws.Nodup) (select : A → Bool) :
    A ≃ Fin (Fintype.card A) :=
  (refinedPrefixChart ws nd select).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (refinedPrefixCard ws nd select))))

private theorem refinedPrefix_active (ws : List A) (nd : ws.Nodup) (select : A → Bool)
    (w : A) (hw : w ∈ ws) : (refinedPrefix ws nd select w).val = ws.idxOf w := by
  simp only [refinedPrefix,refinedPrefixChart,Equiv.trans_apply,finCongr_apply,Fin.val_cast,
    Equiv.sumCompl_symm_apply_of_pos hw,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,
    finSumFinEquiv_apply_left,Fin.val_castAdd]
  rfl

private theorem refinedPrefix_off (ws : List A) (nd : ws.Nodup) (select : A → Bool)
    (w : A) (hw : w ∉ ws) :
    let i := (refinedPrefix ws nd select w).val
    ws.length ≤ i ∧ (i - ws.length < offCount ws select ↔ select w = true) := by
  let v : Off ws := ⟨w,hw⟩
  let e := (Equiv.sumCompl (fun a : Off ws => select a.val = true)).symm
  have pos : (refinedPrefix ws nd select w).val =
      ws.length + (finSumFinEquiv ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)) (e v))).val := by
    simp only [refinedPrefix,refinedPrefixChart,Equiv.trans_apply,finCongr_apply,Fin.val_cast,
      Equiv.sumCompl_symm_apply_of_neg hw,Equiv.sumCongr_apply,Sum.map_inr,
      finSumFinEquiv_apply_right,Fin.val_natAdd]
    rfl
  change ws.length ≤ (refinedPrefix ws nd select w).val ∧ _
  rw [pos,Nat.add_sub_cancel_left]
  by_cases hs : select w = true
  · have eq : e v = .inl ⟨v,hs⟩ := Equiv.sumCompl_symm_apply_of_pos (p := fun a : Off ws => select a.val = true) (a := v) hs
    rw [eq]
    simp only [Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]
    exact ⟨Nat.le_add_right ..,fun _ => hs,fun _ => (Fintype.equivFin (OffOn ws select) ⟨v,hs⟩).isLt⟩
  · have eq : e v = .inr ⟨v,hs⟩ := Equiv.sumCompl_symm_apply_of_neg (p := fun a : Off ws => select a.val = true) (a := v) hs
    rw [eq]
    simp only [Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
    constructor
    · exact Nat.le_add_right ..
    · constructor
      · intro small
        exact False.elim ((not_lt_of_ge (show offCount ws select ≤ _ from Nat.le_add_right ..)) small)
      · intro yes
        exact False.elim (hs yes)

private theorem selectedCard_split (ws : List A) (nd : ws.Nodup) (select : A → Bool) :
    Fintype.card {w : A // select w = true} =
      (ws.filter select).length + offCount ws select := by
  let L := {w : A // select w = true}
  let Yes := {w : L // w.val ∈ ws}
  let No := {w : L // w.val ∉ ws}
  have split : Fintype.card L = Fintype.card Yes + Fintype.card No := by
    simpa only [Fintype.card_sum] using
      (Fintype.card_congr (Equiv.sumCompl (fun w : L => w.val ∈ ws))).symm
  let eYes : Yes ≃ {w : A // w ∈ ws.filter select} :=
    { toFun := fun w => ⟨w.val.val,List.mem_filter.mpr ⟨w.property,w.val.property⟩⟩
      invFun := fun w => ⟨⟨w.val,(List.mem_filter.mp w.property).2⟩,(List.mem_filter.mp w.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eNo : No ≃ OffOn ws select :=
    { toFun := fun w => ⟨⟨w.val.val,w.property⟩,w.val.property⟩
      invFun := fun w => ⟨⟨w.val.val,w.property⟩,w.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cardYes : Fintype.card Yes = (ws.filter select).length := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (eYes.trans ((nd.filter select).getEquiv _).symm)
  exact split.trans (congrArg₂ Nat.add cardYes (Fintype.card_congr eNo))

private theorem isRetRes_card (c : ActiveChain) :
    Fintype.card {w : Res c // isRetRes c w = true} = Fintype.card (RetT c) := by
  let e : RetT c ≃ {w : Res c // isRetRes c w = true} :=
    { toFun := fun r => ⟨.inr (.inr (.inl r)),rfl⟩
      invFun := fun w => match w with
        | ⟨.inr (.inr (.inl r)),_⟩ => r
        | ⟨.inl _,h⟩ => False.elim (by simp [isRetRes] at h)
        | ⟨.inr (.inl _),h⟩ => False.elim (by simp [isRetRes] at h)
        | ⟨.inr (.inr (.inr _)),h⟩ => False.elim (by simp [isRetRes] at h)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨w,h⟩
        rcases w with r | k | b | x <;> first | rfl | simp [isRetRes] at h }
  exact (Fintype.card_congr e).symm

theorem resourceRelabel_isRet {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Res c) :
    isRetRes c (resourceRelabel h w) = isRetRes c w := by
  rcases w with p | ⟨p,j⟩ | b | x
  · change isRetRes c ((resFamilyChart c).symm (.inl ⟨p,receiverSlotPerm h p none⟩)) = _
    cases receiverSlotPerm h p none <;> rfl
  · change isRetRes c ((resFamilyChart c).symm (.inl ⟨p,receiverSlotPerm h p (some j)⟩)) = _
    cases receiverSlotPerm h p (some j) <;> rfl
  · rfl
  · rfl

/-- The active wires use their ranks in the actual emitted factor-bank order. -/
@[no_expose] def retireFreshNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (rows : List (Poly (Pos c))) :
    Res c ≃ Fin (Fintype.card (Res c)) :=
  (resourceRelabel h).trans (refinedPrefix (retireRoster rows) (retireRoster_nodup rows) (isRetRes c))

theorem retireFreshNumbering_active {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (rows : List (Poly (Pos c))) (w : Res c)
    (live : resourceRelabel h w ∈ retireRoster rows) :
    (retireFreshNumbering h rows w).val = @List.idxOf _ (@instBEqOfDecidableEq _ (Merge.decRes c))
      (resourceRelabel h w) (retireRoster rows) :=
  refinedPrefix_active _ _ _ _ live

theorem retireFreshNumbering_off {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (rows : List (Poly (Pos c))) (w : Res c)
    (off : resourceRelabel h w ∉ retireRoster rows) :
    let i := (retireFreshNumbering h rows w).val
    let l := retireRoster rows
    l.length ≤ i ∧
      (i-l.length < Fintype.card (RetT c) - (l.filter (isRetRes c)).length ↔ isRetRes c w = true) := by
  let ws := retireRoster rows
  have region := refinedPrefix_off ws (retireRoster_nodup rows) (isRetRes c) (resourceRelabel h w) off
  have exactCount : offCount ws (isRetRes c) = Fintype.card (RetT c) - (ws.filter (isRetRes c)).length := by
    have cards := selectedCard_split ws (retireRoster_nodup rows) (isRetRes c)
    rw [isRetRes_card c] at cards
    rw [cards,Nat.add_sub_cancel_left]
  dsimp only at region
  rw [exactCount,resourceRelabel_isRet h w] at region
  exact region

/-- The active and inactive-retire blocks fit in the allocated fresh register. -/
theorem retireFreshPrefixFits {c : ActiveChain} (rows : List (Poly (Pos c))) :
    (retireRoster rows).length + (Fintype.card (RetT c) -
      ((retireRoster rows).filter (isRetRes c)).length) ≤ Fintype.card (Res c) := by
  let ws := retireRoster rows
  have count : offCount ws (isRetRes c) =
      Fintype.card (RetT c) - (ws.filter (isRetRes c)).length := by
    have parts := selectedCard_split ws (retireRoster_nodup rows) (isRetRes c)
    rw [isRetRes_card c] at parts
    rw [parts,Nat.add_sub_cancel_left]
  have fit := refinedPrefixCard ws (retireRoster_nodup rows) (isRetRes c)
  change ws.length + _ ≤ _
  rw [← count,← fit]
  omega

/-- All fresh wires keep physical identities under the receiver relabeling.
Its active prefix is ordered by the emitted bank and the remaining retire
targets form the next block. -/
def retireAmbient (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain))) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  (Equiv.sumCongr (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (retireFreshNumbering h rows)).trans finSumFinEquiv

theorem retireAmbient_fresh_val (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (w : Res s.chain) :
    (retireAmbient s h rows (.inr w)).val = (activeNames s.chain).length +
      Fintype.card s.spectators.Wire + (retireFreshNumbering h rows w).val := by
  rfl

/-- When using the original transported row order, both placements agree
on every position in the active output of the merge. -/
theorem retireAmbient_active (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks s.chain))
    (w : (s.old.sum (Merge.mergeEmitter.fresh s)).Wire)
    (live : w ∈ Set.range (Merge.mergeEmitter.placeOver s)) :
    retireAmbient s h (transportedBanks bs h) w = mergeFreshAmbient s h w := by
  rcases w with a | r
  · rfl
  · obtain ⟨x,hx⟩ := live
    rcases x with ⟨x,hxw⟩
    cases x with
    | inl a => cases hx
    | inr x =>
      have eq : x = r := Sum.inr.inj hx
      subst x
      have present : (resourceRelabel h r) ∈ retireRoster (transportedBanks bs h) := by
        change (resourceRelabel h r) ∈ activeFreshNames h
        rw [activeFreshNames_mem,← receiverRelabel_fresh,transported_wires]
        exact hxw
      change finSumFinEquiv (.inr (retireFreshNumbering h (transportedBanks bs h) r)) =
        finSumFinEquiv (.inr (freshMergeNumbering h r))
      congr 2
      apply Fin.ext
      rw [retireFreshNumbering_active h _ r present,freshMergeNumbering_active h r hxw]
      rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
