module

public import DepthReduction.Uniform.TerminalMergeFreshSources
public import DepthReduction.Uniform.TerminalMergeRecursivePlacement

/-! # Physical placement of the active merge wires

Within the merge allocation, place the fresh wires read by the emitted
banks first, in their last-occurrence order. The incoming data and old
spectator blocks keep their order. This chart lets the emitted names
determine the active physical mask without enumerating private scratch.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false

def resFamilyChart (c : ActiveChain) :
    Merge.Res c ≃ (Σ w : Merge.PairRes c, FamilySlot w) ⊕ Merge.RetT c ⊕ Merge.PassScratch c where
  toFun
    | .inl w => .inl ⟨w, none⟩
    | .inr (.inl ⟨w,k⟩) => .inl ⟨w, some k⟩
    | .inr (.inr x) => .inr x
  invFun
    | .inl ⟨w, none⟩ => .inl w
    | .inl ⟨w, some k⟩ => .inr (.inl ⟨w,k⟩)
    | .inr x => .inr (.inr x)
  left_inv := by rintro (w | ⟨w,k⟩ | x) <;> rfl
  right_inv := by rintro (⟨w, _ | k⟩ | x) <;> rfl

/-- The restriction of the receiver relabel to the fresh allocation. -/
def resourceRelabel {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) : Equiv.Perm (Merge.Res c) :=
  (resFamilyChart c).trans ((Equiv.sumCongr (Equiv.sigmaCongrRight (receiverSlotPerm h))
    (Equiv.refl _)).trans (resFamilyChart c).symm)

theorem receiverRelabel_fresh {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Merge.Res c) :
    receiverRelabel h (.inr w) = .inr (resourceRelabel h w) := by
  rcases w with a | ⟨a,k⟩ | x
  · unfold receiverRelabel resourceRelabel
    change (posFamilyChart c).symm (.inr (.inl ⟨a, receiverSlotPerm h a none⟩)) =
      .inr ((resFamilyChart c).symm (.inl ⟨a, receiverSlotPerm h a none⟩))
    cases receiverSlotPerm h a none <;> rfl
  · unfold receiverRelabel resourceRelabel
    change (posFamilyChart c).symm (.inr (.inl ⟨a, receiverSlotPerm h a (some k)⟩)) =
      .inr ((resFamilyChart c).symm (.inl ⟨a, receiverSlotPerm h a (some k)⟩))
    cases receiverSlotPerm h a (some k) <;> rfl
  · rfl

def freshPart {c : ActiveChain} : Merge.Pos c → Option (Merge.Res c)
  | .inl _ => none
  | .inr w => some w

/-- Actual fresh active wires, in the same order as on the output tape. -/
def activeFreshNames {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) : List (Merge.Res c) :=
  (activeNames (transportedChain bs h)).filterMap freshPart

theorem activeFreshNames_mem {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Merge.Res c) :
    w ∈ activeFreshNames h ↔ Sum.inr w ∈ (transportedChain bs h).wires := by
  rw [← activeNames_mem]
  simp only [activeFreshNames, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp [freshPart] at he
    case inr a => subst a; exact ha
  · intro hw
    exact ⟨.inr w, hw, rfl⟩

theorem activeFreshNames_nodup {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) : (activeFreshNames h).Nodup := by
  unfold activeFreshNames activeNames
  apply (List.nodup_dedup _).filterMap
  intro a b x ha hb
  cases a <;> cases b <;> simp [freshPart] at ha hb ⊢
  exact ha.trans hb.symm

private def compactFreshPrefix {α : Type} [Fintype α] [DecidableEq α] (ws : List α)
    (hn : ws.Nodup) : α ≃ Fin (Fintype.card α) := by
  let On := {a // a ∈ ws}
  let Off := {a // a ∉ ws}
  let e : α ≃ Fin ws.length ⊕ Fin (Fintype.card Off) :=
    (Equiv.sumCompl (fun a => a ∈ ws)).symm.trans
      (Equiv.sumCongr (hn.getEquiv _).symm (Fintype.equivFin Off))
  have size := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at size
  exact (e.trans finSumFinEquiv).trans (finCongr size.symm)

private theorem compactFreshPrefix_active {α : Type} [Fintype α] [DecidableEq α] (ws : List α)
    (hn : ws.Nodup) (w : α) (hp : w ∈ ws) :
    (compactFreshPrefix ws hn w).val = ws.idxOf w := by
  simp only [compactFreshPrefix, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Equiv.sumCompl_symm_apply_of_pos hp, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd]
  rfl

private theorem compactFreshPrefix_bounds {α : Type} [Fintype α] [DecidableEq α] (ws : List α)
    (hn : ws.Nodup) (w : α) : (compactFreshPrefix ws hn w).val < ws.length ↔ w ∈ ws := by
  by_cases hp : w ∈ ws
  · rw [compactFreshPrefix_active ws hn w hp]
    exact ⟨fun _ => hp, fun _ => List.idxOf_lt_length_of_mem hp⟩
  · simp only [compactFreshPrefix, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      Equiv.sumCompl_symm_apply_of_neg hp, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd, hp, iff_false]
    omega

/-- The order of fresh physical wires for the actual merge circuit.
The receiver permutation is carried through its original allocation. -/
@[no_expose] def freshMergeNumbering {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) :
    Merge.Res c ≃ Fin (Fintype.card (Merge.Res c)) :=
  (resourceRelabel h).trans (compactFreshPrefix (activeFreshNames h) (activeFreshNames_nodup h))

theorem freshMergeNumbering_active {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Merge.Res c)
    (hw : Sum.inr w ∈ (Merge.mergeChain c).wires) :
    (freshMergeNumbering h w).val = @List.idxOf _ (@instBEqOfDecidableEq _ (Merge.decRes c))
      (resourceRelabel h w) (activeFreshNames h) := by
  change (compactFreshPrefix (activeFreshNames h) (activeFreshNames_nodup h) (resourceRelabel h w)).val = _
  apply compactFreshPrefix_active
  rw [activeFreshNames_mem, ← receiverRelabel_fresh, transported_wires]
  exact hw

theorem freshMergeNumbering_bounds {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (Merge.symBanks c)) (w : Merge.Res c) :
    (freshMergeNumbering h w).val < (activeFreshNames h).length ↔
      Sum.inr w ∈ (Merge.mergeChain c).wires := by
  change (compactFreshPrefix (activeFreshNames h) (activeFreshNames_nodup h) (resourceRelabel h w)).val <
    (activeFreshNames h).length ↔ _
  rw [compactFreshPrefix_bounds, activeFreshNames_mem, ← receiverRelabel_fresh, transported_wires]

end

end DepthReduction.Uniform.TerminalMergeReceiver
