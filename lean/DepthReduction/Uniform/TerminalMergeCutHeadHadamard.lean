module

public import DepthReduction.Uniform.TerminalMergeCutHeadLayout
public import DepthReduction.Uniform.TerminalMergeFreshCopyWidth

/-! # The cut-head block agrees with the physical output-Hadamard mask -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition TerminalInput
  TerminalMergeRecords TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private theorem unusedHead_fixed {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (w : PairRes c)
    (off : (Sum.inr (.inl w) : Pos c) ∉ (mergeChain c).wires) :
    resourceRelabel h (.inl w) = .inl w := by
  have empty : (receivers c w).length = 0 := by
    by_contra hit
    exact off (familySlot_in_merge w (Nat.pos_of_ne_zero hit) none)
  have slots : receiverSlotPerm h w none = none := by
    cases e : receiverSlotPerm h w none with
    | none => rfl
    | some k => have room := k.isLt; omega
  unfold resourceRelabel
  change (resFamilyChart c).symm (.inl ⟨w,receiverSlotPerm h w none⟩) = _
  rw [slots]
  rfl

private theorem unusedCutHead_equiv {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) (r : Res c) :
    (isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows) ↔
      isCutRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires ∧ isRetRes c r = false := by
  rw [not_congr (retireRoster_mem_of_transport h rows order r)]
  by_cases live : (Sum.inr r : Pos c) ∈ (mergeChain c).wires
  · simp [live]
  simp only [live,not_false_eq_true,and_true,true_and]
  rcases r with w | ⟨w,k⟩ | b | x
  · rw [unusedHead_fixed h w live]
    simp [isCutPairHead,isCutRes,isRetRes]
  · have hit := familySlot_in_merge w (by have := k.isLt; omega) (some k)
    exact (live hit).elim
  · simp [isCutPairHead,isRetRes,isCutRes,show resourceRelabel h (.inr (.inr (.inl b))) = .inr (.inr (.inl b)) from rfl]
  · simp [isCutPairHead,isCutRes,show resourceRelabel h (.inr (.inr (.inr x))) = .inr (.inr (.inr x)) from rfl]

/-- The allocated interval contributes exactly the unused cut-head part
of the original `C_out` Hadamards. Unused retirement targets and
retiring `W₂` outputs are handled by their separate masks. -/
theorem cutHeadAmbient_cover (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (r : Res s.chain) :
    let start := (activeNames s.chain).length + Fintype.card s.spectators.Wire + graphTail h rows
    (start ≤ (cutHeadAmbient s h rows order old inj (.inr r)).val ∧
      (cutHeadAmbient s h rows order old inj (.inr r)).val < start + Fintype.card (InactiveCutHead rows)) ↔
    isCutRes s.chain r = true ∧ (Sum.inr r : Pos s.chain) ∉ (mergeChain s.chain).wires ∧ isRetRes s.chain r = false := by
  have char := (cutHeadNumbering_cover h rows order old inj r).trans (unusedCutHead_equiv h rows order r)
  change ((activeNames s.chain).length + Fintype.card s.spectators.Wire + graphTail h rows ≤
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + (cutHeadNumbering h rows order old inj r).val ∧
    (activeNames s.chain).length + Fintype.card s.spectators.Wire + (cutHeadNumbering h rows order old inj r).val <
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + graphTail h rows + Fintype.card (InactiveCutHead rows)) ↔ _
  rw [← char]
  omega

end

end DepthReduction.Uniform.TerminalMergeReceiver
