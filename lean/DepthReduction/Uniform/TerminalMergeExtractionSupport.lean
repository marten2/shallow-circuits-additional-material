module

public import DepthReduction.Uniform.TerminalMergeExtractionBoundary

/-! # Receiver-copy support of the measured merge gadget -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Manuscript.Pair Manuscript.Pair.PairData Merge Paper.Composition TerminalInput TerminalMergeRecords

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem notCopied_of_work {P : PairData} (a : PairWire P) (ha : a.workY ≠ none) :
    isCopied a = false := by
  cases a <;> first | rfl | exact (ha rfl).elim

theorem measured_receiver_invariant (s : RoundState) (hd : IsHD s.chain)
    (hro : NoReadOnly s.chain) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (x : s.old.Wire → Bool) (z : Wl s.chain s.spectators.Wire → Bool)
    (hz : (mergeGadget s).measured x z ≠ 0) :
    (z ∘ Sum.inr) ∘ (resourceRelabel h) = z ∘ Sum.inr := by
  let c := s.chain
  let V := s.spectators.Wire
  let π := outPerm c V
  obtain ⟨d⟩ := inv_upTo hd hro (nPairs c) le_rfl
  obtain ⟨G, _, hGs, hGa⟩ := final_amp (logicalAt s (nPairs c)) d.γ d.reads d.supp d.amp
  rw [Merge.measured_eq s hd x, run_outSwaps] at hz
  change finalOp c V _ (z ∘ π) ≠ 0 at hz
  rw [hGa] at hz
  have supp := (hGs _ (left_ne_zero_of_mul hz)).1
  have copies (w : PairRes c) (k : Fin (nCopies c w)) :
      z (.inr (.inr (.inl ⟨w,k⟩))) = z (.inr (.inl w)) := by
    have ok := ((supp_mono supp (show w.1.val + 1 ≤ nPairs c by omega)).2 w.1.isLt).1 ⟨w,k⟩ rfl
    have fixCopy : π (copyW ⟨w,k⟩) = copyW ⟨w,k⟩ := by
      apply outPerm_fixRes
      intro b r hr
      obtain ⟨_,_,rfl⟩ := outRes_spec hr
      simp
    have hw : w.2.1.workY = none := by
      by_contra hn
      have nc : isCopied w.2.1 = false := notCopied_of_work _ hn
      have := nCopies_eq_zero (w := w) nc
      have := k.isLt
      omega
    have fixHead : π (headW w) = headW w := by
      have eq := outPerm_pw_head (V := V) hd w.1 w.2.1 w.2.2 hw
      rw [pw_head w.1 w.2.1 w.2.2] at eq
      exact eq
    change z (copyW (V := V) ⟨w,k⟩) = z (headW (V := V) w)
    exact (show z (π (copyW ⟨w,k⟩)) = z (π (headW w)) from ok) |> fun e => by rwa [fixCopy,fixHead] at e
  have slot (w : PairRes c) (j : FamilySlot w) :
      z (.inr ((resFamilyChart c).symm (.inl ⟨w,j⟩))) = z (.inr (.inl w)) := by
    cases j with
    | none => rfl
    | some k => exact copies w k
  funext r
  rcases r with w | ⟨w,k⟩ | rest
  · exact slot w (receiverSlotPerm h w none)
  · exact (slot w (receiverSlotPerm h w (some k))).trans (copies w k).symm
  · rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
