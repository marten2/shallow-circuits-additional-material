module

public import DepthReduction.Efficient.ProbeSixPassSupport

/-! # Complete a public readout record with the auxiliary detector copies -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit Pairing RoundLayout

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- Fill the auxiliary selector copies from the public record. Public
coordinates and detector work retain their original values. -/
def completeSelectors (x : Physical ps cut → Bool) : Physical ps cut → Bool
  | .inl w => x (.inl w)
  | .inr ⟨j,.inl p⟩ => x (.inl (.inl (selectorSource ps cut j p)))
  | .inr ⟨j,.inr w⟩ => x (.inr ⟨j,.inr w⟩)

theorem complete_selectors_public (x : Physical ps cut → Bool) (w : Public ps cut) :
    completeSelectors ps cut x (.inl w) = x (.inl w) := rfl

theorem complete_selectors_value (x : Physical ps cut → Bool) :
    value ps cut (completeSelectors ps cut x) = value ps cut x := by
  funext w
  unfold value
  split <;> rfl

theorem complete_selectors_agree (x : Physical ps cut → Bool) :
    SelectorsAgree ps cut (completeSelectors ps cut x) := by
  intro j p
  rw [complete_selectors_value, embed_selector]
  have member : (selectors ps cut j).get p ∈ names ps cut := (selectorSource ps cut j p).property
  rw [value, dite_eq_left member]
  rfl

theorem complete_selectors_scratch (x : Physical ps cut → Bool) (zero : ScratchZero ps cut x) :
    ScratchZero ps cut (completeSelectors ps cut x) := by
  intro j p
  rw [embed_work]
  exact zero j p

theorem complete_selectors_outside_detector (x : Physical ps cut → Bool) (w : Physical ps cut)
    (outside : w ∉ Set.range (embed ps cut)) : completeSelectors ps cut x w = x w := by
  rcases w with w|⟨j,p|p⟩
  · rfl
  · exact (outside ⟨⟨j,.inl (.inl p)⟩,embed_selector ps cut j p⟩).elim
  · rfl

theorem complete_selectors_mask (x : Physical ps cut → Bool) (p : MaskPosition ps) :
    completeSelectors ps cut x (maskPort ps cut p) = x (maskPort ps cut p) :=
  complete_selectors_outside_detector ps cut x _ (maskPort_outside_detector ps cut p)

/-- On initially blank private controls, completion gives the same word
permutation as the numbered readout's coherent copy layer. -/
theorem complete_selectors_eq_copy (x : Physical ps cut → Bool)
    (zero : ∀ j (p : Control ps cut j), x (embed ps cut ⟨j,.inl (.inl p)⟩) = false) :
    completeSelectors ps cut x = Scatter.copyWord (copySource ps cut) x := by
  funext w
  rcases w with w|⟨j,p|p⟩
  · rfl
  · exact (copy_selector_zero ps cut x j p (zero j p)).symm
  · simp [completeSelectors, Scatter.copyWord, copySource]

/-- The auxiliary output record used by the numbered readout, including
its clean outgoing matching scratch. -/
def completeNumberedOutput (x : Physical ps cut → Bool) : OutgoingPhysical ps cut → Bool :=
  Sum.elim (completeSelectors ps cut x) (fun _ => false)

theorem complete_numbered_output_support (x : Physical ps cut → Bool) (zero : ScratchZero ps cut x) :
    let y := completeNumberedOutput ps cut x
    SelectorsAgree ps cut (y ∘ Sum.inl) ∧ ScratchZero ps cut (y ∘ Sum.inl) ∧
      ∀ p : OutgoingScratch ps, y (.inr p) = false :=
  ⟨complete_selectors_agree ps cut x, complete_selectors_scratch ps cut x zero, fun _ => rfl⟩

/-- Evaluate the all-mask column on the completed record. The observed
mask bits, public selector values and spectator amplitudes are those of
the original word. -/
theorem numbered_pairing_readout_on_completed (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x : Physical ps cut → Bool) (zero : ScratchZero ps cut x) :
    run (numberedPairingReadout ps cut)
      (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (numberedMaskInput ps cut q φ))) (completeNumberedOutput ps cut x) =
      (∏ m : NumberedMask ps, ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
        (rightSites ps m.1) m.2.1 m.2.2 (value ps cut x) (q m)) *
        φ (fun w => x w.val.val) := by
  rw [numbered_pairing_readout_column, ite_eq_left (complete_numbered_output_support ps cut x zero)]
  change (∏ m : NumberedMask ps, ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
    (rightSites ps m.1) m.2.1 m.2.2 (value ps cut (completeSelectors ps cut x)) (q m)) *
      φ (fun w => completeSelectors ps cut x w.val.val) = _
  rw [complete_selectors_value]
  exact congrArg (fun a => _ * φ a) (funext fun w =>
    complete_selectors_outside_detector ps cut x w.val.val w.val.property.1)

end
end DepthReduction.Efficient.ProbeSix.Placement
