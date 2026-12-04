module

public import DepthReduction.Efficient.ProbeSixNumberedPass

/-! # The exact support of the numbered six-qubit readout -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

private theorem local_outside_support (x : Physical ps cut → Bool) (j : RoundJob ps cut) (a b : Bool)
    (outside : (∃ p : Control ps cut j, x (embed ps cut ⟨j,.inl (.inl p)⟩) ≠
        value ps cut x ((selectors ps cut j).get p)) ∨
      (∃ w : Work ps cut j, x (embed ps cut ⟨j,.inr w⟩) ≠ false)) :
    run (localReadout ps cut j) (localInput ps cut (value ps cut x) j a b)
      (fun p => x (embed ps cut ⟨j,p⟩)) = 0 := by
  let t := selectors ps cut j
  let selector : Control ps cut j → Bool := fun p => x (embed ps cut ⟨j,.inl (.inl p)⟩)
  let expected := value ps cut x ∘ t.get
  let word : Ports → Bool := fun p => x (embed ps cut ⟨j,.inl (.inr p)⟩)
  let work : Work ps cut j → Bool := fun p => x (embed ps cut ⟨j,.inr p⟩)
  let z := Sum.elim (Sum.elim selector word) work
  have assignment : (fun p => x (embed ps cut ⟨j,p⟩)) = z := by
    funext p
    rcases p with (p|p)|p <;> rfl
  rw [assignment]
  change run (runReadout (List.finRange t.length)) (cleanInput (readoutInput (basis expected) a b)) z = 0
  by_cases clean : ∀ w, work w = false
  · have hwork : work = fun _ => false := funext clean
    have hctrl : selector ≠ expected := by
      rcases outside with ⟨p,ne⟩ | ⟨p,ne⟩
      · exact fun eq => ne (congrFun eq p)
      · exact (ne (clean p)).elim
    have placed : z = Sum.elim (Sum.elim selector word) (fun _ => false) :=
      congrArg (Sum.elim (Sum.elim selector word)) hwork
    rw [placed, branch_action (List.finRange t.length) (basis expected) selector a b word]
    simp [basis, hctrl]
  · rw [runReadout, run_append, CubicStage.Fast.exact_action _ (signs_degree _) (signs_nonempty _),
      logical_action]
    simp only [cleanInput]
    exact ite_eq_right (fun h => clean (fun w => h w))

/-- The loaded detector has zero amplitude outside the agreeing selector and
clean scratch support, for arbitrary input on its unused wires. -/
theorem loaded_readout_outside_support (x : Physical ps cut → Bool) (χ : Ket (Unused ps cut))
    (outside : ¬ (SelectorsAgree ps cut x ∧ ScratchZero ps cut x)) :
    run (loadedReadoutClocks ps cut).program
      (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false) χ) x = 0 := by
  classical
  obtain ⟨j,failed⟩ : ∃ j : RoundJob ps cut,
      (∃ p : Control ps cut j, x (embed ps cut ⟨j,.inl (.inl p)⟩) ≠
        value ps cut x ((selectors ps cut j).get p)) ∨
      (∃ p : Work ps cut j, x (embed ps cut ⟨j,.inr p⟩) ≠ false) := by
    rcases not_and_or.mp outside with sel | zero
    · obtain ⟨j,h⟩ := not_forall.mp sel
      exact ⟨j,Or.inl (not_forall.mp h)⟩
    · obtain ⟨j,h⟩ := not_forall.mp zero
      exact ⟨j,Or.inr (not_forall.mp h)⟩
  let boot := cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
  let part (l : RoundGroup ps → Bool × Bool) := bellSpectator ps cut (fun g => (l g).1)
    (fun g => (l g).2) (bellCoefficient ps cut χ l)
  have linear : boot χ = ∑ l, boot (part l) := by
    have exp : χ = ∑ l, part l := bell_spectator_expansion ps cut χ
    conv_lhs => rw [exp]
    funext y
    simp only [boot, cold, relabel, tensor, Finset.sum_apply, Finset.mul_sum]
  change run (loadedReadoutClocks ps cut).program (boot χ) x = 0
  rw [linear, ← linearRun_apply, map_sum]
  simp only [Finset.sum_apply, linearRun_apply]
  apply Finset.sum_eq_zero
  intro labels _
  rw [show boot (part labels) = cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
    (bellSpectator ps cut (fun g => (labels g).1) (fun g => (labels g).2) (bellCoefficient ps cut χ labels)) from rfl]
  rw [coherent_loaded_native_tensor]
  have bad := local_outside_support ps cut x j (labels (jobGroup ps cut j)).1 (labels (jobGroup ps cut j)).2 failed
  have vanish (F : RoundJob ps cut → ℂ) (h : F j = 0) : ((jobs ps cut).map F).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ j),h⟩)
  rw [vanish _ bad, zero_mul]

/-- A detector output outside its support contributes zero after the Bell
rows as well. The outgoing rows never alter a detector record. -/
theorem numbered_readout_detector_support (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x : OutgoingPhysical ps cut → Bool)
    (outside : ¬ (SelectorsAgree ps cut (x ∘ Sum.inl) ∧ ScratchZero ps cut (x ∘ Sum.inl))) :
    run (numberedPairingReadout ps cut)
      (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (numberedMaskInput ps cut q φ))) x = 0 := by
  classical
  rw [numbered_pairing_readout_clean]
  calc
    _ = run (outgoingFamily ps cut) 0 x := by
      apply outgoing_slice_congr
      intro y agree
      have same : SameOutsideMasks ps cut (y ∘ Sum.inl) (x ∘ Sum.inl) := by
        intro p h
        exact agree (outgoingUnusedOf ps cut p h)
      have off : ¬ (SelectorsAgree ps cut (y ∘ Sum.inl) ∧ ScratchZero ps cut (y ∘ Sum.inl)) := by
        intro good
        exact outside ⟨mask_values_keep_selectors ps cut _ _ same good.1,
          mask_values_keep_scratch ps cut _ _ same good.2⟩
      simp only [cleanInput, loaded_readout_outside_support ps cut _ _ off, ite_self]
      rfl
    _ = 0 := by rw [← linearRun_apply, map_zero]; rfl

open scoped Classical in
/-- The numbered circuit's entry for every output word, including those with
zero amplitude because a selector copy disagrees or scratch is nonzero. -/
theorem numbered_pairing_readout_column (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x : OutgoingPhysical ps cut → Bool) :
    run (numberedPairingReadout ps cut)
      (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (numberedMaskInput ps cut q φ))) x =
    if SelectorsAgree ps cut (x ∘ Sum.inl) ∧ ScratchZero ps cut (x ∘ Sum.inl) ∧
      (∀ p : OutgoingScratch ps, x (.inr p) = false) then
      (∏ m : NumberedMask ps, ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
        (rightSites ps m.1) m.2.1 m.2.2 (value ps cut (x ∘ Sum.inl)) (q m)) *
        φ (fun w => x (.inl w.val.val))
    else 0 := by
  classical
  by_cases detector : SelectorsAgree ps cut (x ∘ Sum.inl) ∧ ScratchZero ps cut (x ∘ Sum.inl)
  · by_cases outgoing : ∀ p : OutgoingScratch ps, x (.inr p) = false
    · rw [ite_eq_left ⟨detector.1, detector.2, outgoing⟩]
      exact numbered_pairing_readout_exact ps cut q φ x detector.1 detector.2 outgoing
    · rw [ite_eq_right (fun h => outgoing h.2.2), numbered_pairing_readout_slice ps cut q φ x detector.1 detector.2]
      exact outgoing_family_scratch_support ps cut _ _ x outgoing
  · rw [ite_eq_right (fun h => detector ⟨h.1,h.2.1⟩)]
    exact numbered_readout_detector_support ps cut q φ x detector

end
end DepthReduction.Efficient.ProbeSix.Placement
