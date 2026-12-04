module

public import DepthReduction.Efficient.ProbeSixOutgoingColumn
public import DepthReduction.SeedPlacedKernels

/-! # Place all outgoing Bell rows on the numbered pass -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank FamilyPreparation
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev OutgoingLocal (m : NumberedMask ps) := MaskData ps m ⊕ Fin (outgoingCount ps m)
abbrev OutgoingScratch := (m : NumberedMask ps) × Fin (outgoingCount ps m)
abbrev OutgoingPhysical := Physical ps cut ⊕ OutgoingScratch ps

/-- Every native row uses its existing mask positions and its own fresh scratch. -/
def outgoingPlace : ((m : NumberedMask ps) × OutgoingLocal ps m) ↪ OutgoingPhysical ps cut where
  toFun
    | ⟨m,.inl p⟩ => .inl (maskPort ps cut ⟨m,p⟩)
    | ⟨m,.inr p⟩ => .inr ⟨m,p⟩
  inj' := by
    rintro ⟨m,p|p⟩ ⟨n,q|q⟩ h
    · exact congrArg (fun z : MaskPosition ps => (⟨z.1,.inl z.2⟩ : (m : NumberedMask ps) × OutgoingLocal ps m))
        ((maskPort ps cut).injective (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg (fun z : OutgoingScratch ps => (⟨z.1,.inr z.2⟩ : (m : NumberedMask ps) × OutgoingLocal ps m)) (Sum.inr.inj h)

@[expose] def numberedMasks : List (NumberedMask ps) := Finset.univ.toList

omit [DecidableEq A] in
theorem numberedMasks_nodup : (numberedMasks ps).Nodup := Finset.nodup_toList _

omit [DecidableEq A] in
private theorem all_numbered (m : NumberedMask ps) : m ∈ numberedMasks ps :=
  Finset.mem_toList.mpr (Finset.mem_univ m)

abbrev OutgoingUnused := FamilyPreparation.Unused (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps)
  (numberedMasks_nodup ps)

/-- The outgoing family reserves every ancillary bit and exactly the numbered
mask coordinates on the original register. -/
theorem outgoing_unused_range (w : OutgoingUnused ps cut) :
    ∃ x : Physical ps cut, w.val = .inl x ∧ x ∉ Set.range (maskPort ps cut) := by
  have complete := complete_range (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps)
    (numberedMasks_nodup ps) (all_numbered ps)
  have outside : w.val ∉ Set.range (outgoingPlace ps cut) :=
    fun h => w.property ((Set.ext_iff.mp complete w.val).mpr h)
  rcases eq : w.val with x | ⟨m,p⟩
  · exact ⟨x,rfl,by rintro ⟨⟨m,p⟩,h⟩; exact outside ⟨⟨m,.inl p⟩,(congrArg Sum.inl h).trans eq.symm⟩⟩
  · exact (outside ⟨⟨m,.inr p⟩,eq.symm⟩).elim

/-- A physical word outside the masks is untouched by every outgoing row. -/
@[expose] def outgoingUnusedOf (w : Physical ps cut) (outside : w ∉ Set.range (maskPort ps cut)) :
    OutgoingUnused ps cut := ⟨.inl w, by
  rintro ⟨p,eq⟩
  have placed : outgoingPlace ps cut (index (OutgoingLocal ps) (numberedMasks ps) p) = .inl w := eq
  generalize index (OutgoingLocal ps) (numberedMasks ps) p = d at placed
  rcases d with ⟨m,q|q⟩
  · exact outside ⟨⟨m,q⟩,Sum.inl.inj placed⟩
  · cases placed⟩

/-- The seven-layer outgoing readout of all numbered masks in parallel. -/
def outgoingFamily : Program (OutgoingPhysical ps cut) := by
  classical
  exact FamilyPreparation.program (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps)
    (numberedMasks_nodup ps) (outgoingMaskProgram ps)

/-- An arbitrary spectator state tensored with the clean local input of each outgoing row. -/
def outgoingInput (ψ : (m : NumberedMask ps) → Ket (MaskData ps m)) (φ : Ket (OutgoingUnused ps cut)) :
    Ket (OutgoingPhysical ps cut) :=
  relabel (FamilyPreparation.layout (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps) (numberedMasks_nodup ps))
    (tensor (product (OutgoingLocal ps) (fun m => cleanInput (ψ m)) (numberedMasks ps)) φ)

theorem outgoing_family_depth : depth (outgoingFamily ps cut) ≤ 7 := by
  classical
  unfold outgoingFamily
  apply program_depth
  intro m _
  exact (outgoing_mask_depth ps m).le

private theorem outgoing_tensor_eval (ψ : (m : NumberedMask ps) → Ket (OutgoingLocal ps m))
    (φ : Ket (OutgoingUnused ps cut)) (x : OutgoingPhysical ps cut → Bool) :
    relabel (FamilyPreparation.layout (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps)
      (numberedMasks_nodup ps)) (tensor (product (OutgoingLocal ps) ψ (numberedMasks ps)) φ) x =
      (∏ m, ψ m (fun p => x (outgoingPlace ps cut ⟨m,p⟩))) * φ (x ∘ Subtype.val) := by
  classical
  refine congrArg (fun z : ℂ => z * φ (x ∘ Subtype.val)) ?_
  change product (OutgoingLocal ps) ψ (numberedMasks ps) (x ∘ outgoingPlace ps cut ∘
    index (OutgoingLocal ps) (numberedMasks ps)) = _
  refine (product_value (OutgoingLocal ps) (numberedMasks ps) ψ (x ∘ outgoingPlace ps cut)).trans ?_
  rw [← List.prod_toFinset _ (numberedMasks_nodup ps), numberedMasks, Finset.toList_toFinset]
  rfl

/-- Evaluate the local input product, with all outgoing ancillas zero. -/
theorem outgoing_input_eval (ψ : (m : NumberedMask ps) → Ket (MaskData ps m))
    (φ : Ket (OutgoingUnused ps cut)) (x : OutgoingPhysical ps cut → Bool) :
    outgoingInput ps cut ψ φ x =
      if ∀ p : OutgoingScratch ps, x (.inr p) = false then
        (∏ m, ψ m (fun p => x (.inl (maskPort ps cut ⟨m,p⟩)))) * φ (x ∘ Subtype.val)
      else 0 := by
  classical
  rw [outgoingInput, outgoing_tensor_eval]
  by_cases zero : ∀ p : OutgoingScratch ps, x (.inr p) = false
  · have local_zero (m : NumberedMask ps) (p : Fin (outgoingCount ps m)) :
        x (outgoingPlace ps cut ⟨m,.inr p⟩) = false := zero ⟨m,p⟩
    simp only [zero, ite_true, cleanInput, local_zero, imp_true_iff]
    rfl
  · obtain ⟨⟨m,p⟩,nonzero⟩ := not_forall.mp zero
    rw [ite_eq_right zero]
    have local_vanish : cleanInput (ψ m) (fun z => x (outgoingPlace ps cut ⟨m,z⟩)) = 0 := by
      unfold cleanInput
      exact ite_eq_right (fun h => nonzero (h p))
    rw [Finset.prod_eq_zero (Finset.mem_univ m) local_vanish, zero_mul]

/-- To evaluate an outgoing row, only the input slice at the unchanged
spectators is needed. -/
theorem outgoing_slice_congr (χ η : Ket (OutgoingPhysical ps cut)) (x : OutgoingPhysical ps cut → Bool)
    (same : ∀ y : OutgoingPhysical ps cut → Bool,
      (∀ w : OutgoingUnused ps cut, y w.val = x w.val) → χ y = η y) :
    run (outgoingFamily ps cut) χ x = run (outgoingFamily ps cut) η x := by
  classical
  let e := embedding (OutgoingLocal ps) (outgoingPlace ps cut) (numberedMasks ps) (numberedMasks_nodup ps)
  let p := runTogether (OutgoingLocal ps) (outgoingMaskProgram ps) (numberedMasks ps)
  change run (Seed.Native.Spatial.placed e p) χ x = run (Seed.Native.Spatial.placed e p) η x
  simp only [Seed.Native.Spatial.placed_slice]
  refine congrArg (fun ψ => run p ψ (x ∘ e)) ?_
  funext a
  apply same
  intro w
  exact Seed.Native.Spatial.overwrite_else e x a w.val w.property

theorem outgoing_family_scratch_support (ψ : (m : NumberedMask ps) → Ket (MaskData ps m))
    (φ : Ket (OutgoingUnused ps cut)) (x : OutgoingPhysical ps cut → Bool)
    (dirty : ¬ ∀ p : OutgoingScratch ps, x (.inr p) = false) :
    run (outgoingFamily ps cut) (outgoingInput ps cut ψ φ) x = 0 := by
  classical
  rw [outgoingFamily, outgoingInput, program_exact, outgoing_tensor_eval]
  obtain ⟨⟨m,p⟩,nonzero⟩ := not_forall.mp dirty
  have del := outgoing_mask_scratch_support ps m (ψ m) (fun z => x (outgoingPlace ps cut ⟨m,z⟩))
    (fun q => nonzero (q p))
  rw [Finset.prod_eq_zero (Finset.mem_univ m) del, zero_mul]

/-- The physical family realizes every native mask branch in parallel, while
keeping an arbitrary spectator amplitude. -/
theorem outgoing_family_branches (v : Wire → Bool) (q : MaskInput ps) (φ : Ket (OutgoingUnused ps cut))
    (x : OutgoingPhysical ps cut → Bool)
    (record : ∀ p : MaskPosition ps, x (.inl (maskPort ps cut p)) = v (maskName ps p))
    (zero : ∀ p : OutgoingScratch ps, x (.inr p) = false) :
    run (outgoingFamily ps cut) (outgoingInput ps cut (fun m => ProbeSix.maskMatrix (innerCut ps cut m.1)
      (leftSites ps m.1) (rightSites ps m.1) m.2.1 m.2.2 v (q m)) φ) x =
    (∏ m : NumberedMask ps, ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 v (q m)) * φ (x ∘ Subtype.val) := by
  classical
  rw [outgoingFamily, outgoingInput, program_exact, outgoing_tensor_eval]
  refine congrArg (fun z : ℂ => z * φ (x ∘ Subtype.val)) ?_
  apply Finset.prod_congr rfl
  intro m _
  have assignment : (fun p => x (outgoingPlace ps cut ⟨m,p⟩)) =
      Sum.elim (fun p => v (maskName ps ⟨m,p⟩)) (fun _ => false) := by
    funext p
    cases p with
    | inl p => exact record ⟨m,p⟩
    | inr p => exact zero ⟨m,p⟩
  rw [assignment]
  exact outgoing_mask_branch ps cut m v (q m)

end
end DepthReduction.Efficient.ProbeSix.Placement
