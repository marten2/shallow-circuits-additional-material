module

public import DepthReduction.Efficient.ProbeSixOutgoingFamily
public import DepthReduction.Efficient.ProbeSixSelectorSupport

/-! # The numbered detector pass followed by its outgoing Bell rows -/

public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit NativeBank
open Pairing RoundLayout ProbeProgram

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

/-- The native detector and outgoing Bell readout on the same mask wires. -/
def numberedPairingReadout : Program (OutgoingPhysical ps cut) :=
  parallel (loadedReadoutClocks ps cut).program ([] : Program (OutgoingScratch ps)) ++ outgoingFamily ps cut

theorem numbered_pairing_readout_depth : depth (numberedPairingReadout ps cut) ≤ 24 := by
  simp only [numberedPairingReadout, depth, List.length_append]
  change depth (parallel (loadedReadoutClocks ps cut).program ([] : Program (OutgoingScratch ps))) +
    depth (outgoingFamily ps cut) ≤ 24
  rw [parallel_depth, show depth ([] : Program (OutgoingScratch ps)) = 0 from rfl, Nat.max_zero]
  exact Nat.add_le_add (loaded_readout_depth ps cut) (outgoing_family_depth ps cut)

private theorem clean_is_tensor {W D : Type} [Fintype D] (ψ : Ket W) :
    cleanInput (A := D) ψ = tensor ψ (basis (fun _ : D => false)) := by
  classical
  funext x
  have ancilla : (x ∘ Sum.inr : D → Bool) = (fun _ => false) ↔ ∀ d : D, x (.inr d) = false :=
    funext_iff
  simp [cleanInput, tensor, basis, ancilla]

theorem numbered_pairing_readout_clean (ψ : Ket (Physical ps cut)) :
    run (numberedPairingReadout ps cut) (cleanInput ψ) =
      run (outgoingFamily ps cut) (cleanInput (run (loadedReadoutClocks ps cut).program ψ)) := by
  rw [numberedPairingReadout, run_append]
  simp only [clean_is_tensor, parallel_run, run_nil]

/-- On an agreeing detector output, the entire input slice to the outgoing
Bell program factors into clean local mask matrices. -/
theorem numbered_pairing_readout_slice (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x : OutgoingPhysical ps cut → Bool)
    (sel : SelectorsAgree ps cut (x ∘ Sum.inl)) (zero : ScratchZero ps cut (x ∘ Sum.inl)) :
    run (numberedPairingReadout ps cut)
      (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (numberedMaskInput ps cut q φ))) x =
    run (outgoingFamily ps cut) (outgoingInput ps cut
      (fun m => ProbeSix.maskMatrix (innerCut ps cut m.1) (leftSites ps m.1)
        (rightSites ps m.1) m.2.1 m.2.2 (value ps cut (x ∘ Sum.inl)) (q m))
      (fun _ => φ (fun w => x (.inl w.val.val)))) x := by
  classical
  rw [numbered_pairing_readout_clean]
  apply outgoing_slice_congr
  intro y agree
  have same : SameOutsideMasks ps cut (x ∘ Sum.inl) (y ∘ Sum.inl) := by
    intro p outside
    exact (agree (outgoingUnusedOf ps cut p outside)).symm
  rw [outgoing_input_eval, cleanInput]
  by_cases y_clean : ∀ p : OutgoingScratch ps, y (.inr p) = false
  · simp only [ite_eq_left y_clean]
    exact numbered_matrix_on_slice ps cut q φ (x ∘ Sum.inl) (y ∘ Sum.inl) same sel zero
  · simp only [ite_eq_right y_clean]

/-- The native pass contracts to the product of its normalized symbolic
mask branches, with arbitrary coherent amplitudes on the other input wires. -/
theorem numbered_pairing_readout_exact (q : MaskInput ps) (φ : Ket (OutsideMasks ps cut))
    (x : OutgoingPhysical ps cut → Bool)
    (sel : SelectorsAgree ps cut (x ∘ Sum.inl)) (zero : ScratchZero ps cut (x ∘ Sum.inl))
    (scratch : ∀ p : OutgoingScratch ps, x (.inr p) = false) :
    run (numberedPairingReadout ps cut)
      (cleanInput (cold ps cut (fun _ => false) (fun _ => false) (fun _ => false)
        (numberedMaskInput ps cut q φ))) x =
    (∏ m : NumberedMask ps, ProbeSix.maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
      (rightSites ps m.1) m.2.1 m.2.2 (value ps cut (x ∘ Sum.inl)) (q m)) *
      φ (fun w => x (.inl w.val.val)) := by
  rw [numbered_pairing_readout_slice ps cut q φ x sel zero]
  exact outgoing_family_branches ps cut (value ps cut (x ∘ Sum.inl)) q _ x
    (fun p => (value_maskPort ps cut (x ∘ Sum.inl) p).symm) scratch

end
end DepthReduction.Efficient.ProbeSix.Placement
