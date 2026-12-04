module

public import DepthReduction.Efficient.ProbeSixReceivingSite
public import DepthReduction.Efficient.ProbeSixFactoryColumns

/-! # Product of the numbered six-qubit receiving-site contractions -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Bank Circuit Pairing RoundLayout OccurrenceGraph SiteCompiler
open Preparation.SiteReadout
open Paper.Composition.RoundState (coordAll xorShift position_sum)
open OrderedData (walsh readNormalization from_eigenvalue)
open Preparation.SlotSupport (coefficient)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

/-- One receiving site in the same numbering as the native masks. -/
abbrev NumberedReceiver := (b : PairIndex ps) × Fin (rightSites ps b).length

abbrev receiverSite (r : NumberedReceiver ps) := (rightSites ps r.1).get r.2

abbrev ReceiverData := (r : NumberedReceiver ps) → Left.Data (receiverSite ps r).axes.length

abbrev ReceiverLocations := (r : NumberedReceiver ps) → Left.Locations (receiverSite ps r).axes.length

abbrev ReceiverTuples := (r : NumberedReceiver ps) → SignTuple (receiverSite ps r).axes.length

def receiverTuple (t : SignTuples ps) (r : NumberedReceiver ps) : SignTuple (receiverSite ps r).axes.length :=
  let q : BlockSite ps := ⟨r.1,.inr r.2⟩
  cast (congrArg (fun a : OldSite A => SignTuple a.axes.length) (occurrence_old ps q))
    (t (occurrenceOf ps q))

def receiverReadout (r : NumberedReceiver ps) (v : Wire → Bool) :
    ReceivingSite (receiverSite ps r).axes.length :=
  receivingSite (innerCut ps cut r.1) (leftSites ps r.1) (rightSites ps r.1) r.2 v

def receiverMaskInput (q : ReceiverLocations ps) : MaskInput ps := fun m =>
  q ⟨m.1,m.2.1⟩ (Right.bitsMask (rightSites ps m.1) m.2.1 m.2.2)

omit [DecidableEq A] in
theorem tuple_receiver_masks (t : SignTuples ps) :
    tupleMaskInput ps t = receiverMaskInput ps (fun r => (receiverTuple ps t r).2) := by
  funext m
  rfl

def numberedMaskBranch (v : Wire → Bool) (q : MaskInput ps) : ℂ :=
  ∏ m : NumberedMask ps, maskBranch (innerCut ps cut m.1) (leftSites ps m.1)
    (rightSites ps m.1) m.2.1 m.2.2 v (q m)

private def splitMasks : ((r : NumberedReceiver ps) × ProbeProgram.Links.Masks (receiverSite ps r)) ≃
    NumberedMask ps where
  toFun m := ⟨m.1.1,m.1.2,m.2⟩
  invFun m := ⟨⟨m.1,m.2.1⟩,m.2.2⟩
  left_inv := by rintro ⟨⟨b,i⟩,m⟩; rfl
  right_inv := by rintro ⟨b,i,m⟩; rfl

set_option maxHeartbeats 600000 in
/-- Regroup the actual mask branches and the exit Walsh entries by their
physical receiving sites. The input may contain independently occupied masks. -/
theorem receiving_product_matrix (v : Wire → Bool) (a : ReceiverData ps) (q : ReceiverLocations ps) :
    (∏ r : NumberedReceiver ps, coefficient (a r) (receiverReadout ps cut r v).exit) *
      numberedMaskBranch ps cut v (receiverMaskInput ps q) =
    ∏ r : NumberedReceiver ps, (receiverReadout ps cut r v).matrix (a r) (q r) := by
  let maskEntry (m : NumberedMask ps) :=
    maskBranch (innerCut ps cut m.1) (leftSites ps m.1) (rightSites ps m.1)
      m.2.1 m.2.2 v (receiverMaskInput ps q m)
  let localMask (r : NumberedReceiver ps) (m : ProbeProgram.Links.Masks (receiverSite ps r)) :=
    maskEntry ((splitMasks ps) ⟨r,m⟩)
  let exit (r : NumberedReceiver ps) := coefficient (a r) (receiverReadout ps cut r v).exit
  let entry (r : NumberedReceiver ps) := ∏ m, localMask r m
  have regroup : numberedMaskBranch ps cut v (receiverMaskInput ps q) = ∏ r, entry r :=
    ((splitMasks ps).prod_comp maskEntry).symm.trans
      (Fintype.prod_sigma (fun p : (r : NumberedReceiver ps) × ProbeProgram.Links.Masks (receiverSite ps r) =>
        localMask p.1 p.2))
  calc
    _ = (∏ r, exit r) * ∏ r, entry r := congrArg ((∏ r, exit r) * ·) regroup
    _ = ∏ r, exit r * entry r := Finset.prod_mul_distrib.symm
    _ = _ := Finset.prod_congr rfl fun r _ =>
      (receiving_matrix_numbered (innerCut ps cut r.1) (leftSites ps r.1) (rightSites ps r.1)
        r.2 v (a r) (q r)).symm

/-- The sampled reflected factory's occupied positions use exactly the same
regrouping, without summing out any additional qubits. -/
theorem tuple_receiving_product (v : Wire → Bool) (t : SignTuples ps) :
    (∏ r : NumberedReceiver ps,
        coefficient (receiverTuple ps t r).1 (receiverReadout ps cut r v).exit) *
      numberedMaskBranch ps cut v (tupleMaskInput ps t) =
    ∏ r : NumberedReceiver ps,
      (receiverReadout ps cut r v).matrix (receiverTuple ps t r).1 (receiverTuple ps t r).2 := by
  rw [tuple_receiver_masks]
  exact receiving_product_matrix ps cut v _ _

/-- The receiving part of an entire round contracts coherently. All mask
branches, both Bell Fourier halves and all occupied Choi positions enter the
sum. The scalar is shared by every entrance control word. -/
theorem receiving_product_coefficient (κ : Amplitudes) (hκ : ∀ k, Factory.ShiftEigen (κ k))
    (positive : ∀ r : NumberedReceiver ps, 0 < (receiverSite ps r).axes.length)
    (v : Wire → Bool) (μ d : ReceiverData ps)
    (off : ∀ (r : NumberedReceiver ps) i, (receiverReadout ps cut r v).off i = xor (μ r i) (d r i)) :
    ∃ weight : ℂ, ∀ c : ReceiverData ps,
      (∑ t : ReceiverTuples ps,
        (∏ r : NumberedReceiver ps,
          let a := (t r).1
          let f := receiverReadout ps cut r v
          walsh (c r) (xorShift (μ r) a) * walsh (xorShift (μ r) a) f.z *
            resourceEntry κ _ a (t r).2 * coefficient a f.exit) *
          numberedMaskBranch ps cut v (receiverMaskInput ps fun r => (t r).2)) =
      weight * ∏ r : NumberedReceiver ps,
        OrderedData.coefficient (receiverReadout ps cut r v).corrected (d r) (c r) coordAll := by
  choose weight signed using
    (fun r : NumberedReceiver ps =>
      (receiverReadout ps cut r v).resource_row_of_positive κ hκ (positive r) (μ r) (d r) (off r))
  refine ⟨∏ r : NumberedReceiver ps,
    weight r * readNormalization (d r) (receiverReadout ps cut r v).corrected, fun c => ?_⟩
  let front (r : NumberedReceiver ps) (t : SignTuple (receiverSite ps r).axes.length) : ℂ :=
    let a := t.1
    let f := receiverReadout ps cut r v
    walsh (c r) (xorShift (μ r) a) * walsh (xorShift (μ r) a) f.z * resourceEntry κ _ a t.2
  calc
    _ = ∑ t : ReceiverTuples ps, ∏ r : NumberedReceiver ps,
        front r (t r) * (receiverReadout ps cut r v).matrix (t r).1 (t r).2 := by
      apply Finset.sum_congr rfl
      intro t _
      change (∏ r : NumberedReceiver ps, front r (t r) *
        coefficient (t r).1 (receiverReadout ps cut r v).exit) * _ = _
      rw [Finset.prod_mul_distrib, mul_assoc, receiving_product_matrix, ← Finset.prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (r : NumberedReceiver ps) t =>
        front r t * (receiverReadout ps cut r v).matrix t.1 t.2), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      dsimp only [front]
      rw [position_sum]
      exact from_eigenvalue _ _ _ _ _ _ (signed r)

end
end DepthReduction.Efficient.ProbeSix.Placement
