module

public import DepthReduction.Efficient.ProbeSixPhysicalPartition
public import DepthReduction.Efficient.ProbeSixOccupiedRound
public import DepthReduction.Efficient.ProbeSixTupleSupport
public import DepthReduction.Efficient.ProbeSixRouteBlocks

/-! # Remove tuple dependence from the exterior route -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.ExteriorWeight

open Circuit Paper.Composition Pairing.RoundLayout CubicPreparation
open Pairing RoundEntrance.Placed
open Pairing.BlockResidual (BellAxis BellBit)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

def bellAddress : BellBit s ↪ Placement.Physical P D :=
  (inputBell s).trans (Placement.oldWire P D)

private theorem choi_ne_pauli (u : Choi P) (o : SiteId) (i : ℕ) : choiWire P u ≠ .pauliZ o i := by
  rcases u with ⟨v, x⟩
  change choiName (siteId P v) _ x ≠ _
  generalize (OccurrenceGraph.term P v).length = k at x ⊢
  cases k with
  | zero => exact nomatch x
  | succ k =>
    rcases x with (source|ex)|⟨mask,j⟩
    · intro h; cases h
    · intro h; cases h
    · by_cases early : (siteId P v).bank % 2 = 0 <;> simp [choiName, signName, early]

theorem sample_bell_address (t : SignTuples P) (q : BellBit s) :
    Placement.placedSampleWord P D t (bellAddress s q) =
      inputBits s (fun _ _ => false) (fun v => (t v.1).1 v.2) q := by
  change Function.extend (Placement.oldWire P D) _ _ (Placement.oldWire P D (inputBell s q)) = _
  rw [(Placement.oldWire P D).injective.extend_apply]
  rcases q with ⟨v,b⟩
  cases b
  · apply sample_else
    rintro ⟨u,e⟩
    exact choi_ne_pauli s u (siteId P v.1) v.2 (congrArg Subtype.val (Sum.inl.inj e))
  · exact source_sample P D t v.1 v.2

private theorem hot_off_bell (q : BellBit s) : oneHotBellMask P D (bellAddress s q) = false := by
  rcases q with ⟨v,b⟩
  cases b <;> rfl

/-- A tuple-independent word for the exterior one-hot Hadamards, after
the Bell coordinates have already been evaluated. -/
def outsideBellWord (z : ResourceWord s) (q : Placement.Physical P D) : Bool :=
  if q ∈ Set.range (bellAddress s) then false else z (PhysicalPartition.numbered s q)

/-- Every exterior odd-H entry depends only on the output record. On a
Bell port the reset agrees with the occupied source before the unchanged
bit is tested. Every other exterior port starts in vacuum. -/
theorem outside_bell_entries {U : Type} [Fintype U] [DecidableEq U] (f : U → Placement.Physical P D)
    (t : SignTuples P) (z : ResourceWord s)
    (clean : ∀ w, f w ∉ Set.range (bellAddress s) → Placement.placedSampleWord P D t (f w) = false) :
    let mask := Finset.univ.filter (fun w => oneHotBellMask P D (f w))
    CutKernel.entries mask (Placement.placedSampleWord P D t ∘ f)
      (beforeBellWord s (fun v => (t v.1).1 v.2) z ∘ PhysicalPartition.numbered s ∘ f) =
      CutKernel.entries mask (fun _ => false) (outsideBellWord s z ∘ f) := by
  classical
  intro mask
  unfold CutKernel.entries
  apply Finset.prod_congr rfl
  intro w _
  by_cases bell : f w ∈ Set.range (bellAddress s)
  · obtain ⟨q, eq⟩ := bell
    have unmeasured : w ∉ mask := by
      intro hit
      exact Bool.false_ne_true ((hot_off_bell s q).symm.trans
        (eq.symm ▸ (Finset.mem_filter.mp hit).2))
    have inp : Placement.placedSampleWord P D t (f w) =
        inputBits s (fun _ _ => false) (fun v => (t v.1).1 v.2) q := eq ▸ sample_bell_address s t q
    have out : beforeBellWord s (fun v => (t v.1).1 v.2) z (PhysicalPartition.numbered s (f w)) =
        inputBits s (fun _ _ => false) (fun v => (t v.1).1 v.2) q :=
      eq ▸ before_bell_label s _ z q
    have reset : outsideBellWord s z (f w) = false := ite_eq_left ⟨q,eq⟩
    simp only [ite_eq_right unmeasured, Function.comp_apply, inp, out, reset, ite_true]
  · have out : beforeBellWord s (fun v => (t v.1).1 v.2) z (PhysicalPartition.numbered s (f w)) =
        z (PhysicalPartition.numbered s (f w)) := by
      apply before_bell_outside
      rintro ⟨q, eq⟩
      exact bell ⟨q, (PhysicalPartition.numbered s).injective eq⟩
    have reset : outsideBellWord s z (f w) = z (PhysicalPartition.numbered s (f w)) := ite_eq_right bell
    simp only [Function.comp_apply, clean w bell, out, reset]

/-- The exact exterior retained by the direct Clifford route can be
evaluated from the output word alone, even when it has odd-H readouts. -/
def routeExterior (z : ResourceWord s) : ℂ :=
  Placement.rawEntries P D (Placement.oddBellCut P D) none (fun _ => false)
    (outsideBellWord s z ∘ Subtype.val)

theorem route_exterior_independent (t : SignTuples P) (z : ResourceWord s) :
    Placement.rawEntries P D (Placement.oddBellCut P D) none
      (Placement.placedSampleWord P D t ∘ Subtype.val)
      (beforeBellWord s (fun v => (t v.1).1 v.2) z ∘ PhysicalPartition.numbered s ∘ Subtype.val) =
      routeExterior s z := by
  classical
  let U := Placement.RawFiber P D none
  let f : U → Placement.Physical P D := fun w => (show Placement.RawOutside P D from w).val
  have mask : Placement.rawCut P D (Placement.oddBellCut P D) none =
      Finset.univ.filter (fun w : U => oneHotBellMask P D (f w)) := by
    apply Finset.ext
    intro w
    simp only [Placement.rawCut, Placement.oddBellCut, Finset.mem_filter, Finset.mem_univ, true_and]
    change oneHotBellMask P D (f w) = true ↔ oneHotBellMask P D (f w) = true
    exact Iff.rfl
  have zero (w : U) (off : f w ∉ Set.range (bellAddress s)) : Placement.placedSampleWord P D t (f w) = false := by
    let p : Placement.RawOutside P D := w
    exact Placement.placed_sample_support P D t p.val
      (fun a eq => off ⟨(a,true),eq⟩) (fun b q eq => p.property ⟨⟨b,q⟩,eq⟩)
  unfold routeExterior Placement.rawEntries
  rw [mask]
  exact outside_bell_entries s f t z zero

/-- The added factory padding contains no input Bell address and is fixed
by replacement of the old source and probe bits. -/
theorem before_bell_padding (a : BellAxis s → Bool) (z : ResourceWord s) (w : FactoryPadding P D) :
    beforeBellWord s a z (physicalFactoryLayout s w.val) = z (physicalFactoryLayout s w.val) := by
  apply before_bell_outside
  rintro ⟨p, eq⟩
  exact w.property ⟨.inl (bellAddress s p), (physicalFactoryLayout s).injective eq⟩

theorem before_bell_factory_extra (a : BellAxis s → Bool) (z : ResourceWord s)
    (w : FactoryExtra P ConjugateExtra) :
    beforeBellWord s a z (physicalFactoryLayout s (.inr w)) = z (physicalFactoryLayout s (.inr w)) := by
  apply before_bell_outside
  rintro ⟨p, eq⟩
  have clash : factoryInto P D (.inl (bellAddress s p)) = Sum.inr w := (physicalFactoryLayout s).injective eq
  cases clash

theorem before_bell_cubic_extra (a : BellAxis s → Bool) (z : ResourceWord s)
    (w : SixRoundExtra P D) :
    beforeBellWord s a z (physicalFactoryLayout s (.inl (.inr w))) = z (physicalFactoryLayout s (.inl (.inr w))) := by
  apply before_bell_outside
  rintro ⟨p, eq⟩
  have clash : factoryInto P D (.inl (bellAddress s p)) = Sum.inl (Sum.inr w) := (physicalFactoryLayout s).injective eq
  cases Sum.inl.inj clash

end
end DepthReduction.Efficient.ProbeSix.ExteriorWeight
