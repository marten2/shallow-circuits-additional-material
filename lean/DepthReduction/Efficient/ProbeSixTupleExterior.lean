module

public import DepthReduction.Efficient.ProbeSixExteriorWeight
public import DepthReduction.Efficient.ProbeSixConcreteInput

/-! # The occupied physical column has a tuple-independent exterior -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.ExteriorWeight

open Circuit Circuit.NativeBank Paper.Composition Pairing.RoundLayout CubicPreparation
open PhysicalGraphProduct PhysicalPartition

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The exterior ket contributes the route kernel on the registered word,
and the vacuum tests on extra factory and padded work coordinates. -/
def recordExterior (v : ResourceOutside s → Bool) : ℂ :=
  let z := resourcePack s v (fun _ _ => false)
  let y := z ∘ physicalFactoryLayout s
  if ∀ (b : PairIndex P) (q : SixRoundWork P D b), y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false then
    routeExterior s z * basis (fun _ : FactoryExtra P ConjugateExtra => false) (y ∘ Sum.inr) *
      basis (fun _ : FactoryPadding P D => false) (y ∘ Subtype.val)
  else 0

/-- Source resets remove the tuple from the exterior input. The shifted
source values are paired only with their identical unchanged outputs. -/
theorem concrete_cubic_outside (t : SignTuples P) (v : ResourceOutside s → Bool) :
    cubicOutside s (concreteInput s t) (fun a => (t a.1).1 a.2) v = recordExterior s v := by
  classical
  let a := fun q : Pairing.BlockResidual.BellAxis s => (t q.1).1 q.2
  let z := resourcePack s v (fun _ _ => false)
  let x := beforeExterior s a v
  let y := z ∘ physicalFactoryLayout s
  have work (b : PairIndex P) (q : SixRoundWork P D b) :
      x (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) :=
    before_bell_cubic_extra s a z ⟨b,q⟩
  have extra : x ∘ factoryInto P D ∘ (Sum.inr : FactoryExtra P ConjugateExtra → Placement.FactoryProbe P D) =
      (y ∘ Sum.inr : FactoryExtra P ConjugateExtra → Bool) := funext (before_bell_factory_extra s a z)
  have padding : (x ∘ Subtype.val : FactoryPadding P D → Bool) = y ∘ Subtype.val :=
    funext (before_bell_padding s a z)
  change (if ∀ b q, x (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false then
    (concreteInput s t).amplitude (x ∘ Sum.inr) ((x ∘ Sum.inl) ∘ Subtype.val) else 0) = _
  unfold recordExterior
  by_cases clean : ∀ (b : PairIndex P) (q : SixRoundWork P D b), y (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false
  · have cleanX (b : PairIndex P) (q : SixRoundWork P D b) : x (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false :=
      (work b q).trans (clean b q)
    have blank : SixRoundBlank P D (x ∘ Sum.inl) := by
      refine ⟨?_,cleanX⟩
      intro b p
      change beforeBellWord s a z (physicalFactoryLayout s (.inl (sixRoundAddresses P D ⟨b,.inl (.inr p)⟩))) = false
      rw [← resource_place_factory s b (.inr p)]
      have observation := congrFun (congrFun (before_bell_resource_blocks s a z) b) (.inr p)
      exact observation.trans (resource_pack_block s v (fun _ _ => false) ⟨b,.inr p⟩)
    rw [ite_eq_left cleanX, ite_eq_left clean, concrete_input_amplitude, exterior_amplitude_on_blank s t x blank]
    have incoming : Placement.liftedSampleWord P D t ∘ Placement.routeInto P D ∘
        (Subtype.val : Placement.RawOutside P D → _) = Placement.placedSampleWord P D t ∘ Subtype.val := by
      funext q
      exact Placement.lifted_sample_at_physical P D t q.val
    have outgoing : x ∘ Placement.routeInto P D ∘ (Subtype.val : Placement.RawOutside P D → _) =
        beforeBellWord s a z ∘ PhysicalPartition.numbered s ∘ Subtype.val := rfl
    have blankExtra : Placement.liftedSampleWord P D t ∘ factoryInto P D ∘
        (Sum.inr : FactoryExtra P ConjugateExtra → _) = fun _ => false :=
      funext (Placement.lifted_sample_at_extra P D t)
    have blankPad : Placement.liftedSampleWord P D t ∘ (Subtype.val : FactoryPadding P D → _) = fun _ => false :=
      funext (Placement.lifted_sample_outside_factory P D t)
    rw [incoming, outgoing, route_exterior_independent s t z, blankExtra, blankPad, extra, padding]
  · have notClean : ¬ ∀ (b : PairIndex P) (q : SixRoundWork P D b),
        x (.inl (sixRoundAddresses P D ⟨b,.inr q⟩)) = false := by
      intro h
      exact clean (fun b q => (work b q).symm.trans (h b q))
    rw [ite_eq_right notClean, ite_eq_right clean]

/-- All coherent public and private exterior records contribute one common
scalar. The remaining factors are the actual numbered cubic readouts. -/
theorem routed_tuple_separated (t : SignTuples P) (r : ResourceWord s)
    (good : writeSupported s (padDataWord s r)) :
    routedWeight s (resourceTuple s t) (fun a => (t a.1).1 a.2) r =
      (∑ v : ResourceOutside s → Bool, exteriorWeight s (resourceExterior s v) (padDataWord s r) * recordExterior s v) *
        ∏ b : PairIndex P, contractBlock s (padDataWord s r) b (cubicPrepared s b (concretePrepared s t b)) := by
  classical
  rw [resource_tuple_cubic, routed_cubic_weight s (occupiedBeforeCubic s t) (concreteInput s t),
    ite_eq_left good, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [concrete_cubic_outside]
  simp only [preparedOnExterior, concrete_input_prepared]

end
end DepthReduction.Efficient.ProbeSix.ExteriorWeight
