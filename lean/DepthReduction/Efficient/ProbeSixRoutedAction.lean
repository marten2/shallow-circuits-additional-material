module

public import DepthReduction.Efficient.ProbeSixOccupiedFactors
public import DepthReduction.Efficient.ProbeSixTupleExterior
public import DepthReduction.Efficient.ProbeSixBlockAgreement

/-! # Assemble the physical pairing round from its numbered columns -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix

open Circuit CubicPreparation Paper.Composition Pairing RoundLayout Placement
open BlockAgreement ConcreteOffsets PhysicalGraphProduct PhysicalPartition
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)
local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

/-- The normalized readout on the actual occupied inputs of each pair
uses the numbered left and right matrices with one common coefficient. -/
def RecordedBlockFactors : Prop :=
  ∀ r : ResourceWord s, SupportedRecord s r → CopyAgreement s r →
    ∃ e : PairIndex P → ℂ, ∀ (t : SignTuples P) (b : PairIndex P),
      recordedBlock s r b (concretePrepared s t b) =
        e b * blockSiteProduct s (recordBits s r) (recordBits s r) (recordBits s r) t b

/-- The block readout scalars and the independent exterior entry form a
single round record. An inconsistent receiving copy gives a zero branch. -/
theorem routed_factors_of_recorded_blocks (localExact : RecordedBlockFactors s) :
    RoutedTupleFactors s := by
  intro r good
  let out := ∑ v : ResourceOutside s → Bool,
    exteriorWeight s (resourceExterior s v) (padDataWord s r) * ExteriorWeight.recordExterior s v
  let columns := concretePrepared s
  have asProduct (t : SignTuples P) : tupleReadoutWeight s t r =
      out * ∏ b : PairIndex P,
        contractBlock s (output s r) b (cubicPrepared s b (columns t b)) :=
    ExteriorWeight.routed_tuple_separated s t r (write_supported s r good)
  by_cases copies : CopyAgreement s r
  · obtain ⟨scales, local_eq⟩ := localExact r good copies
    refine ⟨out * ∏ b, scales b, fun t => ?_⟩
    rw [asProduct, ite_eq_left copies]
    change out * (∏ b : PairIndex P,
        contractBlock s (output s r) b
          (fun z => CubicReadout.localColumn s b (columns t b) (Sum.elim z (fun _ => false)))) = _
    rw [product_contract_occurrences s r good t (columns t) scales (fun _ => local_eq t),
      ite_eq_left copies, mul_assoc]
  · refine ⟨0, fun t => ?_⟩
    rw [asProduct, ite_eq_right copies]
    change out * (∏ b : PairIndex P,
        contractBlock s (output s r) b
          (fun z => CubicReadout.localColumn s b (columns t b) (Sum.elim z (fun _ => false)))) = _
    rw [product_contract_recorded s r good (columns t), ite_eq_right copies, mul_zero]

/-- The clean native source compiler needs only the normalized local
readout identity on its reachable long rounds. -/
theorem numbered_of_recorded_blocks {seed : ActiveChain}
    (blocks : ∀ s : RoundState, RoundOf seed s.chain → BellWellFormed s.chain → ArityTen s →
      3 < s.chain.banks.length → RecordedBlockFactors s) : NumberedBasisContractions seed :=
  numbered_of_routed_factors fun s reachable valid arity more =>
    routed_factors_of_recorded_blocks s (blocks s reachable valid arity more)

end
end DepthReduction.Efficient.ProbeSix
