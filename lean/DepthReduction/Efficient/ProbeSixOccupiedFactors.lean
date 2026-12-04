module

public import DepthReduction.Efficient.ProbeSixOccupiedRound
public import DepthReduction.Efficient.ProbeSixPhysicalResourceSupport
public import DepthReduction.Efficient.ProbeSixConcreteOffsets
public import DepthReduction.Efficient.Direct153Width

/-! # Contract occupied resource columns against the chronological rows -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Circuit Circuit.ExtractionClifford Circuit.TerminalChain Paper.Composition
open Circuit.NativeBank (basis)
open Pairing RoundLayout RoundEntrance.Placed
open Pairing.BlockResidual (BellAxis)
open Preparation.SiteReadout
open Placement ConcreteOffsets
open OccurrenceGraph (Site term)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

local notation "P" => s.chain.banks
local notation "D" => s.chain.cut

def tupleSource (t : SignTuples P) (v : BellAxis s) : Bool := (t v.1).1 v.2

def tupleReadoutWeight (t : SignTuples P) (r : ResourceWord s) : ℂ :=
  routedWeight s (resourceTuple s t) (tupleSource s t) r

/-- All dependence on the extracted Pauli choices is displayed after the
actual write contraction and occupied Choi expansion. -/
def occupiedCoefficient (r : ResourceWord s) (c : s.ProbeControls) : ℂ :=
  Slots.scale ^ (allAxes P).length *
    ∑ t : SignTuples P, entranceBellFactor s (paperWord s r) c (tupleSource s t) *
      tupleWeight P codedFactoryAmplitude t * tupleReadoutWeight s t r

theorem measured_occupied_coefficients (ψ : Ket s.old.Wire) (r : ResourceWord s) :
    slice (run (physicalTerminalRead s) (execute (physicalSteps s)
      (run (physicalEnter s) (tensor ψ (physicalResource s))))) r =
    ∑ c : s.ProbeControls, occupiedCoefficient s r c • s.entranceWord c ψ := by
  classical
  funext y
  change run (physicalTerminalRead s) (execute (physicalSteps s)
    (run (physicalEnter s) (tensor ψ (physicalResource s)))) (Sum.elim y r) = _
  rw [physical_readout_tuples]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have occupied (t : SignTuples P) := occupied_readout s ψ (resourceTuple s t) (tupleSource s t)
    (resource_tuple_initial_blank s t)
    (fun x nz v => resource_tuple_source s t v.1 v.2 x nz)
    (fun x nz v => resource_tuple_probe_blank s t v x nz) y r
  rw [show _ = ∑ t : SignTuples P, tupleWeight P codedFactoryAmplitude t *
      (Slots.scale ^ (allAxes P).length * tupleReadoutWeight s t r *
        ∑ c : s.ProbeControls, entranceBellFactor s (paperWord s r) c (tupleSource s t) * s.entranceWord c ψ y) from
    Finset.sum_congr rfl fun t _ => congrArg (tupleWeight P codedFactoryAmplitude t * ·) (occupied t)]
  let H := Slots.scale ^ (allAxes P).length
  let entry (t : SignTuples P) (c : s.ProbeControls) :=
    entranceBellFactor s (paperWord s r) c (tupleSource s t)
  let W := tupleReadoutWeight s
  let K (t : SignTuples P) := tupleWeight P codedFactoryAmplitude t
  let data (c : s.ProbeControls) := s.entranceWord c ψ y
  change (∑ t, K t * (H * W t r * ∑ c, entry t c * data c)) =
    ∑ c, (H * ∑ t, entry t c * K t * W t r) * data c
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem tuple_weight_unsupported (t : SignTuples P) (r : ResourceWord s)
    (bad : ¬ SupportedRecord s r) : tupleReadoutWeight s t r = 0 := by
  classical
  unfold tupleReadoutWeight routedWeight
  apply Finset.sum_eq_zero
  intro z _
  change ¬ ∀ i : RoundWriteKernel.Clock (PhysicalMatrix.banks s),
    RoundWriteKernel.Supported ((PhysicalMatrix.banks s).get i)
      (PhysicalMatrix.raw s (Sum.elim (fun _ => false) r))
      (PhysicalMatrix.raw s (Sum.elim (fun _ => false) r)) at bad
  rw [resourceGraphKernel, PhysicalWrites.graphWeight, ite_eq_right bad, zero_mul, mul_zero]

/-- The local site matrices use the same physical readout bits as the
chronological source coefficient. -/
theorem tuple_product_factorization (r : ResourceWord s)
    (positive : ∀ q : BlockSite P, 0 < (atSite P q).axes.length)
    (locality : CutLocal P D) (good : SupportedRecord s r) (copies : CopyAgreement s r) :
    ∃ weight : ℂ, ∀ c : s.ProbeControls,
      (∑ t : SignTuples P, entranceBellFactor s (paperWord s r) c (tupleSource s t) *
        tupleWeight P codedFactoryAmplitude t *
        (∏ o : Site P, occurrenceMatrix P D (recordBits s r) (recordBits s r) (recordBits s r) o
          (t o).1 (t o).2)) =
      weight * ∏ o : Site P, s.rowCoefficient (paperWord s r) o (c o) := by
  obtain ⟨w,h⟩ := round_product_coefficient P D codedFactoryAmplitude codedFactoryAmplitude_shift positive
    (recordBits s r) (recordBits s r) (recordBits s r) (blockSource s r) (blockOffset s r) (block_flip s r good copies)
  refine ⟨w,fun c => ?_⟩
  have factor := h c
  dsimp only at factor
  rw [occurrence_frame_eq s r good, occurrence_offset_eq s r locality,
    occurrence_source_eq s r, occurrence_probe_eq s r] at factor
  simp_rw [round_tuple_columns] at factor
  refine Eq.trans ?_ factor
  apply Finset.sum_congr rfl
  intro t _
  rw [entranceBellFactor,tupleWeight, ← Finset.prod_mul_distrib]
  rfl

open scoped Classical in
/-- The substantive remaining round identity is the readout of each
occupied tuple after its entrance Bell factors have been removed. -/
def RoutedTupleFactors : Prop :=
  ∀ r : ResourceWord s, SupportedRecord s r → ∃ weight : ℂ, ∀ t : SignTuples P,
    tupleReadoutWeight s t r =
      if CopyAgreement s r then weight *
        ∏ o : Site P, occurrenceMatrix P D (recordBits s r) (recordBits s r) (recordBits s r) o
          (t o).1 (t o).2
      else 0

/-- The occupied-column identity suffices for the physical round, with no
data-dependent normalization or unmeasured outputs. -/
theorem measured_factorization (positive : ∀ q : BlockSite P, 0 < (atSite P q).axes.length)
    (locality : CutLocal P D) (physical : RoutedTupleFactors s) (r : ResourceWord s) :
    ∃ weight : ℂ, ∀ ψ : Ket s.old.Wire,
      slice (run (physicalTerminalRead s) (execute (physicalSteps s)
        (run (physicalEnter s) (tensor ψ (physicalResource s))))) r =
      word (physicalAxes s) r (weight • conjugatedBanks [] s.steps ψ) := by
  classical
  have zero_branch (ψ : Ket s.old.Wire) (zero : ∀ c : s.ProbeControls, occupiedCoefficient s r c = 0) :
      slice (run (physicalTerminalRead s) (execute (physicalSteps s)
        (run (physicalEnter s) (tensor ψ (physicalResource s))))) r =
      word (physicalAxes s) r ((0 : ℂ) • conjugatedBanks [] s.steps ψ) := by
    rw [measured_occupied_coefficients, physical_frame_word s r]
    have sum_zero : (∑ c : s.ProbeControls, occupiedCoefficient s r c • s.entranceWord c ψ) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      exact (congrArg (· • s.entranceWord c ψ) (zero c)).trans (zero_smul _ _)
    refine sum_zero.trans ?_
    change 0 = word s.outputAxes (paperWord s r) ((0 : ℂ) • conjugatedBanks [] s.steps ψ)
    simpa only [zero_mul, zero_smul, Finset.sum_const_zero] using s.scaled_fourier_data (paperWord s r) 0 ψ
  by_cases good : SupportedRecord s r
  · obtain ⟨out,kernel⟩ := physical r good
    by_cases copies : CopyAgreement s r
    · obtain ⟨localWeight,localExact⟩ := tuple_product_factorization s r positive locality good copies
      refine ⟨(Slots.scale ^ (allAxes P).length * out) * localWeight,fun ψ => ?_⟩
      rw [measured_occupied_coefficients, physical_frame_word s r]
      refine Eq.trans ?_ (s.scaled_fourier_data (paperWord s r) _ ψ)
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (· • s.entranceWord c ψ)
      unfold occupiedCoefficient
      simp only [kernel,ite_eq_left copies]
      have split : (∑ t : SignTuples P,
          entranceBellFactor s (paperWord s r) c (tupleSource s t) * tupleWeight P codedFactoryAmplitude t *
            (out * ∏ o : Site P, occurrenceMatrix P D (recordBits s r) (recordBits s r) (recordBits s r) o
              (t o).1 (t o).2)) =
          out * ∑ t : SignTuples P, entranceBellFactor s (paperWord s r) c (tupleSource s t) *
            tupleWeight P codedFactoryAmplitude t *
            (∏ o : Site P, occurrenceMatrix P D (recordBits s r) (recordBits s r) (recordBits s r) o
              (t o).1 (t o).2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      rw [split,localExact]
      ring
    · refine ⟨0,fun ψ => ?_⟩
      have zero (c : s.ProbeControls) : occupiedCoefficient s r c = 0 := by
        simp [occupiedCoefficient,kernel,copies]
      exact zero_branch ψ zero
  · refine ⟨0,fun ψ => ?_⟩
    have zero (c : s.ProbeControls) : occupiedCoefficient s r c = 0 := by
      simp [occupiedCoefficient,fun t => tuple_weight_unsupported s t r good]
    exact zero_branch ψ zero

/-- It is enough to identify the actual routed columns of the occupied
factory tuples on every reachable long round. -/
theorem numbered_of_routed_factors {seed : ActiveChain}
    (factors : ∀ s : RoundState, RoundOf seed s.chain → BellWellFormed s.chain → ArityTen s →
      3 < s.chain.banks.length → RoutedTupleFactors s) : NumberedBasisContractions seed := by
  classical
  intro s reachable valid arity more
  have positive (q : BlockSite s.chain.banks) : 0 < (atSite s.chain.banks q).axes.length := by
    rw [← occurrence_old s.chain.banks q]
    exact valid.positive (occurrenceOf s.chain.banks q)
  choose weight agreed using measured_factorization s positive valid.1 (factors s reachable valid arity more)
  exact ⟨weight, fun x r => agreed r (basis x)⟩

end
end DepthReduction.Efficient.ProbeSix
