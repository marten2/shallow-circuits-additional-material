module

public import DepthReduction.Efficient.Direct153
public import DepthReduction.Efficient.ProbeSixPhysicalColumns
public import DepthReduction.Efficient.ProbeSixPhysicalMatrix
public import DepthReduction.MeasuredCoefficients

/-! # Separate the physical coefficient from the old data circuit -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Circuit Circuit.CutKernel Circuit.ExtractionClifford Circuit.TerminalChain Paper.Composition
open Circuit.NativeBank (basis)
open PhysicalMatrix (cuts terminalTargets diagonal)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable (s : RoundState)

abbrev ResourceWord := (ResourceRegister s (physicalExtra s)).Wire → Bool

def readoutKernel (a r : ResourceWord s) : ℂ :=
  let x : PhysicalWire s → Bool := Sum.elim (fun _ => false) a
  let y : PhysicalWire s → Bool := Sum.elim (fun _ => false) r
  diagonal s x y * entries (cuts s ∪ terminalTargets s) x y

theorem old_off_readout (w : s.old.Wire) : (Sum.inl w : PhysicalWire s) ∉ cuts s ∪ terminalTargets s := by
  classical
  apply Finset.notMem_union.mpr
  constructor
  · intro hit
    obtain ⟨j,_,_,on⟩ := (Finset.mem_filter.mp hit).2
    cases on
  · intro hit
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp
      (show Sum.inl w ∈ (PhysicalMatrix.oldTerminalTargets s).map (PhysicalMatrix.terminalEmbed s) from hit)
    cases eq

private theorem kernel_without_old (y : s.old.Wire → Bool) (a r : ResourceWord s) :
    diagonal s (Sum.elim y a) (Sum.elim y r) *
      entries (cuts s ∪ terminalTargets s) (Sum.elim y a) (Sum.elim y r) = readoutKernel s a r := by
  classical
  have raw (a₀ : ResourceWord s) :
      PhysicalMatrix.raw s (Sum.elim y a₀) = PhysicalMatrix.raw s (Sum.elim (fun _ => false) a₀) := by
    funext w
    simp only [PhysicalMatrix.raw]
    split <;> rfl
  unfold readoutKernel diagonal
  rw [raw a, raw r]
  congr 1
  unfold entries
  apply Finset.prod_congr rfl
  intro q _
  cases q with
  | inl w => simp [old_off_readout s w]
  | inr q => rfl

/-- Once the original output word is fixed, the physical readout kernel
sums only over the enlarged resource register. -/
theorem readout_amplitude (η : Ket (PhysicalWire s)) (y : s.old.Wire → Bool) (r : ResourceWord s) :
    run (physicalTerminalRead s) (execute (physicalSteps s) η) (Sum.elim y r) =
      ∑ a : ResourceWord s, η (Sum.elim y a) * readoutKernel s a r := by
  classical
  rw [PhysicalMatrix.terminal_amplitude]
  let e := Equiv.sumArrowEquivProdArrow s.old.Wire (ResourceRegister s (physicalExtra s)).Wire Bool
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  change (∑ v : s.old.Wire → Bool, ∑ a : ResourceWord s, η (Sum.elim v a) *
    (diagonal s (Sum.elim v a) (Sum.elim y r) *
      entries (cuts s ∪ terminalTargets s) (Sum.elim v a) (Sum.elim y r))) = _
  rw [Finset.sum_eq_single y]
  · apply Finset.sum_congr rfl
    intro a _
    rw [kernel_without_old]
  · intro v _ ne
    apply Finset.sum_eq_zero
    intro a _
    have zero : entries (cuts s ∪ terminalTargets s) (Sum.elim v a) (Sum.elim y r) = 0 := by
      by_contra nz
      exact ne (PhysicalMatrix.old_word_of_nonzero_entries s nz)
    rw [zero, mul_zero, mul_zero]
  · simp

open Pairing.RoundEntrance.Placed

abbrev SourceWord := s.fresh.Wire → Bool

def frontWeight (a : ResourceWord s) : Ket s.fresh.Wire :=
  run (frontProbe s.chain.banks s.chain.cut)
    (run (Pairing.RoundWriteClocks.prepare s.chain.banks s.chain.cut)
      (resourceSlice s (physicalResource s) (a ∘ Subtype.val)))

def entryWeight (t : SourceWord s) (a : ResourceWord s) : ℂ :=
  frontWeight s a t * s.freshColumn t (a ∘ oldResourceOnPhysical s)

theorem entrance_times_word (ψ : Ket s.old.Wire) (y : s.old.Wire → Bool) (a : ResourceWord s) :
    run (physicalEnter s) (tensor ψ (physicalResource s)) (Sum.elim y a) =
      ∑ t : SourceWord s, entryWeight s t a * s.entranceWord (s.controlsOf t) ψ y := by
  have placed := congrFun
    (physical_entrance_columns s ψ (physicalResource s) (a ∘ Subtype.val))
    (Sum.elim y (a ∘ oldResourceOnPhysical s))
  have sample :
      Sum.elim (Sum.elim y (a ∘ oldResourceOnPhysical s)) (a ∘ Subtype.val) =
        (Sum.elim y a) ∘ extractionLayout s := by
    funext w
    rcases w with (w|w)|w <;> rfl
  simp only [entrySlice, Spectator.slice, relabel, sample, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    tensor] at placed
  have project : ((Sum.elim y a) ∘ extractionLayout s) ∘ (extractionLayout s).symm = Sum.elim y a := by
    funext w
    simp [Function.comp_def]
  rw [project] at placed
  rw [placed]
  apply Finset.sum_congr rfl
  intro t _
  have word := s.entranceWord_native t ψ
  change s.entranceWord (s.controlsOf t) ψ = _ at word
  rw [entryWeight, frontWeight, word]
  exact (congrArg (_ * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm

/-- Every input axis enters through the ordinary extraction word. This
coefficient contains the physical six-qubit resource with no old data. -/
def physicalCoefficient (r : ResourceWord s) (c : s.ProbeControls) : ℂ :=
  ∑ t : {t : SourceWord s // s.controlsOf t = c},
    ∑ a : ResourceWord s, entryWeight s t.val a * readoutKernel s a r

theorem physical_measured_coefficients (r : ResourceWord s) (ψ : Ket s.old.Wire) :
    slice (run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s)
      (tensor ψ (physicalResource s))))) r =
    ∑ c : s.ProbeControls, physicalCoefficient s r c • s.entranceWord c ψ := by
  classical
  funext y
  change run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s)
    (tensor ψ (physicalResource s)))) (Sum.elim y r) = _
  rw [readout_amplitude, Finset.sum_congr rfl fun a _ => by rw [entrance_times_word]]
  simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  let f (t : SourceWord s) := ∑ a : ResourceWord s,
    (entryWeight s t a * s.entranceWord (s.controlsOf t) ψ y) * readoutKernel s a r
  change (∑ t, f t) = _
  rw [← Fintype.sum_fiberwise s.controlsOf f]
  apply Finset.sum_congr rfl
  intro c _
  rw [physicalCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [t.property, mul_right_comm]

/-- One scalar identity for each record and entrance control is sufficient
for the native pass. The original data dependence has already factored. -/
theorem basis_branches_of_coefficients (r : ResourceWord s) (weight : ℂ)
    (factor : ∀ c : s.ProbeControls, physicalCoefficient s r c = weight *
      ∏ v : OccurrenceGraph.Site s.chain.banks, s.rowCoefficient (r ∘ oldResourceOnPhysical s) v (c v))
    (x : s.old.Wire → Bool) :
    slice (run (physicalTerminalRead s) (execute (physicalSteps s) (run (physicalEnter s)
      (tensor (basis x) (physicalResource s))))) r =
      word (physicalAxes s) r (weight • conjugatedBanks [] s.steps (basis x)) := by
  rw [physical_measured_coefficients]
  simp only [factor]
  rw [physical_frame_word s r]
  exact s.scaled_fourier_data _ _ _

/-- The unresolved equality for a physical round is a family of scalar
equations indexed by its coherent output record. -/
def PhysicalCoefficientFactors : Prop :=
  ∀ r : ResourceWord s, ∃ weight : ℂ, ∀ c : s.ProbeControls,
    physicalCoefficient s r c = weight *
      ∏ v : OccurrenceGraph.Site s.chain.banks, s.rowCoefficient (r ∘ oldResourceOnPhysical s) v (c v)

theorem numbered_of_coefficient_factors {seed : ActiveChain}
    (factors : ∀ s : RoundState, RoundOf seed s.chain → BellWellFormed s.chain → ArityTen s →
      3 < s.chain.banks.length → PhysicalCoefficientFactors s) :
    NumberedBasisContractions seed := by
  classical
  intro s reachable valid arity more
  choose weight agreed using factors s reachable valid arity more
  exact ⟨weight, fun x r => basis_branches_of_coefficients s r (weight r) (agreed r) x⟩

end
end DepthReduction.Efficient.ProbeSix
