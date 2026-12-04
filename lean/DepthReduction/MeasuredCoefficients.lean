module

public import DepthReduction.PairInputFourier
public import DepthReduction.ProbePlus

/-! # The native pairing matrix grouped by its old-data Pauli word

All dependence on the logical input and output is confined to the ordered
Pauli word. Its coefficient is a scalar sum on the physical fresh register.
-/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.NativeBank Circuit.ExtractionClifford Circuit.TerminalChain
open Pairing Pairing.RoundLayout OccurrenceGraph
noncomputable section
variable (s : RoundState)

def controlsOf (t : s.fresh.Wire → Bool) : s.ProbeControls :=
  fun v i => t (RoundEntrance.probePort s.chain.banks s.chain.cut ⟨v,i⟩)

def nativeCoefficient (r : s.fresh.Wire → Bool) (c : s.ProbeControls) : ℂ :=
  ∑ t : {t : s.fresh.Wire → Bool // s.controlsOf t = c},
    beforeWriteFront s.chain.banks s.chain.cut t.val *
      ∑ z, s.freshColumn t.val z * s.graphWeight z r

theorem measured_coefficients (r : s.fresh.Wire → Bool) (x : s.old.Wire → Bool) :
    slice (s.measuredEntry x) r = ∑ c : s.ProbeControls, s.nativeCoefficient r c • s.entranceWord c (basis x) := by
  classical
  funext y
  change s.measuredEntry x (Sum.elim y r) = _
  rw [s.measured_graph]
  have entry (z : s.fresh.Wire → Bool) :
      s.bareEntrance x (Sum.elim y z) = ∑ t, beforeWriteFront s.chain.banks s.chain.cut t *
        (s.entranceWord (s.controlsOf t) (basis x) y * s.freshColumn t z) := by
    rw [s.bareExpansion]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro t _
    have h : s.entranceWord (s.controlsOf t) (basis x) = word s.inputAxes t (basis x) := s.entranceWord_native t (basis x)
    rw [h]; rfl
  simp only [entry,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  let f (t : s.fresh.Wire → Bool) := ∑ z, beforeWriteFront s.chain.banks s.chain.cut t *
    (s.entranceWord (s.controlsOf t) (basis x) y * s.freshColumn t z) * s.graphWeight z r
  change (∑ t, f t) = _
  rw [← Fintype.sum_fiberwise s.controlsOf f]
  apply Finset.sum_congr rfl; intro c _
  rw [nativeCoefficient,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  simp only [f,t.property,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro z _
  ring

/-- Matching the scalar coefficients is sufficient for the full physical
pass on every logical input, with an input-independent output record. -/
theorem basisBranches_of_coefficients
    (factor : ∀ r : s.fresh.Wire → Bool, ∃ a : ℂ, ∀ c : s.ProbeControls,
      s.nativeCoefficient r c = a * ∏ v : Site s.chain.banks, s.rowCoefficient r v (c v)) :
    s.BasisBranches := by
  intro r
  obtain ⟨a,ha⟩ := factor r
  exact ⟨a,fun x => (s.measured_coefficients r x).trans (by simp only [ha]; exact s.scaled_fourier_data r a (basis x))⟩

end
end DepthReduction.Paper.Composition.RoundState
