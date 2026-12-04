module

public import DepthReduction.BareFamilyBlocks
public import DepthReduction.MeasuredCoefficients

/-! # The native entrance column at fixed Pauli controls -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Circuit NativeBank Pairing RoundLayout
noncomputable section
variable (s : RoundState)

def bareCoeff (c : s.ProbeControls) (z : s.fresh.Wire → Bool) : ℂ :=
  ∑ t : {t : s.fresh.Wire → Bool // s.controlsOf t = c},
    beforeWriteFront s.chain.banks s.chain.cut t.val * s.freshColumn t.val z

theorem nativeCoefficient_bare (r : s.fresh.Wire → Bool) (c : s.ProbeControls) :
    s.nativeCoefficient r c = ∑ z, s.bareCoeff c z * s.graphWeight z r := by
  classical
  unfold nativeCoefficient bareCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  exact Finset.sum_congr rfl fun t _ => (mul_assoc ..).symm

end
end DepthReduction.Paper.Composition.RoundState

namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

def onControls (c : s.ProbeControls) (t : s.fresh.Wire → Bool) : ℂ :=
  if s.controlsOf t = c then 1 else 0

theorem bareCoeff_full (c : s.ProbeControls) (z : s.fresh.Wire → Bool) :
    s.bareCoeff c z = ∑ t, onControls s c t *
      (beforeWriteFront s.chain.banks s.chain.cut t * s.freshColumn t z) := by
  classical
  let keep (t : s.fresh.Wire → Bool) := s.controlsOf t = c
  let K : Fintype (Subtype keep) := inferInstanceAs (Fintype {t : s.fresh.Wire → Bool // s.controlsOf t = c})
  let f (t : s.fresh.Wire → Bool) := beforeWriteFront s.chain.banks s.chain.cut t * s.freshColumn t z
  have select := Finset.sum_subtype (F := K) (Finset.univ.filter keep) (by simp : ∀ t, t ∈ Finset.univ.filter keep ↔ keep t) f
  apply select.symm.trans
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro t _
  by_cases good : s.controlsOf t = c <;> simp [onControls,f,good]

theorem controls_ext (e : Exterior s → Bool) (xs : Fields s) :
    s.controlsOf (assemble s e xs) = s.controlsOf (external s e) := by
  funext v i; exact probe_ext s e xs ⟨v,i⟩

def exteriorControl (c : s.ProbeControls) (f e : Exterior s → Bool) (a : s.fresh.Wire → Bool) : ℂ :=
  onControls s c (external s f) * ((Slots.scale ^ (allAxes s.chain.banks).length *
    (signProduct s.chain.banks s.chain.cut a * spareWeight s f a)) * s.freshColumn (external s f) (external s e))

theorem bareCoeff_sites (c : s.ProbeControls) (e : Exterior s → Bool) (xs : Fields s) :
    s.bareCoeff c (assemble s e xs) =
      ∑ f : Exterior s → Bool, ∑ a : s.fresh.Wire → Bool,
        exteriorControl s c f e a * ∏ b : Pair s, localPrepared s b (signSites s a b) (xs b) := by
  classical
  rw [bareCoeff_full]
  let F (t : s.fresh.Wire → Bool) := onControls s c t *
    (beforeWriteFront s.chain.banks s.chain.cut t * s.freshColumn t (assemble s e xs))
  apply ((partition s).sum_comp F).symm.trans
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro f _
  change (∑ ys : Fields s, onControls s c (assemble s f ys) *
    (beforeWriteFront _ _ (assemble s f ys) * s.freshColumn (assemble s f ys) (assemble s e xs))) = _
  rw [Finset.sum_eq_single xs]
  · rw [freshColumn_partition,ite_eq_left rfl,beforeWriteFront_value,exterior_preparation]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    unfold exteriorControl onControls
    rw [controls_ext]
    ring
  · intro ys _ ne; rw [freshColumn_partition,ite_eq_right ne,mul_zero,mul_zero]
  · simp

end
end DepthReduction.Pairing.BlockResidual
