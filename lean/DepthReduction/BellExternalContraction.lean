module

public import DepthReduction.BellInputWeights
public import DepthReduction.BareControlSites

/-! # Exterior scalar of the complete physical pairing coefficient -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

def axisControls (c : s.ProbeControls) : AxisBits s := fun q => c q.1 q.2

def commonExterior (out : s.fresh.Wire → Bool) : ℂ :=
  ∑ e : BellSpare s → Bool, externalWeight s (bellField s (outputBell s out) e) out *
    ∑ f : BellSpare s → Bool, spareDefault s f * bellIdle s f e

theorem control_delta (c : s.ProbeControls) (p v : AxisBits s) (f : BellSpare s → Bool) :
    onControls s c (external s (bellField s (mix s p v) f)) = if p = axisControls s c then 1 else 0 := by
  classical
  have one (a : BellAxis s) : s.controlsOf (external s (bellField s (mix s p v) f)) a.1 a.2 = p a := by
    cases a with | mk u i => exact bellField_read s (mix s p v) f (⟨u,i⟩,false)
  have eq : s.controlsOf (external s (bellField s (mix s p v) f)) = c ↔ p = axisControls s c := by
    constructor
    · intro e; funext a; exact (one a).symm.trans (congrFun (congrFun e a.1) a.2)
    · intro e; funext u i; exact (one ⟨u,i⟩).trans (congrFun e ⟨u,i⟩)
  simp only [onControls,eq]

/-- Summing all exterior measurements leaves a transcript-only scalar and
one explicit four-bit Bell phase at each old literal. -/
theorem external_contraction (out : s.fresh.Wire → Bool) (c : s.ProbeControls) (a : s.fresh.Wire → Bool)
    (support : onlyInputOutside s a) :
    (∑ e : Exterior s → Bool, externalWeight s e out * ∑ f : Exterior s → Bool,
      onControls s c (external s f) * spareWeight s f a * s.freshColumn (external s f) (external s e)) =
      commonExterior s out * ∏ v : BellAxis s, bellPhase s (mix s (axisControls s c) (sourceFields s a)) (outputBell s out) v := by
  classical
  let P (p : AxisBits s) := ∏ v : BellAxis s, bellPhase s (mix s p (sourceFields s a)) (outputBell s out) v
  let E (e : BellSpare s → Bool) := bellField s (outputBell s out) e
  have inner (e : BellSpare s → Bool) :
      (∑ f : Exterior s → Bool, onControls s c (external s f) * spareWeight s f a *
        s.freshColumn (external s f) (external s (E e))) =
        (∑ z : BellSpare s → Bool, spareDefault s z * bellIdle s z e) * P (axisControls s c) := by
    calc _ = ∑ f : Exterior s → Bool, spareWeight s f a * (onControls s c (external s f) *
          s.freshColumn (external s f) (external s (E e))) := Finset.sum_congr rfl fun _ _ => by ring
         _ = _ := by
          rw [sum_spareWeight s a support]
          simp only [E,control_delta,freshColumn_bell]
          rw [Finset.sum_eq_single (axisControls s c)]
          · simp only [ite_true,one_mul,Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _; dsimp [P]; ring
          · intro p _ ne; simp [ne]
          · simp
  rw [sum_externalWeight]
  unfold commonExterior
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro e _
  exact (congrArg (externalWeight s (E e) out * ·) (inner e)).trans (mul_assoc _ _ _).symm

end
end DepthReduction.Pairing.BlockResidual
