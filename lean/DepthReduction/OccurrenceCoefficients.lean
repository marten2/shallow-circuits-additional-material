module

public import DepthReduction.OccurrenceReadout
public import DepthReduction.SignSampleColumns

/-! # Native one-hot tuple sums give the chronological data Fourier coefficients -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit OrderedData OccurrenceGraph Paper.Composition RoundLayout Preparation SlotSupport
open Paper.Composition.RoundState (xorShift)
noncomputable section
variable (s : RoundState) (r : s.fresh.Wire → Bool)
local notation "P" => s.chain.banks

theorem physicalSignEntry_tuple : ∀ n (t : SignTuple n),
    signKet n (signTupleWord n t) = physicalSignEntry n t.1 t.2
  | 0,_ => rfl
  | _+1,_ => rfl

def tupleCoefficient (v : Site P) (c : s.ChoiDataBits v) (t : SignTuple (term P v).length) : ℂ :=
  let e := xorShift (sourceOutcome s r v) t.1
  walsh c e * walsh e (probeOutcome s r v) * signKet _ (signTupleWord _ t) * occurrenceColumn s r v t.1 t.2

theorem occurrence_coefficients (positive : ∀ v : Site P, 0 < (term P v).length)
    (good : FixedTranscript.supported s r) (locality : CutLocal P s.chain.cut)
    (agree : ∀ b : Pair s, agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s r b)) :
    ∃ weight : Site P → ℂ, ∀ v c, (∑ t, tupleCoefficient s r v c t) = weight v * s.rowCoefficient r v c := by
  classical
  choose w eq using occurrence_signed s r positive good locality agree
  refine ⟨fun v => w v * readNormalization (s.rowOffset r v) (s.rowControl r v),fun v c => ?_⟩
  simp only [tupleCoefficient,physicalSignEntry_tuple]
  rw [RoundState.position_sum]
  exact from_eigenvalue _ _ _ _ _ _ (eq v)

theorem occurrence_product (positive : ∀ v : Site P, 0 < (term P v).length)
    (good : FixedTranscript.supported s r) (locality : CutLocal P s.chain.cut)
    (agree : ∀ b : Pair s, agrees (fun p : Port (crossing s b) (lefts s b) (rights s b) => p.1) (observed s r b)) :
    ∃ weight : ℂ, ∀ c : s.ProbeControls,
      (∑ t : SignTuples P, ∏ v : Site P, tupleCoefficient s r v (c v) (t v)) =
        weight * ∏ v : Site P, s.rowCoefficient r v (c v) := by
  obtain ⟨w,each⟩ := occurrence_coefficients s r positive good locality agree
  refine ⟨∏ v, w v,fun c => ?_⟩
  rw [←Fintype.prod_sum (fun (v : Site P) t => tupleCoefficient s r v (c v) t)]
  simp only [each,Finset.prod_mul_distrib]

end
end DepthReduction.Pairing.BlockResidual
