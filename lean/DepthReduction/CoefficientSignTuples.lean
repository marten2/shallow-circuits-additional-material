module

public import DepthReduction.NativeCoefficientSites
public import DepthReduction.SignSampleColumns

/-! # Native coefficients as sums of site data and physical one-hot positions -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit NativeBank Paper.Composition RoundLayout RoundEntrance.Placed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

/-- The native weights apart from the independently prepared Choi samples. -/
def controlWeight (c : s.ProbeControls) (f e : Exterior s → Bool) (a : s.fresh.Wire → Bool) : ℂ :=
  onControls s c (external s f) * ((Slots.scale ^ (allAxes s.chain.banks).length *
    spareWeight s f a) * s.freshColumn (external s f) (external s e))

def readSites (r a : s.fresh.Wire → Bool) : ℂ :=
  ∏ b : Pair s, ∏ i : Sites s b, siteFactor s b r i (signSites s a b i)

def tupleWord (t : SignTuples s.chain.banks) : s.fresh.Wire → Bool :=
  sampleWord s.chain.banks s.chain.cut (tupleSamples s.chain.banks t)

open scoped Classical in
theorem coefficient_tuples (r : s.fresh.Wire → Bool) (c : s.ProbeControls) :
    s.nativeCoefficient r c = if FixedTranscript.supported s r ∧ slotsConsistent s r then
      ∑ e : Exterior s → Bool, externalWeight s e r *
        ∑ f : Exterior s → Bool, ∑ t : SignTuples s.chain.banks,
          sampleWeight s.chain.banks (tupleSamples s.chain.banks t) *
            (controlWeight s c f e (tupleWord s t) * readSites s r (tupleWord s t))
      else 0 := by
  classical
  rw [coefficient_sites]
  split <;> rename_i h
  · apply Finset.sum_congr rfl; intro e _
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl; intro f _
    let F (a : s.fresh.Wire → Bool) := controlWeight s c f e a * readSites s r a
    have factor (a : s.fresh.Wire → Bool) :
        exteriorControl s c f e a * readSites s r a = signProduct s.chain.banks s.chain.cut a * F a := by
      dsimp only [F,controlWeight,exteriorControl]; ring
    change (∑ a : s.fresh.Wire → Bool, exteriorControl s c f e a * readSites s r a) = _
    simp only [factor]
    exact (sum_sign s.chain.banks s.chain.cut F).trans
      (sum_signTuples s.chain.banks (fun p => F (sampleWord s.chain.banks s.chain.cut p)))
  · rfl

end
end DepthReduction.Pairing.BlockResidual
