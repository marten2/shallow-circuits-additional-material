module

public import DepthReduction.CoefficientSignTuples
public import DepthReduction.BellExternalContraction
public import DepthReduction.PairBellCharacters
public import DepthReduction.PairChoiData
public import DepthReduction.SignSitePorts

/-! # Fourier coefficients of the actual native pairing pass -/

@[expose] public section
namespace DepthReduction.Pairing.BlockResidual
open Bank Circuit Slots NativeBank OrderedData Paper.Composition RoundLayout RoundEntrance.Placed OccurrenceGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable (s : RoundState)

theorem outside_tuple (t : SignTuples s.chain.banks) : onlyInputOutside s (tupleWord s t) := by
  intro w out source
  apply outside_samples
  · rintro ⟨⟨b,q⟩,rfl⟩; exact out ⟨⟨b,.inl (.inl q)⟩,rfl⟩
  · rintro ⟨a,rfl⟩; exact source a rfl

def walshPair (r : s.fresh.Wire → Bool) (c : s.ProbeControls) (v : Site s.chain.banks)
    (a : Fin (term s.chain.banks v).length → Bool) : ℂ :=
  let e := RoundState.xorShift (sourceBits s.chain.banks s.chain.cut v r) a
  walsh (c v) e * walsh e (probeBits s.chain.banks s.chain.cut v r)

theorem bellPhase_walsh (r : s.fresh.Wire → Bool) (c : s.ProbeControls) (t : SignTuples s.chain.banks) :
    (∏ a : BellAxis s, bellPhase s (mix s (axisControls s c) (sourceFields s (tupleWord s t))) (outputBell s r) a) =
      ∏ v : Site s.chain.banks, walshPair s r c v (t v).1 := by
  classical
  let bits := mix s (axisControls s c) (sourceFields s (tupleWord s t))
  let z := external s (bellField s bits (fun _ => false))
  have pc (v : Site s.chain.banks) : probeBits s.chain.banks s.chain.cut v z = c v := by
    funext i
    exact bellField_read s bits (fun _ => false) (⟨v,i⟩,false)
  have sc (v : Site s.chain.banks) : sourceBits s.chain.banks s.chain.cut v z = (t v).1 := by
    funext i
    exact (bellField_read s bits (fun _ => false) (⟨v,i⟩,true)).trans (source_sample _ _ t v i)
  have each (a : BellAxis s) : bellPhase s bits (outputBell s r) a = (pair s.chain.banks s.chain.cut a).coeff z r := by
    have p := bellField_read s bits (fun _ => false) (a,false)
    have u := bellField_read s bits (fun _ => false) (a,true)
    change _ = scale^2 * Slots.phase (xor (external s _ (bellWire s (a,false))) (r (bellWire s (a,false))) &&
      xor (external s _ (bellWire s (a,true))) (r (bellWire s (a,true))))
    rw [p,u]; rfl
  change (∏ a : BellAxis s, bellPhase s bits (outputBell s r) a) = _
  simp only [each]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl; intro v _
  rw [EntranceBell.coeff_walsh]
  change walsh (probeBits _ _ v z) (EntranceBell.signal (sourceBits _ _ v z) (sourceBits _ _ v r)) *
    walsh (EntranceBell.signal (sourceBits _ _ v z) (sourceBits _ _ v r)) (probeBits _ _ v r) = _
  rw [pc,sc]; rfl

private theorem exchange {E F T : Type} [Fintype E] [Fintype F] [Fintype T]
    (w : E → ℂ) (sel : F → ℂ) (sp : F → T → ℂ) (bell : F → E → ℂ) (u read : T → ℂ) (K : ℂ) :
    (∑ e, w e * ∑ f, ∑ t, u t * ((sel f * ((K * sp f t) * bell f e)) * read t)) =
      ∑ t, (K * u t * read t) * (∑ e, w e * ∑ f, sel f * sp f t * bell f e) := by
  classical
  let S e f t := w e * (u t * (sel f * ((K * sp f t) * bell f e) * read t))
  have swap (e : E) : (∑ f, ∑ t, S e f t) = ∑ t, ∑ f, S e f t := Finset.sum_comm
  calc _ = ∑ e, ∑ f, ∑ t, S e f t := by simp only [S,Finset.mul_sum]
       _ = ∑ t, ∑ e, ∑ f, S e f t := by simp_rw [swap]; exact Finset.sum_comm
       _ = _ := by
         simp only [Finset.mul_sum]
         apply Finset.sum_congr rfl; intro t _
         apply Finset.sum_congr rfl; intro e _
         apply Finset.sum_congr rfl; intro f _
         dsimp only [S]; ring

open scoped Classical in
def globalScale (r : s.fresh.Wire → Bool) : ℂ :=
  if FixedTranscript.supported s r ∧ slotsConsistent s r then
    scale^(allAxes s.chain.banks).length * commonExterior s r else 0

/-- All exterior coordinates in the measured coefficient have been contracted.
The remaining sum runs over the data and one-hot positions belonging to each
site, with a single scalar determined by the physical transcript. -/
theorem coefficient_walsh (r : s.fresh.Wire → Bool) (c : s.ProbeControls) :
    s.nativeCoefficient r c = globalScale s r * ∑ t : SignTuples s.chain.banks,
      (∏ v : Site s.chain.banks, walshPair s r c v (t v).1 *
        signKet (term s.chain.banks v).length (signTupleWord _ (t v))) *
        readSites s r (tupleWord s t) := by
  classical
  rw [coefficient_tuples,globalScale]
  by_cases keep : FixedTranscript.supported s r ∧ slotsConsistent s r
  · simp only [ite_eq_left keep]
    let K := scale^(allAxes s.chain.banks).length
    let u (t : SignTuples s.chain.banks) := sampleWeight s.chain.banks (tupleSamples s.chain.banks t)
    let R (t : SignTuples s.chain.banks) := readSites s r (tupleWord s t)
    apply (exchange (fun e => externalWeight s e r) (fun f => onControls s c (external s f))
      (fun f t => spareWeight s f (tupleWord s t)) (fun f e => s.freshColumn (external s f) (external s e)) u R K).trans
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    rw [external_contraction s r c (tupleWord s t) (outside_tuple s t),bellPhase_walsh,Finset.prod_mul_distrib]
    change (K * (∏ v, signKet (term s.chain.banks v).length (signTupleWord _ (t v))) * R t) * _ = _
    ring
  · simp [keep]

end
end DepthReduction.Pairing.BlockResidual
