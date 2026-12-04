module

public import DepthReduction.CoefficientBellTuples
public import DepthReduction.OccurrenceCoefficients
public import DepthReduction.OccurrenceMeasurement

/-! # The native one-pass depth reduction

A single transcript fixes the support tests, adaptive graph and readout
weight. The independently prepared sign sites leave the Fourier
coefficients of the ordered old circuit. -/

@[expose] public section
namespace DepthReduction.Paper.Composition.RoundState
open Bank Circuit Pairing Pairing.BlockResidual Pairing.RoundLayout OccurrenceGraph OrderedData
noncomputable section
set_option synthInstance.maxSize 4096

/-- The full native preparation, entrance, emitted banks with scheduled
Hadamards and terminal readout implement the old bank chain, with the
recorded output Pauli word and one input-independent branch scalar. -/
theorem pairing_basisBranches (s : RoundState) (locality : CutLocal s.chain.banks s.chain.cut)
    (positive : ∀ v : Site s.chain.banks, 0 < (term s.chain.banks v).length) : s.BasisBranches := by
  classical
  apply s.basisBranches_of_coefficients
  intro r
  by_cases keep : FixedTranscript.supported s r ∧ slotsConsistent s r
  · obtain ⟨weight,measured⟩ := occurrence_product s r positive keep.1 locality keep.2
    refine ⟨globalScale s r * weight,?_⟩
    intro c
    have bits (t : SignTuples s.chain.banks) :
        (∏ v : Site s.chain.banks, walshPair s r c v (t v).1 *
          signKet (term s.chain.banks v).length (signTupleWord _ (t v))) * readSites s r (tupleWord s t) =
        ∏ v : Site s.chain.banks, tupleCoefficient s r v (c v) (t v) := by
      rw [product_occurrence_columns,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro v _
      simp only [walshPair,tupleCoefficient,source_outcome_eq,probe_outcome_eq]
    rw [coefficient_walsh,Finset.sum_congr rfl (fun t _ => bits t),measured,mul_assoc]
  · refine ⟨0,?_⟩
    intro c
    rw [coefficient_walsh]
    simp [globalScale,keep]

end
end DepthReduction.Paper.Composition.RoundState
