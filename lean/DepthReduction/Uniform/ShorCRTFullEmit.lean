module

public import DepthReduction.Uniform.ShorCRTFullBankAction
public import DepthReduction.Uniform.ShorCRTTruthBankEmit

/-! # Emit the complete clean numbered CRT modular exponentiation circuit -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit CircuitCode ShorUniform

/-- The slow-depth checkpoint reads only the supplied-square source tape. Its
sequential sums are kept visible in `emittedProgram_depth`. -/
@[no_expose] noncomputable def emitFull : Transducer :=
  emitNumbered (ShorCRTTruthBankEmit.emit false) (ShorCRTTruthBankEmit.emit true)
    ShorCRTCorrectionPlacement.emit

theorem emitFull_read (src : Source) :
    read (emitFull.output src.tape).toList = some ⟨numberedWidth src,emittedProgram src⟩ :=
  emitNumbered_read src _ _ _ _ _ _ (ShorCRTTruthBankEmit.emit_read false src)
    (ShorCRTTruthBankEmit.emit_read true src) (ShorCRTCorrectionPlacement.emit_read src)

theorem emitFull_workspace : ∃ C, ∀ n, emitFull.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitFull.workspaceBits_le⟩

/-- Exact, phase-one modular exponentiation on any input ket, with arbitrary
entanglement between exponent and dirty target and every work wire returned
to the same zero initialization. The sole source premise validates the
read-only square table for `base`. -/
theorem emitFull_exact (src : Source) (base : ℕ) (valid : src.ValidFor base) :
    ∃ p : Program (Fin (numberedWidth src)),
      read (emitFull.compute src.tape.toList) = some ⟨numberedWidth src,p⟩ ∧
      (∀ ψ : Ket (Logical src), run p (relabel (numberedChart src) (embed src ψ)) =
        relabel (numberedChart src) (embed src (ψ ∘ outputMove src base))) := by
  refine ⟨emittedProgram src,?_,emittedProgram_exact src base valid⟩
  simpa only [Transducer.compute,Input.ofList_toList] using emitFull_read src

end DepthReduction.Uniform.ShorCRTNativePipeline
