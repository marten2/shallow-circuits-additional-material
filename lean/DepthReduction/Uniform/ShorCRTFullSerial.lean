module

public import DepthReduction.Uniform.ShorCRTNativeSumEmit
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Close the numbered CRT schedule by composing its emitted stages -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit CircuitCode ShorUniform ShorParityEmit SerializedCircuitSerial

/-- Source-driven bookends, sum and remainder enclose the three selector emitters.
The same selector and sum streams are replayed for clean uncomputation. -/
@[no_expose] noncomputable def emitNumbered (round wide correct : Transducer) : Transducer :=
  serialGen emitNumberedResidueStage (serialGen round (serialGen wide
    (serialGen emitNumberedRoundSum (serialGen correct (serialGen emitNumberedRemainderTail
      (serialGen correct (serialGen emitNumberedRoundSum (serialGen wide
        (serialGen round emitNumberedResidueStage)))))))))

/-- This theorem composes the actual bytes and verifies the returned circuit.
It accepts typed selector decodes for the same source tape and physical chart. -/
theorem emitNumbered_read (src : Source) (round wide correct : Transducer)
    (rp wp cp : Program (Fin (numberedWidth src)))
    (r : read (round.output src.tape).toList = some ⟨numberedWidth src,rp⟩)
    (w : read (wide.output src.tape).toList = some ⟨numberedWidth src,wp⟩)
    (c : read (correct.output src.tape).toList = some ⟨numberedWidth src,cp⟩) :
    read ((emitNumbered round wide correct).output src.tape).toList =
      some ⟨numberedWidth src,numberedResidueStage src ++ rp ++ wp ++ numberedRoundSum src ++ cp ++
        numberedRemainderTail src ++ cp ++ numberedRoundSum src ++ wp ++ rp ++ numberedResidueStage src⟩ := by
  have book := emitNumberedResidueStage_decode src
  have sum := emitNumberedRoundSum_decode src
  have tail := emitNumberedRemainderTail_decode src
  simp only [emitNumbered,List.append_assoc]
  exact serialGen_read _ _ _ _ _ _ book <|
    serialGen_read _ _ _ _ _ _ r <|
    serialGen_read _ _ _ _ _ _ w <|
    serialGen_read _ _ _ _ _ _ sum <|
    serialGen_read _ _ _ _ _ _ c <|
    serialGen_read _ _ _ _ _ _ tail <|
    serialGen_read _ _ _ _ _ _ c <|
    serialGen_read _ _ _ _ _ _ sum <|
    serialGen_read _ _ _ _ _ _ w <|
    serialGen_read _ _ _ _ _ _ r book

theorem emitNumbered_workspace (round wide correct : Transducer) :
    ∃ C, ∀ n, (emitNumbered round wide correct).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitNumbered round wide correct).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTNativePipeline
