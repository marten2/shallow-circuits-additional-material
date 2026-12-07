module

public import DepthReduction.Uniform.ShorIntervalComplementEmit
public import DepthReduction.Uniform.ShorIntervalRootCopyEmit
public import DepthReduction.Uniform.ShorIntervalFrameAction

/-! # Assembling the serialized balanced interval readout

The outer complement clocks and central copy are derived from the Shor
source. The two input streams supply the checked tree preparation and
cleanup clocks on the same frame, including literal loading and unloading.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorParityEmit

private def doubleComplement (w : ℕ) : Program (Fin (frameWidth w)) :=
  complementFrameProgram w ++ complementFrameProgram w

def emitDoubleComplement : Transducer := serialGen emitComplementFrame emitComplementFrame

/-- Place the two tree streams around the checked numbered root-copy clock.
Both original complement pairs are retained: the numbered zero test and
its all-ones wrapper each contribute one complement on either side. -/
def emitTreeReadout (prepare clean : Transducer) : Transducer :=
  serialGen (serialGen (serialGen (serialGen emitDoubleComplement prepare) emitRootCopy) clean) emitDoubleComplement

/-- Physical native program for the serialized tree readout. -/
@[no_expose] def assembledTreeReadout (w : ℕ) (prepare clean : Program (Fin (frameWidth w))) :
    Program (Fin (frameWidth w)) :=
  doubleComplement w ++ prepare ++ [rootCopyLayer w] ++ clean ++ doubleComplement w

theorem assembledTreeReadout_def (w : ℕ) (prepare clean : Program (Fin (frameWidth w))) :
    assembledTreeReadout w prepare clean =
      (complementFrameProgram w ++ complementFrameProgram w) ++ prepare ++ [rootCopyLayer w] ++
        clean ++ (complementFrameProgram w ++ complementFrameProgram w) := by
  rw [assembledTreeReadout,doubleComplement]

theorem emitTreeReadout_output (src : Source) (prepare clean : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (up : prepare.output src.tape = Input.ofList (encode p).bits)
    (down : clean.output src.tape = Input.ofList (encode q).bits) :
    (emitTreeReadout prepare clean).output src.tape =
      Input.ofList (encode (assembledTreeReadout src.paddedWidth p q)).bits := by
  let w := src.paddedWidth
  let t := src.tape
  let c := encode (doubleComplement w)
  let r := encode [rootCopyLayer w]
  let b := encode (complementFrameProgram w)
  have hb : emitComplementFrame.output t = Input.ofList b.bits := by
    rw [emitComplementFrame_output,complementFrameCode_encode]
  have he : emitDoubleComplement.output t = Input.ofList c.bits := by
    simpa only [emitDoubleComplement,c,doubleComplement,b,encode,List.map_append] using
      serialGen_output emitComplementFrame emitComplementFrame t b b rfl hb hb
  have hr : emitRootCopy.output t = Input.ofList r.bits := by
    rw [emitRootCopy_output,rootCopyCode_encode]
  let s₁ := serialGen emitDoubleComplement prepare
  let s₂ := serialGen s₁ emitRootCopy
  let s₃ := serialGen s₂ clean
  have h₁ := serialGen_output emitDoubleComplement prepare t c (encode p) rfl he up
  have h₂ := serialGen_output s₁ emitRootCopy t ⟨c.width,c.clocks ++ (encode p).clocks⟩ r rfl h₁ hr
  have h₃ := serialGen_output s₂ clean t ⟨c.width,c.clocks ++ (encode p).clocks ++ r.clocks⟩
    (encode q) rfl h₂ down
  have h₄ := serialGen_output s₃ emitDoubleComplement t
    ⟨c.width,c.clocks ++ (encode p).clocks ++ r.clocks ++ (encode q).clocks⟩ c rfl h₃ he
  simpa only [emitTreeReadout,assembledTreeReadout,encode,List.map_append,c,r,s₁,s₂,s₃] using h₄

theorem emitTreeReadout_read (src : Source) (prepare clean : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (up : prepare.output src.tape = Input.ofList (encode p).bits)
    (down : clean.output src.tape = Input.ofList (encode q).bits) :
    read ((emitTreeReadout prepare clean).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,assembledTreeReadout src.paddedWidth p q⟩ := by
  rw [emitTreeReadout_output src prepare clean p q up down,Input.toList_ofList,read_encode_bits]

theorem assembledTreeReadout_depth (w : ℕ) (p q : Program (Fin (frameWidth w))) :
    depth (assembledTreeReadout w p q) = depth p + depth q + 25 := by
  simp only [assembledTreeReadout,doubleComplement,complementFrameProgram,depth,List.length_append,List.length_map,
    NativePauli.program,List.length_cons,List.length_nil]
  omega

theorem emitTreeReadout_workspace (prepare clean : Transducer) : ∃ C, ∀ n,
    (emitTreeReadout prepare clean).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_,(emitTreeReadout prepare clean).workspaceBits_le⟩

/-- The remaining identification is local to the two numbered tree arms:
the source-derived surround, the central flag write, and final layout are fixed. -/
theorem emitNativeTreeIntervalFrame_read (src : Source) (prepare clean : Transducer)
    (p q : Program (Fin (frameWidth src.paddedWidth)))
    (up : prepare.output src.tape = Input.ofList (encode p).bits)
    (down : clean.output src.tape = Input.ofList (encode q).bits)
    (same : assembledTreeReadout src.paddedWidth p q = placedFullReadout src.paddedWidth) :
    read ((emitIntervalFrame (emitTreeReadout prepare clean)).output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,nativeIntervalFrame src⟩ := by
  apply emitNativeIntervalFrame_read
  rw [emitTreeReadout_output src prepare clean p q up down,same]

end DepthReduction.Uniform.ShorIntervalSource
