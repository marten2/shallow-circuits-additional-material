module

public import DepthReduction.Uniform.ShorIntervalTreeEmit
public import DepthReduction.Uniform.ShorIntervalTreeSourceAction

/-! # Source-only emission of the clean native Shor interval frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorIntervalTreeClock

/-- The source supplies its ordinary dimensions and repeated-square
tape; no additional tree, port map, or gate stream is read. -/
def emitSourceTreeInterval : Transducer :=
  emitIntervalFrame (emitTreeReadoutWithLoads (emitTreePass true) (emitTreePass false))

noncomputable def sourceTreeIntervalCode (src : Source) : CircuitCode :=
  intervalFrameCode src (encode (nativeTreeReadout src.paddedWidth))

theorem emitSourceTreeInterval_output (src : Source) :
    emitSourceTreeInterval.output src.tape = Input.ofList (sourceTreeIntervalCode src).bits := by
  unfold emitSourceTreeInterval sourceTreeIntervalCode
  apply emitIntervalFrame_output _ _ _ rfl
  rw [nativeTreeReadout_def]
  exact emitTreeReadoutWithLoads_output src _ _ _ _ (emitTreePass_output true src) (emitTreePass_output false src)

theorem emitSourceTreeInterval_read (src : Source) :
    read (emitSourceTreeInterval.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,nativeTreeIntervalFrame src⟩ := by
  rw [emitSourceTreeInterval,
    emitIntervalWithTreePasses_read src _ _ _ _ (emitTreePass_output true src) (emitTreePass_output false src),
    nativeTreeIntervalFrame_def, nativeTreeReadout_def]

theorem sourceTreeIntervalCode_decode (src : Source) :
    (sourceTreeIntervalCode src).decode = some (nativeTreeIntervalFrame src) := by
  have h := emitSourceTreeInterval_read src
  rw [emitSourceTreeInterval_output,Input.toList_ofList,read_bits] at h
  cases e : (sourceTreeIntervalCode src).decode with
  | none =>
    rw [e] at h
    change none = some _ at h
    cases h
  | some p =>
    rw [e] at h
    change some (⟨frameWidth src.paddedWidth,p⟩ : Σ n, Program (Fin n)) = some _ at h
    exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)

theorem emitSourceTreeInterval_workspace : ∃ C, ∀ n,
    emitSourceTreeInterval.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSourceTreeInterval.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
