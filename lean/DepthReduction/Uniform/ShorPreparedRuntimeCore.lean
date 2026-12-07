module

public import DepthReduction.Uniform.ShorCompiledRadixReadout
public import DepthReduction.Uniform.Streaming
public import DepthReduction.Uniform.TerminalMergeCollectedPreparedCore

/-! # Feed the collected emitter the actual supplied-square zero-test source

This joins the source-side byte producers and preserves the verified
clock and width bounds. The kernel's clean XOR action is verified at the
compiler input. Obtaining that action at the compiler output requires the
complete merge transcript, including the intervening elimination stages.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCompiledRadixReadout

open Circuit CircuitCode Exact.SmallArithmetic Exact.FanoutExpansion
open ShorCompiledZeroReadout ShorCountScale TerminalMergeReceiver
open ShorManySumRadixFlagScatter (probes)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- All input bits are computable with the existing fixed source queries.
No prepared catalyst, compiler transcript or circuit is an extra input. -/
def paddedRadixSource (F : ℕ) (level : Query) : Transducer :=
  padLocal (ShorOrdinaryZeroBodyEmit.emit (radixProbeQuery F level)) (radixPadQuery F level)

def radixPreparedCoreWriter (C E F : ℕ) (level : Query) (t : Input) : ExitBytes.Writer :=
  ordinaryPreparedCoreWriter C E ((paddedRadixSource F level).output t)

/-- The input source generation part uses a fixed logarithmic budget.
The subsequent compiler uses its separate nested replay controller. -/
theorem paddedRadixSource_workspace (F : ℕ) (level : Query) :
    ∃ B, ∀ N, (paddedRadixSource F level).streamingWorkspaceBits N ≤ B*Nat.clog 2 (N+2) :=
  ⟨_,(paddedRadixSource F level).streamingWorkspaceBits_le⟩

/-- The compiler width bound stays polynomial in the actual supplied
tape length, including the cost of the virtual padded zero-test input. -/
theorem paddedRadixSource_width_bound (C E F : ℕ) (level : Query) (t : Input) (r : ℕ)
    (wide : r ≤ ordinaryRuntimeCoreWidthCoefficient C E *
      (((paddedRadixSource F level).output t).length + 2)^ordinaryRuntimeCoreWidthExponent C E) :
    r ≤ (ordinaryRuntimeCoreWidthCoefficient C E * 2^ordinaryRuntimeCoreWidthExponent C E) *
      (t.length+2)^((paddedRadixSource F level).lengthQuery.outputDegree *
        ordinaryRuntimeCoreWidthExponent C E) := by
  let src := paddedRadixSource F level
  let d := src.lengthQuery.outputDegree
  let x := t.length+2
  have pos : 1 ≤ x^d := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have size : (src.output t).length+2 ≤ 2*x^d := by
    have h := src.output_length_lt t
    change (src.output t).length < x^d at h
    omega
  apply wide.trans
  calc
    _ ≤ ordinaryRuntimeCoreWidthCoefficient C E * (2*x^d)^ordinaryRuntimeCoreWidthExponent C E :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by rw [mul_pow,← pow_mul,← Nat.mul_assoc]

/-- The actual supplied-square tape supplies the padded ordinary circuit
that the prepared runtime core reads. Both forward and inverse decode
with the same polynomial physical width and their separate clock budgets. -/
theorem radixPreparedCore_emits (F : ℕ) (level : Query) :
    ∃ C E : ℕ, ∀ (t : Input) (_positive : 0 < F) (_large : 2 ≤ t.length)
      (_selected : level.eval t 0 ≤ t.length.log2),
      let b := radixDigits F t.length (level.eval t 0)
      let _u := Exact.RadixColumn.Size b
      1 ≤ b →
      let wr := radixPreparedCoreWriter C E F level t
      ∃ (r : ℕ) (out back : List Bool) (q : Program (Fin r)),
        ExitBytes.complete wr out ∧ read out = some ⟨r,q⟩ ∧ depth q ≤ ordinaryPreparedCoreClockBound ∧
        r ≤ (ordinaryRuntimeCoreWidthCoefficient C E * 2^ordinaryRuntimeCoreWidthExponent C E) *
          (t.length+2)^((paddedRadixSource F level).lengthQuery.outputDegree *
            ordinaryRuntimeCoreWidthExponent C E) ∧
        ExitBytes.complete (inverseWriter wr) back ∧
        read back = some ⟨r,InversePaddedNative.program q⟩ ∧
        depth (InversePaddedNative.program q) ≤ 4*ordinaryPreparedCoreClockBound ∧
        ∀ φ, run (InversePaddedNative.program q) (run q φ) = φ := by
  obtain ⟨C,E,compiler⟩ := ordinaryPreparedCore_shallow (20*104^2)
  refine ⟨C,E,?_⟩
  intro t positive large selected b u growing wr
  let source := (paddedRadixSource F level).output t
  obtain ⟨pad,arity⟩ := radixQueries_eval F positive level t large selected
  let m := ShorOrdinaryZeroReadout.width (2*b)
  let p := ShorOrdinaryZeroBody.program (2*b)
  let k := (radixPadQuery F level).eval t 0
  let base := padded p k
  have orig : (ShorOrdinaryZeroBodyEmit.emit (radixProbeQuery F level)).output t = Input.ofList (encode p).bits := by
    have output := ShorOrdinaryZeroBodyEmit.emit_output (radixProbeQuery F level) t
    rw [arity] at output
    exact output
  have ordinary := ShorOrdinaryZeroBody.program_ordinary (2*b)
  have bytes : source = Input.ofList (encode base).bits :=
    padLocal_output _ _ _ _ ordinary orig
  have depthInput : depth p ≤ 40*Nat.clog 2 (2*b)+15 := by
    dsimp only [p]
    rw [ShorOrdinaryZeroBody.program_depth]
    change 22*Nat.clog 2 (2*b)+15 ≤ _
    omega
  have widthInput : m ≤ 5*(2*b+1) := ShorOrdinaryZeroBody.program_width _
  have ⟨_,shallow⟩ := radixKernel_bounds b growing p widthInput depthInput
  have ok : (depth base+1)^2 ≤ (20*104^2)*(m+k+2).log2 := by
    rw [show depth base = depth p from padded_depth p k]
    have le : u ≤ m+k := by rw [show k = u from pad]; omega
    apply ShorRadixCompilerBounds.shallow_of_padding le
    exact shallow
  have qOrd := padded_ordinary p k ordinary
  have accepted : ∀ l ∈ base, ∀ g ∈ l.gates, Seed.ordinary g := by
    intro l hl g hg
    have allowed := qOrd l hl g hg
    cases g <;> simp_all [Seed.ordinary,IsOrdinary]
  obtain ⟨r,out,back,q,emit,decode,depthQ,wide,revEmit,revRead,revDepth,undo⟩ :=
    compiler base accepted ok
  have eq : wr = ordinaryPreparedCoreWriter C E (Input.ofList (encode base).bits) :=
    congrArg (ordinaryPreparedCoreWriter C E) bytes
  refine ⟨r,out,back,q,eq.symm ▸ emit,decode,depthQ,?_,eq.symm ▸ revEmit,revRead,revDepth,undo⟩
  apply paddedRadixSource_width_bound C E F level t r
  change r ≤ ordinaryRuntimeCoreWidthCoefficient C E*(source.length+2)^ordinaryRuntimeCoreWidthExponent C E
  rw [bytes]
  exact wide

end
end DepthReduction.Uniform.ShorCompiledRadixReadout
