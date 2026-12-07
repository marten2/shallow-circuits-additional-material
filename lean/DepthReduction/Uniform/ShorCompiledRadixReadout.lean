module

public import DepthReduction.Uniform.ShorCompiledZeroReadout
public import DepthReduction.Uniform.ShorOrdinaryZeroBodyEmit

/-! # Instantiate the ordinary compiler input with the emitted clean tree -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCompiledRadixReadout

open Circuit CircuitCode Exact.SmallArithmetic Exact.FanoutExpansion
open ShorCompiledZeroReadout ShorCountScale
open ShorManySumRadixFlagScatter (probes)
open ShorManySumRadixFlagReadout (Frame Tests toggle)
open ShorManySumRadixFlagSupport (Supported markWord)
open TerminalMergeReceiver (cleanPrefix)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem radix_probes (b : ℕ) : probes (Exact.RadixColumn.Size b) = 2*b := by
  change Nat.clog 2 (((2^b)^2-1)+1) = 2*b
  have positive : 1 ≤ ((2^b : ℕ)^2) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (by decide)))
  rw [Nat.sub_add_cancel positive,← pow_mul,Nat.clog_pow 2 _ (by decide),Nat.mul_comm]

/-- At each selected source level the tree arity is determined by the
supplied-square tape. The tree program, including both traversals,
is serialized by a fixed query. -/
@[no_expose] def emitKernel (F : ℕ) (level : Query) : Transducer :=
  ShorOrdinaryZeroBodyEmit.emit (radixProbeQuery F level)

/-- The compiler still needs its clean, bounded-depth ordinary contract.
Its entire input here is produced from the supplied-square source. -/
theorem compiledRadix_weightFlags (H F : ℕ) (level : Query) (compiler : Transducer)
    (compiled : CleanOrdinaryCompiler compiler (20*104^2) H) :
    ∃ B G : ℕ, ∀ (t : Input) (_positive : 0 < F) (_large : 2 ≤ t.length)
      (_selected : level.eval t 0 ≤ t.length.log2),
      let b := radixDigits F t.length (level.eval t 0)
      let u := Exact.RadixColumn.Size b
      1 ≤ b →
      ∃ (r : ℕ) (fit : probes u+1 ≤ r) (q : Program (Fin r)) (z : ℂ),
        read ((compileLocal compiler (emitKernel F level) (radixPadQuery F level)).output t).toList =
          some ⟨r,q⟩ ∧ depth (compiledBank fit q) ≤ H ∧
        Fintype.card (Σ _ : Tests u, Fin (r-(probes u+1))) ≤ B*(u+2)^G ∧
        ‖bankPhase u z‖ = 1 ∧
        (∀ ψ : Ket (Frame u), run (compiledBank fit q) (cleanInput ψ) =
          bankPhase u z • cleanInput (ψ ∘ toggle u)) ∧
        ∀ ψ : Ket (Frame u), Supported ψ → run (compiledBank fit q) (cleanInput ψ) =
          bankPhase u z • cleanInput (ψ ∘ markWord) := by
  obtain ⟨B,G,place⟩ := compiledLocal_weightFlags (20*104^2) H compiler (emitKernel F level) compiled
  refine ⟨B,G,?_⟩
  intro t positive large selected b u growing
  obtain ⟨pad,arity⟩ := radixQueries_eval F positive level t large selected
  have n_eq : probes u = 2*b := radix_probes b
  let n := probes u
  let p := ShorOrdinaryZeroBody.program n
  let m := ShorOrdinaryZeroReadout.width n
  let fit : n+1 ≤ m := Nat.le_add_right _ _
  have inputCode : (emitKernel F level).output t = Input.ofList (encode p).bits := by
    have output := ShorOrdinaryZeroBodyEmit.emit_output (radixProbeQuery F level) t
    rw [arity,← n_eq] at output
    exact output
  have depthInput : depth p ≤ 40*Nat.clog 2 (2*b)+15 := by
    dsimp only [p]
    rw [ShorOrdinaryZeroBody.program_depth]
    change 22*Nat.clog 2 (probes u)+15 ≤ _
    rw [n_eq]
    omega
  have widthInput : m ≤ 5*(2*b+1) := by
    have w := ShorOrdinaryZeroBody.program_width n
    change ShorOrdinaryZeroReadout.width (probes u) ≤ 5*(probes u+1) at w
    rw [n_eq] at w
    simpa only [m,n,n_eq] using w
  have ⟨wide,shallow⟩ := radixKernel_bounds b growing p widthInput depthInput
  have action (ψ : Ket (Logical n)) :
      run p (cleanPrefix fit (relabel (logicalChart n) ψ)) =
        cleanPrefix fit (relabel (logicalChart n) (zeroTest ψ)) := by
    rw [← sumChart_clean n (ShorOrdinaryZeroReadout.workWidth n) ψ,
      ← sumChart_clean n (ShorOrdinaryZeroReadout.workWidth n) (zeroTest ψ)]
    exact ShorOrdinaryZeroBody.program_exact n ψ
  exact place (radixPadQuery F level) t p fit pad wide inputCode
    (ShorOrdinaryZeroBody.program_ordinary n) shallow action

end

end DepthReduction.Uniform.ShorCompiledRadixReadout
