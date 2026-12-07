module

public import DepthReduction.Efficient.PairBlockAdapter
public import DepthReduction.Efficient.TrackC2AssemblyCore

/-! # Certified depth-99 exact clean compilation (`Direct99Theorem`)

Instantiates `TrackC2.Assembly.PairKernelProvider` with `TrackC2.PairAdapter.pairBlockKernel`
and wires `TrackC2.Assembly.trackC2EngineOfProvider` into `Direct99.TrackC2Engine` and
`TwoStage.Stage2Compiler 138 99`.

Combined with Stage 1 (`Direct138Envelopes`), this yields an exact, clean, ancilla-restoring
compilation of every native circuit over `{H, S, T, CNOT, fanout}` to native depth at most
**99** (`23 + 5 + 43 + 5 + 23 = 99`) with closed-form `poly(n, D) * 2^(O((D+1)^2))` total
qubit width.
-/

@[expose] public section

namespace DepthReduction.Efficient

open Circuit Paper TwoStage
open TrackC2.PairAdapter
open TrackC2.Assembly

noncomputable section

/-- Concrete `PairKernelProvider` backed by `PairBlockKernel` and `PairBlockAdapter`. -/
def pairKernelProvider99 : PairKernelProvider where
  pairKernel B := pairBlockKernel B
  steps_eq B := pairBlockKernel_steps B
  card_catIdx_le B := pairBlockKernel_card_catIdx B
  card_parallelChoi_le B :=
    (pairBlockKernel_card_parallelChoi B).trans (Nat.mul_le_mul_right _ (by decide))
  card_aux_le B := pairBlockKernel_card_aux B
  sw_length_le B := pairBlockKernel_sw_length B
  deltaA_length_le B y := pairBlockKernel_deltaA_length B y
  deltaB_length_le B y := pairBlockKernel_deltaB_length B y
  deltaA_deg_pairWeight B x := pairBlockKernel_deltaA_deg_pairWeight B x
  bankPoly_length_le := by
    intro Y _ _ B W_amb _ rEmb yEmb aIn bIn L_in hA hB
    exact (pairBlockKernel_bankPoly_length B rEmb yEmb aIn bIn hA hB).trans (le_of_eq (by ring))

/-- Concrete Track C2 depth-99 engine. -/
def trackC2Engine99 : Direct99.TrackC2Engine :=
  trackC2EngineOfProvider pairKernelProvider99

/-- Concrete Stage-2 compiler reducing any depth-≤-138 native circuit to depth ≤ 99
with polynomial width blowup. -/
def stage2Compiler99 : Stage2Compiler 138 99 :=
  trackC2Engine99.toStage2Compiler

/-- Stage-2 depth-99 compilation on arbitrary depth-≤-138 native circuits. -/
theorem direct_99_stage2 (W : ℕ) (c : Program (Fin W)) (hc : c.length ≤ 138) :
    Paper.implementsWithin c 99
      (stage2Compiler99.polyConst * (W + 1) ^ stage2Compiler99.polyExp) :=
  stage2Compiler99.compile W c hc

/-- Closed-form polynomial prefactor constant for `direct_99_main` and `direct_99_envelopes`. -/
def poly99Const : ℕ := twoStagePolyConst stage2Compiler99

/-- Closed-form polynomial exponent for `direct_99_main` and `direct_99_envelopes`. -/
def poly99Exp : ℕ := 8 * stage2Compiler99.polyExp

/-- Closed-form quadratic exponent factor for ordinary circuits at depth 99. -/
def ordExp99 : ℕ := twoStageOrdExp stage2Compiler99

/-- Main depth-99 theorem for arbitrary bounded-arity ordinary native circuits over
`{H, S, T, CNOT, fanout}`: exact clean implementation in depth `≤ min p.length 99`
with `poly(n, D) * 2^(O((D+1)^2))` total qubits. -/
theorem direct_99_main (n : ℕ) (p : Program (Fin n))
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    Paper.implementsWithin p (min p.length 99)
      (poly99Const * ((n + 1) * (p.length + 1)) ^ poly99Exp *
        2 ^ (ordExp99 * (p.length + 1) ^ 2)) :=
  trackC2Engine99.direct_99_envelopes.1 n p h

end
end DepthReduction.Efficient
