module

public import DepthReduction.Manuscript.ApproxConsequences
public import DepthReduction.Manuscript.Consequences
public import DepthReduction.Exact.ContinuousCircuit
public import DepthReduction.Exact.FanoutExpansion

/-! # Explicit parametric single-qubit synthesis interfaces -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Exact
open ObliviousAA (RegisterKet cleanEmbedding)

noncomputable section

/-- Integer bit precision used in the resource envelopes. -/
def synthesisPrecision (ε : ℝ) : ℕ := ⌈Real.logb 2 ε⁻¹⌉₊

/-- The extra slot makes the local budget positive even for a source
with no single-qubit replacements. -/
def synthesisTolerance (count : ℕ) (ε : ℝ) : ℝ := ε / (2*(count+1))

theorem synthesisTolerance_bounds (count : ℕ) {ε : ℝ} (h : 0 < ε) (h₁ : ε < 1) :
    0 < synthesisTolerance count ε ∧ synthesisTolerance count ε < 1 ∧
      count*synthesisTolerance count ε ≤ ε/2 := by
  have pos : (0 : ℝ) < (count : ℝ)+1 := by positivity
  unfold synthesisTolerance
  refine ⟨div_pos h (by positivity), (div_lt_one (by positivity)).mpr ?_, ?_⟩
  · have cn : (0 : ℝ) ≤ count := by positivity
    linarith
  · calc
      _ = ((count : ℝ)/((count : ℝ)+1))*(ε/2) := by
        field_simp
      _ ≤ 1*(ε/2) := mul_le_mul_of_nonneg_right
        ((div_le_one pos).mpr (by linarith)) (by positivity)
      _ = _ := one_mul _

/-- Bounded-arity single-qubit synthesis, with the fixed Toffoli
decomposition already absorbed in the resource constants. -/
structure VasconcelosBounded where
  ancillaryConstant : ℕ
  depthConstant : ℕ
  gateConstant : ℕ
  synthesize : ∀ (U : LocalUnitary 1) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (A : Paper.Composition.Register) (p : Program (Fin 1 ⊕ A.Wire)),
      CleanApprox p U.toLinearIsometry.toContinuousLinearMap ε ∧
      FanoutExpansion.OrdinaryProgram p ∧
      Fintype.card A.Wire ≤ ancillaryConstant*(synthesisPrecision ε+1) ∧
      depth p ≤ depthConstant*(Nat.clog 2 (synthesisPrecision ε+2)+1) ∧
      (p.map (fun l => l.gates.length)).sum ≤ gateConstant*(synthesisPrecision ε+1)

/-- The wide alphabet keeps large controlled gates visible in its
specification. X is an empty-control NOT, and CZ is a one-control Z. -/
def WideAllowed {W : Type} [DecidableEq W] (fan cap : ℝ) : CGate W → Prop
  | .native (.H _) | .native (.S _) | .native (.cnot ..) => True
  | .native (.T _) => False
  | .native (.fanout _ ts _) => (ts.card : ℝ) ≤ fan
  | .phase _ θ => θ = Real.pi ∨ θ = -(Real.pi / 2)
  | .local .. => False
  | .mcx cs _ _ => ((cs.card+1 : ℕ) : ℝ) ≤ cap
  | .cnz cs _ _ => cs.card ≤ 1

/-- The constant-depth wide compiler is a separate hypothesis. Its
error includes leakage from the clean ancillary subspace. -/
structure VasconcelosWide (γ : ℝ) where
  gammaPositive : 0 < γ
  gammaSmall : γ < 1
  ancillaryConstant : ℝ
  fanoutConstant : ℝ
  controlConstant : ℝ
  depthConstant : ℕ
  gateConstant : ℕ
  synthesize : ∀ (U : LocalUnitary 1) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (A : Paper.Composition.Register) (p : CProgram (Fin 1 ⊕ A.Wire)),
      (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : RegisterKet (Fin 1),
        ‖WithLp.toLp 2 (crun p (cleanEmbedding (Fin 1) A.Wire ψ).ofLp) -
          z • cleanEmbedding (Fin 1) A.Wire (U ψ)‖ ≤ ε*‖ψ‖) ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed
        (fanoutConstant*((synthesisPrecision ε+1 : ℕ) : ℝ)^(1/2+γ))
        (controlConstant*(synthesisPrecision ε+1)) g) ∧
      (Fintype.card A.Wire : ℝ) ≤ ancillaryConstant*((synthesisPrecision ε+1 : ℕ) : ℝ)^(1+γ) ∧
      cdepth p ≤ depthConstant ∧
      (p.map (fun l => l.gates.length)).sum ≤ gateConstant*(synthesisPrecision ε+1)

end
end DepthReduction.Manuscript
