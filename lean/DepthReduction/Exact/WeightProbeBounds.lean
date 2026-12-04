module

public import DepthReduction.Exact.DoubleControlledAddition

/-! # Uniform arithmetic envelopes for a family of weight-probe rows -/

@[expose] public section

namespace DepthReduction.Exact.WeightProbe

/-- Ordinary clock budget for a row before local compression. -/
def rowDepth (k : ℕ) :=
  ControlledAddition.depthBudget k + 20 * (2 * Nat.clog 2 (k + 3) + 1)

theorem addition_width_mono : Monotone ControlledAddition.widthBudget := by
  intro m n h
  unfold ControlledAddition.widthBudget ControlledAddition.scratchBudget
  gcongr

theorem rowDepth_mono : Monotone rowDepth := by
  intro m n h
  have h₁ := Nat.clog_mono_right 2 (show m + 3 ≤ n + 3 by omega)
  have h₂ := Nat.clog_mono_right 2 (addition_width_mono h)
  unfold rowDepth ControlledAddition.depthBudget
  omega

/-- The symbolic row envelope after local constant-depth compilation. -/
def compiledRowWidth (k : ℕ) : ℕ :=
  Manuscript.Assembly.ordinaryPolynomial (ControlledAddition.widthBudget k + 2) (rowDepth k) *
    2 ^ (Manuscript.Assembly.ordinaryExponent * (rowDepth k + 1)^2)

theorem compiledRowWidth_mono : Monotone compiledRowWidth := by
  intro m n h
  have w := addition_width_mono h
  have d := rowDepth_mono h
  unfold compiledRowWidth Manuscript.Assembly.ordinaryPolynomial Manuscript.Assembly.mainPolynomial
  gcongr

end DepthReduction.Exact.WeightProbe
