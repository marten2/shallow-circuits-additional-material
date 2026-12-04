module

import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian

public section

namespace DepthReduction.Exact.CatalyticQFT

open MeasureTheory ProbabilityTheory

/-- Independent binary trials with a common probability of success. -/
noncomputable def bernoulliTranscript (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n => bernoulliMeasure true false p)

instance bernoulliTranscript_probability (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliTranscript n p) := by
  unfold bernoulliTranscript
  infer_instance

/-- The cylinder for a fixed transcript has the product law of independent trials. -/
theorem bernoulliTranscript_singleton (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    bernoulliTranscript n p {x} =
      ∏ i : Fin n, bernoulliMeasure true false p {x i} := by
  classical
  rw [bernoulliTranscript, ← Measure.pi_pi]
  congr 1
  ext y
  simp [Set.mem_pi, funext_iff]

/-- The expected per-trial indicator is the probability of the chosen sign. -/
theorem bernoulliTranscript_indicator_mean {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (i : Fin n) (sign : Bool) :
    (∫ ω, (if ω i = sign then (1 : ℝ) else 0) ∂bernoulliTranscript n p) =
      if sign then (p : ℝ) else 1 - (p : ℝ) := by
  let f (b : Bool) : ℝ := if b = sign then 1 else 0
  have he := measurePreserving_eval (fun _ : Fin n => bernoulliMeasure true false p) i
  calc
    (∫ ω, f (ω i) ∂bernoulliTranscript n p) =
        ∫ b, f b ∂Measure.map (Function.eval i) (bernoulliTranscript n p) :=
      (integral_map he.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm
    _ = ∫ b, f b ∂bernoulliMeasure true false p := by rw [bernoulliTranscript, he.map_eq]
    _ = _ := by cases sign <;> simp [integral_bernoulliMeasure, f]

/-- Hoeffding's bound for the centered count of either sign. Each trial contributes
an indicator in the interval `[0, 1]`. -/
theorem bernoulliTranscript_centered_tail (n : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (sign : Bool) :
    let μ := bernoulliTranscript n p
    let X (i : Fin n) (ω : Fin n → Bool) : ℝ := if ω i = sign then 1 else 0
    μ.real {ω | (n : ℝ) / 8 ≤ ∑ i, (X i ω - ∫ z, X i z ∂μ)} ≤
      Real.exp (-(n : ℝ) / 32) := by
  classical
  dsimp only
  let μ := bernoulliTranscript n p
  let X (i : Fin n) (ω : Fin n → Bool) : ℝ := if ω i = sign then 1 else 0
  let Y (i : Fin n) (ω : Fin n → Bool) := X i ω - ∫ z, X i z ∂μ
  let Z (i : Fin n) (b : Bool) := (if b = sign then (1 : ℝ) else 0) - ∫ z, X i z ∂μ
  have : IsProbabilityMeasure μ := by
    dsimp [μ, bernoulliTranscript]
    infer_instance
  have independent : iIndepFun Y μ :=
    iIndepFun_pi (X := Z) (fun _ => (measurable_of_finite _).aemeasurable)
  have bounded (i : Fin n) : HasSubgaussianMGF (Y i) (1 / 4) μ := by
    have hm : Measurable (X i) :=
      (measurable_of_finite (fun b : Bool => if b = sign then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
    have hb : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun ω => by
        by_cases h : ω i = sign <;> simp [X, h]
    convert hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb using 1
    norm_num
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) independent (fun i _ => bounded i) (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
  change μ.real {ω | (n : ℝ) / 8 ≤ ∑ i, Y i ω} ≤ _
  refine h.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

/-- One-sided deviation for either sign of the sample statistic. -/
theorem bernoulliTranscript_sign_tail (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (sign : Bool) :
    (bernoulliTranscript n p).real
      {ω | (n : ℝ) / 8 ≤ ∑ i : Fin n,
        ((if ω i = sign then (1 : ℝ) else 0) - (if sign then (p : ℝ) else 1 - (p : ℝ)))} ≤
      Real.exp (-(n : ℝ) / 32) := by
  simpa only [bernoulliTranscript_indicator_mean] using bernoulliTranscript_centered_tail n p sign

/-- Use a pointwise finite product law to transfer the tail bound to a concrete
measurement distribution. For one basis of the estimator take `n = L/2`. -/
theorem sign_tail_of_product_law {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (sign : Bool)
    (μ : Measure (Fin n → Bool))
    (law : ∀ x : Fin n → Bool, μ {x} =
      ∏ i : Fin n, bernoulliMeasure true false p {x i}) :
    μ.real {ω | (n : ℝ) / 8 ≤ ∑ i : Fin n,
      ((if ω i = sign then (1 : ℝ) else 0) - (if sign then (p : ℝ) else 1 - (p : ℝ)))} ≤
      Real.exp (-(n : ℝ) / 32) := by
  have eq : μ = bernoulliTranscript n p := Measure.ext_of_singleton fun x =>
    (law x).trans (bernoulliTranscript_singleton n p x).symm
  rw [eq]
  exact bernoulliTranscript_sign_tail n p sign

/-- Transcripts whose success count deviates by at least one eighth of
the sample size. -/
@[expose] def bernoulliBad (n : ℕ) (p : Set.Icc (0 : ℝ) 1) : Set (Fin n → Bool) :=
  {ω | (n : ℝ)/8 ≤ |∑ i : Fin n, ((if ω i then (1 : ℝ) else 0) - (p : ℝ))|}

/-- Combine the two centered Bernoulli tails for a single basis. -/
theorem bernoulliTranscript_abs_tail (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (bernoulliTranscript n p).real (bernoulliBad n p) ≤ 2*Real.exp (-(n : ℝ)/32) := by
  let X (ω : Fin n → Bool) := ∑ i : Fin n, ((if ω i then (1 : ℝ) else 0) - (p : ℝ))
  let Y (ω : Fin n → Bool) := ∑ i : Fin n, ((if ω i = false then (1 : ℝ) else 0) - (1 - (p : ℝ)))
  have opp (ω) : Y ω = -X ω := by
    dsimp [X,Y]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ω i <;> simp
  let H : Set (Fin n → Bool) := {ω | (n : ℝ)/8 ≤ X ω}
  let L : Set (Fin n → Bool) := {ω | (n : ℝ)/8 ≤ Y ω}
  have eq : bernoulliBad n p = H ∪ L := by
    ext ω
    change (n : ℝ)/8 ≤ |X ω| ↔ (n : ℝ)/8 ≤ X ω ∨ (n : ℝ)/8 ≤ Y ω
    rw [opp,le_abs]
  have hi : (bernoulliTranscript n p).real H ≤ Real.exp (-(n : ℝ)/32) := by
    simpa [H,X] using bernoulliTranscript_sign_tail n p true
  have lo : (bernoulliTranscript n p).real L ≤ Real.exp (-(n : ℝ)/32) := by
    simpa [L,Y] using bernoulliTranscript_sign_tail n p false
  let μ := bernoulliTranscript n p
  have : IsProbabilityMeasure μ := by
    dsimp [μ,bernoulliTranscript]
    infer_instance
  change μ.real (bernoulliBad n p) ≤ _
  rw [eq,two_mul]
  exact (measureReal_union_le H L).trans (add_le_add hi lo)

/-- The probability of a failed test in either of two bases. Only the
product laws within each basis are required. -/
theorem two_basis_bad_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (n : ℕ) (p q : Set.Icc (0 : ℝ) 1)
    (X Y : Ω → Fin n → Bool) (hX : Measurable X) (hY : Measurable Y)
    (lawX : Measure.map X μ = bernoulliTranscript n p)
    (lawY : Measure.map Y μ = bernoulliTranscript n q) :
    μ.real (X ⁻¹' bernoulliBad n p ∪ Y ⁻¹' bernoulliBad n q) ≤ 4*Real.exp (-(n : ℝ)/32) := by
  have mx : μ.real (X ⁻¹' bernoulliBad n p) = (bernoulliTranscript n p).real (bernoulliBad n p) := by
    rw [← lawX,Measure.real,Measure.real,Measure.map_apply hX MeasurableSet.of_discrete]
  have my : μ.real (Y ⁻¹' bernoulliBad n q) = (bernoulliTranscript n q).real (bernoulliBad n q) := by
    rw [← lawY,Measure.real,Measure.real,Measure.map_apply hY MeasurableSet.of_discrete]
  refine (measureReal_union_le _ _).trans ?_
  rw [mx,my]
  linarith [bernoulliTranscript_abs_tail n p,bernoulliTranscript_abs_tail n q]

/-- A linear number of samples per basis meets the masked estimator's
`1/(8*2^m)` failure budget. -/
theorem two_basis_sample_budget (m n : ℕ) (samples : 32*(m+5) ≤ n) :
    4*Real.exp (-(n : ℝ)/32) ≤ 1/(8*(2 : ℝ)^m) := by
  have realSamples : 32*((m : ℝ)+5) ≤ (n : ℝ) := by exact_mod_cast samples
  have exponent : -(n : ℝ)/32 ≤ -((m+5 : ℕ) : ℝ) := by
    push_cast
    linarith
  have expBound : (2 : ℝ)^(m+5) ≤ Real.exp ((m+5 : ℕ) : ℝ) := by
    calc
      _ ≤ (Real.exp 1)^(m+5) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  calc
    _ ≤ 4*Real.exp (-((m+5 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)
    _ = 4*(Real.exp ((m+5 : ℕ) : ℝ))⁻¹ := by rw [Real.exp_neg]
    _ ≤ 4*((2 : ℝ)^(m+5))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) expBound) (by norm_num)
    _ = _ := by
      rw [pow_add]
      norm_num
      field_simp
      ring

end DepthReduction.Exact.CatalyticQFT
