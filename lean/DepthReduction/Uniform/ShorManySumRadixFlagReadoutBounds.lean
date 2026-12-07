module

public import DepthReduction.Uniform.ShorManySumRadixFlagReadout

/-! # Polynomial width for the short probe-word all-zero readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixFlagReadout

open Circuit
open Exact.SmallArithmetic (depthBudget)
open Exact.WeightProbe (compiledReadoutWidth)
open ShorManySumRadixFlagScatter (probes)
open Manuscript.Assembly (ordinaryExponent ordinaryPolynomial mainPolynomial widthConstant)

private theorem two_pow_clog_le_twice (n : ℕ) (positive : 0 < n) :
    2 ^ Nat.clog 2 n ≤ 2*n := by
  cases h : Nat.clog 2 n with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have hk : k < Nat.clog 2 n := by omega
    have low : 2^k < n := Nat.pow_lt_of_lt_clog hk
    rw [pow_succ]
    omega

private theorem next_sq_le_two_pow (k : ℕ) : (k+1)^2 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 2
    · interval_cases k <;> decide
    · have h : (k+1+1)^2 ≤ 2*(k+1)^2 := by nlinarith
      rw [pow_succ 2 k]
      omega

private theorem clog_sq_le (n : ℕ) (positive : 0 < n) :
    (Nat.clog 2 n+1)^2 ≤ 8*n := by
  have h := next_sq_le_two_pow (Nat.clog 2 n)
  have w := two_pow_clog_le_twice n positive
  omega

private theorem depth_le (m : ℕ) (positive : 0 < m) :
    depthBudget m + 1 ≤ 104 * (Nat.clog 2 m + 1) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) m
  have k : Nat.clog 2 (3*m+1) ≤ Nat.clog 2 m+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    norm_num
    omega
  unfold depthBudget
  omega

/-- Exponent in the width of one compressed all-zero test, measured in the
original data length rather than in the length of the probe word. -/
def exponentAt (e : ℕ) : ℕ := e * 104^2 * 8

def readoutExponent : ℕ := exponentAt ordinaryExponent

/-- An absolute coefficient for the polynomial width of one local readout. -/
def coefficientAt (e w : ℕ) : ℕ := w * 312^8 * 2^(exponentAt e)

def readoutCoefficient : ℕ := coefficientAt ordinaryExponent widthConstant

private theorem probes_eq (u : ℕ) : probes u = Nat.clog 2 (u+1) := rfl

private theorem abstract_width (e w u : ℕ) :
    w * ((3 * probes u + 1 + 1) * (depthBudget (probes u) + 1))^8 *
        2^(e * (depthBudget (probes u) + 1)^2) ≤ coefficientAt e w * (u+2)^(16+exponentAt e) := by
  set m := probes u with hm
  have mEq : m = Nat.clog 2 (u+1) := hm.trans (probes_eq u)
  have mLe : m ≤ u+1 := by
    rw [mEq]
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hmPositive : 0 < m ∨ m=0 := by omega
  have mUpper : 2^m ≤ 2*(u+2) := by
    rw [mEq]
    have := two_pow_clog_le_twice (u+1) (by omega)
    omega
  rcases hmPositive with positive | zero
  · have dc := depth_le m positive
    have logLe : Nat.clog 2 m ≤ m :=
      Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    have dl : depthBudget m+1 ≤ 104*(u+2) := by omega
    have fac₀ : (3*m+1+1) ≤ 3*(u+2) := by omega
    have fac : (3*m+1+1)*(depthBudget m+1) ≤ 312*(u+2)^2 :=
      (Nat.mul_le_mul fac₀ dl).trans (by ring_nf; exact le_rfl)
    have de : e*(depthBudget m+1)^2 ≤ exponentAt e*m := by
      have h := Nat.pow_le_pow_left dc 2
      rw [mul_pow] at h
      have r := h.trans (Nat.mul_le_mul_left (104^2) (clog_sq_le m positive))
      exact (Nat.mul_le_mul_left e r).trans (by unfold exponentAt; ring_nf; exact le_rfl)
    calc
      _ ≤ w * (312*(u+2)^2)^8 * 2^(exponentAt e*m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fac 8))
          (Nat.pow_le_pow_right (by decide) de)
      _ ≤ w * (312*(u+2)^2)^8 * (2*(u+2))^exponentAt e := by
        rw [mul_comm (exponentAt e) m, pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mUpper _)
      _ = _ := by
        rw [coefficientAt, mul_pow, ← pow_mul, mul_pow, pow_add]
        ring
  · have simple : depthBudget m+1 = 68 := by simp [zero,depthBudget]
    have ex : e * (depthBudget m+1)^2 ≤ exponentAt e := by
      rw [simple,exponentAt]
      exact (Nat.mul_le_mul_left e (show 68^2 ≤ 104^2*8 by decide)).trans
        (Nat.le_of_eq (by ac_rfl))
    have fac : (3*m+1+1)*(depthBudget m+1) ≤ 312 := by rw [simple,zero]; decide
    have h : w * ((3*m+1+1)*(depthBudget m+1))^8 * 2^(e*(depthBudget m+1)^2) ≤
        coefficientAt e w := by
      unfold coefficientAt
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fac 8))
        (Nat.pow_le_pow_right (by decide) ex)
    exact h.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

set_option maxRecDepth 8192 in
theorem compiled_probe_readout_width (u : ℕ) :
    compiledReadoutWidth (probes u) ≤ readoutCoefficient * (u+2)^(16+readoutExponent) :=
  by
    unfold readoutCoefficient readoutExponent compiledReadoutWidth ordinaryPolynomial mainPolynomial
    exact abstract_width ordinaryExponent widthConstant u

private theorem mul_succ_width (u e c : ℕ) :
    (u+2)*(c*(u+2)^(16+e)) = c*(u+2)^(17+e) := by
  rw [show 17+e = (16+e)+1 by omega, pow_succ]
  ac_rfl

/-- The placed constant-depth family has polynomial scratch in the data
length even with the actual logarithmically growing readout word. This uses
the nonuniform local compressor. -/
theorem compressed_readout_polynomial (u : ℕ) :
    ∃ (a : Paper.Composition.Register) (p : Program (Frame u ⊕ a.Wire)),
      Clean p (fun ψ => ψ ∘ toggle u) ∧ depth p ≤ Manuscript.depthBound ∧
        Fintype.card a.Wire ≤ readoutCoefficient * (u+2)^(17+readoutExponent) := by
  obtain ⟨a,p,exact_p,dep,wide⟩ := compressed_readout u
  refine ⟨a,p,exact_p,dep,wide.trans ?_⟩
  have h := Nat.mul_le_mul (show u+1 ≤ u+2 by omega) (compiled_probe_readout_width u)
  exact h.trans (mul_succ_width u readoutExponent readoutCoefficient).le

end DepthReduction.Uniform.ShorManySumRadixFlagReadout
