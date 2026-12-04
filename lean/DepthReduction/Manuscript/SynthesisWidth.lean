module

public import DepthReduction.Manuscript.ApproxMagic

/-! # A polynomial width envelope at logarithmic synthesis precision -/

@[expose] public section

namespace DepthReduction.Manuscript

open Assembly

private theorem square_le_nine_pow (k : ℕ) : (k+2)^2 ≤ 9*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have h : (k+1+2+1)^2 ≤ 2*(k+1+2)^2 := by nlinarith [Nat.zero_le k, Nat.zero_le (k*k)]
      calc
        _ ≤ 2*(k+1+2)^2 := h
        _ ≤ 2*(9*2^(k+1)) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ 2 (k+1)]; ring

private theorem clog_square_bound (m : ℕ) (hm : 2 ≤ m) :
    (Nat.clog 2 m+1)^2 ≤ 9*m := by
  let t := Nat.clog 2 m
  have ht : 0 < t := Nat.clog_pos (by decide) (by omega)
  have he : t-1+2 = t+1 := by omega
  calc
    _ = (t-1+2)^2 := by rw [he]
    _ ≤ 9*2^(t-1) := square_le_nine_pow _
    _ ≤ 9*m := Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog (by omega : t-1 < t)).le

/-- An inverse-polynomial tolerance requires only logarithmic bit
precision. The extra two bits in the envelope cover rounding. -/
theorem synthesisPrecision_log_bound (n k : ℕ) {δ : ℝ} (pos : 0 < δ)
    (inv : δ⁻¹ ≤ ((n : ℝ)+2)^k) :
    synthesisPrecision δ+2 ≤ (2*k+2)*(n+2).log2 := by
  let t := (n+2).log2
  have hn : n+2 ≤ 2^(t+1) := Nat.lt_log2_self.le
  have hr : (n : ℝ)+2 ≤ (2 : ℝ)^(t+1) := by exact_mod_cast hn
  have hi : δ⁻¹ ≤ (2 : ℝ)^(k*(t+1)) := by
    refine inv.trans ((pow_le_pow_left₀ (by positivity) hr k).trans_eq ?_)
    rw [← pow_mul,Nat.mul_comm]
  have h : synthesisPrecision δ ≤ k*(t+1) := by
    unfold synthesisPrecision
    apply Nat.ceil_le.mpr
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr pos)).mpr
    rw [Real.rpow_natCast]
    exact hi
  have ht : 1 ≤ t := (Nat.le_log2 (by omega)).mpr (by simp)
  have he : k*(t+1) ≤ 2*k*t := by
    calc
      _ ≤ k*(2*t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have hz : (2*k+2)*t = 2*k*t+2*t := Nat.add_mul _ _ _
  change synthesisPrecision δ+2 ≤ (2*k+2)*t
  omega

/-- The uniform per-gate budget keeps the inverse tolerance polynomial
when the inverse global tolerance and the number of copies are polynomial. -/
theorem synthesisTolerance_inv_bound (n count a b : ℕ) {ε : ℝ} (pos : 0 < ε)
    (inv : ε⁻¹ ≤ ((n : ℝ)+2)^a) (copies : (count : ℝ)+1 ≤ ((n : ℝ)+2)^b) :
    (synthesisTolerance count ε)⁻¹ ≤ ((n : ℝ)+2)^(a+b+1) := by
  let N := (n : ℝ)+2
  have hn : (2 : ℝ) ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : (0 : ℝ) ≤ ε⁻¹ := (inv_pos.mpr pos).le
  unfold synthesisTolerance
  rw [inv_div,div_eq_mul_inv]
  change 2*((count : ℝ)+1)*ε⁻¹ ≤ N^(a+b+1)
  calc
    _ ≤ (2*N^b)*N^a := mul_le_mul
      (mul_le_mul_of_nonneg_left copies (by norm_num)) inv h (by positivity)
    _ ≤ (N*N^b)*N^a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
    _ = _ := by simp only [pow_add,pow_one]; ac_rfl

/-- At logarithmic precision the per-clock native module depth has a
logarithmic dependence on the logarithm of the ambient size. -/
theorem synthesisClockDepth_loglog (vas : VasconcelosBounded) (n K : ℕ) (δ : ℝ)
    (precision : synthesisPrecision δ+2 ≤ K*(n+2).log2) :
    max (vas.depthConstant*(Nat.clog 2 (synthesisPrecision δ+2)+1)) 1 ≤
      max (vas.depthConstant*(Nat.clog 2 K+Nat.clog 2 (n+2).log2+1)) 1 := by
  apply max_le_max _ le_rfl
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact precision.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

/-- At logarithmic bit precision the width of one compressed
synthesis module is polynomial in the ambient size parameter. -/
theorem VasconcelosBounded.moduleWidth_polynomial (vas : VasconcelosBounded)
    (n K : ℕ) (δ : ℝ) (precision : synthesisPrecision δ+2 ≤ K*(n+2).log2) :
    vas.moduleWidth δ ≤
      widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
        (n+2)^(16+(ordinaryExponent*((vas.depthConstant+1)^2*9))*K) := by
  let m := synthesisPrecision δ+2
  let t := Nat.clog 2 m
  let d := vas.depthConstant*(t+1)
  let A := vas.ancillaryConstant+2
  let D := vas.depthConstant+1
  change ordinaryPolynomial _ d * 2^(ordinaryExponent*(d+1)^2) ≤ _
  unfold ordinaryPolynomial mainPolynomial
  generalize ordinaryExponent = exponent
  generalize widthConstant = scale
  let E := exponent*(D^2*9)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have td : t+1 ≤ m := by
    have h : t ≤ m-1 := Nat.clog_le_of_le_pow (by
      have hh := Nat.lt_two_pow_self (n := m-1)
      omega)
    omega
  have db : d+1 ≤ D*(t+1) := by dsimp [d,D]; rw [Nat.add_mul,Nat.one_mul]; omega
  have nd : 1+vas.ancillaryConstant*(synthesisPrecision δ+1)+1 ≤ A*m := by
    dsimp [A,m]
    rw [Nat.add_mul]
    have h := Nat.mul_le_mul_left vas.ancillaryConstant
      (show synthesisPrecision δ+1 ≤ synthesisPrecision δ+2 by omega)
    omega
  have de : exponent*(d+1)^2 ≤ E*m := by
    have h : (d+1)^2 ≤ (D^2*9)*m := by
      calc
        _ ≤ (D*(t+1))^2 := Nat.pow_le_pow_left db 2
        _ = D^2*(t+1)^2 := mul_pow _ _ _
        _ ≤ D^2*(9*m) := Nat.mul_le_mul_left _ (clog_square_bound m hm)
        _ = _ := by ac_rfl
    simpa only [E,Nat.mul_assoc] using Nat.mul_le_mul_left exponent h
  have mp : m ≤ K*(n+2) := precision.trans
    (Nat.mul_le_mul_left _ (Nat.log2_le_self _))
  have poly : ((1+vas.ancillaryConstant*(synthesisPrecision δ+1)+1)*(d+1))^8 ≤
      (A*D*K^2)^8 * (n+2)^16 := by
    calc
      _ ≤ ((A*m)*(D*m))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul nd
        (db.trans (Nat.mul_le_mul_left _ td))) _
      _ ≤ ((A*(K*(n+2)))*(D*(K*(n+2))))^8 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ mp) (Nat.mul_le_mul_left _ mp)) _
      _ = _ := by
        have hprod : A*(K*(n+2))*(D*(K*(n+2))) = (A*D*K^2)*(n+2)^2 := by
          simp only [pow_two]
          ac_rfl
        rw [hprod,mul_pow,← pow_mul]
  have exp : 2^(exponent*(d+1)^2) ≤ (n+2)^(E*K) := by
    calc
      _ ≤ 2^(E*m) := Nat.pow_le_pow_right (by decide) de
      _ ≤ 2^(E*(K*(n+2).log2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ precision)
      _ = (2^(n+2).log2)^(E*K) := by
        rw [← pow_mul]
        congr 1
        ac_rfl
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  calc
    _ ≤ (scale*((A*D*K^2)^8 * (n+2)^16))*(n+2)^(E*K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ poly) exp
    _ = _ := by
      change _ = scale*(A*D*K^2)^8 * (n+2)^(16+E*K)
      rw [pow_add]
      ac_rfl

/-- The polynomial's constants are uniform over inputs and tolerances
with a fixed inverse-polynomial lower bound. -/
theorem VasconcelosBounded.moduleWidth_of_inversePolynomial (vas : VasconcelosBounded) (k : ℕ) :
    ∃ C E : ℕ, ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ⁻¹ ≤ ((n : ℝ)+2)^k →
      vas.moduleWidth δ ≤ C*(n+2)^E := by
  let K := 2*k+2
  refine ⟨widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8,
    16+(ordinaryExponent*((vas.depthConstant+1)^2*9))*K,?_⟩
  intro n δ hp h
  exact vas.moduleWidth_polynomial n K δ (synthesisPrecision_log_bound n k hp h)

end DepthReduction.Manuscript
