module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.End

/-! # Arithmetic for the exact catalytic QFT -/

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

/-- The truncated geometric series in the catalytic QFT's odd-multiplicative
mask removes the mask exactly modulo `2^n`. -/
theorem odd_modular_inverse (n : ℕ) (b : ℤ) (hb : Odd b) :
    (b : ZMod (2 ^ n)) * (∑ j ∈ Finset.range n, (1 - (b : ZMod (2 ^ n))) ^ j) = 1 := by
  let v : ZMod (2 ^ n) := 1 - (b : ZMod (2 ^ n))
  have nilpotent : v ^ n = 0 := by
    obtain ⟨t, ht⟩ := hb
    have he : v = 2 * (-(t : ZMod (2 ^ n))) := by
      dsimp [v]
      rw [ht]
      push_cast
      ring
    rw [he, mul_pow, show (2 : ZMod (2 ^ n)) ^ n = 0 by
      exact_mod_cast ZMod.natCast_self (2 ^ n), zero_mul]
  have telescope := geom_sum_mul v n
  rw [nilpotent, zero_sub] at telescope
  have h : (b : ZMod (2 ^ n)) = -(v - 1) := by simp [v]
  change (b : ZMod (2 ^ n)) * (∑ j ∈ Finset.range n, v ^ j) = 1
  rw [h, mul_comm, mul_neg, telescope, neg_neg]

/-- A finite estimator reaches its target whenever none of its
sample-statistic tests fails. This turns individual tail bounds into
a success bound without an independence assumption between the tests. -/
theorem estimator_success_of_bad_cover {Ω I Y : Type}
    [Fintype Ω] [Fintype I] [DecidableEq Y]
    (weight : Ω → ℝ) (estimate : Ω → Y) (target : Y) (bad : I → Ω → Prop)
    [∀ i o, Decidable (bad i o)] (δ : ℝ)
    (nonneg : ∀ o, 0 ≤ weight o) (normalized : ∑ o : Ω, weight o = 1)
    (cover : ∀ o, estimate o ≠ target → ∃ i, bad i o)
    (tail : ∀ i, (∑ o : Ω, if bad i o then weight o else 0) ≤ δ) :
    1 - (Fintype.card I : ℝ)*δ ≤ ∑ o : Ω, if estimate o = target then weight o else 0 := by
  classical
  have split : (∑ o : Ω, if estimate o = target then weight o else 0) +
      (∑ o : Ω, if estimate o ≠ target then weight o else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← normalized]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : estimate o = target <;> simp [h]
  have failure : (∑ o : Ω, if estimate o ≠ target then weight o else 0) ≤
      (Fintype.card I : ℝ)*δ := calc
    _ ≤ ∑ o : Ω, ∑ i : I, if bad i o then weight o else 0 := by
      apply Finset.sum_le_sum
      intro o _
      have positive (i : I) : 0 ≤ (if bad i o then weight o else 0) := by
        split <;> simp [nonneg]
      by_cases h : estimate o = target
      · rw [ite_eq_right (fun bad => bad h)]
        exact Finset.sum_nonneg (fun i _ => positive i)
      · obtain ⟨i,hi⟩ := cover o h
        have le := Finset.single_le_sum (f := fun j : I => if bad j o then weight o else 0)
          (fun j _ => positive j) (Finset.mem_univ i)
        rw [ite_eq_left h]
        simpa only [hi,ite_true] using le
    _ = ∑ i : I, ∑ o : Ω, if bad i o then weight o else 0 := Finset.sum_comm
    _ ≤ ∑ _ : I, δ := Finset.sum_le_sum (fun i _ => tail i)
    _ = _ := by simp
  linarith

/-- The allocated per-test tails meet the Fourier-label estimator's
required success probability. This applies to any finite collection
of test statistics, including dependent ones. -/
theorem estimator_success_at_mask_budget {Ω I Y : Type}
    [Fintype Ω] [Fintype I] [DecidableEq Y]
    (n : ℕ) (weight : Ω → ℝ) (estimate : Ω → Y) (target : Y) (bad : I → Ω → Prop)
    [∀ i o, Decidable (bad i o)]
    (nonneg : ∀ o, 0 ≤ weight o) (normalized : ∑ o : Ω, weight o = 1)
    (cover : ∀ o, estimate o ≠ target → ∃ i, bad i o)
    (tail : ∀ i, (∑ o : Ω, if bad i o then weight o else 0) ≤
      1/(8*(2 : ℝ)^n*((Fintype.card I : ℝ)+1))) :
    1 - 1/(8*(2 : ℝ)^n) ≤ ∑ o : Ω, if estimate o = target then weight o else 0 := by
  let k : ℝ := Fintype.card I
  let b : ℝ := 8*(2 : ℝ)^n
  have bp : 0 < b := by positivity
  have kp : 0 < k+1 := by positivity
  have h := estimator_success_of_bad_cover weight estimate target bad _ nonneg normalized cover tail
  have total : k*(1/(b*(k+1))) ≤ 1/b := by
    rw [mul_one_div]
    apply (div_le_div_iff₀ (mul_pos bp kp) bp).mpr
    nlinarith
  exact (sub_le_sub_left total 1).trans h

/-- Unnormalized acceptance weight of the two independent estimators
at a fixed masked label. The unit-indexed sum implements odd acceptance. -/
noncomputable def maskedWeight {R K : Type} [CommRing R] [Fintype Rˣ] [CommSemiring K]
    (P : R → R → K) (z : R) : K :=
  ∑ a : Rˣ, ∑ b : Rˣ, P (a : R) (b : R) * P ((a : R)*z) ((b : R)*z)

/-- The additive mask makes the coefficient independent of the input
label, before dividing by the size of the two masks. -/
theorem maskedWeight_translate {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    (P : R → R → ℝ) (x : R) :
    (∑ t : R, maskedWeight P (x+t)) = ∑ z : R, maskedWeight P z :=
  Equiv.sum_comp (Equiv.addLeft x) (maskedWeight P)

/-- Keeping only the correct first-estimator transcript gives the squared
success lower bound needed by the dyadic completion argument. -/
theorem maskedWeight_lower {R : Type} [CommRing R] [Fintype Rˣ]
    (P : R → R → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (nonneg : ∀ a b, 0 ≤ P a b) (success : ∀ a, c ≤ P a a) (z : R) :
    (Fintype.card Rˣ : ℝ)*c^2 ≤ maskedWeight P z := by
  have count : (∑ _a : Rˣ, c^2) = (Fintype.card Rˣ : ℝ)*c^2 := by
    simp [nsmul_eq_mul]
  rw [← count]
  unfold maskedWeight
  apply Finset.sum_le_sum
  intro a _
  calc
    c^2 ≤ P (a : R) (a : R) * P ((a : R)*z) ((a : R)*z) :=
      (pow_two c).le.trans (mul_le_mul (success _) (success _) hc (nonneg _ _))
    _ ≤ _ := Finset.single_le_sum (f := fun b : Rˣ =>
      P (a : R) (b : R) * P ((a : R)*z) ((b : R)*z))
      (fun b _ => mul_nonneg (nonneg _ _) (nonneg _ _)) (Finset.mem_univ a)

/-- Abstract covariance step for the cyclotomic argument. A field
endomorphism that multiplies the true label by a unit while retaining
the decoded outcome fixes the masked weight. -/
theorem maskedWeight_endomorphism {R K : Type} [CommRing R] [Fintype Rˣ] [CommSemiring K]
    (P : R → R → K) (σ : K →+* K) (r : Rˣ)
    (covariant : ∀ a b, σ (P a b) = P ((r : R)*a) b) (z : R) :
    σ (maskedWeight P z) = maskedWeight P z := by
  simp only [maskedWeight,map_sum,map_mul,covariant]
  have step (a : Rˣ) : Equiv.mulLeft r a = r*a := rfl
  simpa only [step,Units.val_mul,mul_assoc] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun a : Rˣ =>
      ∑ b : Rˣ, P (a : R) (b : R) * P ((a : R)*z) ((b : R)*z))

/-- The residual scalar address in the dyadic QFT completion. If the
masked block has amplitude `a/2^B`, the interval length `k` makes
the companion block of amplitude `1/N` contribute exactly the missing
coefficient. The successful address interval fits within one quarter
of the register under the stated success estimate. -/
theorem dyadic_completion_address (N B a : ℕ) (size : 0 < N) (fits : a ≤ 2^B)
    (success : 1-1/(4*(N : ℝ)) ≤ (a : ℝ)/(2 : ℝ)^B) :
    let k := N*(2^B-a)
    4*k ≤ 2^B ∧ ((k : ℝ)/(2 : ℝ)^B)/(N : ℝ) = 1-(a : ℝ)/(2 : ℝ)^B := by
  intro k
  have npos : (0 : ℝ) < N := by exact_mod_cast size
  have dpos : 0 < (2 : ℝ)^B := pow_pos (by norm_num) _
  have al : (a : ℝ) ≤ (2 : ℝ)^B := by exact_mod_cast fits
  have cast : (k : ℝ) = (N : ℝ)*((2 : ℝ)^B-a) := by
    dsimp [k]
    rw [Nat.cast_mul,Nat.cast_sub fits]
    push_cast
    rfl
  constructor
  · have hs : ((2 : ℝ)^B-a)/(2 : ℝ)^B ≤ 1/(4*(N : ℝ)) := by
      rw [sub_div,div_self dpos.ne']
      linarith
    have hu := (div_le_div_iff₀ dpos (by positivity : 0 < 4*(N : ℝ))).mp hs
    have bound : 4*(k : ℝ) ≤ (2 : ℝ)^B := by rw [cast]; nlinarith
    exact_mod_cast bound
  · rw [cast]
    field_simp


/-- Normalize the two masked estimators and obtain exactly the interval
completion success budget from a per-label error of at most 1/(8N). -/
theorem normalized_masked_success {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    (P : R → R → ℝ) (N : ℕ) (size : 0 < N)
    (nonneg : ∀ a b, 0 ≤ P a b) (le_one : ∀ a b, P a b ≤ 1)
    (row : ∀ a, (∑ b : Rˣ, P a (b : R)) ≤ 1)
    (success : ∀ a, 1-1/(8*(N : ℝ)) ≤ P a a) :
    let p := (∑ z : R, maskedWeight P z) / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ))
    1-1/(4*(N : ℝ)) ≤ p ∧ p ≤ 1 := by
  intro p
  let c := 1-1/(8*(N : ℝ))
  have N1 : 1 ≤ (N : ℝ) := by exact_mod_cast size
  have inv : 1/(8*(N : ℝ)) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have den : 0 < (Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ) := by
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  have lower : (Fintype.card R : ℝ) * ((Fintype.card Rˣ : ℝ)*c^2) ≤
      ∑ z : R, maskedWeight P z := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun z _ => maskedWeight_lower P c hc nonneg success z))
  have upper (z : R) : maskedWeight P z ≤ (Fintype.card Rˣ : ℝ) := by
    unfold maskedWeight
    calc
      _ ≤ ∑ _a : Rˣ, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply le_trans _ (row (a : R))
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_of_le_one_right (nonneg _ _) (le_one _ _)
      _ = _ := by simp
  have hi : (∑ z : R, maskedWeight P z) ≤ (Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun z _ => upper z))
  have lo : c^2 ≤ p := by
    apply (le_div_iff₀ den).mpr
    convert lower using 1
    ring
  refine ⟨le_trans ?_ lo,(div_le_iff₀ den).mpr (by simpa using hi)⟩
  have sq : 0 ≤ (1/(8*(N : ℝ)))^2 := sq_nonneg _
  dsimp [c]
  rw [show (1 : ℝ)/(4*N) = 2*(1/(8*N)) by ring]
  nlinarith

/-- If the estimator entries have a shared dyadic denominator, the
two masked estimators and the normalization retain an explicit
denominator. All numerator products are taken over natural numbers. -/
theorem normalized_masked_dyadic {R : Type} [CommRing R] [Fintype R] [Fintype Rˣ]
    (m s B : ℕ) (size : Fintype.card R = 2^m) (units : Fintype.card Rˣ = 2^s)
    (w : R → R → ℕ) :
    let P := fun a b => (w a b : ℝ)/(2 : ℝ)^B
    let num := ∑ z : R, maskedWeight w z
    (∑ z : R, maskedWeight P z) / ((Fintype.card R : ℝ)*(Fintype.card Rˣ : ℝ)) =
      (num : ℝ)/(2 : ℝ)^(2*B+m+s) := by
  intro P num
  have weight (z : R) : maskedWeight P z =
      (↑(maskedWeight (K := ℕ) w z) : ℝ)/((2 : ℝ)^B*(2 : ℝ)^B) := by
    simp only [maskedWeight,Nat.cast_sum,Nat.cast_mul,P,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_inv]
    ring
  simp only [weight,size,units,Nat.cast_pow,Nat.cast_ofNat,num,Nat.cast_sum]
  simp only [div_eq_mul_inv,← Finset.sum_mul,pow_add,two_mul,mul_inv]
  ring

end DepthReduction.Exact.CatalyticQFT
