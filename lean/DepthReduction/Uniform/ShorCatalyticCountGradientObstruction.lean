module

public import DepthReduction.Exact.DyadicCatalysis
public import DepthReduction.Exact.DyadicResidual

/-! # Exact preparation boundary for the supplied QFT gradient

The catalytic QFT and word kickback consume a supplied pure dyadic gradient
and return it. For four or more gradient bits its adjacent coefficient ratio
has order divisible by sixteen, which is outside the native coefficient field.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCatalyticCountGradientObstruction

open Circuit NativeBank Exact.SmallRegister Exact.DyadicCatalysis

noncomputable section

private theorem nativeCoefficient {W : Type} [DecidableEq W] (p : Program W) (x y : W → Bool) :
    ∃ z : K8, complexEmbedding z = run p (basis x) y := by
  classical
  let init : (W → Bool) → K8 := fun z => if z = x then 1 else 0
  have embedded : complexEmbedding ∘ init = basis x := by
    funext z
    by_cases h : z = x <;> simp [init,basis,h,Function.comp_apply]
  refine ⟨fieldRun p init y,?_⟩
  have exact' := congrFun (fieldRun_embedding p init) y
  rw [embedded] at exact'
  exact exact'

/-- The native coefficient field has no primitive root of an order
that is a multiple of sixteen. -/
theorem nativeField_no_primitive_multiple16 {N : ℕ} (hN : 16 ∣ N) (positive : 0 < N) (z : K8) :
    ¬ IsPrimitiveRoot (complexEmbedding z) N := by
  intro h
  have primitive : IsPrimitiveRoot z N := by
    constructor
    · apply complexEmbedding.injective
      rw [map_pow,map_one]
      exact h.pow_eq_one
    · intro m hm
      apply h.dvd_of_pow_eq_one
      rw [← map_pow,hm,map_one]
  have lcmPositive : 0 < Nat.lcm 8 N := Nat.lcm_pos (by decide) positive
  have upper := primitive_ζ.lcm_totient_le_finrank (K := ℚ) primitive
    (Polynomial.cyclotomic.irreducible_rat lcmPositive)
  have small := IsCyclotomicExtension.finrank (n := 8) K8
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))
  rw [small] at upper
  have divisor := Nat.totient_dvd_of_dvd (hN.trans (Nat.dvd_lcm_right 8 N))
  have lower := Nat.le_of_dvd (Nat.totient_pos.mpr lcmPositive) divisor
  exact (by decide : ¬ (16 : ℕ).totient ≤ (8 : ℕ).totient) (lower.trans upper)

/-- Ratios of physical basis coefficients obey the same restriction, so a
common complex phase cannot remove the obstruction. -/
theorem nativeRatio_no_primitive_multiple16 {W : Type} [DecidableEq W] (p : Program W)
    (x₀ y₀ x₁ y₁ : W → Bool) {N : ℕ} (hN : 16 ∣ N) (positive : 0 < N) :
    ¬ IsPrimitiveRoot (run p (basis x₁) y₁ / run p (basis x₀) y₀) N := by
  obtain ⟨z₀,h₀⟩ := nativeCoefficient p x₀ y₀
  obtain ⟨z₁,h₁⟩ := nativeCoefficient p x₁ y₁
  rw [← h₁,← h₀,← map_div₀]
  exact nativeField_no_primitive_multiple16 hN positive (z₁/z₀)

private theorem angle_primitive (k : ℕ) : IsPrimitiveRoot (Complex.exp (angle k)) (2^k) := by
  have root := Complex.isPrimitiveRoot_exp (2^k) (pow_ne_zero _ (by decide))
  convert root using 2
  unfold angle
  push_cast
  ring

private theorem gradientAdjacent_ratio (k : ℕ) (positive : 0 < k) :
    gradient k (wordEquiv k (BitVec.ofNat k 1)) / gradient k (wordEquiv k (BitVec.ofNat k 0)) =
      Complex.exp (-angle k) := by
  have word (v : ℕ) : wordValue (wordEquiv k (BitVec.ofNat k v)) = BitVec.ofNat k v :=
    (wordEquiv k).symm_apply_apply _
  have one : (BitVec.ofNat k 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : 1 < 2) positive.ne')]
  have zero : (BitVec.ofNat k 0).toNat = 0 := by simp
  have nonzero : (Real.sqrt ((2 : ℝ)^k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < (2 : ℝ)^k)).ne'
  simp only [gradient,word,one,zero,Nat.cast_one,Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,
    mul_one,neg_mul,one_mul]
  field_simp

/-- The exact gradient cannot be factored out of a native basis-state
preparation for any `k ≥ 4`. The other register may have any nonzero ket,
so the result includes zero workspace and arbitrary nonzero common phase. -/
theorem noNativeGradientProduct {R : Type} [DecidableEq R] (k : ℕ) (large : 4 ≤ k)
    (p : Program (Fin k ⊕ R)) (input : Fin k ⊕ R → Bool) (residual : Ket R)
    (r : R → Bool) (nonzero : residual r ≠ 0) :
    run p (basis input) ≠ tensor (gradient k) residual := by
  intro exact'
  let y₀ := Sum.elim (wordEquiv k (BitVec.ofNat k 0)) r
  let y₁ := Sum.elim (wordEquiv k (BitVec.ofNat k 1)) r
  have positive : 0 < 2^k := by positivity
  have divides : 16 ∣ 2^k := by
    change 2^4 ∣ 2^k
    exact pow_dvd_pow _ (by omega)
  apply nativeRatio_no_primitive_multiple16 p input y₀ input y₁ divides positive
  rw [exact']
  change IsPrimitiveRoot ((gradient k (wordEquiv k (BitVec.ofNat k 1)) * residual r) /
    (gradient k (wordEquiv k (BitVec.ofNat k 0)) * residual r)) (2^k)
  rw [mul_div_mul_right _ _ nonzero,gradientAdjacent_ratio k (by omega),Complex.exp_neg]
  exact (angle_primitive k).inv

/-- In particular, starting all wires at zero cannot prepare the prescribed
large gradient and return the work register to zero, even up to phase. -/
theorem noCleanNativeGradient {R : Type} [DecidableEq R] [Fintype R] (k : ℕ) (large : 4 ≤ k)
    (p : Program (Fin k ⊕ R)) (scalar : ℂ) (nz : scalar ≠ 0) :
    run p (basis fun _ => false) ≠ scalar • cleanInput (gradient k) := by
  intro h
  let zero := fun _ : R => false
  let r : Ket R := scalar • basis zero
  have hr : r zero ≠ 0 := by simpa [r,basis,smul_eq_mul] using nz
  apply noNativeGradientProduct k large p (fun _ => false) r zero hr
  rw [h]
  funext x
  simp only [tensor,r,Pi.smul_apply,smul_eq_mul,cleanInput,basis]
  by_cases clean : ∀ a, x (.inr a) = false
  · have eq : x ∘ Sum.inr = zero := funext clean
    rw [ite_eq_left clean,ite_eq_left eq,mul_one,mul_comm]
  · have neq : x ∘ Sum.inr ≠ zero := fun eq => clean (fun a => congrFun eq a)
    simp only [ite_eq_right clean,ite_eq_right neq,mul_zero]

end

end DepthReduction.Uniform.ShorCatalyticCountGradientObstruction
