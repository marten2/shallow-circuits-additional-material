module

public import DepthReduction.Exact.DyadicResidual

/-! # Phase field boundary for the direct lowest-probe replacement

A direct diagonal Hadamard test for every weight bit would require a
primitive sixteenth-root coefficient already at probe three. The native
circuit coefficient field excludes this operation. This leaves open
replacements using other resources or a different computation.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookaheadProbeObstruction

open Circuit NativeBank
open Exact.SmallRegister

private theorem nativeCoeff_range {W : Type} [DecidableEq W] (p : Program W) (x y : W → Bool) :
    run p (basis x) y ∈ Set.range complexEmbedding := by
  classical
  let v : (W → Bool) → K8 := fun z => if z = x then 1 else 0
  have iv : complexEmbedding ∘ v = basis x := by
    funext z
    by_cases h : z = x <;> simp [v,basis,h,Function.comp_apply]
  have eq := congrFun (fieldRun_embedding p v) y
  rw [iv] at eq
  exact ⟨fieldRun p v y,eq⟩

private theorem embedding_no_primitive16 (z : K8) : ¬ IsPrimitiveRoot (complexEmbedding z) 16 := by
  intro prim
  have hr : IsPrimitiveRoot z 16 := by
    constructor
    · apply complexEmbedding.injective
      rw [map_pow,map_one]
      exact prim.pow_eq_one
    · intro m hm
      apply prim.dvd_of_pow_eq_one
      rw [← map_pow,hm,map_one]
  have bound := primitive_ζ.lcm_totient_le_finrank (K := ℚ) hr
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < Nat.lcm 8 16))
  have small := IsCyclotomicExtension.finrank (n := 8) K8
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))
  rw [small] at bound
  exact (by decide : ¬ (Nat.lcm 8 16).totient ≤ Nat.totient 8) bound

/-- The basis coefficient of a native circuit cannot be a primitive
sixteenth root of unity, including with clean ancillas. -/
theorem nativeCoeff_no_primitive16 {W : Type} [DecidableEq W] (p : Program W) (x y : W → Bool) :
    ¬ IsPrimitiveRoot (run p (basis x) y) 16 := by
  obtain ⟨z,hz⟩ := nativeCoeff_range p x y
  rw [← hz]
  exact embedding_no_primitive16 z

/-- The same obstruction applies to the ratio of two basis coefficients.
It rules out making the direct phase exact only after cancelling a
common nonzero phase. -/
theorem nativeCoeff_ratio_no_primitive16 {W : Type} [DecidableEq W] (p : Program W)
    (x₀ y₀ x₁ y₁ : W → Bool) :
    ¬ IsPrimitiveRoot (run p (basis x₁) y₁ / run p (basis x₀) y₀) 16 := by
  obtain ⟨z₀,h₀⟩ := nativeCoeff_range p x₀ y₀
  obtain ⟨z₁,h₁⟩ := nativeCoeff_range p x₁ y₁
  rw [← h₁,← h₀,← map_div₀]
  exact embedding_no_primitive16 (z₁/z₀)


end DepthReduction.Uniform.ShorCarryLookaheadProbeObstruction
