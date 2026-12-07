module

public import DepthReduction.Exact.SignedIntervalSelect
public import DepthReduction.Exact.IntervalFlags
public import DepthReduction.Exact.VasconcelosDyadic
public import DepthReduction.Exact.VasconcelosOAA

/-! # Four-interval diagonal block for shallow synthesis

This is the Hadamard sandwich of arXiv:2609.34659v1, Section 3.4.1.
It identifies the projected block of a physical phase-exact interval
dispatcher and accounts for the two address Hadamard layers.
-/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

open Circuit FanoutExpansion Manuscript
open SmallRegister SmallRegister.IntervalSelect
open scoped ComplexConjugate

noncomputable section

/-- The selected diagonal for an individual interval. -/
def diagonalMap (z : ℂ) : Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1) where
  toFun ψ x := diagonalCoefficient z x * ψ x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The source phases are respectively (I,-I,-iZ,iZ). -/
def diagonalBank (a b c d : ℕ) : List (ℕ × (Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1))) :=
  [(a, diagonalMap 1), (b, diagonalMap (-1)), (c, diagonalMap Complex.I),
    (d, diagonalMap (-Complex.I))]

theorem diagonalBank_length (a b c d : ℕ) : length (diagonalBank a b c d) = a+b+c+d := by
  simp [diagonalBank, length, add_assoc]

private theorem dyadicCoefficient_eq (a b c d : ℕ) (m : ℕ) :
    dyadicCoefficient a b c d (2^m) =
      ((2 : ℂ)^m)⁻¹ * ((a : ℂ)-b + ((c : ℂ)-d)*Complex.I) := by
  rw [←Complex.re_add_im (dyadicCoefficient a b c d (2^m))]
  simp only [dyadicCoefficient, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  ring

/-- If the selected four branches have exact relative phases, the
physical two-Hadamard sandwich has the required diagonal zero block.
The dispatcher may have arbitrary ancillary behavior away from that
zero block. -/
theorem projected_diagonal_block {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (p : Program ((Fin 1 ⊕ Fin m) ⊕ R)) (a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (action : ∀ ψ, FreshBlocks.block (run p) ψ = dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w)) ψ)
    (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    FreshBlocks.block (run (projectedProgram p)) ψ x =
      diagonalCoefficient (dyadicCoefficient a b c d (2^m)) x * ψ x := by
  rw [projectedProgram_zero_block p _ action]
  let e := IntervalFlags.addressEquiv m
  let f := fun i : ℕ => select (diagonalMap 1) (diagonalBank a b c d) i
  have s : ∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) =
      ∑ i ∈ Finset.range (2^m), f i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact e.sum_comp (fun i => f i.val)
  have data : ∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) ψ x =
      (∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w)) ψ x := by
    simp
  change ((2 : ℂ)^m)⁻¹*(∑ w : Fin m → Bool, f (IntervalFlags.addressValue m w) ψ x) = _
  have avg : (∑ i ∈ Finset.range (2^m), f i) =
      ((diagonalBank a b c d).map (fun entry => entry.1 • entry.2)).sum := by
    rw [←tot, ←diagonalBank_length, sum_select]
  rw [data, s, avg, dyadicCoefficient_eq]
  cases hv : x 0 <;>
    simp [diagonalBank, diagonalMap, diagonalCoefficient, hv, map_sub, map_add, map_mul,
      map_inv₀, map_pow, map_ofNat] <;> ring

/-- The phase-exact dispatcher contributes all existing gates; the
address sandwich adds precisely two Hadamards per address wire. -/
theorem projected_diagonal_resources {R : Type} [DecidableEq R] {m : ℕ}
    (p : Program ((Fin 1 ⊕ Fin m) ⊕ R)) (ordinary : OrdinaryProgram p) :
    OrdinaryProgram (projectedProgram p) ∧
      depth (projectedProgram p) = depth p+2 ∧
      gateCount (projectedProgram p) = gateCount p+2*m := by
  have hOrd : OrdinaryProgram ([SignedCube.uniformLayer] : Program (Fin m)) := by
    intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    trivial
  have hCount : gateCount ([SignedCube.uniformLayer] : Program (Fin m)) = m := by
    simp [SignedCube.uniformLayer]
  refine ⟨?_, projectedProgram_depth p, ?_⟩
  · apply ordinary_rename
    have hp := ordinary_parallel (parallel ([] : Program (Fin 1)) [SignedCube.uniformLayer])
      ([] : Program R) (ordinary_parallel _ _ (by simp [OrdinaryProgram]) hOrd)
      (by simp [OrdinaryProgram])
    exact ordinary_append (ordinary_append hp ordinary) hp
  · simp only [projectedProgram, gateCount_rename, gateCount_append, gateCount_parallel,
      gateCount_nil, hCount, zero_add, add_zero]
    omega

/-- From the exact dispatcher and an exact work-only reflection,
obtain the clean-output synthesis bound with the original physical
gate set and explicit depth and gate overhead. Both ancilla banks
start at zero, and the approximation norm includes the entire output. -/
theorem synthesize_from_interval_dispatch {R B : Type} [Fintype R] [Fintype B]
    [DecidableEq R] [DecidableEq B] {m : ℕ}
    (p : Program ((Fin 1 ⊕ Fin m) ⊕ R)) (op : OrdinaryProgram p)
    (f : Program ((Fin 1 ⊕ (Fin m ⊕ R)) ⊕ B)) (ofl : OrdinaryProgram f)
    (reflection : ∀ ψ, run f (cleanInput ψ) = cleanInput (zeroReflection ψ))
    (a b c d : ℕ) (tot : a+b+c+d = 2^m)
    (action : ∀ ψ, FreshBlocks.block (run p) ψ = dispatch (fun w =>
      select (diagonalMap 1) (diagonalBank a b c d) (IntervalFlags.addressValue m w)) ψ)
    (u : ℂ) (hu : ‖u‖ = 1) (ε : ℝ) (hε : ε ≤ 1)
    (near : ‖dyadicCoefficient a b c d (2^m) - (2⁻¹ : ℂ)*u‖ ≤ ε/16) :
    ∃ q : Program (Fin 1 ⊕ ((Fin m ⊕ R) ⊕ B)),
      CleanApprox q (diagonalRotation u hu).toLinearIsometry.toContinuousLinearMap ε ∧
      OrdinaryProgram q ∧ depth q ≤ 6*depth p+2*depth f+12 ∧
      gateCount q ≤ 6*gateCount p+2*gateCount f+12*m := by
  obtain ⟨ok, depthQ, gcQ⟩ := projected_diagonal_resources p op
  have err : ε/16 ≤ 1/8 := by linarith
  obtain ⟨q, clean, oq, dq, gq⟩ := amplify_native_approx (projectedProgram p) f ok ofl
    reflection _ u hu (ε/16) err near (projected_diagonal_block p a b c d tot action)
  have pos : 0 ≤ ε/16 := (norm_nonneg _).trans near
  refine ⟨q, clean.mono (by linarith), oq, ?_, ?_⟩
  · rw [dq, depthQ]
    omega
  · rw [gcQ] at gq
    omega

end
end DepthReduction.Exact.Vasconcelos
