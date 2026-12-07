module

public import DepthReduction.Exact.VasconcelosBounded
public import DepthReduction.Exact.ApproxOrdinary
public import DepthReduction.Exact.ApproxGeneralized

/-! # Approximation consequences of the bounded Vasconcelos compiler -/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

open Circuit Manuscript ObliviousAA ApproxFamilies
open ApproxOrdinary (Compiles LocalDecomposition)
open GeneralizedParallel (Generalized)
open Paper.Composition (Register)
open scoped Nat

/-- One-qubit synthesis for polynomially many sites with the verified bounded compiler. -/
theorem arbitrary_one_qubit_family (a b w : ℕ) :
    ∃ C D : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (_s : BoundedProgram p) (ε : ℝ),
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a →
      (synthesisSites p : ℝ)+1 ≤ ((n : ℝ)+2)^b → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ C*cdepth p*loglog n ∧
        Fintype.card R.Wire ≤ synthesisSites p*(D*(n+2).log2) ∧
        Fintype.card (W ⊕ R.Wire) ≤ (D+1)*(n+2)^(max w (b+1)) :=
  ApproxOrdinary.arbitrary_one_qubit_family bounded a b w

/-- The shallow-depth consequence with its fixed-arity decomposition premise. -/
theorem shallow_local_family {k : ℕ} (cert : LocalDecomposition k) (a w K : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ((cdepth p+1)*loglog n)^2 ≤ K*(n+2).log2 →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ Assembly.depthBound ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E :=
  ApproxOrdinary.shallow_local_family bounded cert a w K

/-- The NC depth and width alternatives with the same local decomposition premise. -/
theorem nc_local_family {k : ℕ} (cert : LocalDecomposition k)
    (a w j K : ℕ) (jp : 1 ≤ j) :
    ∃ H C E F : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      cdepth p ≤ K*((n+2).log2+1)^j →
      (∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧
        depth q ≤ (H*((n+2).log2+1)^j*loglog n ⌈/⌉ (n+2).log2.sqrt)*Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E) ∧
      (∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ Assembly.widthConstant*2^(F*(((n+2).log2+1)^j*loglog n)^2)) :=
  ApproxOrdinary.nc_local_family bounded cert a w j K jp

/-- The reverse depth tradeoff with bounded synthesis supplied. -/
theorem nc_reverse_family {k : ℕ} (cert : LocalDecomposition k)
    (a w j K : ℕ) :
    ∃ H C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), (∀ l ∈ p, l.Local k) →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      cdepth p*loglog n ≤ K*((n+2).log2+1)^j*(n+2).log2.sqrt →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Compiles p q ε ∧ depth q ≤ H*((n+2).log2+1)^j ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+2)^E :=
  ApproxOrdinary.nc_reverse_family bounded cert a w j K

/-- The serial collapse for generalized circuits with fresh work per block. -/
theorem general_collapse_family (a b w c : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (f : ℕ) (ε : ℝ), Generalized p → cdepth p ≤ c*f →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → f ≤ (n+2)^b → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧
        CleanApprox q U.toContinuousLinearMap (ε/2) ∧ CleanChannelApprox q U ε ∧
        depth q ≤ f*Assembly.depthBound ∧ Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E :=
  ApproxGeneralized.general_collapse_family bounded a b w c

/-- The bounded synthesis instance of the fixed-depth generalized-circuit collapse. -/
theorem approximate_qac_family (a w c : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), Generalized p → cdepth p ≤ c →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧ CleanApprox q U.toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q U ε ∧ depth q ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E :=
  ApproxGeneralized.approximate_qac_family bounded a w c

/-- The bounded synthesis instance of the two-local magic hierarchy collapse. -/
theorem approximate_magic_family (a w k : ℕ) :
    ∃ C E : ℕ, ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (p : CProgram W) (ε : ℝ), MagicLevel p k →
      0 < ε → ε < 1 → ε⁻¹ ≤ ((n : ℝ)+2)^a → Fintype.card W ≤ (n+2)^w →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)) (U : RegisterKet W →ₗᵢ[ℂ] RegisterKet W),
        (∀ x, (U x).ofLp = crun p x.ofLp) ∧ CleanApprox q U.toContinuousLinearMap (ε/2) ∧
        CleanChannelApprox q U ε ∧ depth q ≤ Assembly.depthBound ∧
        MagicNormalization.nativeTDepth (ofNative q) ≤ Assembly.depthBound ∧
        Fintype.card (W ⊕ R.Wire) ≤ C*(n+4)^E :=
  ApproxGeneralized.approximate_magic_family bounded a w k

end DepthReduction.Exact.Vasconcelos
