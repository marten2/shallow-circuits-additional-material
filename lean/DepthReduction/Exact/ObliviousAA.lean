module

public import DepthReduction.Circuit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # One round of exact oblivious amplitude amplification

The proof of Lemma 2.2 works for any isometric embedding of the logical
space. For register kets the embedding is extension by zero ancillas. -/

@[expose] public section

namespace DepthReduction.Exact.ObliviousAA

open scoped InnerProductSpace

noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The zero-sector reflection `I - 2 J J†` for an isometric embedding `J`. -/
def reflect (J : H →ₗᵢ[ℂ] K) (v : K) : K :=
  v - (2 : ℂ) • J ((ContinuousLinearMap.adjoint J.toContinuousLinearMap) v)

private theorem compress_embed (J : H →ₗᵢ[ℂ] K) (x : H) :
    (ContinuousLinearMap.adjoint J.toContinuousLinearMap) (J x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact J.inner_map_map y x

/-- One round amplifies a block of exactly half amplitude to the exact
embedded target. Equality in the full space certifies zero leakage. -/
theorem amplify (J : H →ₗᵢ[ℂ] K) (Q : K ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (block : ∀ x, (ContinuousLinearMap.adjoint J.toContinuousLinearMap) (Q (J x)) = (2⁻¹ : ℂ) • U x) (ψ : H) :
    -Q (reflect J (Q.symm (reflect J (Q (J ψ))))) = J (U ψ) := by
  let P := ContinuousLinearMap.adjoint J.toContinuousLinearMap
  have inverse_block : P (Q.symm (J (U ψ))) = (2⁻¹ : ℂ) • ψ := by
    apply ext_inner_left ℂ
    intro x
    calc
      ⟪x, P (Q.symm (J (U ψ)))⟫_ℂ = ⟪J x, Q.symm (J (U ψ))⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪Q (J x), J (U ψ)⟫_ℂ := (Q.inner_map_eq_flip _ _).symm
      _ = ⟪P (Q (J x)), U ψ⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap (U ψ) (Q (J x))).symm
      _ = _ := by
        change ⟪(ContinuousLinearMap.adjoint J.toContinuousLinearMap) (Q (J x)), U ψ⟫_ℂ = _
        rw [block, inner_smul_left, inner_smul_right, U.inner_map_map]
        rw [map_inv₀, map_ofNat]
  have double (x : K) : (2 : ℂ) • ((2⁻¹ : ℂ) • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have first : reflect J (Q (J ψ)) = Q (J ψ) - J (U ψ) := by
    unfold reflect
    rw [block, map_smul, double]
  have middle : Q.symm (reflect J (Q (J ψ))) = J ψ - Q.symm (J (U ψ)) := by
    simp only [first, map_sub, LinearIsometryEquiv.symm_apply_apply]
  have half_sub (x : H) : x - (2⁻¹ : ℂ) • x = (2⁻¹ : ℂ) • x := by
    calc
      _ = ((1 : ℂ) - 2⁻¹) • x := by rw [sub_smul, one_smul]
      _ = _ := by norm_num
  have compressed : P (J ψ - Q.symm (J (U ψ))) = (2⁻¹ : ℂ) • ψ := by
    rw [map_sub, inverse_block]
    exact (congrArg (fun z => z - (2⁻¹ : ℂ) • ψ) (compress_embed J ψ)).trans (half_sub ψ)
  rw [middle, reflect]
  change -Q (J ψ - Q.symm (J (U ψ)) - (2 : ℂ) • J (P (J ψ - Q.symm (J (U ψ))))) = _
  rw [compressed, map_smul, double, map_sub, map_sub, Q.apply_symm_apply]
  abel

omit [CompleteSpace H] [CompleteSpace K] in
/-- The reflection may select a larger sector than the embedding,
such as zero work with arbitrary catalyst. Both half blocks are
full-vector equalities on the embedded logical space. -/
theorem amplify_with_projection (J : H →ₗᵢ[ℂ] K)
    (Q : K ≃ₗᵢ[ℂ] K) (U : H ≃ₗᵢ[ℂ] H)
    (P : K →L[ℂ] K) (preserve : ∀ x, P (J x) = J x)
    (forward : ∀ x, P (Q (J x)) = (2⁻¹ : ℂ) • J (U x))
    (backward : ∀ x, P (Q.symm (J x)) = (2⁻¹ : ℂ) • J (U.symm x))
    (ψ : H) :
    let R := fun v : K => v - (2 : ℂ) • P v;
    -Q (R (Q.symm (R (Q (J ψ))))) = J (U ψ) := by
  dsimp only
  have double (x : K) : (2 : ℂ) • ((2⁻¹ : ℂ) • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have first : Q.symm (Q (J ψ) - (2 : ℂ) • P (Q (J ψ))) =
      J ψ - Q.symm (J (U ψ)) := by
    rw [forward, double, map_sub, Q.symm_apply_apply]
  rw [first]
  have middle : P (J ψ - Q.symm (J (U ψ))) = (2⁻¹ : ℂ) • J ψ := by
    rw [map_sub, preserve, backward, U.symm_apply_apply]
    calc
      _ = ((1 : ℂ) - 2⁻¹) • J ψ := by rw [sub_smul, one_smul]
      _ = _ := by norm_num
  rw [middle, double, map_sub, map_sub, Q.apply_symm_apply]
  abel

/-- Append zero ancillas to a computational-basis label. -/
def appendZeros (L A : Type*) : (L → Bool) ↪ (L ⊕ A → Bool) where
  toFun x := Sum.elim x (fun _ => false)
  inj' _ _ h := funext fun i => congrFun h (.inl i)

/-- The finite ket space equipped with its Euclidean norm. -/
abbrev RegisterKet (L : Type*) := EuclideanSpace ℂ (L → Bool)

/-- Tensor a ket with the all-zero basis state of an ancillary register. -/
def cleanEmbedding (L A : Type*) [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A] :
    RegisterKet L →ₗᵢ[ℂ] RegisterKet (L ⊕ A) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (appendZeros L A)

/-- The isometric embedding agrees pointwise with the native circuit convention. -/
theorem cleanEmbedding_apply {L A : Type*} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A] (ψ : RegisterKet L)
    (y : L ⊕ A → Bool) : cleanEmbedding L A ψ y = Circuit.cleanInput (fun x => ψ x) y := by
  classical
  by_cases zero : ∀ a : A, y (.inr a) = false
  · let x := y ∘ Sum.inl
    have hy : appendZeros L A x = y := by
      funext i
      cases i with
      | inl l => rfl
      | inr a => exact (zero a).symm
    have hval : cleanEmbedding L A ψ (appendZeros L A x) = ψ x := by
      simp [cleanEmbedding, Function.Injective.extend_apply (appendZeros L A).injective]
    rw [hy] at hval
    rw [hval, Circuit.cleanInput, ite_eq_left zero]
  · have outside : y ∉ Set.range (appendZeros L A) := by
      rintro ⟨x, rfl⟩
      exact zero (fun _ => rfl)
    rw [Circuit.cleanInput, ite_eq_right zero]
    exact LinearIsometry.piLpExtendByZero_apply_eq_zero outside ψ

/-- The adjoint of clean embedding reads exactly the zero-ancilla coordinates. -/
theorem cleanCompression_apply {L A : Type*} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
    (φ : RegisterKet (L ⊕ A)) (x : L → Bool) :
    (ContinuousLinearMap.adjoint (cleanEmbedding L A).toContinuousLinearMap) φ x = φ (Sum.elim x fun _ => false) := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (cleanEmbedding L A).toContinuousLinearMap
    (EuclideanSpace.single x 1) φ
  change ⟪EuclideanSpace.single x 1, (ContinuousLinearMap.adjoint (cleanEmbedding L A).toContinuousLinearMap) φ⟫_ℂ =
    ⟪cleanEmbedding L A (EuclideanSpace.single x 1), φ⟫_ℂ at h
  rw [cleanEmbedding, EuclideanSpace.single, LinearIsometry.piLpExtendByZero_apply_single] at h
  change ⟪EuclideanSpace.single x 1, (ContinuousLinearMap.adjoint (cleanEmbedding L A).toContinuousLinearMap) φ⟫_ℂ =
    ⟪EuclideanSpace.single (appendZeros L A x) 1, φ⟫_ℂ at h
  change _ = φ (appendZeros L A x)
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h

/-- Lemma 2.2 for a logical register and a zero-initialized ancillary register. -/
theorem amplify_register {L A : Type*} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]
    (Q : RegisterKet (L ⊕ A) ≃ₗᵢ[ℂ] RegisterKet (L ⊕ A))
    (U : RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L)
    (block : ∀ (ψ : RegisterKet L) (x : L → Bool),
      Q (cleanEmbedding L A ψ) (Sum.elim x fun _ => false) = (2⁻¹ : ℂ) * U ψ x)
    (ψ : RegisterKet L) :
    -Q (reflect (cleanEmbedding L A) (Q.symm (reflect (cleanEmbedding L A)
      (Q (cleanEmbedding L A ψ))))) = cleanEmbedding L A (U ψ) := by
  apply amplify
  intro v
  ext x
  simpa only [cleanCompression_apply, PiLp.smul_apply, smul_eq_mul] using block v x

end
end DepthReduction.Exact.ObliviousAA
