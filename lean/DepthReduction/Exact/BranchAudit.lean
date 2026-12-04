module

public import DepthReduction.Exact.HTHProjection
public import DepthReduction.Exact.SigmaNative
public import DepthReduction.Exact.WorkspacePhasePair

/-! # Operator-norm audit of physically supplied HTH branches -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.BranchAudit

open Circuit ObliviousAA HTHProjection

noncomputable section

/-- Operator reading the raw zero block of a native circuit. -/
def nativeBlockOperator {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (p : Program (L ⊕ R)) : RegisterKet L →L[ℂ] RegisterKet L :=
  let J := (cleanEmbedding L R).toContinuousLinearMap
  (ContinuousLinearMap.adjoint J).comp ((Manuscript.nativeIsometry p).toContinuousLinearMap.comp J)

theorem nativeBlockOperator_norm {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (p : Program (L ⊕ R)) : ‖nativeBlockOperator p‖ ≤ 1 := by
  let J := (cleanEmbedding L R).toContinuousLinearMap
  let P := (Manuscript.nativeIsometry p).toContinuousLinearMap
  have j : ‖J‖ ≤ 1 := (cleanEmbedding L R).norm_toContinuousLinearMap_le
  have a : ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have b : ‖P‖ ≤ 1 := (Manuscript.nativeIsometry p).norm_toContinuousLinearMap_le
  have c : ‖P.comp J‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul b j (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul a c (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem nativeBlockOperator_column {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R)) (i j : L → Bool) :
    nativeBlockOperator p (EuclideanSpace.single j 1) i =
      complexEmbedding (nativeZeroMatrix p i j) := by
  have eq : (EuclideanSpace.single j (1 : ℂ)).ofLp = NativeBank.basis j := by
    funext x
    simp [EuclideanSpace.single,NativeBank.basis,Pi.single_apply,eq_comm]
  change ((ContinuousLinearMap.adjoint (cleanEmbedding L R).toContinuousLinearMap)
    (Manuscript.nativeIsometry p (cleanEmbedding L R (EuclideanSpace.single j 1)))) i = _
  rw [cleanCompression_apply,Manuscript.nativeIsometry_apply,nativeZeroMatrix_embedding]
  apply congrArg (fun ψ => run p ψ (Sum.elim i (fun _ => false)))
  have emb : (cleanEmbedding L R (EuclideanSpace.single j 1)).ofLp =
      cleanInput (NativeBank.basis j) := by
    funext x
    rw [cleanEmbedding_apply]
    exact congrFun (congrArg cleanInput eq) x
  rw [emb]
  funext x
  have coords : x = Sum.elim j (fun _ => false) ↔
      x ∘ Sum.inl = j ∧ ∀ a : R, x (.inr a) = false := by
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ => rfl⟩
    · rintro ⟨d,w⟩
      funext a
      rcases a with a|a
      · exact congrFun d a
      · exact w a
  simp only [cleanInput,NativeBank.basis,coords]
  by_cases a : x ∘ Sum.inl = j <;> by_cases b : ∀ a : R, x (.inr a) = false <;>
    simp [a,b]

theorem entryOperator_native {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (p : Program (L ⊕ R)) :
    entryOperator complexEmbedding (nativeZeroMatrix p) = nativeBlockOperator p := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (L → Bool) ℂ).toBasis.ext
  intro j
  apply WithLp.ofLp_injective
  funext i
  change (entryOperator complexEmbedding (nativeZeroMatrix p)
      (EuclideanSpace.basisFun (L → Bool) ℂ j)).ofLp i =
    (nativeBlockOperator p (EuclideanSpace.basisFun (L → Bool) ℂ j)).ofLp i
  rw [EuclideanSpace.basisFun_apply]
  change ((Matrix.toEuclideanLin ((nativeZeroMatrix p).map complexEmbedding))
      (EuclideanSpace.single j 1)).ofLp i = _
  rw [Matrix.ofLp_toLpLin]
  change (((nativeZeroMatrix p).map complexEmbedding).mulVec (Pi.single j 1)) i = _
  rw [Matrix.mulVec_single_one]
  exact (nativeBlockOperator_column p i j).symm

/-- A full physical clean-input error bounds the error of the raw zero
block. The actual output is allowed to leak into private work. -/
theorem nativeBlockOperator_error {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R))
    (T : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ) (hε : 0 ≤ ε)
    (close : ∀ ψ, ‖Manuscript.nativeIsometry p (cleanEmbedding L R ψ) -
      cleanEmbedding L R (T ψ)‖ ≤ ε * ‖ψ‖) :
    ‖nativeBlockOperator p - T‖ ≤ ε := by
  let J := (cleanEmbedding L R).toContinuousLinearMap
  let Jstar := ContinuousLinearMap.adjoint J
  have adj : ‖Jstar‖ ≤ 1 := by
    change ‖ContinuousLinearMap.adjoint J‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (cleanEmbedding L R).norm_toContinuousLinearMap_le
  have cancel (ψ : RegisterKet L) : Jstar (J ψ) = ψ := by
    apply WithLp.ofLp_injective
    funext x
    change (ContinuousLinearMap.adjoint (cleanEmbedding L R).toContinuousLinearMap)
      (cleanEmbedding L R ψ) x = ψ x
    rw [cleanCompression_apply, cleanEmbedding_apply]
    simp [cleanInput]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun ψ => ?_
  change ‖Jstar (Manuscript.nativeIsometry p (cleanEmbedding L R ψ)) - T ψ‖ ≤ _
  rw [← cancel (T ψ), ← map_sub]
  exact ((Jstar.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) adj)).trans (close ψ)

/-- The sum of the per-clock full-workspace errors bounds the
operator-norm error presented to the two-embedding branch audit. -/
theorem native_schedule_block_error {I L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (p : I → Program (L ⊕ R))
    (U : I → RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L) (ε : I → ℝ)
    (close : ∀ i ψ, ‖WorkspacePhasePair.asUnitary (p i) (cleanEmbedding L R ψ) -
      cleanEmbedding L R (U i ψ)‖ ≤ ε i * ‖ψ‖)
    (is : List I) (T : RegisterKet L →L[ℂ] RegisterKet L)
    (target : ∀ ψ, T ψ = is.foldl (fun x i => U i x) ψ)
    (budget : ℝ) (nonneg : 0 ≤ budget) (le_budget : (is.map ε).sum ≤ budget) :
    ‖nativeBlockOperator (is.flatMap p) - T‖ ≤ budget := by
  apply nativeBlockOperator_error _ _ _ nonneg
  intro ψ
  have act : Manuscript.nativeIsometry (is.flatMap p) (cleanEmbedding L R ψ) =
      WorkspacePhasePair.asUnitary (is.flatMap p) (cleanEmbedding L R ψ) := by
    apply WithLp.ofLp_injective
    funext x
    rw [Manuscript.nativeIsometry_apply, WorkspacePhasePair.asUnitary_apply]
  rw [act, target]
  exact (WorkspacePhasePair.native_schedule_clean_error p U ε close is ψ).trans
    (mul_le_mul_of_nonneg_right le_budget (norm_nonneg _))

/-- A supplied physical branch is a contraction in both embeddings.
The second inequality uses the depth-preserving native sign compiler
and its one additional clean wire. -/
theorem native_branch_contractions {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R)) :
    ‖entryOperator complexEmbedding (nativeZeroMatrix p)‖ ≤ 1 ∧
    ‖entryOperator (complexEmbedding.comp sigma.toAlgHom) (nativeZeroMatrix p)‖ ≤ 1 := by
  refine ⟨by rw [entryOperator_native]; exact nativeBlockOperator_norm p,?_⟩
  obtain ⟨q,_,h⟩ := SigmaNative.native_branch_second_embedding_work p
  have matrix : (nativeZeroMatrix p).map (complexEmbedding.comp sigma.toAlgHom) =
      (nativeZeroMatrix q).map complexEmbedding := by
    ext i j
    have e := congrArg sigma (h i j)
    rw [sigma_involutive] at e
    change complexEmbedding (sigma (nativeZeroMatrix p i j)) = _
    rw [← e]
    rfl
  change ‖(Matrix.toEuclideanLin
    ((nativeZeroMatrix p).map (complexEmbedding.comp sigma.toAlgHom))).toContinuousLinearMap‖ ≤ 1
  rw [matrix]
  change ‖entryOperator complexEmbedding (nativeZeroMatrix q)‖ ≤ 1
  rw [entryOperator_native]
  exact nativeBlockOperator_norm q

/-- Two supplied physical branch approximations suffice. The second
branch is transferred to the second embedding with phase one, and
all cross-embedding contraction hypotheses follow from physical
native execution. -/
theorem native_hth_branch_audit {L R S : Type} [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (m : ℕ) (p : Program (L ⊕ R)) (q : Program (L ⊕ S))
    (U : Matrix (L → Bool) (L → Bool) K8)
    (u₀ : ‖entryOperator complexEmbedding U‖ ≤ 1)
    (u₁ : ‖entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤ 1)
    (hp : ‖nativeBlockOperator p-entryOperator complexEmbedding U‖ ≤
      1/(96*((2 : ℝ)^m)^2))
    (hq : ‖nativeBlockOperator q-entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤
      1/(96*((2 : ℝ)^m)^2)) :
    ∃ r : Program (L ⊕ (S ⊕ Fin 1)), depth r ≤ 3*depth q+16 ∧
      let C : Matrix (L → Bool) (L → Bool) K8 := fun i j =>
        selectorEntry (2*(2*m+7)+1) (nativeZeroMatrix p i j) (nativeZeroMatrix r i j)
      ‖entryOperator complexEmbedding C-entryOperator complexEmbedding U‖ ≤
        1/(32*((2 : ℝ)^m)^2) ∧
      ‖entryOperator (complexEmbedding.comp sigma.toAlgHom) C -
          entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤
        1/(32*((2 : ℝ)^m)^2) := by
  obtain ⟨r,d,h⟩ := SigmaNative.native_branch_second_embedding_work q
  refine ⟨r,d,?_⟩
  have B : entryOperator (complexEmbedding.comp sigma.toAlgHom) (nativeZeroMatrix r) =
      nativeBlockOperator q := by
    rw [← entryOperator_native]
    have matrix : (nativeZeroMatrix r).map (complexEmbedding.comp sigma.toAlgHom) =
        (nativeZeroMatrix q).map complexEmbedding := by
      ext i j
      change complexEmbedding (sigma (nativeZeroMatrix r i j)) = _
      rw [h]
      rfl
    simp only [entryOperator,matrix]
  apply hth_candidate_two_embedding_error m (nativeZeroMatrix p) (nativeZeroMatrix r) U
  · rw [entryOperator_native]
    exact hp
  · rw [B]
    exact hq
  · exact (native_branch_contractions r).1
  · exact (native_branch_contractions p).2
  · exact u₀
  · exact u₁

end
end DepthReduction.Exact.SmallRegister.BranchAudit
