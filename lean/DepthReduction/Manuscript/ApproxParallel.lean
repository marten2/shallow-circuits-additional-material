module

public import DepthReduction.Manuscript.ApproxSpectators

/-! # Parallel approximate modules with a uniform error budget -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit NativeBank BigOperators
open Exact.ObliviousAA (RegisterKet)

noncomputable section

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [DecidableEq E] [DecidableEq F]

/-- Permuting wire names preserves the Euclidean register norm. -/
def wireIsometry (e : A ≃ B) : RegisterKet A →ₗᵢ[ℂ] RegisterKet B where
  toLinearMap := {
    toFun := fun x => WithLp.toLp 2 (relabel e x.ofLp)
    map_add' := by intro x y; rfl
    map_smul' := by intro z x; rfl }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact (Equiv.arrowCongr e (Equiv.refl Bool)).symm.sum_comp (fun i => ‖x i‖^2)

def leftLift (T : RegisterKet A →L[ℂ] RegisterKet C) :
    RegisterKet (A ⊕ B) →L[ℂ] RegisterKet (C ⊕ B) :=
  (wireIsometry (Equiv.sumComm B C)).toContinuousLinearMap.comp
    ((rightLift T).comp (wireIsometry (Equiv.sumComm A B)).toContinuousLinearMap)

def leftLiftIsometry (T : RegisterKet A →ₗᵢ[ℂ] RegisterKet C) :
    RegisterKet (A ⊕ B) →ₗᵢ[ℂ] RegisterKet (C ⊕ B) :=
  (wireIsometry (Equiv.sumComm B C)).comp
    ((rightLiftIsometry T).comp (wireIsometry (Equiv.sumComm A B)))

theorem isometry_opNorm_le_one (J : RegisterKet A →ₗᵢ[ℂ] RegisterKet B) :
    ‖J.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul,LinearIsometry.coe_toContinuousLinearMap,J.norm_map] using (le_rfl : ‖x‖ ≤ ‖x‖)

theorem norm_leftLift_le (T : RegisterKet A →L[ℂ] RegisterKet C) : ‖leftLift (B := B) T‖ ≤ ‖T‖ := by
  unfold leftLift
  calc
    _ ≤ ‖(wireIsometry (Equiv.sumComm B C)).toContinuousLinearMap‖ *
        (‖rightLift (S := B) T‖ * ‖(wireIsometry (Equiv.sumComm A B)).toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := mul_le_mul
      (isometry_opNorm_le_one _) (mul_le_mul (norm_rightLift_le _) (isometry_opNorm_le_one _)
        (norm_nonneg _) (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := by ring

/-- Operator on the disjoint union of two finite registers. -/
def tensorOp (a : RegisterKet A →L[ℂ] RegisterKet C)
    (b : RegisterKet B →L[ℂ] RegisterKet D) :
    RegisterKet (A ⊕ B) →L[ℂ] RegisterKet (C ⊕ D) :=
  (leftLift a).comp (rightLift b)

def tensorIso (a : RegisterKet A →ₗᵢ[ℂ] RegisterKet C)
    (b : RegisterKet B →ₗᵢ[ℂ] RegisterKet D) :
    RegisterKet (A ⊕ B) →ₗᵢ[ℂ] RegisterKet (C ⊕ D) :=
  (leftLiftIsometry a).comp (rightLiftIsometry b)

theorem tensorIso_clm (a : RegisterKet A →ₗᵢ[ℂ] RegisterKet C)
    (b : RegisterKet B →ₗᵢ[ℂ] RegisterKet D) :
    (tensorIso a b).toContinuousLinearMap = tensorOp a.toContinuousLinearMap b.toContinuousLinearMap := rfl

theorem norm_tensorOp_le (a : RegisterKet A →L[ℂ] RegisterKet C)
    (b : RegisterKet B →L[ℂ] RegisterKet D) : ‖tensorOp a b‖ ≤ ‖a‖*‖b‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_leftLift_le _) (norm_rightLift_le _) (norm_nonneg _) (norm_nonneg _))

def tensorKet (x : RegisterKet A) (y : RegisterKet B) : RegisterKet (A ⊕ B) :=
  WithLp.toLp 2 (tensor x.ofLp y.ofLp)

theorem rightLift_tensor (b : RegisterKet B →L[ℂ] RegisterKet D)
    (x : RegisterKet A) (y : RegisterKet B) :
    rightLift b (tensorKet x y) = tensorKet x (b y) := by
  ext v
  have slice (u : A → Bool) : rightSlice (tensorKet x y) u = x u • y := by
    ext w
    rfl
  change b (rightSlice (tensorKet x y) (v ∘ Sum.inl)) (v ∘ Sum.inr) = x (v ∘ Sum.inl) * b y (v ∘ Sum.inr)
  rw [slice,map_smul]
  rfl

theorem swap_tensor (x : RegisterKet A) (y : RegisterKet B) :
    wireIsometry (Equiv.sumComm A B) (tensorKet x y) = tensorKet y x := by
  ext v
  exact mul_comm _ _

theorem leftLift_tensor (a : RegisterKet A →L[ℂ] RegisterKet C)
    (x : RegisterKet A) (y : RegisterKet B) :
    leftLift a (tensorKet x y) = tensorKet (a x) y := by
  unfold leftLift
  change wireIsometry (Equiv.sumComm B C)
    (rightLift a (wireIsometry (Equiv.sumComm A B) (tensorKet x y))) = _
  rw [swap_tensor,rightLift_tensor,swap_tensor]

theorem tensorOp_tensor (a : RegisterKet A →L[ℂ] RegisterKet C)
    (b : RegisterKet B →L[ℂ] RegisterKet D) (x : RegisterKet A) (y : RegisterKet B) :
    tensorOp a b (tensorKet x y) = tensorKet (a x) (b y) := by
  unfold tensorOp
  rw [ContinuousLinearMap.comp_apply,rightLift_tensor,leftLift_tensor]

omit [Fintype C] [DecidableEq C] in
theorem ext_tensor (p q : RegisterKet (A ⊕ B) →L[ℂ] RegisterKet C)
    (h : ∀ x y, p (tensorKet x y) = q (tensorKet x y)) : p = q := by
  classical
  ext ψ v
  let β (s : A ⊕ B → Bool) := WithLp.toLp 2 (basis s)
  have ex : ψ = ∑ s : A ⊕ B → Bool, ψ s • β s := by
    ext x
    simp [β,basis,Finset.sum_ite_eq]
  have packed (s : A ⊕ B → Bool) :
      β s = tensorKet (WithLp.toLp 2 (basis (s ∘ Sum.inl))) (WithLp.toLp 2 (basis (s ∘ Sum.inr))) := by
    have e : Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) = s := by
      funext j
      cases j <;> rfl
    change WithLp.toLp 2 (basis s) = WithLp.toLp 2 (tensor (basis (s ∘ Sum.inl)) (basis (s ∘ Sum.inr)))
    rw [← tensor_basis,e]
  rw [ex,map_sum,map_sum]
  have same (s : A ⊕ B → Bool) : p (ψ s • β s) = q (ψ s • β s) := by
    rw [map_smul,map_smul,packed,h]
  exact congrArg (fun x : RegisterKet C => x v) (Finset.sum_congr rfl fun s _ => same s)

theorem tensorOp_comp (a : RegisterKet A →L[ℂ] RegisterKet C)
    (b : RegisterKet B →L[ℂ] RegisterKet D)
    (c : RegisterKet C →L[ℂ] RegisterKet E) (d : RegisterKet D →L[ℂ] RegisterKet F) :
    (tensorOp c d).comp (tensorOp a b) = tensorOp (c.comp a) (d.comp b) := by
  apply ext_tensor
  intro x y
  simp only [ContinuousLinearMap.comp_apply,tensorOp_tensor]

theorem native_parallel_tensor (p : Program A) (q : Program B) :
    (nativeIsometry (parallel p q)).toContinuousLinearMap =
      tensorOp (nativeIsometry p).toContinuousLinearMap (nativeIsometry q).toContinuousLinearMap := by
  apply ext_tensor
  intro x y
  rw [tensorOp_tensor]
  ext v
  simp only [LinearIsometry.coe_toContinuousLinearMap,nativeIsometry_apply,tensorKet]
  simp only [tensor,nativeIsometry_apply]
  exact congrFun (parallel_run p q x.ofLp y.ofLp) v

private theorem tensor_difference (a a' : RegisterKet A →L[ℂ] RegisterKet C)
    (b b' : RegisterKet B →L[ℂ] RegisterKet D) (z t : ℂ) :
    tensorOp a b - (z*t) • tensorOp a' b' =
      tensorOp (a-z • a') b + z • tensorOp a' (b-t • b') := by
  apply ext_tensor
  intro x y
  ext w
  simp only [sub_apply,add_apply,smul_apply,
    tensorOp_tensor,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp only [tensorKet,tensor,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- Parallel modules add their errors in operator norm, including on
joint entangled inputs, and share the maximum of their depths. -/
theorem ApproxOn.parallel (p : Program C) (q : Program D)
    (J : RegisterKet A →ₗᵢ[ℂ] RegisterKet C) (K : RegisterKet B →ₗᵢ[ℂ] RegisterKet D)
    (U : RegisterKet A →ₗᵢ[ℂ] RegisterKet A) (V : RegisterKet B →ₗᵢ[ℂ] RegisterKet B)
    {ε δ : ℝ} (hp : ApproxOn J p U.toContinuousLinearMap ε)
    (hq : ApproxOn K q V.toContinuousLinearMap δ) :
    ApproxOn (tensorIso J K) (parallel p q) (tensorIso U V).toContinuousLinearMap (ε+δ) := by
  obtain ⟨z,hz,ep⟩ := hp
  obtain ⟨t,ht,eq⟩ := hq
  have en : 0 ≤ ε := (norm_nonneg _).trans ep
  let a := (nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap
  let b := (nativeIsometry q).toContinuousLinearMap.comp K.toContinuousLinearMap
  let a' := J.toContinuousLinearMap.comp U.toContinuousLinearMap
  let b' := K.toContinuousLinearMap.comp V.toContinuousLinearMap
  refine ⟨z*t,by simp [hz,ht],?_⟩
  rw [native_parallel_tensor,tensorIso_clm,tensorIso_clm,tensorOp_comp,tensorOp_comp]
  change ‖tensorOp a b-(z*t) • tensorOp a' b'‖ ≤ _
  rw [tensor_difference]
  have b1 : ‖b‖ ≤ 1 := isometry_opNorm_le_one ((nativeIsometry q).comp K)
  have a1 : ‖a'‖ ≤ 1 := isometry_opNorm_le_one (J.comp U)
  calc
    _ ≤ ‖tensorOp (a-z • a') b‖+‖z • tensorOp a' (b-t • b')‖ := norm_add_le _ _
    _ = ‖tensorOp (a-z • a') b‖+‖tensorOp a' (b-t • b')‖ := by rw [norm_smul,hz,one_mul]
    _ ≤ ‖a-z • a'‖*‖b‖+‖a'‖*‖b-t • b'‖ := add_le_add (norm_tensorOp_le _ _) (norm_tensorOp_le _ _)
    _ ≤ ε*1+1*δ := add_le_add (mul_le_mul ep b1 (norm_nonneg _) en)
      (mul_le_mul a1 eq (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Physical wire placement preserves the approximation error. -/
theorem ApproxOn.rename (e : C ≃ D) {J : RegisterKet A →ₗᵢ[ℂ] RegisterKet C}
    {p : Program C} {U : RegisterKet A →L[ℂ] RegisterKet A} {ε : ℝ}
    (h : ApproxOn J p U ε) :
    ApproxOn ((wireIsometry e).comp J) (p.map (Layer.rename e.toEmbedding)) U ε := by
  obtain ⟨z,hz,h⟩ := h
  let R := wireIsometry e
  let E := (nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap
    - z • J.toContinuousLinearMap.comp U
  have action (x : RegisterKet C) :
      nativeIsometry (p.map (Layer.rename e.toEmbedding)) (R x) = R (nativeIsometry p x) := by
    ext v
    rw [nativeIsometry_apply]
    change run (p.map (Layer.rename e.toEmbedding)) (relabel e x.ofLp) v = _
    rw [rename_run]
    change run p x.ofLp (v ∘ e) = (nativeIsometry p x).ofLp (v ∘ e)
    rw [nativeIsometry_apply]
  refine ⟨z,hz,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro x
  change ‖nativeIsometry (p.map (Layer.rename e.toEmbedding)) (R (J x)) -
    z • R (J (U x))‖ ≤ _
  rw [action,← map_smul,← map_sub,R.norm_map]
  exact (E.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- A module retains the same error when fresh idle work is added. -/
theorem ApproxOn.with_idle_work {J : RegisterKet A →ₗᵢ[ℂ] RegisterKet C}
    {p : Program C} {U : RegisterKet A →L[ℂ] RegisterKet A} {ε : ℝ}
    (h : ApproxOn J p U ε) :
    ApproxOn ((Exact.ObliviousAA.cleanEmbedding C D).comp J) (Circuit.parallel p ([] : Program D)) U ε := by
  apply h.after_exact
  refine ⟨1,by simp,fun ψ => ?_⟩
  simp only [one_smul]
  rw [clean_tensor (A := D),parallel_run,run_nil,← clean_tensor]


end
end DepthReduction.Manuscript
