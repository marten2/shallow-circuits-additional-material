module

public import DepthReduction.Exact.NSYClock
public import DepthReduction.Exact.BranchAudit
public import DepthReduction.Manuscript.ApproxParallel

/-! # Phase-one full-workspace errors for guarded NSY sites -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYError

open Circuit GuardedNative ObliviousAA WorkspacePhasePair
open CleanMixedClock (phaseBasis)
open scoped BigOperators

noncomputable section

/-- Each computational slice carries its own (possibly leaked) reference
output. The logical amplitude is retained coherently. -/
def branchVectors {S R : Type} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (v : (S → Bool) → RegisterKet R) : RegisterKet S →L[ℂ] RegisterKet (S ⊕ R) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ψ => WithLp.toLp 2 (fun x => ψ (x ∘ Sum.inl) * v (x ∘ Sum.inl) (x ∘ Sum.inr))
    map_add' := by intro ψ χ; ext x; exact add_mul _ _ _
    map_smul' := by intro z ψ; ext x; exact mul_assoc _ _ _ }

theorem branchVectors_slice {S R : Type} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (v : (S → Bool) → RegisterKet R) (ψ : RegisterKet S) (s : S → Bool) :
    Manuscript.rightSlice (branchVectors v ψ) s = ψ s • v s := by
  ext x
  rfl

/-- Orthogonal logical slices give the maximum column error, without a
dimension factor or an assumption of product inputs. -/
theorem branchVectors_error {S R : Type} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (v u : (S → Bool) → RegisterKet R) (ε : ℝ) (hε : 0 ≤ ε)
    (close : ∀ s, ‖v s - u s‖ ≤ ε) :
    ‖branchVectors v - branchVectors u‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro ψ
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [Manuscript.norm_sq_slices, mul_pow, EuclideanSpace.norm_sq_eq ψ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have split : Manuscript.rightSlice ((branchVectors v - branchVectors u) ψ) s =
      ψ s • (v s - u s) := by
    ext x
    change ψ s * v s x - ψ s * u s x = ψ s * (v s x - u s x)
    exact (mul_sub _ _ _).symm
  rw [split, norm_smul, ← mul_pow, mul_comm ε]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (close s) (norm_nonneg _))

/-- The same phase-one error on an arbitrary entangled left reference. -/
theorem extend_absolute_error {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B]
    (P T : RegisterKet A →L[ℂ] RegisterKet B) {ε : ℝ} (h : ‖P-T‖ ≤ ε)
    (ψ : RegisterKet (S ⊕ A)) :
    ‖Manuscript.rightLift P ψ - Manuscript.rightLift T ψ‖ ≤ ε * ‖ψ‖ := by
  have b := (Manuscript.norm_rightLift_le (S := S) (P-T)).trans h
  have e := (Manuscript.rightLift (S := S) (P-T)).le_opNorm ψ
  rw [Manuscript.rightLift_sub, sub_apply] at e
  exact e.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

/-- Physical spectator placement preserves an absolute error
certificate for the same circuit and input embedding. -/
theorem native_absolute_spectator {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B]
    (p : Program B) (J T : RegisterKet A →L[ℂ] RegisterKet B) {ε : ℝ}
    (h : ‖(Manuscript.nativeIsometry p).toContinuousLinearMap.comp J - T‖ ≤ ε)
    (ψ : RegisterKet (S ⊕ A)) :
    ‖Manuscript.nativeIsometry (parallel ([] : Program S) p) (Manuscript.rightLift J ψ) -
      Manuscript.rightLift T ψ‖ ≤ ε * ‖ψ‖ := by
  have act := congrArg (fun Q : RegisterKet (S ⊕ B) →L[ℂ] RegisterKet (S ⊕ B) =>
    Q (Manuscript.rightLift J ψ)) (Manuscript.native_rightLift (S := S) p)
  change Manuscript.nativeIsometry (parallel ([] : Program S) p) (Manuscript.rightLift J ψ) =
    Manuscript.rightLift (Manuscript.nativeIsometry p).toContinuousLinearMap
      (Manuscript.rightLift J ψ) at act
  rw [act]
  have e := extend_absolute_error (S := S)
    ((Manuscript.nativeIsometry p).toContinuousLinearMap.comp J) T h ψ
  rwa [Manuscript.rightLift_comp] at e

/-- Two disjoint replacements add their absolute errors on arbitrary
joint kets, with the full output workspaces retained. -/
theorem tensor_absolute_error {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (a a' : RegisterKet A →L[ℂ] RegisterKet C) (b b' : RegisterKet B →L[ℂ] RegisterKet D)
    {ε δ : ℝ} (ha : ‖a-a'‖ ≤ ε) (hb : ‖b-b'‖ ≤ δ) (a'₁ : ‖a'‖ ≤ 1) (b₁ : ‖b‖ ≤ 1) :
    ‖Manuscript.tensorOp a b - Manuscript.tensorOp a' b'‖ ≤ ε+δ := by
  have diff : Manuscript.tensorOp a b - Manuscript.tensorOp a' b' =
      Manuscript.tensorOp (a-a') b + Manuscript.tensorOp a' (b-b') := by
    apply Manuscript.ext_tensor
    intro x y
    ext w
    simp only [sub_apply,add_apply,Manuscript.tensorOp_tensor,
      PiLp.sub_apply,PiLp.add_apply]
    simp only [Manuscript.tensorKet,tensor,PiLp.sub_apply]
    ring
  rw [diff]
  calc
    _ ≤ ‖Manuscript.tensorOp (a-a') b‖ + ‖Manuscript.tensorOp a' (b-b')‖ := norm_add_le _ _
    _ ≤ ‖a-a'‖*‖b‖ + ‖a'‖*‖b-b'‖ :=
      add_le_add (Manuscript.norm_tensorOp_le _ _) (Manuscript.norm_tensorOp_le _ _)
    _ ≤ ε*1 + 1*δ := add_le_add
      (mul_le_mul ha b₁ (norm_nonneg _) ((norm_nonneg _).trans ha))
      (mul_le_mul a'₁ hb (norm_nonneg _) zero_le_one)
    _ = _ := by ring

open Circuit.FamilyPreparation (Bundle)
open NSYClock
open CleanClockBatch (bundleFintype)

/-- The tensor of all site operators in a clock, retaining private
output references in their separate factors. -/
def batchOperator {I : Type} {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (p : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i)) :
    (is : List I) → RegisterKet (Bundle A is) →L[ℂ] RegisterKet (Bundle B is)
  | [] => ContinuousLinearMap.id ℂ (RegisterKet Empty)
  | i :: is => Manuscript.tensorOp (p i) (batchOperator p is)

/-- Full-workspace error is additive across arbitrarily many disjoint
sites, including on entangled logical inputs. -/
theorem batch_absolute_error {I : Type} {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (p q : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (ε : I → ℝ) (hp : ∀ i, ‖p i‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (close : ∀ i, ‖p i - q i‖ ≤ ε i) (is : List I) :
    ‖batchOperator p is - batchOperator q is‖ ≤ (is.map ε).sum := by
  have bounded (js : List I) : ‖batchOperator p js‖ ≤ 1 := by
    induction js with
    | nil => exact ContinuousLinearMap.norm_id_le
    | cons i js ih =>
      change ‖Manuscript.tensorOp (p i) (batchOperator p js)‖ ≤ 1
      exact (Manuscript.norm_tensorOp_le _ _).trans
        ((mul_le_mul (hp i) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  induction is with
  | nil => change ‖ContinuousLinearMap.id ℂ (RegisterKet Empty) -
      ContinuousLinearMap.id ℂ (RegisterKet Empty)‖ ≤ 0
           simp
  | cons i is ih =>
    change ‖Manuscript.tensorOp (p i) (batchOperator p is) -
      Manuscript.tensorOp (q i) (batchOperator q is)‖ ≤ _
    exact tensor_absolute_error _ _ _ _ (close i) ih (hq i) (bounded is)

/-- Exact selector broadcasts and wire permutations can transport
the error certificate through their isometric pre- and post-maps. -/
theorem sandwich_absolute_error {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (pre : RegisterKet A →ₗᵢ[ℂ] RegisterKet B)
    (post : RegisterKet C →ₗᵢ[ℂ] RegisterKet D)
    (P T : RegisterKet B →L[ℂ] RegisterKet C) {ε : ℝ} (h : ‖P-T‖ ≤ ε)
    (ψ : RegisterKet A) :
    ‖post (P (pre ψ)) - post (T (pre ψ))‖ ≤ ε * ‖ψ‖ := by
  rw [← map_sub, post.norm_map, ← sub_apply]
  exact ((P-T).le_opNorm (pre ψ)).trans
    (by rw [pre.norm_map]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Exact guarded action on arbitrary retained reference kets. This
identifies the very same program used in the norm certificate. -/
def GuardedPairExact {W : Type} [DecidableEq W] (v : Program (Bit ⊕ W))
    (q : Program (Wires (Bit ⊕ W))) : Prop :=
  ∀ ψ : Ket ((Bit ⊕ Bit) ⊕ (Bit ⊕ W)),
    run q (fun x => if x flag then 0 else
      ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))) =
    fun x => if x flag then 0 else
      if x data && x selector then
        pairMap v (fun y => ψ (Sum.elim (x ∘ Sum.inl) y)) (x ∘ Sum.inr ∘ Sum.inl)
      else ψ (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))

/-- Realize the guarded phase on the entire local clean-input subspace.
The norm estimate counts reference leakage before zero projection. -/
theorem native_guarded_angle_full {W : Type} [Fintype W] [DecidableEq W]
    (v : Program (Bit ⊕ W)) (θ ε : ℝ) (hε : 0 ≤ ε)
    (close : Manuscript.CleanApprox v (phaseBasis θ).toLinearIsometry.toContinuousLinearMap ε) :
    let S := Bit ⊕ Bit
    let R := Bit ⊕ W
    let χ := cleanEmbedding Bit W (LocalSynthesis.ket false)
    let J := branchVectors (S := S) (fun _ => cleanEmbedding R Bit χ)
    let T := branchVectors (fun s : S → Bool =>
      cleanEmbedding R Bit ((if s (.inl 0) && s (.inr 0)
        then Complex.exp ((θ : ℂ)*Complex.I) else 1) • χ))
    ∃ q : Program (Wires R), depth q ≤ 5*depth v+22 ∧ GuardedPairExact v q ∧
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - T‖ ≤ 2*ε := by
  dsimp only
  let S := Bit ⊕ Bit
  let R := Bit ⊕ W
  let χ := cleanEmbedding Bit W (LocalSynthesis.ket false)
  let χ' : RegisterKet R := WithLp.toLp 2 (pairMap v χ.ofLp)
  let embed := cleanEmbedding R Bit
  let u (s : S → Bool) := embed ((if s (.inl 0) && s (.inr 0)
        then Complex.exp ((θ : ℂ)*Complex.I) else 1) • χ)
  let w (s : S → Bool) := embed (if s (.inl 0) && s (.inr 0) then χ' else χ)
  obtain ⟨q,d,hq⟩ := native_guarded_pair v
  refine ⟨q,d,hq,?_⟩
  have act : (Manuscript.nativeIsometry q).toContinuousLinearMap.comp
      (branchVectors (S := S) (fun _ => embed χ)) = branchVectors w := by
    ext ψ x
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Manuscript.nativeIsometry_apply]
    let inp : Ket (S ⊕ R) := fun y => ψ (y ∘ Sum.inl) * χ (y ∘ Sum.inr)
    have input : (branchVectors (S := S) (fun _ => embed χ) ψ).ofLp =
        fun y => if y flag then 0 else inp (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl)) := by
      funext y
      change ψ (y ∘ Sum.inl) * embed χ (y ∘ Sum.inr) = _
      rw [cleanEmbedding_apply]
      simp only [cleanInput, Fin.forall_fin_one]
      by_cases h : y flag = false
      · have hy : (y ∘ Sum.inr) (.inr 0) = false := h
        simp only [h, hy, Bool.false_eq_true, ite_false, ite_true]
        rfl
      · have ht := Bool.eq_true_of_not_eq_false h
        have hy : (y ∘ Sum.inr) (.inr 0) = true := ht
        simp only [ht, hy, Bool.true_eq_false, ite_false, ite_true, mul_zero]
    rw [input, hq inp]
    let s := x ∘ Sum.inl
    let r := x ∘ Sum.inr ∘ Sum.inl
    have si : (fun y : R → Bool => inp (Sum.elim s y)) = ψ s • χ.ofLp := by
      funext y
      rfl
    change (if x flag then 0 else if x data && x selector then
      pairMap v (fun y => inp (Sum.elim s y)) r else inp (Sum.elim s r)) =
      ψ s * w s (x ∘ Sum.inr)
    rw [si, map_smul]
    change _ = ψ s * embed _ (x ∘ Sum.inr)
    rw [cleanEmbedding_apply]
    simp only [cleanInput, flag, Fin.forall_fin_one, Function.comp_apply]
    have active : (s (.inl 0) && s (.inr 0)) = (x data && x selector) := rfl
    simp only [active]
    cases hf : x (.inr (.inr 0)) <;> cases ha : x data && x selector <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, mul_zero] <;> rfl
  change ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp
      (branchVectors (S := S) (fun _ => embed χ)) - branchVectors u‖ ≤ _
  rw [act]
  apply branchVectors_error w u _ (by positivity)
  intro s
  cases h : s (.inl 0) && s (.inr 0)
  · simp only [w,u,h,Bool.false_eq_true,ite_false,one_smul,sub_self,norm_zero]
    positivity
  · simp only [w,u,h,ite_true]
    rw [← map_sub, embed.norm_map]
    have eq : χ.ofLp = cleanInput (LocalSynthesis.ket false).ofLp := by
      funext x
      exact cleanEmbedding_apply _ x
    simpa only [χ', eq] using bounded_angle_error v θ ε close


/-- Per-site tolerance allocated across the entire branch, including
the exact normalization's inverse replica sites. -/
theorem branch_tolerance {I : Type} (m sites : ℕ) (clocks : List I) (count : I → ℕ)
    (fits : (clocks.map count).sum ≤ sites) :
    let budget : ℝ := 1/(96*((2 : ℝ)^m)^2)
    let τ := Manuscript.synthesisTolerance sites budget
    0 < τ ∧ τ < 1 ∧ (clocks.map fun i => (count i : ℝ)*(2*τ)).sum ≤ budget := by
  dsimp only
  let budget : ℝ := 1/(96*((2 : ℝ)^m)^2)
  have base : (1 : ℝ) ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have pos : 0 < budget := by positivity
  have small : budget < 1 := by
    change 1/(96*((2 : ℝ)^m)^2) < 1
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨p,s,b⟩ := Manuscript.synthesisTolerance_bounds sites pos small
  refine ⟨p,s,?_⟩
  let τ := Manuscript.synthesisTolerance sites budget
  have cast : (clocks.map fun i => (count i : ℝ)).sum = ((clocks.map count).sum : ℝ) := by
    induction clocks with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih (Nat.le_trans (Nat.le_add_left _ _) fits)]
  change (clocks.map fun i => (count i : ℝ)*(2*τ)).sum ≤ budget
  rw [List.sum_map_mul_right, cast]
  calc
    _ ≤ (sites : ℝ)*(2*τ) := mul_le_mul_of_nonneg_right (by exact_mod_cast fits) (by positivity)
    _ ≤ budget := by dsimp only [τ]; linarith

/-- Use the bounded synthesizer at exactly the branch tolerance.
A polynomial site bound gives the explicit per-module width bound. -/
theorem compile_branch_angle (vas : Manuscript.VasconcelosBounded)
    (θ : ℝ) (m sites b : ℕ) (count : (sites : ℝ)+1 ≤ (((2^m : ℕ) : ℝ)+2)^b) :
    let N := 2^m
    let K := 2*(7+b+1)+2
    let τ := Manuscript.synthesisTolerance sites (1/(96*((2 : ℝ)^m)^2))
    let S := Bit ⊕ Bit
    ∃ (R : Paper.Composition.Register) (v : Program (Bit ⊕ R.Wire))
      (q : Program (Wires (Bit ⊕ R.Wire))),
      depth q ≤ 5*Manuscript.depthBound+22 ∧
      Fintype.card R.Wire ≤
        Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*(vas.depthConstant+1)*K^2)^8 *
          (N+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*K) ∧
      GuardedPairExact v q ∧
      let χ := cleanEmbedding Bit R.Wire (LocalSynthesis.ket false)
      let J := branchVectors (S := S) (fun _ => cleanEmbedding (Bit ⊕ R.Wire) Bit χ)
      let T := branchVectors (fun s : S → Bool => cleanEmbedding (Bit ⊕ R.Wire) Bit
        ((if s (.inl 0) && s (.inr 0) then Complex.exp ((θ : ℂ)*Complex.I) else 1) • χ))
      ‖(Manuscript.nativeIsometry q).toContinuousLinearMap.comp J - T‖ ≤ 2*τ := by
  dsimp only
  let N := 2^m
  let budget : ℝ := 1/(96*((2 : ℝ)^m)^2)
  have hn : (N : ℝ) = (2 : ℝ)^m := by norm_num [N]
  have base : (1 : ℝ) ≤ N := by rw [hn]; exact one_le_pow₀ (by norm_num)
  have cube : (96 : ℝ) ≤ ((N : ℝ)+2)^5 := by
    calc
      _ ≤ (3 : ℝ)^5 := by norm_num
      _ ≤ ((N : ℝ)+2)^5 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have inv : budget⁻¹ ≤ ((N : ℝ)+2)^7 := by
    change (1/(96*((2 : ℝ)^m)^2))⁻¹ ≤ _
    rw [← hn, one_div, inv_inv, show (7 : ℕ) = 2+5 by rfl, pow_add]
    calc
      _ ≤ ((N : ℝ)+2)^2 * 96 := by
        rw [mul_comm 96]
        gcongr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left cube (by positivity)
  have pos : 0 < budget := by positivity
  have small : budget < 1 := by
    change 1/(96*((2 : ℝ)^m)^2) < 1
    rw [← hn]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨R,v,hv,dv,wv⟩ := compile_bounded_site vas (phaseBasis θ) N sites 7 b budget pos small inv count
  obtain ⟨q,dq,act,eq⟩ := native_guarded_angle_full v θ _ (Manuscript.synthesisTolerance_bounds sites pos small).1.le hv
  exact ⟨R,v,q,by omega,wv,act,eq⟩

/-- Apply the audited zero-block estimate to a common-layout branch
once its physical clock errors are bounded by their phase-site counts. -/
theorem native_branch_budget {I L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (m sites : ℕ) (clocks : List I) (count : I → ℕ)
    (fits : (clocks.map count).sum ≤ sites)
    (p : I → Program (L ⊕ R))
    (U : I → RegisterKet L ≃ₗᵢ[ℂ] RegisterKet L)
    (T : RegisterKet L →L[ℂ] RegisterKet L)
    (target : ∀ ψ, T ψ = clocks.foldl (fun x i => U i x) ψ)
    (close : ∀ i ψ, ‖asUnitary (p i) (cleanEmbedding L R ψ) -
      cleanEmbedding L R (U i ψ)‖ ≤ (count i : ℝ) *
        (2 * Manuscript.synthesisTolerance sites (1/(96*((2 : ℝ)^m)^2))) * ‖ψ‖) :
    ‖BranchAudit.nativeBlockOperator (clocks.flatMap p) - T‖ ≤ 1/(96*((2 : ℝ)^m)^2) :=
  BranchAudit.native_schedule_block_error p U _ close clocks T target _ (by positivity)
    (branch_tolerance m sites clocks count fits).2.2

end

end DepthReduction.Exact.SmallRegister.NSYError
