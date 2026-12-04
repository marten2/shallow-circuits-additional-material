module

public import DepthReduction.Exact.ChannelComparison
public import Mathlib.Analysis.Matrix.PosDef
public import DepthReduction.Manuscript.ApproxCompilation

/-! # Singular-value identification of the finite operator cost -/

@[expose] public section

namespace DepthReduction.Exact.ChannelComparison

open Matrix
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem action_mul (X Y : Matrix ι ι ℂ) (v : Vec ι) :
    action (X*Y) v = action X (action Y v) := by
  apply WithLp.ofLp_injective 2
  exact (mulVec_mulVec _ _ _).symm

theorem action_inner (X : Matrix ι ι ℂ) (u v : Vec ι) :
    inner ℂ (action X u) (action X v) = inner ℂ u (action (Xᴴ*X) v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  change (X *ᵥ v.ofLp) ⬝ᵥ star (X *ᵥ u.ofLp) = ((Xᴴ*X) *ᵥ v.ofLp) ⬝ᵥ star u.ofLp
  rw [star_mulVec,dotProduct_comm (X *ᵥ v.ofLp),← dotProduct_mulVec,mulVec_mulVec,dotProduct_comm]

theorem action_outer (u v x : Vec ι) : action (outer u v) x = inner ℂ v x • u := by
  apply WithLp.ofLp_injective 2
  change vecMulVec u.ofLp (star v.ofLp) *ᵥ x.ofLp = _ • u.ofLp
  rw [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  funext i
  exact mul_comm _ _

theorem action_matrix_sum {J : Type} (s : Finset J) (f : J → Matrix ι ι ℂ) (v : Vec ι) :
    action (∑ j ∈ s, f j) v = ∑ j ∈ s, action (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective 2; simp [action]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]
    apply WithLp.ofLp_injective 2
    exact add_mulVec _ _ _

theorem action_add_input (X : Matrix ι ι ℂ) (u v : Vec ι) :
    action X (u+v) = action X u + action X v := by
  apply WithLp.ofLp_injective 2
  exact mulVec_add _ _ _

theorem action_smul_input (X : Matrix ι ι ℂ) (a : ℂ) (v : Vec ι) :
    action X (a • v) = a • action X v := by
  apply WithLp.ofLp_injective 2
  exact mulVec_smul _ _ _

theorem action_input_sum {J : Type} (X : Matrix ι ι ℂ) (s : Finset J) (f : J → Vec ι) :
    action X (∑ j ∈ s, f j) = ∑ j ∈ s, action X (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective 2; simp [action]
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,action_add_input,ih]

theorem eq_of_action_eq {X Y : Matrix ι ι ℂ} (h : ∀ v, action X v = action Y v) : X = Y := by
  ext i j
  have eq := congrArg (fun v : Vec ι => v i) (h (WithLp.toLp 2 (Pi.single j 1)))
  change (X *ᵥ Pi.single j 1) i = (Y *ᵥ Pi.single j 1) i at eq
  rw [mulVec_single_one,mulVec_single_one] at eq
  exact eq

/-- Trace norm as the sum of the singular values of a square complex
matrix, defined using the positive Gram matrix. -/
def traceNorm (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).1.eigenvalues i)

/-- The positive Gram matrix supplies a rank-one decomposition and a
saturating contraction, identifying the two trace-norm formulations. -/
theorem projectiveCost_eq_traceNorm (X : Matrix ι ι ℂ) :
    projectiveCost X = traceNorm X := by
  classical
  let gram := Matrix.posSemidef_conjTranspose_mul_self X
  let v := gram.1.eigenvectorBasis
  let u (i : ι) := action X (v i)
  let σ (i : ι) := ‖u i‖
  let t (i : ι) := ((σ i : ℝ) : ℂ)⁻¹ • u i
  have orth (i j : ι) : inner ℂ (v i) (v j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp v.orthonormal) i j
  have ev (i : ι) : action (Xᴴ*X) (v i) = (gram.1.eigenvalues i : ℂ) • v i := by
    apply WithLp.ofLp_injective 2
    exact gram.1.mulVec_eigenvectorBasis i
  have uq (i j : ι) : inner ℂ (u i) (u j) = (gram.1.eigenvalues j : ℂ) * (if i = j then 1 else 0) := by
    change inner ℂ (action X (v i)) (action X (v j)) = _
    rw [action_inner,ev,inner_smul_right,orth]
  have sing (i : ι) : σ i = Real.sqrt (gram.1.eigenvalues i) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (gram.eigenvalues_nonneg i)]
    calc
      _ = (inner ℂ (u i) (u i)).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = _ := by rw [uq,ite_eq_left rfl,mul_one,Complex.ofReal_re]
  let J := {i : ι // σ i ≠ 0}
  let _ : Fintype J := Fintype.ofFinite J
  have orth_t : Orthonormal ℂ (fun j : J => t j.val) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hpos : 0 < σ i.val := lt_of_le_of_ne (norm_nonneg _) i.property.symm
      have ht : ‖t i.val‖ = 1 := by
        change ‖((σ i.val : ℝ) : ℂ)⁻¹ • u i.val‖ = _
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hpos.le]
        exact inv_mul_cancel₀ i.property
      rw [inner_self_eq_norm_sq_to_K,ht]
      norm_num
    · rw [ite_eq_right h]
      have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
      change inner ℂ (((σ i.val : ℝ) : ℂ)⁻¹ • u i.val) (((σ j.val : ℝ) : ℂ)⁻¹ • u j.val) = 0
      rw [inner_smul_left,inner_smul_right,uq,ite_eq_right ne]
      simp
  let f (i : ι) : Term ι := (u i,v i)
  let xs := Finset.univ.toList.map f
  have decomp : assemble xs = X := by
    apply eq_of_action_eq
    intro x
    change action ((Finset.univ.toList.map f |>.map (fun (u,v) => outer u v)).sum) x = _
    rw [List.map_map,Finset.sum_map_toList,action_matrix_sum]
    change (∑ i, action (outer (u i) (v i)) x) = _
    simp only [action_outer]
    conv_rhs => rw [← v.sum_repr' x,action_input_sum]
    simp only [action_smul_input,u]
  let C := ∑ i, outer (v i) (t i)
  have coeff (x : Vec ι) (i : ι) : inner ℂ (v i) (action C x) = inner ℂ (t i) x := by
    change inner ℂ (v i) (action (∑ i, outer (v i) (t i)) x) = _
    rw [action_matrix_sum,inner_sum]
    simp only [action_outer,inner_smul_right,orth,mul_ite,mul_one,mul_zero]
    simp
  have contractive (x : Vec ι) : ‖action C x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← v.sum_sq_norm_inner_right (action C x)]
    simp_rw [coeff]
    have bessel := orth_t.sum_inner_products_le x (s := Finset.univ)
    have filter_eq :
        (∑ i ∈ (Finset.univ.filter (fun i => σ i ≠ 0)), ‖inner ℂ (t i) x‖^2) =
          ∑ i : J, ‖inner ℂ (t i.val) x‖^2 :=
      Finset.sum_subtype _ (fun i => by simp [J]) _
    rw [← filter_eq] at bessel
    rw [Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => by
      have h0 : σ i = 0 := by simpa using hi
      simp [t,h0])] at bessel
    exact bessel
  have pairing (i : ι) : inner ℂ (t i) (u i) = (σ i : ℂ) := by
    by_cases h0 : σ i = 0
    · simp [t,h0]
    · change inner ℂ (((σ i : ℝ) : ℂ)⁻¹ • u i) (u i) = _
      rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
      change (starRingEnd ℂ) ((σ i : ℂ)⁻¹) * (σ i : ℂ)^2 = (σ i : ℂ)
      rw [map_inv₀,Complex.conj_ofReal]
      have hn : (σ i : ℂ) ≠ 0 := by exact_mod_cast h0
      field_simp
  have w : weight xs = ∑ i, σ i := by
    change (List.map (fun x : Term ι => ‖x.1‖*‖x.2‖) xs).sum = _
    rw [show xs = Finset.univ.toList.map f from rfl,List.map_map,Finset.sum_map_toList]
    simp [f,σ,v.norm_eq_one]
  have tr : Matrix.trace (C * assemble xs) = ∑ i, (σ i : ℂ) := by
    change Matrix.trace (C * ((Finset.univ.toList.map f |>.map (fun (u,v) => outer u v)).sum)) = _
    rw [List.map_map,Finset.sum_map_toList,Finset.mul_sum,Matrix.trace_sum]
    change (∑ i, Matrix.trace (C * outer (u i) (v i))) = _
    simp only [trace_outer,coeff,pairing]
  have opt : ‖Matrix.trace (C * assemble xs)‖ = weight xs := by
    rw [tr,w,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  conv_lhs => rw [← decomp,projectiveCost_eq_of_certificate C xs contractive opt,w]
  exact Finset.sum_congr rfl fun i _ => sing i

/-- Trace-norm estimate on every input operator at every finite
reference dimension, including non-Hermitian inputs. -/
theorem amplified_traceNorm_le_of_phase {κ ρ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : ∀ u, ‖action A u‖ = ‖u‖) (hb : ∀ u, ‖action B u‖ = ‖u‖)
    (close : ∀ u, ‖action A u-z • action B u‖ ≤ ε*‖u‖)
    (X : Matrix (ι × ρ) (ι × ρ) ℂ) :
    traceNorm (channel (amplify A) X - channel (amplify B) X) ≤ 2*ε*traceNorm X := by
  simpa only [projectiveCost_eq_traceNorm] using
    amplified_projective_channel_le_of_phase A B ε hε z hz ha hb close X

/-- Matrix of an isometry between the standard Euclidean bases. -/
def isometryMatrix {κ : Type} [Fintype κ] (I : Vec ι →ₗᵢ[ℂ] Vec κ) : Matrix κ ι ℂ :=
  fun i j => I (EuclideanSpace.single j 1) i

theorem action_isometryMatrix {κ : Type} [Fintype κ]
    (I : Vec ι →ₗᵢ[ℂ] Vec κ) (v : Vec ι) :
    action (isometryMatrix I) v = I v := by
  apply WithLp.ofLp_injective 2
  funext i
  have rep := (EuclideanSpace.basisFun ι ℂ).sum_repr v
  have eq := congrArg (fun x : Vec ι => I x i) rep
  rw [map_sum] at eq
  change (∑ j, I ((EuclideanSpace.basisFun ι ℂ).repr v j • EuclideanSpace.basisFun ι ℂ j)) i =
    I v i at eq
  simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] at eq
  change (∑ j, I (EuclideanSpace.single j 1) i * v j) = _
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,mul_comm] using eq

open Circuit Manuscript ObliviousAA in
/-- The compiler's ApproxOn certificate bounds the encoded output
channel on every finite reference extension. The output register here
includes all work wires. -/
theorem approxOn_traceNorm {L W ρ : Type} [Fintype L] [Fintype W] [Fintype ρ]
    [DecidableEq L] [DecidableEq W] [DecidableEq ρ]
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) (p : Program W)
    (U : RegisterKet L →ₗᵢ[ℂ] RegisterKet L) (ε : ℝ)
    (h : ApproxOn J p U.toContinuousLinearMap ε)
    (X : Matrix ((L → Bool) × ρ) ((L → Bool) × ρ) ℂ) :
    traceNorm (channel (amplify (isometryMatrix ((nativeIsometry p).comp J))) X -
      channel (amplify (isometryMatrix (J.comp U))) X) ≤ 2*ε*traceNorm X := by
  obtain ⟨z,hz,hε⟩ := h
  have he : 0 ≤ ε := (norm_nonneg _).trans hε
  apply amplified_traceNorm_le_of_phase _ _ ε he z hz
  · intro v
    rw [action_isometryMatrix]
    exact ((nativeIsometry p).comp J).norm_map v
  · intro v
    rw [action_isometryMatrix]
    exact (J.comp U).norm_map v
  · intro v
    rw [action_isometryMatrix,action_isometryMatrix]
    let diff := (nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap -
      z • J.toContinuousLinearMap.comp U.toContinuousLinearMap
    exact (diff.le_opNorm v).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

end
end DepthReduction.Exact.ChannelComparison
