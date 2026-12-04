module

public import DepthReduction.Exact.ContinuousIsometry
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Channel error on arbitrary finite operators by rank-one decompositions -/

@[expose] public section

namespace DepthReduction.Exact.ChannelComparison

open Matrix
open scoped Matrix BigOperators
noncomputable section

abbrev Vec (ι : Type) := EuclideanSpace ℂ ι
abbrev Term (ι : Type) := Vec ι × Vec ι

def outer {ι : Type} (u v : Vec ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

def assemble {ι : Type} (xs : List (Term ι)) : Matrix ι ι ℂ :=
  (xs.map fun (u,v) => outer u v).sum

def weight {ι : Type} [Fintype ι] (xs : List (Term ι)) : ℝ :=
  (xs.map fun (u,v) => ‖u‖ * ‖v‖).sum

theorem weight_nonneg {ι : Type} [Fintype ι] (xs : List (Term ι)) : 0 ≤ weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    exact add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ih

/-- Matrix action as a linear map on Euclidean coordinates. -/
def action {ι κ : Type} [Fintype ι] (A : Matrix κ ι ℂ) (u : Vec ι) : Vec κ :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

def channel {ι κ : Type} [Fintype ι] (A : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    Matrix κ κ ℂ := A * X * Aᴴ

private theorem channel_outer {ι κ : Type} [Fintype ι]
    (A : Matrix κ ι ℂ) (u v : Vec ι) :
    channel A (outer u v) = outer (action A u) (action A v) := by
  rw [channel,outer,mul_vecMulVec,vecMulVec_mul]
  change Matrix.vecMulVec (A *ᵥ u.ofLp) (star v.ofLp ᵥ* Aᴴ) =
    Matrix.vecMulVec (A *ᵥ u.ofLp) (star (A *ᵥ v.ofLp))
  rw [Matrix.star_mulVec]

private theorem outer_sub_left {ι : Type} (x y z : Vec ι) :
    outer (x-y) z = outer x z - outer y z := by
  ext i j
  simp [outer,vecMulVec_apply,sub_mul]

private theorem outer_sub_right {ι : Type} (x y z : Vec ι) :
    outer x (y-z) = outer x y - outer x z := by
  ext i j
  simp [outer,vecMulVec_apply,mul_sub]

/-- A rank-one atom contributes two terms to the channel difference. -/
def differenceTerms {ι κ : Type} [Fintype ι] (A B : Matrix κ ι ℂ)
    (xs : List (Term ι)) : List (Term κ) :=
  xs.flatMap fun (u,v) =>
    [(action A u-action B u,action A v),(action B u,action A v-action B v)]

theorem assemble_difference {ι κ : Type} [Fintype ι] (A B : Matrix κ ι ℂ)
    (xs : List (Term ι)) :
    assemble (differenceTerms A B xs) = channel A (assemble xs) - channel B (assemble xs) := by
  induction xs with
  | nil => simp [differenceTerms,assemble,channel]
  | cons x xs ih =>
    rcases x with ⟨u,v⟩
    change assemble (_ :: _ :: differenceTerms A B xs) =
      channel A (outer u v + assemble xs) - channel B (outer u v + assemble xs)
    simp only [assemble,List.map_cons,List.sum_cons] at ⊢
    change outer (action A u-action B u) (action A v) +
      (outer (action B u) (action A v-action B v) + assemble (differenceTerms A B xs)) = _
    rw [outer_sub_left,outer_sub_right,ih]
    rw [← channel_outer,← channel_outer]
    simp only [channel,Matrix.mul_add,Matrix.add_mul]
    abel

theorem weight_difference_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (A B : Matrix κ ι ℂ) (ε : ℝ)
    (ha : ∀ u, ‖action A u‖ = ‖u‖) (hb : ∀ u, ‖action B u‖ = ‖u‖)
    (close : ∀ u, ‖action A u-action B u‖ ≤ ε*‖u‖)
    (xs : List (Term ι)) :
    weight (differenceTerms A B xs) ≤ 2*ε*weight xs := by
  induction xs with
  | nil => simp [weight,differenceTerms]
  | cons x xs ih =>
    rcases x with ⟨u,v⟩
    change ‖action A u-action B u‖*‖action A v‖ +
      (‖action B u‖*‖action A v-action B v‖ + weight (differenceTerms A B xs)) ≤
      2*ε*(‖u‖*‖v‖ + weight xs)
    rw [ha,hb]
    calc
      _ ≤ (ε*‖u‖)*‖v‖+(‖u‖*(ε*‖v‖)+2*ε*weight xs) :=
        add_le_add (mul_le_mul_of_nonneg_right (close u) (norm_nonneg _))
          (add_le_add (mul_le_mul_of_nonneg_left (close v) (norm_nonneg _)) ih)
      _ = _ := by ring

/-- The projective matrix cost is the infimum of the sum of products
of Euclidean norms over finite rank-one decompositions. -/
def projectiveCost {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  sInf {c | ∃ xs : List (Term ι), assemble xs = X ∧ weight xs = c}

theorem costs_bounded {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    BddBelow {c | ∃ xs : List (Term ι), assemble xs = X ∧ weight xs = c} := by
  refine ⟨0,?_⟩
  rintro _ ⟨xs,_,rfl⟩
  exact weight_nonneg xs

theorem exists_decomposition {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    ∃ xs : List (Term ι), assemble xs = X := by
  classical
  let f (j : ι) : Term ι :=
    (WithLp.toLp 2 (fun i => X i j),WithLp.toLp 2 (fun k => if k = j then 1 else 0))
  refine ⟨Finset.univ.toList.map f,?_⟩
  rw [assemble,List.map_map,Finset.sum_map_toList]
  ext i j
  simp [f,outer,vecMulVec_apply,Matrix.sum_apply,mul_ite]

/-- Comparison on arbitrary matrices in the rank-one decomposition
cost. The factor depends only on the common ket error, so the lemma
can be applied at every amplified dimension. -/
theorem projective_channel_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (A B : Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ u, ‖action A u‖ = ‖u‖) (hb : ∀ u, ‖action B u‖ = ‖u‖)
    (close : ∀ u, ‖action A u-action B u‖ ≤ ε*‖u‖) (X : Matrix ι ι ℂ) :
    projectiveCost (channel A X - channel B X) ≤ 2*ε*projectiveCost X := by
  obtain ⟨xs,hxs⟩ := exists_decomposition X
  have ne : {c | ∃ ys : List (Term ι), assemble ys = X ∧ weight ys = c}.Nonempty :=
    ⟨weight xs,xs,hxs,rfl⟩
  by_cases zero : ε = 0
  · subst ε
    have bound := weight_difference_le A B 0 ha hb close xs
    have hc : projectiveCost (channel A X - channel B X) ≤ weight (differenceTerms A B xs) :=
      csInf_le (costs_bounded _) ⟨_,by rw [assemble_difference,hxs],rfl⟩
    simpa using hc.trans bound
  · have pos : 0 < 2*ε := by positivity
    rw [mul_comm (2*ε)]
    apply (div_le_iff₀ pos).mp
    apply le_csInf ne
    rintro _ ⟨ys,hy,rfl⟩
    apply (div_le_iff₀ pos).mpr
    have hc : projectiveCost (channel A X - channel B X) ≤ weight (differenceTerms A B ys) :=
      csInf_le (costs_bounded _) ⟨_,by rw [assemble_difference,hy],rfl⟩
    simpa only [mul_comm (weight ys) (2*ε)] using hc.trans (weight_difference_le A B ε ha hb close ys)

/-- Identity amplification on a finite reference register. -/
def amplify {ι κ ρ : Type} [DecidableEq ρ] (A : Matrix κ ι ℂ) :
    Matrix (κ × ρ) (ι × ρ) ℂ :=
  fun i j => if i.2 = j.2 then A i.1 j.1 else 0

def refSlice {ι ρ : Type} (x : Vec (ι × ρ)) (r : ρ) : Vec ι :=
  WithLp.toLp 2 (fun i => x (i,r))

theorem action_amplify_slice {ι κ ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix κ ι ℂ) (x : Vec (ι × ρ)) (r : ρ) :
    refSlice (action (amplify A) x) r = action A (refSlice x r) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (∑ j : ι × ρ, (if r = j.2 then A i j.1 else 0) * x j) = ∑ j : ι, A i j * x (j,r)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul]

theorem norm_sq_refSlice {ι ρ : Type} [Fintype ι] [Fintype ρ] (x : Vec (ι × ρ)) :
    ‖x‖^2 = ∑ r : ρ, ‖refSlice x r‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,refSlice]
  exact Finset.sum_comm

/-- An isometric ket approximation yields a dimension-independent
channel comparison on every finite reference extension. -/
theorem amplified_projective_channel_le {ι κ ρ : Type}
    [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ u, ‖action A u‖ = ‖u‖) (hb : ∀ u, ‖action B u‖ = ‖u‖)
    (close : ∀ u, ‖action A u-action B u‖ ≤ ε*‖u‖) (X : Matrix (ι × ρ) (ι × ρ) ℂ) :
    projectiveCost (channel (amplify A) X - channel (amplify B) X) ≤ 2*ε*projectiveCost X := by
  have preserve (T : Matrix κ ι ℂ) (h : ∀ u, ‖action T u‖ = ‖u‖) (x : Vec (ι × ρ)) :
      ‖action (amplify T) x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_refSlice,action_amplify_slice,h]
  apply projective_channel_le _ _ ε hε (preserve A ha) (preserve B hb) _ X
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [norm_sq_refSlice,mul_pow,norm_sq_refSlice,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have sub : refSlice (action (amplify A) x-action (amplify B) x) r =
      refSlice (action (amplify A) x) r-refSlice (action (amplify B) x) r := rfl
  rw [sub,action_amplify_slice,action_amplify_slice,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mpr (close _)

/-- A common ket phase cancels exactly in the operator channel. -/
theorem channel_smul_phase {ι κ : Type} [Fintype ι]
    (A : Matrix κ ι ℂ) (z : ℂ) (hz : ‖z‖ = 1) (X : Matrix ι ι ℂ) :
    channel (z • A) X = channel A X := by
  have hc : z * star z = 1 := by
    rw [show star z = (starRingEnd ℂ) z from rfl,Complex.mul_conj,← Complex.sq_norm,hz,one_pow]
    simp
  simp only [channel,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm (star z) z,hc,one_smul]

theorem amplify_smul {ι κ ρ : Type} [DecidableEq ρ] (z : ℂ) (A : Matrix κ ι ℂ) :
    amplify (ρ := ρ) (z • A) = z • amplify A := by
  ext i j
  by_cases h : i.2 = j.2 <;> simp [amplify,h]

/-- Comparison with an ideal channel when the ket approximation is
certified only up to a common unit-modulus phase. -/
theorem amplified_projective_channel_le_of_phase {ι κ ρ : Type}
    [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε) (z : ℂ) (hz : ‖z‖ = 1)
    (ha : ∀ u, ‖action A u‖ = ‖u‖) (hb : ∀ u, ‖action B u‖ = ‖u‖)
    (close : ∀ u, ‖action A u-z • action B u‖ ≤ ε*‖u‖)
    (X : Matrix (ι × ρ) (ι × ρ) ℂ) :
    projectiveCost (channel (amplify A) X - channel (amplify B) X) ≤ 2*ε*projectiveCost X := by
  have act (u : Vec ι) : action (z • B) u = z • action B u := by
    apply WithLp.ofLp_injective 2
    exact Matrix.smul_mulVec _ _ _
  have preserve (u : Vec ι) : ‖action (z • B) u‖ = ‖u‖ := by rw [act,norm_smul,hz,hb,one_mul]
  have h := amplified_projective_channel_le A (z • B) ε hε ha preserve
    (by simpa only [act] using close) X
  rw [amplify_smul,channel_smul_phase _ _ hz] at h
  exact h

theorem trace_outer {ι : Type} [Fintype ι] (C : Matrix ι ι ℂ) (u v : Vec ι) :
    Matrix.trace (C * outer u v) = inner ℂ v (action C u) := by
  rw [outer,mul_vecMulVec,Matrix.trace_vecMulVec,EuclideanSpace.inner_eq_star_dotProduct]
  rfl

/-- A contraction tests a lower bound for the cost via the trace
pairing. This supplies the dual half of a singular-value certificate. -/
theorem trace_contraction_le_cost {ι : Type} [Fintype ι] (C X : Matrix ι ι ℂ)
    (contractive : ∀ u, ‖action C u‖ ≤ ‖u‖) :
    ‖Matrix.trace (C * X)‖ ≤ projectiveCost X := by
  have bound (xs : List (Term ι)) : ‖Matrix.trace (C * assemble xs)‖ ≤ weight xs := by
    induction xs with
    | nil => simp [assemble,weight]
    | cons x xs ih =>
      rcases x with ⟨u,v⟩
      change ‖Matrix.trace (C * (outer u v + assemble xs))‖ ≤ ‖u‖*‖v‖+weight xs
      rw [Matrix.mul_add,Matrix.trace_add,trace_outer]
      apply (norm_add_le _ _).trans
      apply add_le_add _ ih
      rw [mul_comm ‖u‖]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (contractive u) (norm_nonneg _))
  obtain ⟨xs,hxs⟩ := exists_decomposition X
  apply le_csInf (show {c | ∃ ys : List (Term ι), assemble ys = X ∧ weight ys = c}.Nonempty from
    ⟨weight xs,xs,hxs,rfl⟩)
  rintro _ ⟨ys,hy,rfl⟩
  simpa only [hy] using bound ys

/-- A rank-one presentation and a saturating contraction certify the
exact value of the projective cost of a finite matrix. -/
theorem projectiveCost_eq_of_certificate {ι : Type} [Fintype ι] (C : Matrix ι ι ℂ)
    (xs : List (Term ι)) (contractive : ∀ u, ‖action C u‖ ≤ ‖u‖)
    (saturates : ‖Matrix.trace (C * assemble xs)‖ = weight xs) :
    projectiveCost (assemble xs) = weight xs := by
  apply le_antisymm (csInf_le (costs_bounded _) ⟨xs,rfl,rfl⟩)
  rw [← saturates]
  exact trace_contraction_le_cost C _ contractive

end
end DepthReduction.Exact.ChannelComparison
