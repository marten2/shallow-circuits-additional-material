module

public import DepthReduction.Manuscript.Vasconcelos
public import DepthReduction.Manuscript.Consequences

/-! # Exact compression after an operator-norm synthesis estimate -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Assembly
open Exact.ObliviousAA (RegisterKet cleanEmbedding cleanEmbedding_apply)
open scoped Nat

noncomputable section

variable {L W : Type} [Fintype L] [Fintype W] [DecidableEq L] [DecidableEq W]

/-- Approximation on an isometrically encoded logical input, measured
on the entire physical output. -/
def ApproxOn (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) (p : Program W)
    (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap
    - z • J.toContinuousLinearMap.comp U‖ ≤ ε

theorem cleanApprox_iff_approxOn {A : Type} [Fintype A] [DecidableEq A]
    (p : Program (L ⊕ A)) (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ) :
    CleanApprox p U ε ↔ ApproxOn (cleanEmbedding L A) p U ε := Iff.rfl

/-- Successive modules can reuse one workspace. The error accounts for
the component that has left the encoded subspace before the next module. -/
theorem ApproxOn.append
    {J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W} {p q : Program W}
    {U V : RegisterKet L →L[ℂ] RegisterKet L} {ε δ : ℝ}
    (hp : ApproxOn J p U ε) (hq : ApproxOn J q V δ)
    (Ucontract : ∀ ψ, ‖U ψ‖ ≤ ‖ψ‖) :
    ApproxOn J (p ++ q) (V.comp U) (ε+δ) := by
  obtain ⟨z,hz,ep⟩ := hp
  obtain ⟨t,ht,eq⟩ := hq
  have en : 0 ≤ ε := (norm_nonneg _).trans ep
  have dn : 0 ≤ δ := (norm_nonneg _).trans eq
  let E := (nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap
    - z • J.toContinuousLinearMap.comp U
  let F := (nativeIsometry q).toContinuousLinearMap.comp J.toContinuousLinearMap
    - t • J.toContinuousLinearMap.comp V
  refine ⟨z*t,by simp [hz,ht],?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg en dn)
  intro ψ
  let a := nativeIsometry p (J ψ)
  let b := J (U ψ)
  let c := J (V (U ψ))
  let Q := nativeIsometry q
  have compiled : nativeIsometry (p ++ q) (J ψ) = Q a := by
    ext x
    simp only [nativeIsometry_apply,Q,a]
    rw [run_append]
    apply congrArg (fun η => run q η x)
    funext j
    exact (nativeIsometry_apply p (J ψ) j).symm
  have split : Q a - (z*t) • c = Q (a - z • b) + z • (Q b - t • c) := by
    rw [map_sub,map_smul,smul_sub,smul_smul]
    abel
  change ‖nativeIsometry (p ++ q) (J ψ) - (z*t) • c‖ ≤ _
  rw [compiled,split]
  calc
    _ ≤ ‖Q (a-z • b)‖ + ‖z • (Q b-t • c)‖ := norm_add_le _ _
    _ = ‖E ψ‖ + ‖F (U ψ)‖ := by rw [Q.norm_map,norm_smul,hz,one_mul]; rfl
    _ ≤ ε*‖ψ‖ + δ*‖U ψ‖ := add_le_add
      ((E.le_opNorm ψ).trans (mul_le_mul_of_nonneg_right ep (norm_nonneg _)))
      ((F.le_opNorm (U ψ)).trans (mul_le_mul_of_nonneg_right eq (norm_nonneg _)))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Ucontract ψ) dn)

/-- A schedule of approximate blocks sharing a common clean encoding. -/
structure ApproxBlock (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W) where
  program : Program W
  ideal : RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  error : ℝ
  approximate : ApproxOn J program ideal.toContinuousLinearMap error

def ApproxBlock.idealRun {J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W} :
    List (ApproxBlock J) → RegisterKet L →ₗᵢ[ℂ] RegisterKet L
  | [] => LinearIsometry.id
  | b :: bs => (idealRun bs).comp b.ideal

theorem ApproxBlock.schedule {J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W}
    (bs : List (ApproxBlock J)) :
    ApproxOn J (bs.flatMap ApproxBlock.program) (idealRun bs).toContinuousLinearMap
      (bs.map ApproxBlock.error).sum ∧
    depth (bs.flatMap ApproxBlock.program) = (bs.map (fun b => depth b.program)).sum := by
  induction bs with
  | nil =>
    refine ⟨⟨1,by simp,?_⟩,rfl⟩
    simp only [List.flatMap_nil,List.map_nil,List.sum_nil,one_smul,norm_le_zero_iff]
    apply sub_eq_zero.mpr
    ext x v
    simp [nativeIsometry_apply,idealRun,run_nil]
  | cons b bs ih =>
    constructor
    · simp only [List.flatMap_cons,idealRun,List.map_cons,List.sum_cons]
      have h := ApproxOn.append b.approximate ih.1 (fun x => le_of_eq (b.ideal.norm_map x))
      exact h
    · simpa only [List.flatMap_cons,depth,List.length_append,List.map_cons,List.sum_cons]
        using congrArg (b.program.length + ·) ih.2

theorem ApproxOn.after_exact {A : Type} [Fintype A] [DecidableEq A]
    {J : RegisterKet L →ₗᵢ[ℂ] RegisterKet W} {p : Program W} {q : Program (W ⊕ A)}
    {U : RegisterKet L →L[ℂ] RegisterKet L} {ε : ℝ}
    (h : ApproxOn J p U ε) (exactly : Clean q (run p)) :
    ApproxOn ((cleanEmbedding W A).comp J) q U ε := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨t,ht,eq⟩ := exactly
  let K := cleanEmbedding W A
  let E := (nativeIsometry p).toContinuousLinearMap.comp J.toContinuousLinearMap
    - z • J.toContinuousLinearMap.comp U
  have carry (x : RegisterKet W) : nativeIsometry q (K x) = t • K (nativeIsometry p x) := by
    have embed : (K x).ofLp = cleanInput x.ofLp := funext (cleanEmbedding_apply x)
    ext v
    simpa only [nativeIsometry_apply, embed, K, cleanEmbedding_apply,PiLp.smul_apply,Pi.smul_apply]
      using congrFun (eq x.ofLp) v
  refine ⟨t*z,by simp [hz,ht],?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro x
  change ‖nativeIsometry q (K (J x)) - (t*z) • K (J (U x))‖ ≤ ε*‖x‖
  rw [carry,← smul_smul,← smul_sub,← map_smul,← map_sub,norm_smul,K.norm_map,ht,one_mul]
  exact (E.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The shallow bound after a bounded-arity synthesis has provided the
specified source depth and the full-register approximation estimate. -/
theorem approx_shallow_after_synthesis {n K : ℕ}
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet (Fin n)) (p : Program (Fin n))
    (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ)
    (synth : ApproxOn J p U ε)
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    ∃ (a : Paper.Composition.Register) (q : Program (Fin n ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U ε ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤
        widthConstant*K^8*(n+2)^(16+ordinaryExponent*K) := by
  obtain ⟨a,q,h,d,w⟩ := shallow_ordinary p ord shallow
  exact ⟨a,q,synth.after_exact h,d,w⟩

/-- Both NC resource envelopes after arbitrary gates have been synthesized
into a bounded-arity native source. The error stays unchanged. -/
theorem approx_nc_after_synthesis {n : ℕ}
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet (Fin n)) (p : Program (Fin n))
    (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ)
    (synth : ApproxOn J p U ε) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (∃ (a : Paper.Composition.Register) (q : Program (Fin n ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U ε ∧
      depth q ≤ (p.length ⌈/⌉ (n+2).log2.sqrt)*depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ widthConstant*4^8*(n+2)^(16+ordinaryExponent*4)) ∧
    (∃ (a : Paper.Composition.Register) (q : Program (Fin n ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U ε ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ ordinaryPolynomial n p.length *
        2^(ordinaryExponent*(p.length+1)^2)) := by
  obtain ⟨a,q,h,d,w⟩ := serial_chunking_polynomial p ord
  obtain ⟨b,r,h',d',w'⟩ := main.1 n p ord
  exact ⟨⟨a,q,synth.after_exact h,d,w⟩,⟨b,r,synth.after_exact h',d',w'⟩⟩

/-- The final constant-T-depth compression in the approximate collapse.
The premise records the complete synthesized source and its error. -/
theorem approx_const_t_after_synthesis {n d : ℕ}
    (J : RegisterKet L →ₗᵢ[ℂ] RegisterKet (Fin n)) (S : Source n)
    (U : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ)
    (synth : ApproxOn J S.program U ε) (td : S.tDepth ≤ d) :
    ∃ (a : Paper.Composition.Register) (q : Program (Fin n ⊕ a.Wire)),
      ApproxOn ((cleanEmbedding (Fin n) a.Wire).comp J) q U ε ∧
      depth q ≤ depthBound ∧
      Fintype.card (Fin n ⊕ a.Wire) ≤ mainPolynomial n d * (2*n+2)^(mainExponent*(d+1)^2) := by
  obtain ⟨a,q,h,t,w⟩ := const_t_fanout S td
  exact ⟨a,q,synth.after_exact h,t,w⟩

end
end DepthReduction.Manuscript
