module

public import DepthReduction.Exact.SmallRegisterPhase
public import DepthReduction.Exact.ControlledPauliBlock

/-! # Phase-insensitive error of paired basis changes -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.ControlledKernelError

noncomputable section

open ContinuousLinearMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- An approximate basis change and its adjoint preserve the phase of
the conjugated kernel. The bound is on the full active operator. -/
theorem conjugation_error (Q U D : V →L[ℂ] V) (z : ℂ) (ε : ℝ)
    (hz : ‖z‖ = 1) (hq : ‖Q‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (close : ‖Q-z • U‖ ≤ ε) :
    ‖(adjoint Q).comp (D.comp Q) - (adjoint U).comp (D.comp U)‖ ≤ 2*ε := by
  let W := z • U
  have hw : ‖W‖ ≤ 1 := by simpa [W,norm_smul,hz] using hu
  have aw : ‖adjoint W‖ ≤ 1 := by rwa [adjoint.norm_map]
  have aq : ‖adjoint Q-adjoint W‖ ≤ ε := by
    rw [← map_sub, adjoint.norm_map]
    exact close
  have unit : star z*z = 1 := by
    rw [mul_comm,show star z = (starRingEnd ℂ) z from rfl,Complex.mul_conj,
      ← Complex.sq_norm,hz,one_pow]
    simp
  have phase : (adjoint W).comp (D.comp W) = (adjoint U).comp (D.comp U) := by
    rw [show adjoint W = star z • adjoint U from map_smulₛₗ adjoint z U]
    change (star z • adjoint U).comp (D.comp (z • U)) = _
    rw [comp_smul,smul_comp,comp_smul,smul_smul,unit,one_smul]
  have split : (adjoint Q).comp (D.comp Q) - (adjoint W).comp (D.comp W) =
      (adjoint Q-adjoint W).comp (D.comp Q) + (adjoint W).comp (D.comp (Q-W)) := by
    ext x
    simp only [comp_apply,sub_apply,add_apply,map_sub]
    abel
  rw [← phase,split]
  have dQ : ‖D.comp Q‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul hd hq (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have dW : ‖D.comp (Q-W)‖ ≤ ‖Q-W‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hd)
  have f : ‖(adjoint Q-adjoint W).comp (D.comp Q)‖ ≤ ε :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) dQ).trans aq)
  have g : ‖(adjoint W).comp (D.comp (Q-W))‖ ≤ ε :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) aw).trans (dW.trans close))
  exact (norm_add_le _ _).trans ((add_le_add f g).trans_eq (two_mul ε).symm)

/-- Budget the paired approximation independently in both embeddings.
The two projective approximation phases may differ. -/
theorem two_embedding_conjugation_error
    (Q U D : Bool → (V →L[ℂ] V)) (z : Bool → ℂ) (ε : ℝ)
    (hz : ∀ b, ‖z b‖ = 1) (hq : ∀ b, ‖Q b‖ ≤ 1)
    (hu : ∀ b, ‖U b‖ ≤ 1) (hd : ∀ b, ‖D b‖ ≤ 1)
    (close : ∀ b, ‖Q b-z b • U b‖ ≤ ε) :
    ∀ b, ‖(adjoint (Q b)).comp ((D b).comp (Q b)) -
      (adjoint (U b)).comp ((D b).comp (U b))‖ ≤ 2*ε :=
  fun b => conjugation_error (Q b) (U b) (D b) (z b) ε (hz b) (hq b) (hu b) (hd b) (close b)

open Circuit
open ControlledPauliBlock (controlledMap)

/-- X on the reference bit. -/
def flipRef : Ket (Fin 1) →ₗ[ℂ] Ket (Fin 1) where
  toFun ψ := fun x => ψ (fun i => !(x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cx : Program (Fin 1 ⊕ Fin 1) :=
  [⟨[.cnot (.inr 0) (.inl 0) (by simp)],by simp⟩]

private theorem cx_action (ψ : Ket (Fin 1 ⊕ Fin 1)) :
    run cx ψ = controlledMap flipRef ψ := by
  funext x
  change ψ (flipTargets (.inr 0) {(.inl 0)} x) = _
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  by_cases h : x (.inr 0)
  · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
    rw [ite_eq_left h]
    apply congrArg ψ
    funext j
    rcases j with i|i
    · have e : i = 0 := Subsingleton.elim _ _
      subst i
      simp [flipTargets,h]
    · simp [flipTargets]
  · change _ = if x (.inr 0) then ψ (Sum.elim (fun i => !(x (.inl i))) (x ∘ Sum.inr)) else ψ x
    rw [ite_eq_right h]
    apply congrArg ψ
    funext j
    simp [flipTargets,h]

/-- Implement the active operator V† X V X by two controlled-X kernels.
The reference is restored on the inactive branch for every basis
change V, regardless of its phase or approximation accuracy. -/
theorem native_phase_pair (v : Program (Fin 1)) :
    ∃ r : Program (Fin 1 ⊕ Fin 1), depth r ≤ 5*depth v+2 ∧
      ∀ ψ, run r ψ = controlledMap
        ((linearRun (Inverse.program v)).comp (flipRef.comp ((linearRun v).comp flipRef))) ψ := by
  obtain ⟨q,d,act⟩ := ControlledPauliBlock.native_controlled_conjugation v cx flipRef cx_action
  refine ⟨cx++q,?_,?_⟩
  · have one : depth cx = 1 := rfl
    rw [show depth (cx++q) = depth cx + depth q from List.length_append]
    omega
  · intro ψ
    rw [run_append,cx_action,act]
    funext x
    let d := x ∘ Sum.inl
    let c := x ∘ Sum.inr
    have sc : Spectator.slice (controlledMap flipRef ψ) c =
        if c 0 then flipRef (Spectator.slice ψ c) else Spectator.slice ψ c := by
      funext y
      change (if c 0 then flipRef (Spectator.slice ψ c) y else Spectator.slice ψ c y) = _
      split <;> rfl
    let op := (linearRun (Inverse.program v)).comp (flipRef.comp (linearRun v))
    change (if c 0 then op (Spectator.slice (controlledMap flipRef ψ) c) d
        else controlledMap flipRef ψ x) =
      (if c 0 then op (flipRef (Spectator.slice ψ c)) d else ψ x)
    rw [sc]
    cases h : c 0
    · have h' : x (.inr 0) = false := h
      simp [controlledMap,h,h']
    · simp [h]

/-- The diagonal basis change can be approximated projectively.
Its ideal paired action is the phase and its inverse on the two
reference states, so the zero-reference block is the required phase. -/
theorem ideal_phase_pair (u : ℂ) (ψ : Ket (Fin 1)) (x : Fin 1 → Bool) :
    (if x 0 then u⁻¹ else 1) *
      (flipRef (fun y => (if y 0 then u else 1) * flipRef ψ y) x) =
    (if x 0 then u⁻¹ else u) * ψ x := by
  change (if x 0 then u⁻¹ else 1) *
      ((if !(x 0) then u else 1) * ψ (fun i => !(!(x i)))) = _
  have cfg : (fun i => !(!(x i))) = x := by funext i; simp
  rw [cfg]
  cases h : x 0 <;> simp [h]

/-- Telescoping a list of contraction kernels charges each active
operator error once. It applies separately in either embedding. -/
theorem kernel_product_error {ι : Type} (sites : List ι)
    (Q U : ι → (V →L[ℂ] V)) (ε : ℝ)
    (hq : ∀ j, ‖Q j‖ ≤ 1) (hu : ∀ j, ‖U j‖ ≤ 1)
    (close : ∀ j, ‖Q j-U j‖ ≤ ε) :
    ‖sites.foldr (fun j t => (Q j).comp t) (ContinuousLinearMap.id ℂ V) -
      sites.foldr (fun j t => (U j).comp t) (ContinuousLinearMap.id ℂ V)‖ ≤ sites.length * ε := by
  let prod (A : ι → V →L[ℂ] V) (is : List ι) :=
    is.foldr (fun j t => (A j).comp t) (ContinuousLinearMap.id ℂ V)
  have contraction (is : List ι) : ‖prod Q is‖ ≤ 1 := by
    induction is with
    | nil =>
      change ‖ContinuousLinearMap.id ℂ V‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | cons j is ih =>
      change ‖(Q j).comp (prod Q is)‖ ≤ 1
      exact (opNorm_comp_le _ _).trans
        ((mul_le_mul (hq j) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  change ‖prod Q sites-prod U sites‖ ≤ _
  induction sites with
  | nil => simp [prod]
  | cons j is ih =>
    change ‖(Q j).comp (prod Q is) - (U j).comp (prod U is)‖ ≤ ↑(is.length+1)*ε
    have split : (Q j).comp (prod Q is) - (U j).comp (prod U is) =
        (Q j-U j).comp (prod Q is) + (U j).comp (prod Q is-prod U is) := by
      ext x
      simp only [comp_apply,sub_apply,add_apply,map_sub]
      abel
    rw [split]
    have h₁ : ‖(Q j-U j).comp (prod Q is)‖ ≤ ε :=
      (opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (contraction is)).trans (close j))
    have h₂ : ‖(U j).comp (prod Q is-prod U is)‖ ≤ ↑is.length * ε :=
      (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu j)).trans ih)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by push_cast; ring))

open scoped InnerProductSpace

/-- Identify the physical inverse used by the paired compiler with the
adjoint used in the operator error estimate. -/
theorem native_inverse_is_adjoint {L : Type} [Fintype L] [DecidableEq L] (p : Program L) :
    (Manuscript.nativeIsometry (Inverse.program p)).toContinuousLinearMap =
      adjoint (Manuscript.nativeIsometry p).toContinuousLinearMap := by
  ext ψ : 1
  apply ext_inner_left ℂ
  intro χ
  rw [ContinuousLinearMap.adjoint_inner_right]
  let I := Manuscript.nativeIsometry p
  let J := Manuscript.nativeIsometry (Inverse.program p)
  change ⟪χ,J ψ⟫_ℂ = ⟪I χ,ψ⟫_ℂ
  have inv : I (J ψ) = ψ := by
    apply J.injective
    have act (q : Program L) (φ : ObliviousAA.RegisterKet L) :
        (Manuscript.nativeIsometry q φ).ofLp = run q φ.ofLp :=
      funext (Manuscript.nativeIsometry_apply q φ)
    ext x
    change (J (I (J ψ))).ofLp x = (J ψ).ofLp x
    simp only [I,J,act,Inverse.cancel]
  rw [← I.inner_map_map χ (J ψ),inv]

end
end DepthReduction.Exact.SmallRegister.ControlledKernelError
