module

public import DepthReduction.Exact.SmallRegister

/-! # Phase alignment for a controlled-unitary block and its reference arm -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister

open Circuit

/-- The zero-control slice of the exact NSY target is the identity.
This exact scalar reference is used for absolute-phase cancellation. -/
theorem controlled_zero {m : ℕ} (U : LocalUnitary m) (ψ : Ket (Fin m ⊕ Unit))
    (x : Fin m → Bool) :
    controlled U ψ (Sum.elim x fun _ => false) = ψ (Sum.elim x fun _ => false) := by
  simp [controlled]

theorem controlled_one {m : ℕ} (U : LocalUnitary m) (ψ : Ket (Fin m ⊕ Unit))
    (x : Fin m → Bool) :
    controlled U ψ (Sum.elim x fun _ => true) =
      U (WithLp.toLp 2 (fun y => ψ (Sum.elim y fun _ => true))) x := by
  rfl

/-- Contracting an adjoint reference arm contributes the conjugate of
its forward diagonal block scalar. -/
theorem adjoint_reference {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (Q : V →L[ℂ] V) (x : V) :
    inner ℂ x (ContinuousLinearMap.adjoint Q x) = star (inner ℂ x (Q x)) := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- Cancelling the phase of a contraction by the adjoint scalar
reference incurs only the sum of the two approximation budgets. -/
theorem phase_cancel_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B U : V) (z a : ℂ) (δ ε : ℝ)
    (hz : ‖z‖ = 1) (ref : ‖a-z‖ ≤ δ) (close : ‖B-z • U‖ ≤ ε)
    (contraction : ‖B‖ ≤ 1) :
    ‖star a • B-U‖ ≤ ε+δ := by
  have unit : star z*z = 1 := by
    rw [mul_comm,show star z = (starRingEnd ℂ) z from rfl,Complex.mul_conj,
      ← Complex.sq_norm,hz,one_pow]
    simp
  have cancel : star z • (z • U) = U := by rw [smul_smul,unit,one_smul]
  have split : star a • B-U = star z • (B-z • U)+(star a-star z) • B := by
    rw [smul_sub,cancel,sub_smul]
    abel
  rw [split]
  calc
    _ ≤ ‖star z • (B-z • U)‖+‖(star a-star z) • B‖ := norm_add_le _ _
    _ ≤ ε+δ := by
      rw [norm_smul,norm_smul,norm_star,hz,one_mul,← star_sub,norm_star]
      apply add_le_add close
      exact (mul_le_of_le_one_right (norm_nonneg _) contraction).trans ref

/-- If the control-zero reference ket is preserved to error `δ` up
to the same phase as the data block, using its adjoint diagonal
amplitude removes that phase with error at most `ε+δ`. Leakage is
included in the reference-arm ket hypothesis. -/
theorem phase_cancel_adjoint {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Q : H →L[ℂ] H) (x : H) (unit : ‖x‖ = 1)
    (B U : V) (z : ℂ) (δ ε : ℝ)
    (hz : ‖z‖ = 1) (ref : ‖Q x-z • x‖ ≤ δ)
    (close : ‖B-z • U‖ ≤ ε) (contraction : ‖B‖ ≤ 1) :
    ‖inner ℂ x (ContinuousLinearMap.adjoint Q x) • B-U‖ ≤ ε+δ := by
  rw [adjoint_reference]
  apply phase_cancel_bound B U z _ δ ε hz _ close contraction
  have self : inner ℂ x x = 1 := by rw [inner_self_eq_norm_sq_to_K,unit]; simp
  have difference : inner ℂ x (Q x-z • x) = inner ℂ x (Q x)-z := by
    rw [inner_sub_right,inner_smul_right,self,mul_one]
  rw [← difference]
  calc
    _ ≤ ‖x‖*‖Q x-z • x‖ := norm_inner_le_norm _ _
    _ ≤ _ := by simpa [unit] using ref


/-- Run the data arm and its scalar reference on disjoint registers. At
zero work the resulting data block is multiplied by the reference
amplitude, even if the reference circuit has leakage. -/
theorem native_reference_product {L A S : Type}
    [DecidableEq L] [DecidableEq A] [DecidableEq S] [Fintype A]
    (dataArm : Program (L ⊕ A)) (refArm : Program S) (refInput : Ket S)
    (ψ : Ket L) (x : L → Bool) (refOutput : S → Bool) :
    run (parallel dataArm refArm) (tensor (cleanInput ψ) refInput)
        (Sum.elim (Sum.elim x (fun _ => false)) refOutput) =
      run refArm refInput refOutput * run dataArm (cleanInput ψ)
        (Sum.elim x (fun _ => false)) := by
  rw [parallel_run]
  exact mul_comm _ _

/-- Instantiate the one-qubit finite-basis certificate at the allocated
site tolerance. The gate budget is polynomial in the logarithm of the
size parameter, and the approximation retains its explicit phase. -/
theorem one_qubit_site_approximation (sk : SolovayKitaevOne) (U : LocalUnitary 1)
    (N sites a b : ℕ) (ε : ℝ) (hp : 0 < ε) (hs : ε < 1)
    (inv : ε⁻¹ ≤ ((N : ℝ)+2)^a) (count : (sites : ℝ)+1 ≤ ((N : ℝ)+2)^b) :
    ∃ (p : Program (Fin 1)) (z : ℂ), ‖z‖ = 1 ∧ FanoutExpansion.OrdinaryProgram p ∧
      (p.map fun l => l.gates.length).sum ≤
        sk.scale * (((2*(a+b+1)+2)*(N+2).log2)^sk.exponent) ∧
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap -
        z • U.toLinearIsometry.toContinuousLinearMap‖ ≤ Manuscript.synthesisTolerance sites ε := by
  obtain ⟨pos,lt,_⟩ := Manuscript.synthesisTolerance_bounds sites hp hs
  obtain ⟨p,z,hz,ordinary,gates,err⟩ := sk.approximate U _ pos lt
  have prec := Manuscript.synthesisPrecision_log_bound N (a+b+1) pos
    (Manuscript.synthesisTolerance_inv_bound N sites a b hp inv count)
  exact ⟨p,z,hz,ordinary,gates.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _)),err⟩

end DepthReduction.Exact.SmallRegister
