module

public import DepthReduction.Exact.CleanCompression
public import DepthReduction.Exact.SuppliedFamilies

/-! # Compile the online use of a resource before attaching its preparation -/

@[expose] public section

namespace DepthReduction.Exact.SuppliedCompression

open Circuit NativeBank Manuscript.Assembly

/-- Compile while treating the supplied resource as input. Then attach its
preparer and inverse. The source depth for the second compression is at
most the first compiler's depth plus five times the preparation depth. -/
theorem isolate {L : Type} [Fintype L] [DecidableEq L]
    (R S : Paper.Composition.Register) (ρ : Ket R.Wire)
    (p : Program (L ⊕ R.Wire)) (q : Program (R.Wire ⊕ S.Wire))
    (F : Ket L → Ket L) (M D : ℕ)
    (width : Fintype.card (L ⊕ R.Wire) ≤ M) (dep : depth p ≤ D)
    (prep : run q (basis (fun _ => false)) = tensor ρ (basis (fun _ => false)))
    (act : ∀ ψ, run p (tensor ψ ρ) = tensor (F ψ) ρ) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out F ∧ depth out ≤ Manuscript.depthBound + 5 * depth q ∧
      Fintype.card (L ⊕ a.Wire) ≤
        mainPolynomial M D * (2*M+2)^(mainExponent * (D+1)^2) + Fintype.card S.Wire := by
  let W := L ⊕ R.Wire
  let E : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
  let e : W ≃ W ⊕ Empty := (Equiv.sumEmpty W Empty).symm
  let p' := p.map (Layer.rename e.toEmbedding)
  have carry (ψ : Ket W) : relabel e ψ = cleanInput (A := Empty) ψ := by
    funext x
    rw [show cleanInput ψ x = ψ (x ∘ Sum.inl) from ite_eq_left (fun j => j.elim)]
    rfl
  have dp' : depth p' ≤ D := by simpa [p',depth] using dep
  have wp' : Fintype.card (W ⊕ E.Wire) ≤ M := (Fintype.card_congr e.symm).le.trans width
  have ep' (ψ : Ket W) : run p' (cleanInput (A := E.Wire) ψ) = cleanInput (run p ψ) := by
    rw [← carry, ← carry]
    exact rename_run e p ψ
  obtain ⟨B,u,⟨z,hz,eu⟩,du,wu⟩ :=
    CleanCompression.compress_native E p' (run p) _ _ wp' dp' ep'
  let H := Equiv.sumAssoc L R.Wire B.Wire
  let u' := u.map (Layer.rename H.toEmbedding)
  let σ : Ket (R.Wire ⊕ B.Wire) := tensor ρ (basis (fun _ => false))
  have pack (ψ : Ket L) : relabel H (cleanInput (A := B.Wire) (tensor ψ ρ)) = tensor ψ σ := by
    rw [clean_tensor]
    funext v
    exact mul_assoc _ _ _
  have act' (ψ : Ket L) : run u' (tensor ψ σ) = tensor (z • F ψ) σ := by
    dsimp only [u']
    rw [← pack ψ, rename_run, eu, act]
    change z • relabel H (cleanInput (A := B.Wire) (tensor (F ψ) ρ)) = _
    rw [pack]
    funext v
    exact (mul_assoc _ _ _).symm
  let layout : (R.Wire ⊕ S.Wire) ⊕ B.Wire ≃ (R.Wire ⊕ B.Wire) ⊕ S.Wire :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  let v := (parallel q ([] : Program B.Wire)).map (Layer.rename layout.toEmbedding)
  have dv : depth v = depth q := (List.length_map _).trans ((parallel_depth _ _).trans (max_zero _))
  have prep' : run v (basis (fun _ => false)) = tensor σ (basis (fun _ => false)) := by
    have initial : relabel layout (tensor (basis (fun _ => false)) (basis (fun _ => false))) =
        basis (fun _ => false) := by
      rw [ParallelKetFamilies.tensor_zero_basis, ParallelKetFamilies.relabel_zero_basis]
    dsimp only [v]
    rw [← initial,rename_run,parallel_run,run_nil,prep]
    funext x
    simp only [relabel,tensor,σ]
    rw [mul_right_comm]
    rfl
  obtain ⟨out,dout,eout⟩ := RadixNode.prepare_use_erase u' v σ (fun ψ => z • F ψ) prep' act'
  let a := (R.sum B).sum S
  refine ⟨a,out,⟨z,hz,fun ψ => ?_⟩,?_,?_⟩
  · rw [clean_tensor, clean_tensor, eout]
    funext x
    exact mul_assoc _ _ _
  · rw [dout,dv]
    exact Nat.add_le_add_right ((List.length_map _).le.trans du) _
  · change Fintype.card (L ⊕ ((R.Wire ⊕ B.Wire) ⊕ S.Wire)) ≤ _
    simp only [W, Fintype.card_sum, Nat.add_assoc] at wu ⊢
    simpa only [Nat.add_assoc] using Nat.add_le_add_right wu (Fintype.card S.Wire)

/-- Cancel the compiler phase by running the inverse on a separate
zero input, when zero is a fixed point of the intended operation. -/
theorem exact_at_zero {L : Type} [Fintype L] [DecidableEq L]
    (A : Paper.Composition.Register) (p : Program (L ⊕ A.Wire))
    (F : Ket L → Ket L) (hp : Clean p F)
    (fixed : F (basis (fun _ => false)) = basis (fun _ => false)) :
    ∃ (q : Program (L ⊕ (A.Wire ⊕ (L ⊕ A.Wire)))),
      depth q ≤ 4 * depth p ∧ ∀ ψ, run q (cleanInput ψ) = cleanInput (F ψ) := by
  obtain ⟨z,hz,h⟩ := hp
  have nz : z ≠ 0 := by
    intro e
    simp [e] at hz
  let θ : Ket (L ⊕ A.Wire) := basis (fun _ => false)
  have zero : cleanInput (A := A.Wire) (basis (fun _ : L => false)) = θ := by
    rw [clean_tensor, ParallelKetFamilies.tensor_zero_basis]
  have p_zero : run p θ = z • θ := by rw [← zero, h, fixed]
  have inv_zero : run (Inverse.program p) θ = z⁻¹ • θ := by
    have e := Inverse.cancel p θ
    rw [p_zero, ← linearRun_apply, map_smul, linearRun_apply] at e
    calc
      _ = (z⁻¹ * z) • run (Inverse.program p) θ := by rw [inv_mul_cancel₀ nz, one_smul]
      _ = z⁻¹ • θ := by rw [← smul_smul, e]
  let E := Equiv.sumAssoc L A.Wire (L ⊕ A.Wire)
  let q := (parallel p (Inverse.program p)).map (Layer.rename E.toEmbedding)
  refine ⟨q,?_,fun ψ => ?_⟩
  · have d : depth q = max (depth p) (depth (Inverse.program p)) :=
      (List.length_map _).trans (parallel_depth _ _)
    rw [d, Inverse.depth_program, max_eq_right (by omega)]
  · have pack (φ : Ket L) :
        relabel E (tensor (cleanInput (A := A.Wire) φ) θ) = cleanInput φ := by
      rw [clean_tensor, clean_tensor, ← ParallelKetFamilies.tensor_zero_basis]
      funext v
      exact mul_assoc _ _ _
    dsimp only [q]
    rw [← pack ψ, rename_run, parallel_run, h, inv_zero, ← pack (F ψ)]
    apply congrArg (relabel E)
    funext x
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ nz, one_mul]


end DepthReduction.Exact.SuppliedCompression
