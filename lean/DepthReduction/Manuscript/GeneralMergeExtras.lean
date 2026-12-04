module

public import DepthReduction.Manuscript.GeneralMerge
public import DepthReduction.Manuscript.PairPrograms
public import DepthReduction.NativeNorm

/-! # Transcript normalization and isolated-pair correction -/

@[expose] public section

namespace DepthReduction.Manuscript.Pair.PairData

open Circuit Bank Slots Kernels

noncomputable section

variable (P : PairData)

private theorem prepared_mass : mass P.prepared = 1 := by
  rw [← mass_cleanInput (A := P.Scratch), ← P.prep_exact, mass_run,mass_basis]

private def referenceLayout {W A R : Type} (e : W ≃ A ⊕ R) (E : Type) :
    W ⊕ E ≃ (A ⊕ E) ⊕ R :=
  (Equiv.sumCongr e (Equiv.refl E)).trans ((Equiv.sumAssoc A R E).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm R E)).trans (Equiv.sumAssoc A E R).symm))

private theorem mass_reindex {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (e : W ≃ V) (ψ : Ket W) : mass (fun y : V → Bool => ψ (y ∘ e)) = mass ψ :=
  Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl Bool)) (fun x => Complex.normSq (ψ x))

private theorem phase_mass (b : Bool) : Complex.normSq (phase b) = 1 := by
  cases b <;> simp [phase]

private theorem action_mass {W : Type} [Fintype W] [DecidableEq W] (p : Poly W) (ψ : Ket W) :
    mass (NativeBank.action p ψ) = mass ψ := by
  simp [mass,action_eq_phaseOp,phaseOp,Complex.normSq_mul,phase_mass]

private theorem frame_mass {W : Type} [Fintype W] [DecidableEq W] (f : Frame W) (ψ : Ket W) :
    mass (f.act ψ) = mass ψ := by
  simp only [mass,Frame.act_apply,Complex.normSq_mul,phase_mass,one_mul]
  exact Equiv.sum_comp ((xorShift_involutive f.x).toPerm _) (fun x => Complex.normSq (ψ x))

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem attach_mass (ψ : Ket (P.Y ⊕ E)) :
    mass (P.attach ψ P.prepared) = mass ψ := by
  let e := referenceLayout P.dataSplit E
  have eq : P.attach ψ P.prepared = fun x => tensor ψ P.prepared (x ∘ e.symm) := by
    funext x
    unfold attach tensor
    congr 1
    apply congrArg ψ
    funext i
    cases i <;> rfl
  rw [eq,mass_reindex,mass_tensor,prepared_mass,mul_one]

private theorem circuit_mass (σ : P.Prev → Bool) (ψ : Ket (P.Y ⊕ E)) :
    mass (P.circuit σ ψ) = mass ψ := by
  rw [circuit,hReadOp,mass_run,action_mass,bellOp,mass_run,attach_mass]

private theorem logical_mass (ψ : Ket (P.Y ⊕ E)) : mass (P.logical ψ) = mass ψ := by
  rw [logical,action_mass,mass_run,action_mass]

private theorem branch_mass (Φ : Ket (PairWire P ⊕ E)) :
    ∑ τ, mass (P.branch τ Φ) = mass Φ := by
  let e := referenceLayout P.split E
  let split := Equiv.sumArrowEquivProdArrow (P.Y ⊕ E) P.Rec Bool
  calc
    _ = ∑ y : (P.Y ⊕ E → Bool) × (P.Rec → Bool), Complex.normSq
        (Φ (split.symm y ∘ e)) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      unfold mass branch
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun x _ => ?_
      congr 2
      funext i
      rcases i with w | j
      · cases hw : P.split w <;> simp [e,referenceLayout,assemble,split,hw]
      · rfl
    _ = mass (fun y => Φ (y ∘ e)) := Equiv.sum_comp split.symm (fun y => Complex.normSq (Φ (y ∘ e)))
    _ = _ := mass_reindex e Φ

/-- The branch coefficients in the checked merge identity have unit
squared norm. The physical preparation supplies a normalized input
resource, and the transcript chart exhausts the output coordinates. -/
theorem general_merge_normalized (hP : P.WF) (σ : P.Prev → Bool) :
    ∃ coef : (P.Rec → Bool) → ℂ, (∑ τ, Complex.normSq (coef τ)) = 1 ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (τ : P.Rec → Bool) (ψ : Ket (P.Y ⊕ E)),
        P.branch τ (P.circuit σ ((P.frameIn σ).lift.act ψ)) =
          coef τ • (P.frameOut σ τ).lift.act (P.logical ψ) := by
  obtain ⟨coef,act⟩ := P.general_merge_identity hP σ
  refine ⟨coef,?_,act⟩
  let ψ : Ket (P.Y ⊕ Empty) := NativeBank.basis (fun _ => false)
  let Φ := P.circuit σ ((P.frameIn σ).lift.act ψ)
  calc
    _ = ∑ τ, mass (P.branch τ Φ) := by
      apply Finset.sum_congr rfl
      intro τ _
      change Complex.normSq (coef τ) = mass (P.branch τ (P.circuit σ ((P.frameIn σ).lift.act ψ)))
      rw [act Empty,mass_smul,frame_mass,logical_mass,mass_basis,mul_one]
    _ = _ := by rw [branch_mass]; exact (circuit_mass P σ _).trans ((frame_mass _ _).trans (mass_basis _))

/-- Apply the inverse Pauli frame on each transcript, retaining the
record in the left register. The second sign fixes the phase of the
inverse when both X and Z occur on the same wires. -/
def correctReadout (σ : P.Prev → Bool) (Φ : Ket (PairWire P ⊕ E)) :
    Ket (P.Rec ⊕ (P.Y ⊕ E)) := fun v =>
  let τ := v ∘ Sum.inl
  let f := (P.frameOut σ τ).lift (E := E)
  phase (dot f.z f.x) * f.act (P.branch τ Φ) (v ∘ Sum.inr)

/-- For an isolated pair with zero incoming frame, the controlled
correction leaves a normalized record ket independent of the logical
input, including for an arbitrary finite reference. -/
theorem isolated_pair_corrected (hP : P.WF) (σ : P.Prev → Bool) (zero : P.frameIn σ = Frame.zero) :
    ∃ η : Ket P.Rec, mass η = 1 ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (ψ : Ket (P.Y ⊕ E)),
        P.correctReadout σ (P.circuit σ ψ) = tensor η (P.logical ψ) := by
  obtain ⟨η,normη,act⟩ := P.general_merge_normalized hP σ
  refine ⟨η,normη,fun E _ _ ψ => ?_⟩
  have hz : (P.frameIn σ).lift (E := E) = Frame.zero := by
    rw [zero]
    ext x <;> cases x <;> rfl
  funext v
  let τ := v ∘ Sum.inl
  let f := (P.frameOut σ τ).lift (E := E)
  have out := act E τ ψ
  rw [hz,Frame.act_zero] at out
  change phase (dot f.z f.x) * f.act (P.branch τ (P.circuit σ ψ)) (v ∘ Sum.inr) = _
  rw [out,Frame.act_smul,Frame.act_act]
  simp only [tensor,Pi.smul_apply,smul_eq_mul]
  have sign : phase (dot f.z f.x) * phase (dot f.z f.x) = 1 := phase_mul_self _
  calc
    _ = η τ * ((phase (dot f.z f.x) * phase (dot f.z f.x)) * P.logical ψ (v ∘ Sum.inr)) := by ring
    _ = _ := by rw [sign,one_mul]

end

end DepthReduction.Manuscript.Pair.PairData
