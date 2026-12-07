module

public import DepthReduction.Uniform.TerminalMergePrepCopyRows

/-! # Serial stages of an arbitrary placed pair family -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Two placed families can execute their stages in separate clock
blocks while preserving the joint action on arbitrary ambient kets. -/
theorem placedFamily_serial_run {I B : Type} [DecidableEq B] [Fintype B]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (place : (Σ i, W i) ↪ B) (is : List I) (nd : is.Nodup)
    (p q : (i : I) → Program (W i)) (ψ : Ket B) :
    run (FamilyPreparation.program W place is nd q)
      (run (FamilyPreparation.program W place is nd p) ψ) =
    run (FamilyPreparation.program W place is nd (fun i => p i ++ q i)) ψ := by
  let before := FamilyPreparation.program W place is nd p
  let after := FamilyPreparation.program W place is nd q
  let together := FamilyPreparation.program W place is nd (fun i => p i ++ q i)
  have onBasis (x : B → Bool) :
      run after (run before (NativeBank.basis x)) = run together (NativeBank.basis x) := by
    change run (FamilyPreparation.program W place is nd q)
      (run (FamilyPreparation.program W place is nd p) (NativeBank.basis x)) =
      run (FamilyPreparation.program W place is nd (fun i => p i ++ q i)) (NativeBank.basis x)
    rw [FamilyPreparation.program_basis W place is nd p x,FamilyPreparation.program_exact,
      FamilyPreparation.program_basis W place is nd (fun i => p i ++ q i) x]
    have rows : (fun i => run (q i) (run (p i) (NativeBank.basis (fun w => x (place ⟨i,w⟩))))) =
        (fun i => run (p i ++ q i) (NativeBank.basis (fun w => x (place ⟨i,w⟩)))) :=
      funext fun i => (run_append (p i) (q i) _).symm
    rw [rows]
  classical
  have asSum : ψ = ∑ x, ψ x • NativeBank.basis x := by
    funext y
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  change run after (run before ψ) = run together ψ
  rw [← run_append,← linearRun_apply,← linearRun_apply]
  conv_lhs => rw [asSum,map_sum]
  conv_rhs => rw [asSum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,linearRun_apply,linearRun_apply,run_append,onBasis]

/-- A family whose local actions are diagonal has the product of those
diagonals on a shared register, including on entangled inputs. -/
theorem placedFamily_diagonal {I B : Type} [DecidableEq B] [Fintype B]
    (W : I → Type) [∀ i, DecidableEq (W i)]
    (place : (Σ i, W i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (W i)) (d : (i : I) → (W i → Bool) → ℂ)
    (localAction : ∀ i ψ x, run (p i) ψ x = d i x * ψ x)
    (ψ : Ket B) (x : B → Bool) :
    run (FamilyPreparation.program W place is nd p) ψ x =
      (is.map fun i => d i (fun w => x (place ⟨i,w⟩))).prod * ψ x := by
  classical
  let whole := FamilyPreparation.program W place is nd p
  let diagonal := fun y : B → Bool => (is.map fun i => d i (fun w => y (place ⟨i,w⟩))).prod
  have smuls (coef : I → ℂ) (v : (i : I) → Ket (W i)) (js : List I) :
      FamilyPreparation.product W (fun i => coef i • v i) js = (js.map coef).prod •
        FamilyPreparation.product W v js := by
    induction js with
    | nil => simp [FamilyPreparation.product]
    | cons i js ih =>
      rw [FamilyPreparation.product,FamilyPreparation.product,ih]
      funext y
      simp only [List.map_cons,List.prod_cons,Pi.smul_apply,smul_eq_mul,tensor]
      ac_rfl
  have onBasis (y : B → Bool) : run whole (NativeBank.basis y) = diagonal y • NativeBank.basis y := by
    have rows (i : I) : run (p i) (NativeBank.basis (fun w => y (place ⟨i,w⟩))) =
        d i (fun w => y (place ⟨i,w⟩)) • NativeBank.basis (fun w => y (place ⟨i,w⟩)) := by
      funext z
      rw [localAction]
      change _ = _ * NativeBank.basis (fun w => y (place ⟨i,w⟩)) z
      by_cases eq : z = (fun w => y (place ⟨i,w⟩))
      · rw [eq]
      · simp [NativeBank.basis,eq]
    let layout := FamilyPreparation.layout W place is nd
    have intermediate :
        run whole (NativeBank.basis y) =
          relabel layout (tensor
            (FamilyPreparation.product W
              (fun i => run (p i) (NativeBank.basis (fun w => y (place ⟨i,w⟩)))) is)
            (NativeBank.basis (fun q : FamilyPreparation.Unused W place is nd => y q.val))) :=
      FamilyPreparation.program_basis W place is nd p y
    rw [intermediate,funext rows,smuls,
      FamilyPreparation.product_basis W (fun k => y (place k))]
    have baseline :
        relabel layout (tensor (NativeBank.basis ((fun k => y (place k)) ∘ FamilyPreparation.index W is))
          (NativeBank.basis (fun q : FamilyPreparation.Unused W place is nd => y q.val))) = NativeBank.basis y := by
      rw [← NativeBank.tensor_basis]
      have word : Sum.elim ((fun k => y (place k)) ∘ FamilyPreparation.index W is)
          (fun q : FamilyPreparation.Unused W place is nd => y q.val) = y ∘ layout := by
        funext q; cases q <;> rfl
      rw [word]
      funext z
      have inject : z ∘ layout = y ∘ layout ↔ z = y :=
        ⟨fun h => funext fun a => by simpa using congrFun h (layout.symm a),fun h => h ▸ rfl⟩
      simp [relabel,NativeBank.basis,inject]
    rw [← baseline]
    funext z
    simp only [relabel,tensor,Pi.smul_apply,smul_eq_mul,diagonal,mul_assoc]
  have sum : ψ = ∑ y, ψ y • NativeBank.basis y := by
    funext z
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  change run whole ψ x = diagonal x * ψ x
  rw [← linearRun_apply]
  conv_lhs => rw [sum,map_sum]
  conv_rhs => rw [sum]
  simp only [Finset.sum_apply,map_smul,linearRun_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [onBasis]
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases eq : x = y
  · rw [eq]
    ac_rfl
  · simp [NativeBank.basis,eq]

end

end DepthReduction.Uniform.TerminalMergeReceiver
