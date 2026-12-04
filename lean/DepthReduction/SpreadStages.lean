module

public import DepthReduction.PositionedStages
public import DepthReduction.SpreadSource
public import DepthReduction.SpreadIncidence

/-! # Resource-assisted native stages for sparse Clifford and T-layer sources -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank
noncomputable section

def withWork {I A P : Type} (e : I ⊕ A ≃ P) (C G : Type) :
    I ⊕ ((A ⊕ C) ⊕ G) ≃ (P ⊕ G) ⊕ C :=
  (Stage.assoc (Stage.assoc e C) G).trans Stage.shuffle

theorem withWork_tensor {I A P C G : Type} (e : I ⊕ A ≃ P)
    (ψ : Ket I) (φ : Ket A) (χ : Ket C) (τ : Ket G) :
    relabel (withWork e C G) (tensor ψ (tensor (tensor φ χ) τ)) =
      tensor (tensor (relabel e (tensor ψ φ)) τ) χ := by
  funext y
  let a := ψ (fun i => y (.inl (.inl (e (.inl i)))))
  let s := φ (fun i => y (.inl (.inl (e (.inr i)))))
  let c := χ (fun i => y (.inr i))
  let g := τ (fun i => y (.inl (.inr i)))
  change a * ((s*c)*g) = ((a*s)*g)*c
  ring

theorem tensor_scale {A B : Type} (ζ : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor ψ (ζ • φ) = ζ • tensor ψ φ := by
  funext x; simp [tensor,smul_eq_mul,mul_left_comm]

theorem scale_tensor {A B : Type} (ζ : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (ζ • ψ) φ = ζ • tensor ψ φ := by
  funext x; simp [tensor,smul_eq_mul,mul_assoc]

@[simp] theorem relabel_scale {A B : Type} (e : A ≃ B) (ζ : ℂ) (ψ : Ket A) :
    relabel e (ζ • ψ) = ζ • relabel e ψ := rfl

theorem basis_sum_zero {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] :
    basis (fun _ : A ⊕ B => false) = tensor (basis fun _ => false) (basis fun _ => false) := by
  rw [←tensor_basis]; congr 1; funext i; cases i <;> rfl

variable {n : ℕ} (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)

abbrev GraphWork := Edges p .X ⊕ Edges p .Z

set_option maxHeartbeats 1000000 in
def cliffordStage : Stage (Fin n) (run p) where
  ancillary := ⟨(Register n ⊕ ChoiWork p cl) ⊕ GraphWork p,inferInstance,inferInstance⟩
  ambient := ⟨(Triple n ⊕ GraphWork p) ⊕ ChoiWork p cl,inferInstance,inferInstance⟩
  first := withWork (Equiv.sumAssoc (Fin n) (Fin n) (Fin n)).symm _ _
  last := withWork (Equiv.sumComm (Fin n) (Register n)) _ _
  prepare := parallel (prepare p cl) ([] : Program (GraphWork p))
  program := parallel (online p) ([] : Program (ChoiWork p cl))
  record := (prepare_exact p cl).choose • tensor (cleanInput (A := ChoiWork p cl)
    (online_action p cl).choose) (basis (fun _ : GraphWork p => false))
  exact_action ψ := by
    let ζ := (prepare_exact p cl).choose
    let χ := (online_action p cl).choose
    have prep := (prepare_exact p cl).choose_spec.2
    have on : run (online p) (cleanInput (attach p ψ)) = cleanInput (tensor χ (run p ψ)) :=
      (online_action p cl).choose_spec ψ
    have swap : relabel (Equiv.sumComm (Fin n) (Register n)) (tensor (run p ψ) χ) = tensor χ (run p ψ) := by
      funext y; exact mul_comm ..
    change run (parallel (online p) []) (relabel _ (tensor ψ (run (parallel (prepare p cl) [])
      (basis fun _ => false)))) = relabel _ (tensor (run p ψ) (ζ • _))
    rw [basis_sum_zero,parallel_run,run_nil,prep,scale_tensor,tensor_scale,relabel_scale,
      ←linearRun_apply,map_smul,linearRun_apply,tensor_scale,relabel_scale]
    apply congrArg (ζ • ·)
    rw [clean_tensor,withWork_tensor,parallel_run,run_nil]
    simp only [clean_tensor] at on
    change tensor (run (online p) (tensor (attach p ψ) (basis fun _ => false))) _ = _
    rw [on,clean_tensor,withWork_tensor,swap]

theorem cliffordStage_cost (b : ℕ) (h : Sparse p b) :
    depth (cliffordStage p cl).prepare ≤ GeneralClifford.depthBound ∧ depth (cliffordStage p cl).program = 14 ∧
    Fintype.card (cliffordStage p cl).ancillary.Wire ≤ 69*(2*n)+86*(2*n)^2+2*n*b ∧
    Bound (max 1 b + 1) (cliffordStage p cl).program := by
  refine ⟨?_,?_,?_,(online_bound p b h).pad⟩
  · exact (parallel_depth ..).le.trans (max_le (preparation_cost p cl).1 (Nat.zero_le _))
  · change depth (parallel (online p) ([] : Program (ChoiWork p cl))) = 14
    rw [parallel_depth,online_depth]; rfl
  · change Fintype.card ((Register n ⊕ ChoiWork p cl) ⊕ GraphWork p) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add (preparation_cost p cl).2 (scratch_bound p b h)

end
end DepthReduction.Seed.Native.Spread
