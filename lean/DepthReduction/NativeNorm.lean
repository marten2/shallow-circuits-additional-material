module

public import DepthReduction.NativeBank

/-! # Squared norm of a native circuit state

For Hadamard the two outcomes of the target bit are paired at every setting
of the other bits. Reindexing the full register then sums the two-outcome
identity, with the same proof for every spectator amplitude slice.
-/

@[expose] public section
namespace DepthReduction.Circuit

variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def mass (ψ : Ket W) := ∑ x, Complex.normSq (ψ x)

theorem mass_smul (c : ℂ) (ψ : Ket W) : mass (c • ψ) = Complex.normSq c * mass ψ := by
  simp [mass,Finset.mul_sum,smul_eq_mul]

private theorem half_scale : Complex.normSq Slots.scale = 1/2 := by
  rw [show Slots.scale = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by simp [Slots.scale],Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private theorem pair_mass (f : Bool → ℂ) :
    Complex.normSq (Slots.H f false) + Complex.normSq (Slots.H f true) =
      Complex.normSq (f false) + Complex.normSq (f true) := by
  simp only [Slots.H,Slots.phase,ite_false,ite_true,one_mul,neg_one_mul,Bool.false_eq_true,
    ← sub_eq_add_neg,Complex.normSq_mul,half_scale,Complex.normSq_add,Complex.normSq_sub]
  ring

private theorem hadamard_mass (q : W) (ψ : Ket W) : mass ((Gate.H q).act ψ) = mass ψ := by
  let swap (x : W → Bool) := Function.update x q (!x q)
  have inv : Function.Involutive swap := by intro x; simp [swap,Function.update_idem]
  let φ := (Gate.H q).act ψ
  have pair (x : W → Bool) :
      Complex.normSq (φ x) + Complex.normSq (φ (swap x)) =
        Complex.normSq (ψ x) + Complex.normSq (ψ (swap x)) := by
    have h := pair_mass (fun b => ψ (Function.update x q b))
    have id := Function.update_eq_self q x
    cases eq : x q <;> rw [eq] at id <;>
      simpa only [φ,Gate.act,swap,eq,Bool.not_true,Bool.not_false,Function.update_self,Function.update_idem,id,
        add_comm] using h
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  simp only [Finset.sum_add_distrib] at sums
  have perm (f : Ket W) : ∑ x, Complex.normSq (f (swap x)) = mass f :=
    Equiv.sum_comp (inv.toPerm swap) (fun x => Complex.normSq (f x))
  rw [perm,perm] at sums
  change mass φ + mass φ = mass ψ + mass ψ at sums
  change mass φ = mass ψ; linarith

theorem Gate.mass_act (g : Gate W) (ψ : Ket W) : mass (g.act ψ) = mass ψ := by
  cases g with
  | H q => exact hadamard_mass q ψ
  | S q =>
    apply Finset.sum_congr rfl
    intro x _; cases eq : x q <;> simp [Gate.act,eq]
  | T q =>
    have h : Complex.normSq eighthRoot = 1 := by
      have e := congrArg Complex.normSq root_sq
      simp only [map_pow,Complex.normSq_I] at e
      nlinarith [Complex.normSq_nonneg eighthRoot]
    apply Finset.sum_congr rfl
    intro x _; cases eq : x q <;> simp [Gate.act,eq,h]
  | cnot c q h =>
    exact Equiv.sum_comp ((flipTargets_twice c {q} (by simpa using h)).toPerm _) (fun x => Complex.normSq (ψ x))
  | fanout c ts h =>
    exact Equiv.sum_comp ((flipTargets_twice c ts h).toPerm _) (fun x => Complex.normSq (ψ x))

theorem mass_sweep (gs : List (Gate W)) (ψ : Ket W) : mass (sweep gs ψ) = mass ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => rw [sweep_cons,ih,g.mass_act]

theorem mass_run (p : Program W) (ψ : Ket W) : mass (run p ψ) = mass ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => rw [run_cons,ih,mass_sweep]

theorem mass_run_reference (p : Program W) (Ψ : S → Ket W) (s : S) :
    mass (run p (Ψ s)) = mass (Ψ s) := mass_run p (Ψ s)

theorem mass_basis (x : W → Bool) : mass (NativeBank.basis x) = 1 := by
  classical
  simp [mass,NativeBank.basis,apply_ite Complex.normSq]

theorem mass_tensor {V : Type*} [Fintype V] [DecidableEq V] (ψ : Ket W) (φ : Ket V) :
    mass (tensor ψ φ) = mass ψ * mass φ := by
  classical
  let e := Equiv.sumArrowEquivProdArrow W V Bool
  rw [mass,← Equiv.sum_comp e.symm]
  change ∑ x : (W → Bool) × (V → Bool), Complex.normSq (ψ x.1 * φ x.2) = _
  simp [Fintype.sum_prod_type,mass,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem mass_cleanInput {A : Type*} [Fintype A] [DecidableEq A] (ψ : Ket W) :
    mass (cleanInput (A := A) ψ) = mass ψ := by
  classical
  have eq : cleanInput (A := A) ψ = tensor ψ (NativeBank.basis (fun _ => false)) := by
    funext x
    have h : x ∘ Sum.inr = (fun _ => false) ↔ ∀ a, x (.inr a) = false := funext_iff
    by_cases zero : ∀ a, x (.inr a) = false <;> simp [tensor,cleanInput,NativeBank.basis,h,zero]
  rw [eq,mass_tensor,mass_basis,mul_one]

/-- A scalar relating two native programs on the same nonzero input is a
unit phase. A single input of positive mass suffices. -/
theorem norm_of_run_scalar (p q : Program W) (ψ : Ket W) (hψ : mass ψ ≠ 0) (c : ℂ)
    (h : run p ψ = c • run q ψ) : ‖c‖ = 1 := by
  have m := congrArg mass h
  rw [mass_run,mass_smul,mass_run] at m
  have one : Complex.normSq c = 1 := mul_right_cancel₀ hψ (by simpa using m.symm)
  nlinarith [Complex.sq_norm c,norm_nonneg c]

end DepthReduction.Circuit
