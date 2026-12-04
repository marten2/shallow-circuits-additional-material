module

public import DepthReduction.RoundUndo

/-! # Reversing a native program on its conjugated output -/

@[expose] public section

namespace DepthReduction.Pairing.PreparationUndo

open Circuit

variable {A : Type}

/-- Complex conjugation in the computational basis. -/
def conjKet (ψ : Ket A) : Ket A := fun x => star (ψ x)

@[simp] theorem conjKet_conjKet (ψ : Ket A) : conjKet (conjKet ψ) = ψ := by
  funext x
  exact star_star (ψ x)

@[simp] theorem conjKet_basis (x : A → Bool) : conjKet (NativeBank.basis x) = NativeBank.basis x := by
  classical
  funext y
  by_cases h : y = x <;> simp [conjKet, NativeBank.basis, h]

theorem conjKet_smul (c : ℂ) (ψ : Ket A) : conjKet (c • ψ) = star c • conjKet ψ := by
  funext x
  simp [conjKet, smul_eq_mul, star_mul, mul_comm]

theorem conjKet_tensor {B : Type} (ψ : Ket A) (φ : Ket B) :
    conjKet (tensor ψ φ) = tensor (conjKet ψ) (conjKet φ) := by
  funext x
  simp [conjKet, tensor, star_mul, mul_comm]

theorem conjKet_sum {I : Type} (s : Finset I) (ψ : I → Ket A) :
    conjKet (∑ i ∈ s, ψ i) = ∑ i ∈ s, conjKet (ψ i) := by
  funext x
  simp only [conjKet, Finset.sum_apply, star_sum]

variable [DecidableEq A]

private theorem hadamard_conj (q : A) (ψ : Ket A) :
    (Gate.H q).act (conjKet ψ) = conjKet ((Gate.H q).act ψ) := by
  funext x
  cases hx : x q <;> simp [Gate.act, conjKet, Slots.H, Slots.phase, Slots.scale, hx]

private theorem cancel_diagonal (z w : ℂ) (hz : z * star z = 1) : z * star (z * w) = star w := by
  rw [star_mul]
  calc
    _ = (z * star z) * star w := by ring
    _ = _ := by rw [hz, one_mul]

private theorem root_unit : eighthRoot * star eighthRoot = 1 := by
  have e := congrArg Complex.normSq root_sq
  simp only [map_pow, Complex.normSq_I] at e
  have h : Complex.normSq eighthRoot = 1 := by
    nlinarith [Complex.normSq_nonneg eighthRoot]
  simpa [h] using Complex.mul_conj eighthRoot

/-- Each supported gate equals its matrix transpose in the computational basis. -/
theorem gate_conj_undo (g : Gate A) (ψ : Ket A) : g.act (conjKet (g.act ψ)) = conjKet ψ := by
  cases g with
  | H q =>
    rw [← hadamard_conj]
    funext x
    simpa [Gate.act, Slots.H, Function.update_idem] using
      congrFun (Slots.H_twice (fun b => conjKet ψ (Function.update x q b))) (x q)
  | S q =>
    funext x
    cases h : x q with
    | false => simp [Gate.act, conjKet, h]
    | true =>
      have hi : Complex.I * star Complex.I = 1 := by simp
      simpa only [Gate.act, conjKet, h, ite_true] using cancel_diagonal Complex.I (ψ x) hi
  | T q =>
    funext x
    cases h : x q with
    | false => simp [Gate.act, conjKet, h]
    | true =>
      simpa only [Gate.act, conjKet, h, ite_true] using cancel_diagonal eighthRoot (ψ x) root_unit
  | cnot c t h =>
    funext x
    exact congrArg (conjKet ψ) (flipTargets_twice c {t} (by simpa using h) x)
  | fanout c qs h =>
    funext x
    exact congrArg (conjKet ψ) (flipTargets_twice c qs h x)

private theorem sweep_conj_undo (gs : List (Gate A)) (ψ : Ket A) :
    sweep gs.reverse (conjKet (sweep gs ψ)) = conjKet ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, sweep_append, sweep_cons, sweep_nil]
    rw [ih]
    exact gate_conj_undo g ψ

/-- Reversing the layers and gates undoes the conjugated program at the
original native clock depth. -/
theorem reverse_conj_undo (p : Program A) (ψ : Ket A) :
    run (reverse p) (conjKet (run p ψ)) = conjKet ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    simp only [reverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, run_cons,
      run_append]
    change sweep l.gates.reverse (run (reverse p) (conjKet (run p (sweep l.gates ψ)))) = conjKet ψ
    rw [ih]
    exact sweep_conj_undo l.gates ψ

/-- A preparation of the conjugated target provides its exact inverse. -/
theorem reverse_of_conj (p : Program A) (ψ χ : Ket A) (h : run p ψ = conjKet χ) :
    run (reverse p) χ = conjKet ψ := by
  simpa only [h, conjKet_conjKet] using reverse_conj_undo p ψ

end DepthReduction.Pairing.PreparationUndo
