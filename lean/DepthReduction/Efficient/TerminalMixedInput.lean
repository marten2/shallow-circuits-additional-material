module

public import DepthReduction.Efficient.TerminalMixedBank

/-! # Coherent terminal input with privately copied Clifford literals -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [Fintype A] [DecidableEq A]

/-- One fanout clock furnishes every low-term literal while keeping
constant scratch in the zero state. -/
def lowCopy (ls : List (LowTerm A)) : Layer (A ⊕ LowWire ls) :=
  Scatter.layer (lowOrigin ls)

theorem low_copy_exact (ls : List (LowTerm A)) (x : A → Bool) :
    run [lowCopy ls] (basis (Sum.elim x (fun _ => false))) = tensor (basis x) (lowState ls x) := by
  rw [low_state_basis, ← tensor_basis, lowCopy, run_singleton]
  funext y
  rw [Scatter.layer_act]
  let src := lowOrigin ls
  let v : A ⊕ LowWire ls → Bool := Sum.elim x (fun _ => false)
  have loaded : Scatter.copyWord src v = Sum.elim x (fun w => ((src w).map x).getD false) := by
    funext w
    cases w <;> simp [Scatter.copyWord, v, Function.comp_def]
  have e : Scatter.copyWord src y = v ↔ y = Scatter.copyWord src v :=
    ⟨fun h => by rw [← h, Scatter.copy_twice], fun h => by rw [h, Scatter.copy_twice]⟩
  classical
  change basis v (Scatter.copyWord src y) = basis (Sum.elim x (fun w => ((src w).map x).getD false)) y
  rw [← loaded]
  simp [basis, e]

theorem low_copy_unloads (ls : List (LowTerm A)) (x : A → Bool) :
    run [lowCopy ls] (tensor (basis x) (lowState ls x)) = basis (Sum.elim x (fun _ => false)) := by
  rw [← low_copy_exact, lowCopy, run_singleton, run_singleton]
  funext y
  simp only [Scatter.layer_act, Scatter.copy_twice]

abbrev PolynomialPivotWire (p : Bank.Poly A) := PolynomialWire p ⊕ (polynomialClocks p).Workspace

instance polynomialPivotEq (p : Bank.Poly A) : DecidableEq (PolynomialPivotWire p) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (PolynomialWire p)))
    (inferInstanceAs (DecidableEq ((polynomialClocks p).Workspace)))

def tensorInput {W : Type} (state : (A → Bool) → Ket W) (ψ : Ket A) : Ket (A ⊕ W) :=
  ∑ x : A → Bool, ψ x • tensor (basis x) (state x)

private theorem coherent_on_basis {W : Type} [DecidableEq W] (program : Program W)
    (state : (A → Bool) → Ket W) (weight : (A → Bool) → ℂ) (ψ : Ket A)
    (action : ∀ x, run program (state x) = weight x • state x) :
    run (parallel ([] : Program A) program) (tensorInput state ψ) =
      tensorInput state (fun x => weight x * ψ x) := by
  unfold tensorInput
  rw [← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, parallel_run, run_nil, action]
  funext z
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

private theorem clean_smul {B C : Type} [Fintype C] (a : ℂ) (ψ : Ket B) :
    cleanInput (A := C) (a • ψ) = a • cleanInput ψ := by
  funext z
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- The live data can be entangled with its supplied private branch
states. The pivot program changes the coefficient on each branch. -/
def polynomialInput (p : Bank.Poly A) (ψ : Ket A) : Ket (A ⊕ PolynomialPivotWire p) :=
  tensorInput (fun x => cleanInput (polynomialState p x)) ψ

theorem polynomial_program_coherent_exact (p : Bank.Poly A) (ψ : Ket A) :
    run (parallel ([] : Program A) (polynomialClocks p).program) (tensorInput (polynomialState p) ψ) =
      tensorInput (polynomialState p) (NativeBank.action p ψ) :=
  coherent_on_basis _ _ (fun x => Slots.phase (Bank.eval p x)) ψ (polynomial_exact p)

theorem polynomial_coherent_exact (p : Bank.Poly A) (ψ : Ket A) :
    let c := polynomialClocks p
    run (parallel ([] : Program A) (c.firstPivot ++ c.middlePivot ++ c.lastPivot)) (polynomialInput p ψ) =
      polynomialInput p (NativeBank.action p ψ) := by
  dsimp only
  exact coherent_on_basis _ _ (fun x => Slots.phase (Bank.eval p x)) ψ
    (fun x => (polynomial_pivot_exact p x).trans (clean_smul _ _))

end
end DepthReduction.Efficient.TerminalBellBank
