module

public import DepthReduction.PauliRigidity
public import DepthReduction.NativeNorm

/-! # Lifting equality of unsigned Clifford actions to native amplitudes -/

@[expose] public section

namespace DepthReduction.Circuit.PhaseLift
open PauliRigidity NativeBank

abbrev State (n : ℕ) := Ket (Fin n)

/-- Both programs carry a Pauli generator to the same operator, allowing
different constant phases for the two intertwiners. -/
def Same (p q : Program (Fin n)) (G : State n → State n) :=
  ∃ T : State n → State n, ∃ s t : ℂ, s ≠ 0 ∧ ∀ ψ,
    run p (G ψ) = s • T (run p ψ) ∧ run q (G ψ) = t • T (run q ψ)

private theorem bijective (p : Program (Fin n)) : Function.Bijective (linearRun p) := by
  have inv : Function.LeftInverse (run (Inverse.program p)) (linearRun p) := fun ψ => by
    rw [linearRun_apply,Inverse.cancel]
  exact ⟨inv.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inv.injective⟩

private theorem op_smul (a b : Bits n) (z : ℂ) (ψ : State n) :
    pauli a b (z • ψ) = z • pauli a b ψ := (pauliLinear a b).map_smul z ψ

private theorem pauli_mass (a b : Bits n) (ψ : State n) : mass (pauli a b ψ) = mass ψ := by
  have inv : Function.Involutive (shift a) := fun x => by funext i; simp [shift]
  have unit (x : Bits n) : Complex.normSq (weight b x) = 1 := by
    rw [weight,map_prod]
    apply Finset.prod_eq_one
    intro i _
    cases b i && x i <;> simp [Slots.phase]
  change (∑ x, Complex.normSq (weight b x * ψ (shift a x))) = _
  simp only [map_mul,unit,one_mul]
  exact Equiv.sum_comp (inv.toPerm _) (fun x => Complex.normSq (ψ x))

theorem compare (p q : Program (Fin n)) (hx : ∀ i, Same p q (X i)) (hz : ∀ i, Same p q (Z i)) :
    ∃ a b : Bits n, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ, run q (pauli a b ψ) = c • run p ψ := by
  let P := linearRun p
  let Q := linearRun q
  let backwards := linearRun (Inverse.program p)
  have cancel (ψ : State n) : backwards (P ψ) = ψ := by simp only [backwards,P,linearRun_apply,Inverse.cancel]
  have undo (ψ : State n) : P (backwards ψ) = ψ := by
    obtain ⟨v,rfl⟩ := (bijective p).surjective ψ
    rw [cancel]
  let D := backwards.comp Q
  have pd (ψ : State n) : P (D ψ) = Q ψ := undo _
  have dsur : Function.Surjective D := by
    intro v; obtain ⟨u,hu⟩ := (bijective q).surjective (P v)
    exact ⟨u,(congrArg backwards hu).trans (cancel v)⟩
  have alive : ∃ ψ, D ψ ≠ 0 := by
    let one : State n := fun _ => 1
    obtain ⟨φ,hφ⟩ := dsur one
    exact ⟨φ,by rw [hφ]; intro h; have := congrFun h (fun _ => false); norm_num [one] at this⟩
  have residual (G : State n → State n) (h : Same p q G) :
      ∃ z : ℂ, ∀ ψ, D (G ψ) = z • G (D ψ) := by
    obtain ⟨T,s,t,hs,act⟩ := h
    refine ⟨t/s,fun ψ => ?_⟩
    apply (bijective p).injective
    change P (D (G ψ)) = P ((t/s) • G (D ψ))
    rw [pd,map_smul]
    have pp := (act (D ψ)).1
    have qq := (act ψ).2
    simp only [← linearRun_apply] at pp qq
    change P (G (D ψ)) = s • T (P (D ψ)) at pp
    change Q (G ψ) = t • T (Q ψ) at qq
    rw [pp,qq,pd,smul_smul,div_mul_cancel₀ _ hs]
  obtain ⟨a,b,c,eq⟩ := unsigned D alive (fun i => residual _ (hx i)) (fun i => residual _ (hz i))
  have compare' (ψ : State n) : Q (pauli a b ψ) = c • P ψ := by
    obtain ⟨u,rfl⟩ := dsur ψ
    rw [eq,map_smul,pd]
  refine ⟨a,b,c,?_,fun ψ => by simpa [P,Q,linearRun_apply] using compare' ψ⟩
  let vac : State n := basis (fun _ => false)
  have m := congrArg mass (compare' vac)
  simp only [P,Q,linearRun_apply,mass_run,mass_smul,pauli_mass,vac,mass_basis,mul_one] at m
  nlinarith [Complex.sq_norm c,norm_nonneg c]

end DepthReduction.Circuit.PhaseLift
