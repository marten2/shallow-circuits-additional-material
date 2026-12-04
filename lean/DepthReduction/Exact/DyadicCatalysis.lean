module

public import DepthReduction.Exact.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Exact phase kickback from a supplied dyadic phase gradient -/

@[expose] public section

namespace DepthReduction.Exact.DyadicCatalysis

open Circuit FanoutExpansion Manuscript.Assembly
open Paper.Composition (Register)
open scoped BigOperators

noncomputable section

/-- The basis word denotes its unsigned value with least significant
bit at index zero. -/
def wordEquiv (k : ℕ) : BitVec k ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun x i => x.getLsbD i.val)
    ⟨fun x y h => BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i,hi⟩),
      fun w => by
        obtain ⟨c,x,h⟩ := ControlledIncrement.encode_surj (Sum.elim (fun _ => false) w)
        exact ⟨x,funext (fun i => congrFun h (.inr i))⟩⟩

def wordValue (x : Fin k → Bool) : BitVec k := (wordEquiv k).symm x

def angle (k : ℕ) : ℂ := ((2 * Real.pi / (2 : ℝ)^k : ℝ) : ℂ) * Complex.I

def gradient (k : ℕ) : Ket (Fin k) := fun x =>
  (Real.sqrt ((2 : ℝ)^k) : ℂ)⁻¹ * Complex.exp (-((wordValue x).toNat : ℂ) * angle k)

def phase (k : ℕ) (ψ : Ket Unit) : Ket Unit := fun x =>
  (if x () then Complex.exp (angle k) else 1) * ψ x

private theorem angle_period (k : ℕ) :
    (2 : ℂ)^k * angle k = 2 * Real.pi * Complex.I := by
  unfold angle
  push_cast
  field_simp

private theorem word_encode (c : Bool) (x : BitVec k) :
    wordValue (ControlledIncrement.encode c x ∘ Sum.inr) = x := by
  exact (wordEquiv k).symm_apply_apply x

/-- The character at the negative translate by the control bit.
The wrap at zero contributes a full turn. -/
private theorem exp_decrement (k : ℕ) (hk : 0 < k) (c : Bool) (x : BitVec k) :
    Complex.exp (-((x - (BitVec.ofBool c).setWidth k).toNat : ℂ) * angle k) =
      (if c then Complex.exp (angle k) else 1) *
        Complex.exp (-(x.toNat : ℂ) * angle k) := by
  have one : ((BitVec.ofBool true).setWidth k).toNat = 1 :=
    (BitVec.toNat_setWidth_of_le (by omega)).trans rfl
  cases c with
  | false => simp
  | true =>
    simp only [ite_true,← Complex.exp_add]
    by_cases h : 0 < x.toNat
    · have hle : (BitVec.ofBool true).setWidth k ≤ x := by
        change ((BitVec.ofBool true).setWidth k).toNat ≤ x.toNat
        omega
      rw [BitVec.toNat_sub_of_le hle,one,Nat.cast_sub (by omega),Nat.cast_one]
      congr 1
      ring
    · have hx : x.toNat = 0 := by omega
      have hlt : x < (BitVec.ofBool true).setWidth k := by
        change x.toNat < ((BitVec.ofBool true).setWidth k).toNat
        omega
      rw [BitVec.toNat_sub_of_lt hlt,hx,one]
      have hN : 1 ≤ 2^k := Nat.one_le_two_pow
      simp only [Nat.cast_sub hN,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
        neg_zero,zero_mul,add_zero]
      rw [show -((2 : ℂ)^k-1)*angle k = angle k + -(2*Real.pi*Complex.I) by
        rw [← angle_period k]
        ring,
        Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]

/-- Pulling an arbitrary data ket and the supplied gradient through
the inverse controlled increment produces the desired phase and
restores the original gradient. -/
theorem kickback (k : ℕ) (hk : 0 < k) (ψ : Ket Unit) :
    tensor ψ (gradient k) ∘ ControlledIncrement.backwards =
      tensor (phase k ψ) (gradient k) := by
  funext v
  obtain ⟨c,x,rfl⟩ := ControlledIncrement.encode_surj v
  rw [Function.comp_apply,ControlledIncrement.backwards_correct]
  simp only [tensor,gradient,phase,word_encode]
  change ψ (fun _ => c) *
      (_ * Complex.exp (-((x - (BitVec.ofBool c).setWidth k).toNat : ℂ) * angle k)) =
    ((if c then Complex.exp (angle k) else 1) * ψ (fun _ => c)) *
      (_ * Complex.exp (-(x.toNat : ℂ) * angle k))
  rw [exp_decrement k hk c x]
  ring

/-- The supplied phase gradient has unit norm in the computational basis. -/
theorem gradient_normalized (k : ℕ) :
    ∑ x : Fin k → Bool, ‖gradient k x‖^2 = 1 := by
  have hp : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have hs : (0 : ℝ) < Real.sqrt ((2 : ℝ)^k) := Real.sqrt_pos.mpr hp
  have unit (x : Fin k → Bool) : ‖Complex.exp (-((wordValue x).toNat : ℂ) * angle k)‖ = 1 := by
    rw [angle,← mul_assoc]
    have h : (-((wordValue x).toNat : ℂ)) * ((2 * Real.pi / (2 : ℝ)^k : ℝ) : ℂ) =
        ((-((wordValue x).toNat : ℝ) * (2 * Real.pi / (2 : ℝ)^k) : ℝ) : ℂ) := by push_cast; rfl
    rw [h,Complex.norm_exp_ofReal_mul_I]
  simp only [gradient,norm_mul,unit,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs,inv_pow,Real.sq_sqrt hp.le,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_inv_cancel₀ hp.ne'

/-- The physical implementation uses exactly the supplied k-qubit
gradient and initially zero private work. Fanout is eliminated with
CNOTs, and the final ket equality fixes the global phase as well. -/
theorem phase_ordinary :
    ∃ C E, ∀ k : ℕ, 0 < k →
      ∃ (R : Register) (p : Program (ControlledIncrement.Wire k ⊕ R.Wire)),
        OrdinaryProgram p ∧ tClocks p ≤ Arithmetic.incrementDepth ∧
        depth p ≤ Arithmetic.incrementDepth*(2*Nat.clog 2 (Arithmetic.incrementWidth C E k)+1) ∧
        Fintype.card (ControlledIncrement.Wire k ⊕ R.Wire) ≤ Arithmetic.incrementWidth C E k ∧
        ∀ ψ : Ket Unit, run p (cleanInput (tensor ψ (gradient k))) =
          cleanInput (tensor (phase k ψ) (gradient k)) := by
  obtain ⟨C,E,H⟩ := Arithmetic.increment_native
  refine ⟨C,E,fun k hk => ?_⟩
  obtain ⟨R,p,d,w,e⟩ := H k
  obtain ⟨q,dq,t,oq,eq⟩ := expand_program p (Arithmetic.incrementWidth C E k)
    (fun _ _ g _ => (Finset.card_le_univ g.support).trans w)
  refine ⟨R,q,oq,t.trans d,dq.trans (Nat.mul_le_mul_right _ d),w,fun ψ => ?_⟩
  rw [eq,e,kickback k hk]


end
end DepthReduction.Exact.DyadicCatalysis
