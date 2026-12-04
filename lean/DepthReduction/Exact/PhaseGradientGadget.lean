module

public import DepthReduction.Exact.PhaseGradientPreparation
public import DepthReduction.Exact.PhaseGradientMiddle

/-! # The zero-ancilla entry of the endpoint-flagged circuit -/

@[expose] public section

namespace DepthReduction.Exact.PhaseGradientBlock

open Circuit NativeBank BigOperators
open scoped ComplexConjugate
open Paper.Composition (Register)

noncomputable section

def preparedGradient (k : ℕ) (θ : ℝ) : Ket (Fin k) :=
  crun (prepare k θ) (basis (fun _ => false))

private def shift (k : ℕ) (c : Bool) : Equiv.Perm (BitVec k) :=
  ⟨ControlledIncrement.increment c,fun x => x-(BitVec.ofBool c).setWidth k,
    fun _ => BitVec.add_sub_cancel _ _,fun _ => BitVec.sub_add_cancel _ _⟩

private def label (k : ℕ) : Fin ((2^k-1)+1) ≃ BitVec k :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)))).trans BitVec.equivFin.symm.toEquiv

private theorem label_toNat (k : ℕ) (j : Fin ((2^k-1)+1)) : (label k j).toNat = j.val := rfl

private theorem endpoint_iff (k : ℕ) (x : BitVec k) :
    (∀ i : Fin k, DyadicCatalysis.wordEquiv k x i = true) ↔ x.toNat = 2^k-1 := by
  constructor
  · intro h
    have e : x = BitVec.allOnes k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hh := h ⟨i,hi⟩
      change x.getLsbD i = true at hh
      simp [hh,hi]
    rw [e,BitVec.toNat_allOnes]
  · intro h i
    have he : x = BitVec.allOnes k := BitVec.eq_of_toNat_eq (h.trans BitVec.toNat_allOnes.symm)
    change x.getLsbD i.val = true
    simp [he,i.isLt]

def zeroFlagWord (b : Bool) (x : Fin k → Bool) : Active k → Bool :=
  Sum.elim (Sum.elim (fun _ => b) x) (fun _ => false)

/-- The input of the middle circuit, after the two-clock gradient
preparation and with the endpoint flag at zero. -/
def middleInput (k : ℕ) (θ : ℝ) (ψ : Ket Unit) : Ket (Active k) :=
  cleanInput (tensor ψ (preparedGradient k θ))

private theorem retained_output (k : ℕ) (θ : ℝ) (b : Bool) (x : BitVec k) (ψ : Ket Unit) :
    middleInput k θ ψ
      (flagPull (incrementPull (zeroFlagWord b (DyadicCatalysis.wordEquiv k (shift k b x))))) =
      if x.toNat = 2^k-1 then 0 else ψ (fun _ => b)*preparedGradient k θ (DyadicCatalysis.wordEquiv k x) := by
  have h : incrementPull (zeroFlagWord b (DyadicCatalysis.wordEquiv k (shift k b x))) =
      zeroFlagWord b (DyadicCatalysis.wordEquiv k x) := by
    change Sum.elim (ControlledIncrement.backwards (ControlledIncrement.encode b (shift k b x)))
      (fun _ => false) = _
    rw [ControlledIncrement.backwards_correct]
    change Sum.elim (ControlledIncrement.encode b ((shift k b).symm (shift k b x))) _ = _
    rw [(shift k b).symm_apply_apply]
    rfl
  rw [h]
  simp only [middleInput,cleanInput,flagPull,zeroFlagWord,tensor,Sum.elim_inr,Sum.elim_inl,
    Function.comp_def,Bool.false_xor]
  by_cases he : x.toNat = 2^k-1
  · have hh := (endpoint_iff k x).mpr he
    simp [hh,he]
  · have hh := fun h => he ((endpoint_iff k x).mp h)
    simp [he]
    intro htrue
    exact (hh (of_decide_eq_true htrue)).elim

private theorem gradient_of_label (k : ℕ) (θ : ℝ) (j : Fin ((2^k-1)+1)) :
    preparedGradient k θ (DyadicCatalysis.wordEquiv k (label k j)) = gradient (2^k-1) θ j := by
  unfold preparedGradient
  rw [prepare_gradient]
  have h : DyadicCatalysis.wordValue (DyadicCatalysis.wordEquiv k (label k j)) = label k j :=
    (DyadicCatalysis.wordEquiv k).symm_apply_apply _
  simp only [h,label_toNat]

private theorem gradient_of_shifted_label (k : ℕ) (θ : ℝ) (b : Bool)
    (j : Fin (2^k-1)) :
    preparedGradient k θ (DyadicCatalysis.wordEquiv k (shift k b (label k j.castSucc))) =
      gradient (2^k-1) θ (retainedIndex j b) := by
  unfold preparedGradient
  rw [prepare_gradient]
  have h : DyadicCatalysis.wordValue (DyadicCatalysis.wordEquiv k (shift k b (label k j.castSucc))) =
      shift k b (label k j.castSucc) := (DyadicCatalysis.wordEquiv k).symm_apply_apply _
  simp only [h]
  apply congrArg (gradient (2^k-1) θ)
  apply Fin.ext
  change (ControlledIncrement.increment b (label k j.castSucc)).toNat = j.val+b.toNat
  rw [ControlledIncrement.increment_toNat,label_toNat,Fin.val_castSucc]
  apply Nat.mod_eq_of_lt
  have hj := j.isLt
  have hk : 1 ≤ 2^k := Nat.one_le_two_pow
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- The zero block from preparation, endpoint flagging, controlled
increment and inverse preparation. Here the last output flag is
projected to zero, so the discarded endpoint cannot wrap. -/
theorem zero_block (k : ℕ) (θ : ℝ) (b : Bool) (ψ : Ket Unit) :
    crun (unprepare k θ)
      (fun x => middleInput k θ ψ (flagPull (incrementPull (zeroFlagWord b x))))
      (fun _ => false) =
    (1-((2 : ℂ)^k)⁻¹) * Complex.exp ((θ*(b.toNat : ℝ) : ℝ)*Complex.I) * ψ (fun _ => b) := by
  rw [unprepare_at_zero]
  let e := (label k).trans ((shift k b).trans (DyadicCatalysis.wordEquiv k))
  rw [← e.sum_comp]
  change ∑ j : Fin ((2^k-1)+1), conj (preparedGradient k θ (DyadicCatalysis.wordEquiv k (shift k b (label k j)))) *
      middleInput k θ ψ (flagPull (incrementPull (zeroFlagWord b (DyadicCatalysis.wordEquiv k (shift k b (label k j)))))) = _
  simp only [retained_output,label_toNat]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last]
  have term (j : Fin (2^k-1)) : (j.castSucc.val = 2^k-1) = False :=
    propext ⟨fun h => (Nat.ne_of_lt j.isLt) h,False.elim⟩
  simp only [term,ite_false,gradient_of_label,gradient_of_shifted_label]
  have he : (∑ j : Fin (2^k-1),
        conj (gradient (2^k-1) θ (retainedIndex j b)) *
          (ψ (fun _ => b)*gradient (2^k-1) θ j.castSucc)) =
      (∑ j : Fin (2^k-1), conj (gradient (2^k-1) θ (retainedIndex j b)) *
        gradient (2^k-1) θ j.castSucc)*ψ (fun _ => b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,endpoint_amplitude]
  have hk : (1 : ℕ) ≤ 2^k := Nat.one_le_two_pow
  rw [Nat.cast_sub hk]
  push_cast
  ring

/-- This version takes the amplitude of the actual native middle with
its extra work wires set to zero, then applies the two inverse clocks
on the gradient slice. -/
theorem zero_block_circuit :
    ∃ C E A B : ℕ, ∀ k : ℕ, ∃ (R : Register) (p : Program (Active k ⊕ R.Wire)),
      depth p ≤ 35*Manuscript.depthBound+119+Arithmetic.incrementDepth ∧
      Fintype.card (Active k ⊕ R.Wire) ≤
        2+k + (k+C*(k+5)^E) + Arithmetic.incrementWidth A B k ∧
      ∀ (θ : ℝ) (b : Bool) (ψ : Ket Unit),
        crun (unprepare k θ)
          (fun x => run p (cleanInput (middleInput k θ ψ))
            (Sum.elim (zeroFlagWord b x) (fun _ => false))) (fun _ => false) =
        (1-((2 : ℂ)^k)⁻¹) * Complex.exp ((θ*(b.toNat : ℝ) : ℝ)*Complex.I) * ψ (fun _ => b) := by
  obtain ⟨C,E,A,B,H⟩ := middle_circuit
  refine ⟨C,E,A,B,fun k => ?_⟩
  obtain ⟨R,p,d,w,e⟩ := H k
  refine ⟨R,p,d,w,fun θ b ψ => ?_⟩
  simp only [e]
  simpa [cleanInput,Function.comp_def] using zero_block k θ b ψ

end
end DepthReduction.Exact.PhaseGradientBlock
