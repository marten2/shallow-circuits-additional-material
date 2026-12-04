module

public import DepthReduction.Exact.ArithmeticBank
public import DepthReduction.Exact.ObliviousAA

/-! # Exact circuit for the all-zero ancilla reflection -/

@[expose] public section

namespace DepthReduction.Exact

open Circuit NativeBank ObliviousAA
open Paper.Composition (Register)

noncomputable section

variable {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A]

/-- Reflection about the orthogonal complement of the all-zero work
sector, in the amplitude convention used by native circuits. -/
def zeroReflection (ψ : Ket (L ⊕ A)) : Ket (L ⊕ A) := fun x =>
  if ∀ a : A, x (.inr a) = false then -ψ x else ψ x

theorem zeroReflection_is_reflect (ψ : RegisterKet (L ⊕ A)) :
    zeroReflection ψ.ofLp = (ObliviousAA.reflect (cleanEmbedding L A) ψ).ofLp := by
  funext x
  by_cases h : ∀ a : A, x (.inr a) = false
  · have eq : Sum.elim (x ∘ Sum.inl) (fun _ => false) = x := by
      funext i
      cases i with
      | inl l => rfl
      | inr a => exact (h a).symm
    rw [zeroReflection,ite_eq_left h]
    simp only [reflect,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    rw [cleanEmbedding_apply,cleanInput,ite_eq_left h,cleanCompression_apply,eq]
    ring
  · rw [zeroReflection,ite_eq_right h]
    simp only [reflect,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    rw [cleanEmbedding_apply,cleanInput,ite_eq_right h,mul_zero,sub_zero]

def flipAll (A : Type) [Fintype A] [DecidableEq A] : Program A :=
  (NativePauli.program (fun _ : Fin (Fintype.card A) => true) (fun _ => false)).map
    (Layer.rename (Fintype.equivFin A).symm.toEmbedding)

private theorem flipAll_action (ψ : Ket A) : run (flipAll A) ψ = ψ ∘ fun x i => !x i := by
  let e := Fintype.equivFin A
  have h : relabel e.symm (relabel e ψ) = ψ := by
    funext x
    simp [relabel,Function.comp_def]
  conv_lhs => rw [← h]
  change run ((NativePauli.program _ _).map (Layer.rename e.symm.toEmbedding)) (relabel e.symm (relabel e ψ)) = _
  rw [rename_run,NativePauli.exact_action]
  funext x
  have zeroWeight (y : Fin (Fintype.card A) → Bool) : PauliRigidity.weight (fun _ => false) y = 1 := by
    simp [PauliRigidity.weight,Slots.phase]
  have shift (y : Fin (Fintype.card A) → Bool) : PauliRigidity.shift (fun _ => true) y = fun i => !y i := by
    funext i
    simp [PauliRigidity.shift]
  simp only [relabel,PauliRigidity.pauli,zeroWeight,one_mul,shift,Equiv.symm_symm,Function.comp_apply]
  apply congrArg ψ
  funext i
  simp [Function.comp_def]

def flipWork : Program (L ⊕ A) := parallel ([] : Program L) (flipAll A)

theorem flipWork_action (ψ : Ket (L ⊕ A)) :
    run flipWork ψ = ψ ∘ fun x => Sum.elim (x ∘ Sum.inl) (fun a => !x (.inr a)) :=
  funext (ControlledIncrement.parallel_right_word _ _ flipAll_action ψ)

/-- Complement all private wires, use a single exact phase monomial,
and undo the complement. This implements the physical reflection with
a separate clean workspace at fixed depth and polynomial width. -/
theorem zeroReflection_native :
    ∃ C E, ∀ {L A : Type} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq A],
      ∃ (R : Register) (p : Program ((L ⊕ A) ⊕ R.Wire)),
        depth p ≤ 70*Manuscript.depthBound+256 ∧
        Fintype.card ((L ⊕ A) ⊕ R.Wire) ≤ Fintype.card (L ⊕ A)+C*(Fintype.card A+5)^E ∧
        ∀ ψ, run p (cleanInput ψ) = cleanInput (zeroReflection ψ) := by
  classical
  obtain ⟨C,E,H⟩ := ArithmeticBank.phase_bank
  refine ⟨C,E,fun {L A} _ _ _ _ => ?_⟩
  let term : List (L ⊕ A) := (Finset.univ : Finset A).toList.map Sum.inr
  have hlen : term.length = Fintype.card A := by simp [term]
  obtain ⟨R,p,d,w,h⟩ := H [term] (Fintype.card A) (by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact hlen.le)
  let f := parallel (flipWork (L := L) (A := A)) ([] : Program R.Wire)
  refine ⟨R,f++p++f,?_,by simpa using w,fun ψ => ?_⟩
  · have df : depth f = 6 := rfl
    simp only [depth,List.length_append] at d df ⊢
    omega
  · rw [run_append,run_append]
    simp only [f,logical_action,h,flipWork_action]
    apply congrArg cleanInput
    funext x
    let flip := fun (x : L ⊕ A → Bool) => Sum.elim (x ∘ Sum.inl) fun a => !x (.inr a)
    have twice : flip (flip x) = x := by
      funext j
      cases j <;> simp [flip,Function.comp_def]
    have terms : term.all (flip x) = true ↔ ∀ a : A, x (.inr a) = false := by
      simp [term,List.all_eq_true,flip]
    change Slots.phase (Bank.eval [term] (flip x)) * ψ (flip (flip x)) = _
    rw [twice]
    simp only [Bank.eval,List.foldr_cons,List.foldr_nil,Bool.xor_false]
    by_cases hz : ∀ a : A, x (.inr a) = false
    · rw [terms.mpr hz]
      simp [zeroReflection,hz,Slots.phase]
    · have hfalse : term.all (flip x) = false := Bool.eq_false_iff.mpr (fun ht => hz (terms.mp ht))
      rw [hfalse]
      simp [zeroReflection,hz,Slots.phase]

end
end DepthReduction.Exact
