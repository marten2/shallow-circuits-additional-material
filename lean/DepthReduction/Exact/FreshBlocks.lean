module

public import DepthReduction.PassComposition

/-! # Multiplying zero blocks on separate private registers -/

@[expose] public section

namespace DepthReduction.Exact.FreshBlocks

open Circuit

noncomputable section

/-- Contract the output with the zero word on the private register. -/
def projectZero {L A : Type} (χ : Ket (L ⊕ A)) : Ket L :=
  fun x => χ (Sum.elim x (fun _ => false))

/-- The input work word is also zero. -/
def block {L A : Type} [Fintype A] (T : Ket (L ⊕ A) → Ket (L ⊕ A)) : Ket L → Ket L :=
  fun ψ => projectZero (T (cleanInput ψ))

variable {L A B : Type}

/-- First module on the logical wires and its private register, with
the second register held fixed. -/
def first (T : Ket (L ⊕ A) → Ket (L ⊕ A)) (χ : Ket ((L ⊕ A) ⊕ B)) :
    Ket ((L ⊕ A) ⊕ B) :=
  fun x => T (fun y => χ (Sum.elim y (x ∘ Sum.inr))) (x ∘ Sum.inl)

/-- Second module on the same logical wires and the second private
register, with the first register held fixed. -/
def second (T : Ket (L ⊕ B) → Ket (L ⊕ B)) (χ : Ket ((L ⊕ A) ⊕ B)) :
    Ket ((L ⊕ A) ⊕ B) :=
  fun x =>
    T (fun y => χ (Sum.elim (Sum.elim (y ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr)) (y ∘ Sum.inr)))
      (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr))

/-- Postselecting the two separate private registers multiplies the
zero blocks in circuit order. This identity allows arbitrary leakage in
either module before the final projection. -/
theorem composed_block [Fintype A] [Fintype B]
    (T : Ket (L ⊕ A) → Ket (L ⊕ A)) (U : Ket (L ⊕ B) → Ket (L ⊕ B)) (ψ : Ket L)
    (linearT : ∀ (z : ℂ) χ, T (z • χ) = z • T χ) :
    projectZero (A := A) (projectZero (A := B)
      (second U (first T (cleanInput (A := B) (cleanInput (A := A) ψ))))) =
    block U (block T ψ) := by
  funext x
  change U _ (Sum.elim x (fun _ => false)) = U _ (Sum.elim x (fun _ => false))
  apply congrArg (fun φ => U φ (Sum.elim x (fun _ => false)))
  funext y
  let a := fun _ : A => false
  let b := y ∘ Sum.inr
  let z := y ∘ Sum.inl
  change T (fun v => cleanInput (A := B) (cleanInput (A := A) ψ) (Sum.elim v b))
    (Sum.elim z a) = cleanInput (block T ψ) y
  by_cases hb : ∀ j, b j = false
  · have eq : (fun v => cleanInput (A := B) (cleanInput (A := A) ψ) (Sum.elim v b)) =
        cleanInput (A := A) ψ := by
      funext v
      change (if ∀ j, b j = false then cleanInput ψ v else 0) = cleanInput ψ v
      rw [ite_eq_left hb]
    rw [eq]
    change _ = if ∀ j, b j = false then T (cleanInput ψ) (Sum.elim z a) else 0
    rw [ite_eq_left hb]
  · have eq : (fun v => cleanInput (A := B) (cleanInput (A := A) ψ) (Sum.elim v b)) = 0 := by
      funext v
      change (if ∀ j, b j = false then cleanInput ψ v else 0) = 0
      rw [ite_eq_right hb]
    have tz : T 0 = 0 := by simpa using linearT 0 (0 : Ket (L ⊕ A))
    rw [eq,tz]
    change _ = if ∀ j, b j = false then _ else 0
    rw [ite_eq_right hb]
    rfl

/-- If the two blocks have scalar success amplitudes, the composed
amplitude is their product and the ideal actions compose. -/
theorem composed_scalar [Fintype A] [Fintype B]
    (T : Ket (L ⊕ A) → Ket (L ⊕ A)) (U : Ket (L ⊕ B) → Ket (L ⊕ B))
    (f g : Ket L → Ket L) (α β : ℂ) (ψ : Ket L)
    (linearT : ∀ (z : ℂ) χ, T (z • χ) = z • T χ)
    (linearG : ∀ (z : ℂ) χ, g (z • χ) = z • g χ)
    (ht : ∀ χ, block T χ = α • f χ) (hu : ∀ χ, block U χ = β • g χ) :
    projectZero (A := A) (projectZero (A := B)
      (second U (first T (cleanInput (A := B) (cleanInput (A := A) ψ))))) =
    (β*α) • g (f ψ) := by
  rw [composed_block T U ψ linearT,hu,ht,linearG,smul_smul]

open Paper.Composition (Register)

/-- A logical operation with a fresh work register and a fixed
postselection amplitude. -/
structure Module (L : Type) [DecidableEq L] where
  work : Register
  apply : Ket (L ⊕ work.Wire) → Ket (L ⊕ work.Wire)
  hom : ∀ (z : ℂ) χ, apply (z • χ) = z • apply χ
  ideal : Ket L → Ket L
  idealHom : ∀ (z : ℂ) χ, ideal (z • χ) = z • ideal χ
  amplitude : ℂ
  correct : ∀ ψ, block apply ψ = amplitude • ideal ψ

variable [DecidableEq L]

/-- Combine two modules on a disjoint union of their work registers. -/
def Module.then (a b : Module L) : Module L := by
  let e := Equiv.sumAssoc L a.work.Wire b.work.Wire
  let W := a.work.sum b.work
  refine ⟨W,fun ψ => relabel e (second b.apply (first a.apply (relabel e.symm ψ))),?_,
    b.ideal ∘ a.ideal,?_,b.amplitude*a.amplitude,?_⟩
  · intro z ψ
    funext x
    have fa : first a.apply (relabel e.symm (z • ψ)) =
        z • first a.apply (relabel e.symm ψ) := by
      funext y
      change a.apply (z • fun v => (relabel e.symm ψ) (Sum.elim v (y ∘ Sum.inr))) _ = _
      rw [a.hom]
      rfl
    have sb (χ : Ket ((L ⊕ a.work.Wire) ⊕ b.work.Wire)) :
        second b.apply (z • χ) = z • second b.apply χ := by
      funext y
      change b.apply (z • fun v =>
        χ (Sum.elim (Sum.elim (v ∘ Sum.inl) (y ∘ Sum.inl ∘ Sum.inr)) (v ∘ Sum.inr))) _ = _
      rw [b.hom]
      rfl
    rw [fa,sb]
    rfl
  · intro z χ
    simp only [Function.comp_apply,a.idealHom,b.idealHom]
  · intro ψ
    have input : relabel e.symm (cleanInput (A := a.work.Wire ⊕ b.work.Wire) ψ) =
        cleanInput (A := b.work.Wire) (cleanInput (A := a.work.Wire) ψ) := by
      rw [← nested_input (A := a.work.Wire) (B := b.work.Wire) ψ]
      funext x
      simp [relabel,e,Function.comp_def]
    change projectZero (relabel e (second b.apply (first a.apply (relabel e.symm (cleanInput ψ))))) = _
    rw [input]
    change projectZero (projectZero (second b.apply (first a.apply (cleanInput (cleanInput ψ))))) = _
    exact composed_scalar _ _ _ _ _ _ ψ a.hom b.idealHom a.correct b.correct

def Module.identity (L : Type) [DecidableEq L] : Module L :=
  ⟨⟨Empty,inferInstance,inferInstance⟩,id,fun _ _ => rfl,id,fun _ _ => rfl,1,fun ψ => by
    funext x
    simp [block,projectZero,cleanInput]⟩

/-- Compose a list of modules while assigning a fresh work register to
each occurrence, including repeated uses of the same gadget. -/
def schedule : List (Module L) → Module L
  | [] => Module.identity L
  | m::ms => m.then (schedule ms)

/-- A sequential family gives one factor of its postselection
amplitude per module. -/
theorem schedule_amplitude (ms : List (Module L)) :
    (schedule ms).amplitude = (ms.map Module.amplitude).prod := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change (schedule ms).amplitude * m.amplitude = _
    rw [ih,mul_comm]
    rfl

theorem schedule_zero_block (ms : List (Module L)) (ψ : Ket L) :
    block (schedule ms).apply ψ = (ms.map Module.amplitude).prod • (schedule ms).ideal ψ := by
  rw [← schedule_amplitude]
  exact (schedule ms).correct ψ

end
end DepthReduction.Exact.FreshBlocks
