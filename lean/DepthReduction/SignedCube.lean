module

public import DepthReduction.NativeBank

/-! # Preparing a signed uniform superposition of binary words -/

@[expose] public section

namespace DepthReduction.Circuit.SignedCube

variable {A : Type*} [DecidableEq A] [Fintype A]

/-- Hadamards on all coordinates share one native clock. -/
noncomputable def uniformLayer : Layer A :=
  let qs := (Finset.univ : Finset A).toList
  ⟨qs.map Gate.H, List.Pairwise.map _ (fun a b (ne : a ≠ b) => by
    simpa [Gate.support] using ne) (Finset.nodup_toList _)⟩

noncomputable def program (q : A) : Program A := [uniformLayer] ++ serial (zGate q)

theorem depth_program (q : A) : depth (program q) = 3 := rfl

private noncomputable def partialState (qs : List A) (s : ℂ) (x : A → Bool) : ℂ :=
  if ∀ j ∈ qs, x j = false then s else 0

private theorem release (a : A) (qs : List A) (fresh : a ∉ qs) (s : ℂ) :
    (Gate.H a).act (partialState (a::qs) s) = partialState qs (Slots.scale * s) := by
  funext x
  have agrees (j : A) (hj : j ∈ qs) (b : Bool) :
      Function.update x a b j = x j :=
    Function.update_of_ne (by rintro rfl; exact fresh hj) ..
  have test (b : Bool) : (∀ j ∈ a::qs, Function.update x a b j = false) ↔
      b = false ∧ ∀ j ∈ qs, x j = false := by
    simp only [List.forall_mem_cons, Function.update_self]
    constructor <;> rintro ⟨hb,h⟩ <;> refine ⟨hb,fun j hj => ?_⟩
    · simpa only [agrees j hj] using h j hj
    · rw [agrees j hj]; exact h j hj
  simp only [Gate.act,Slots.H,partialState,test]
  split_ifs <;> simp_all

private theorem sweep_uniform (qs : List A) (nd : qs.Nodup) (s : ℂ) :
    sweep (qs.map Gate.H) (partialState qs s) = fun _ => Slots.scale ^ qs.length * s := by
  induction qs generalizing s with
  | nil => funext x; simp [partialState]
  | cons a qs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,sweep_cons,release a qs fresh,ih tail,List.length_cons,pow_succ,mul_assoc]

theorem uniform_action (x : A → Bool) :
    run [uniformLayer] (NativeBank.basis (fun _ : A => false)) x = Slots.scale ^ Fintype.card A := by
  classical
  let qs := (Finset.univ : Finset A).toList
  have initial : NativeBank.basis (fun _ : A => false) = partialState qs 1 := by
    funext y
    unfold NativeBank.basis partialState
    have same : y = (fun _ => false) ↔ ∀ j ∈ qs, y j = false := by simp [qs,funext_iff]
    split_ifs <;> tauto
  rw [run_singleton,initial]
  change sweep (qs.map Gate.H) _ x = _
  rw [sweep_uniform qs (Finset.nodup_toList _) 1]
  simp [qs]

theorem exact_action (q : A) (x : A → Bool) :
    run (program q) (NativeBank.basis (fun _ : A => false)) x =
      Slots.scale ^ Fintype.card A * Slots.phase (x q) := by
  rw [program,run_append,run_serial,zGate_act,uniform_action,mul_comm]

end DepthReduction.Circuit.SignedCube
