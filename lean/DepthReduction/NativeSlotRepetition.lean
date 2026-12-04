module

public import DepthReduction.NativeSlotWord

/-! # Native preparation of a Fourier slot repetition register -/

@[expose] public section

namespace DepthReduction.Circuit.NativeSlots

/-- The innermost wire holds the original qubit. -/
def live : (k : ℕ) → Wire k
  | 0 => ()
  | k+1 => .inr (live k)

/-- An arbitrary amplitude on the live wire with all added slots initialized to zero. -/
def input (k : ℕ) (f : Bool → ℂ) (x : Wire k → Bool) : ℂ :=
  if ∀ j, j ≠ live k → x j = false then f (x (live k)) else 0

def repetition (k : ℕ) : Program (Wire k) :=
  serial [.H (live k),.fanout (live k) (Finset.univ.erase (live k)) (by simp)]

theorem repetition_depth (k : ℕ) : depth (repetition k) = 2 := rfl

private theorem input_H (k : ℕ) (f : Bool → ℂ) :
    (Gate.H (live k)).act (input k f) = input k (Slots.H f) := by
  funext x
  have stable (b : Bool) : (∀ j, j ≠ live k → Function.update x (live k) b j = false) ↔
      ∀ j, j ≠ live k → x j = false := by
    constructor <;> intro h j hj <;> simpa [Function.update_of_ne hj] using h j hj
  simp only [Gate.act,Slots.H,input,stable,Function.update_self]
  split_ifs <;> simp

private theorem repeat_value (k : ℕ) (f : Bool → ℂ) (x : Wire k → Bool) :
    lift k (Slots.repeatBit k f) x = if ∀ i, x i = x (live k) then f (x (live k)) else 0 := by
  induction k generalizing f with
  | zero =>
    have h : ∀ i : Wire 0, x i = x (live 0) := fun ⟨⟩ => rfl
    rw [ite_eq_left h]; rfl
  | succ k ih =>
    let y : Wire k → Bool := x ∘ Sum.inr
    have allBits : (∀ i, x i = x (live (k+1))) ↔
        (∀ j, y j = y (live k)) ∧ x (.inl ()) = y (live k) := by
      constructor
      · intro h; exact ⟨fun j => h (.inr j),h (.inl ())⟩
      · rintro ⟨rest,head⟩ (⟨⟩|j); exact head; exact rest j
    change lift k (Slots.repeatBit k (fun b => if x (.inl ()) = b then f b else 0)) y = _
    rw [ih]
    rw [← ite_and]
    exact if_congr allBits.symm rfl rfl

/-- A live H and one disjoint-target fanout prepare the repeated Fourier bit,
including every zero amplitude off the repetition subspace. -/
theorem repetition_exact (k : ℕ) (f : Bool → ℂ) :
    run (repetition k) (input k f) = lift k (Slots.repeatBit k (Slots.H f)) := by
  rw [repetition,run_serial,sweep_cons,sweep_cons,sweep_nil,input_H]
  funext x
  let q := live k
  let ts := Finset.univ.erase q
  change input k (Slots.H f) (flipTargets q ts x) = _
  have equal : (∀ j, j ≠ live k → flipTargets q ts x j = false) ↔ ∀ j, x j = x (live k) := by
    constructor
    · intro h j
      by_cases hj : j = q
      · exact congrArg x hj
      · have val := h j hj
        simpa [flipTargets,ts,hj,q] using val
    · intro h j hj
      simp [flipTargets,ts,q,hj,h j]
  rw [repeat_value,input]
  simp only [equal]
  simp [flipTargets,ts,q]

end DepthReduction.Circuit.NativeSlots
