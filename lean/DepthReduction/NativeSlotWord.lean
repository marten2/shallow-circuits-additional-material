module

public import DepthReduction.LinearAction

/-! # Physical wires for the Fourier slot register -/

@[expose] public section

namespace DepthReduction.Circuit.NativeSlots

def Wire : ℕ → Type
  | 0 => Unit
  | k+1 => Unit ⊕ Wire k

instance wireFin : (k : ℕ) → Fintype (Wire k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := wireFin k; inferInstanceAs (Fintype (Unit ⊕ Wire k))

instance wireEq : (k : ℕ) → DecidableEq (Wire k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := wireEq k; inferInstanceAs (DecidableEq (Unit ⊕ Wire k))

def bits : (k : ℕ) → (Wire k → Bool) ≃ Slots.Word k
  | 0 => { toFun := fun x => x (), invFun := fun b _ => b,
           left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  | k+1 => {
    toFun := fun x => (x (.inl ()), bits k (x ∘ Sum.inr))
    invFun := fun w => Sum.elim (fun _ => w.1) ((bits k).symm w.2)
    left_inv := by
      intro x; funext i
      cases i with
      | inl a => cases a; rfl
      | inr j => change (bits k).symm (bits k _) j = _; rw [Equiv.symm_apply_apply]; rfl
    right_inv := by
      rintro ⟨b,w⟩
      change (b,bits k ((bits k).symm w)) = _
      rw [Equiv.apply_symm_apply] }

def lift (k : ℕ) (f : Slots.Word k → ℂ) : Ket (Wire k) := f ∘ bits k

theorem wire_card (k : ℕ) : Fintype.card (Wire k) = k+1 := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Unit ⊕ Wire k) = k+1+1
    rw [Fintype.card_sum,Fintype.card_unit,ih]; omega

end DepthReduction.Circuit.NativeSlots
