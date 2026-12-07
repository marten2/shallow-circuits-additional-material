module

public import DepthReduction.Uniform.ShorCountTreeInput
public import DepthReduction.Uniform.ShorCountTreeNumbering

/-! # Data and padding ports for the numbered count layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

def inputWire : (d : ℕ) → Fin (size d) → Wires d
  | 0, _ => .inr (.inl ())
  | d+1, i =>
    if h : i.val < size d then .inr (.inl (.inl (inputWire d ⟨i.val,h⟩)))
    else .inr (.inl (.inr (inputWire d ⟨i.val-size d,by
      have fit := i.isLt
      change i.val < size d+size d at fit
      omega⟩)))

noncomputable def inputIndex : ℕ → ℕ → ℕ
  | 0, _ => 2
  | d+1, i =>
    if i < size d then size (d+1)+1+inputIndex d i
    else size (d+1)+1+(physicalWidth d+inputIndex d (i-size d))

set_option backward.isDefEq.respectTransparency false in
theorem numbering_input (d : ℕ) (i : Fin (size d)) :
    (numbering d (inputWire d i)).val = inputIndex d i.val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [inputWire,inputIndex]
    split
    · rw [numbering_left,ih]
    · rw [numbering_right,ih]

set_option backward.isDefEq.respectTransparency false in
theorem inputWire_injective (d : ℕ) : Function.Injective (inputWire d) := by
  induction d with
  | zero => intro a b _; exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; change a.val < 1 at ha; change b.val < 1 at hb; omega)
  | succ d ih =>
    intro a b h
    by_cases ha : a.val < size d <;> by_cases hb : b.val < size d
    · simp only [inputWire,dite_eq_left ha,dite_eq_left hb] at h
      apply Fin.ext
      exact congrArg (fun i : Fin (size d) => i.val)
        (ih (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))))
    · simp only [inputWire,dite_eq_left ha,dite_eq_right hb] at h
      cases Sum.inl.inj (Sum.inr.inj h)
    · simp only [inputWire,dite_eq_right ha,dite_eq_left hb] at h
      cases Sum.inl.inj (Sum.inr.inj h)
    · simp only [inputWire,dite_eq_right ha,dite_eq_right hb] at h
      have eq := congrArg Fin.val (ih (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h))))
      apply Fin.ext
      change a.val-size d = b.val-size d at eq
      omega

theorem inputWire_value (d : ℕ) (x : Fin (size d) → Bool) (i : Fin (size d)) :
    startWord d (assignment d x) (inputWire d i) = x i := by
  induction d with
  | zero =>
    change x ⟨0,by decide⟩ = x i
    congr 1
    apply Fin.ext
    have h := i.isLt
    change i.val < 1 at h
    change 0 = i.val
    omega
  | succ d ih =>
    rw [inputWire]
    split
    · rename_i h
      change startWord d (assignment d (fun j => x (j.castAdd (size d)))) (inputWire d ⟨i.val,h⟩) = _
      rw [ih]
      exact congrArg x (Fin.ext rfl)
    · rename_i h
      change startWord d (assignment d (fun j => x (j.natAdd (size d))))
        (inputWire d ⟨i.val-size d,by
          have fit := i.isLt
          change i.val < size d+size d at fit
          omega⟩) = _
      rw [ih]
      apply congrArg x
      apply Fin.ext
      change size d+(i.val-size d) = i.val
      omega

theorem paddedInputWire_value {n : ℕ} (x : Fin n → Bool) (i : Fin (size (paddedHeight n))) :
    startWord (paddedHeight n) (paddedAssignment x) (inputWire (paddedHeight n) i) = zeroPad x i := by
  exact inputWire_value (paddedHeight n) (zeroPad x) i

end DepthReduction.Uniform.ShorCountTree
