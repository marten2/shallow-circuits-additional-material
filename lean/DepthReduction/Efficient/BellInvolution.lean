module

public import DepthReduction.Efficient.ControlledInvolution
public import DepthReduction.NativeBellMatching
public import DepthReduction.SubsetShifts

/-! # The signed shift from two controlled Bell reflections -/

@[expose] public section

namespace DepthReduction.Efficient.BellInvolution

open Circuit
set_option synthInstance.maxSize 4096

variable {C : Type} (n : ℕ) [NeZero n]

def wire : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv

def first (positive : Bool) (j : Fin n) : Fin n :=
  (wire n).symm (Catalyst.A positive (wire n j))

def second (j : Fin n) : Fin n :=
  (wire n).symm (Catalyst.B (wire n j))

theorem first_involutive (positive : Bool) : Function.Involutive (first n positive) := by
  intro j
  simp only [first, Equiv.apply_symm_apply]
  rw [Catalyst.A_involution positive (wire n j), Equiv.symm_apply_apply]

theorem second_involutive : Function.Involutive (second n) := by
  intro j
  simp only [second, Equiv.apply_symm_apply]
  rw [Catalyst.B_involution (wire n j), Equiv.symm_apply_apply]

def offset (positive : Bool) : ZMod n := if positive then 1 else -1

def translated (positive : Bool) (j : Fin n) : Fin n :=
  (wire n).symm (wire n j + offset n positive)

theorem two_reflections (positive : Bool) (j : Fin n) :
    second n (first n positive j) = translated n positive j := by
  simp [first, second, translated, offset, Catalyst.shift]

theorem wire_eq_cast (j : Fin n) : wire n j = (j.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    apply ZMod.val_injective (m+1)
    exact (ZMod.val_natCast_of_lt j.isLt).symm

/-- The first circuit acts on the same physical reflection used to generate
the Bell edges. -/
theorem first_native (m : ℕ) [NeZero (2*m)] (positive : Bool) (j : Fin (2*m)) :
    first (2*m) positive j = NativeBellMatching.reflect m (if positive then 0 else 2) j := by
  apply (wire (2*m)).injective
  have cast (c : ℕ) :
      wire (2*m) (NativeBellMatching.reflect m c j) = (c : ZMod (2*m)) - wire (2*m) j := by
    rw [wire_eq_cast, wire_eq_cast]
    change (((2*m+c-j.val)%(2*m) : ℕ) : ZMod (2*m)) = _
    rw [ZMod.natCast_mod, Nat.cast_sub (show j.val ≤ 2*m+c by have := j.isLt; omega)]
    simp
  rw [cast]
  cases positive <;> simp [first, Catalyst.A]

theorem second_native (m : ℕ) [NeZero (2*m)] (j : Fin (2*m)) :
    second (2*m) j = NativeBellMatching.reflect m 1 j := by
  apply (wire (2*m)).injective
  simp only [second, Equiv.apply_symm_apply, Catalyst.B]
  rw [wire_eq_cast, wire_eq_cast]
  change _ = (((2*m+1-j.val)%(2*m) : ℕ) : ZMod (2*m))
  rw [ZMod.natCast_mod, Nat.cast_sub (show j.val ≤ 2*m+1 by have := j.isLt; omega)]
  simp

theorem matching_partner (m : ℕ) [NeZero (2*m)] (positive flip : Bool) (j : Fin (2*m)) :
    NativeBellMatching.partner m positive flip j =
      if flip then first (2*m) positive (second (2*m) (first (2*m) positive j))
      else second (2*m) j := by
  simp [NativeBellMatching.partner, first_native, second_native]

theorem first_parity (m : ℕ) [NeZero (2*m)] (positive : Bool) (j : Fin (2*m)) :
    (first (2*m) positive j).val % 2 = j.val % 2 := by
  rw [first_native]
  change ((2*m+(if positive then 0 else 2)-j.val)%(2*m))%2 = _
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  have bound := j.isLt
  cases positive <;> simp <;> omega

theorem second_parity (m : ℕ) [NeZero (2*m)] (j : Fin (2*m)) :
    (second (2*m) j).val % 2 = 1 - j.val % 2 := by
  rw [second_native]
  change ((2*m+1-j.val)%(2*m))%2 = _
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  have bound := j.isLt
  omega

/-- The amplitude reindexing of a selected shift, with the selectors intact. -/
def shiftWord (positive : Bool) (xs : List C) (x : C ⊕ Fin n → Bool) : C ⊕ Fin n → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun j =>
    x (.inr (if ControlledInvolution.fire xs x then translated n positive j else j)))

theorem moved_eq_shift (positive : Bool) (xs : List C) (x : C ⊕ Fin n → Bool) :
    ControlledInvolution.moved (first n positive) xs
        (ControlledInvolution.moved (second n) xs x) =
      shiftWord n positive xs x := by
  have sel : ControlledInvolution.fire xs (ControlledInvolution.moved (second n) xs x) =
      ControlledInvolution.fire xs x := rfl
  funext j
  cases j with
  | inl c => rfl
  | inr j =>
    change ControlledInvolution.moved (second n) xs x
        (.inr (if ControlledInvolution.fire xs (ControlledInvolution.moved (second n) xs x)
          then first n positive j else j)) = _
    rw [sel]
    cases h : ControlledInvolution.fire xs x <;>
      simp [h, ControlledInvolution.moved, shiftWord, two_reflections]

theorem shiftWord_injective (positive : Bool) (xs : List C) :
    Function.Injective (shiftWord n positive xs) := by
  intro x y h
  rw [← moved_eq_shift n positive xs x, ← moved_eq_shift n positive xs y] at h
  exact (ControlledInvolution.moved_involutive _ (second_involutive n) xs).injective
    ((ControlledInvolution.moved_involutive _ (first_involutive n positive) xs).injective h)

def hot (q : ZMod n) (j : Fin n) : Bool := decide (wire n j = q)

def nextLabel (positive : Bool) (xs : List C) (v : C → Bool) (q : ZMod n) : ZMod n :=
  if Junction.parity (xs.map v) then q + offset n positive else q

omit [NeZero n] in
theorem nextLabel_registerStep (positive : Bool) (xs : List C) (v : C → Bool)
    (q : ZMod n) (bits : List Bool) (m : Catalyst.Mask bits)
    (selectors : Catalyst.controls bits false false m = (positive, Junction.parity (xs.map v))) :
    nextLabel n positive xs v q = Catalyst.registerStep bits m q := by
  simp [nextLabel, Catalyst.registerStep, selectors, Catalyst.shift, offset]

theorem shiftWord_hot (positive : Bool) (xs : List C) (v : C → Bool) (q : ZMod n) :
    shiftWord n positive xs (Sum.elim v (hot n (nextLabel n positive xs v q))) =
      Sum.elim v (hot n q) := by
  let z := Sum.elim v (hot n (nextLabel n positive xs v q))
  have sel : ControlledInvolution.fire xs z = Junction.parity (xs.map v) := rfl
  funext w
  cases w with
  | inl c => rfl
  | inr j =>
    change hot n (nextLabel n positive xs v q)
      (if ControlledInvolution.fire xs z then translated n positive j else j) = hot n q j
    rw [sel]
    cases h : Junction.parity (xs.map v) <;> simp [nextLabel, hot, translated, h]

variable [DecidableEq C] [Fintype C]

abbrev Work (positive : Bool) (xs : List C) :=
  ControlledInvolution.Work (first n positive) xs ⊕ ControlledInvolution.Work (second n) xs

noncomputable def program (positive : Bool) (xs : List C) :
    Program ((C ⊕ Fin n) ⊕ Work n positive xs) :=
  onSharedData (ControlledInvolution.compile (first n positive) (first_involutive n positive) xs)
    (ControlledInvolution.compile (second n) (second_involutive n) xs)

theorem exact_action (positive : Bool) (xs : List C) (ψ : Ket (C ⊕ Fin n)) :
    run (program n positive xs) (cleanInput ψ) =
      cleanInput (fun x => ψ (shiftWord n positive xs x)) := by
  rw [program, onSharedData_exact _ _ _ _
    (ControlledInvolution.exact_action _ _ _) (ControlledInvolution.exact_action _ _ _)]
  exact congrArg cleanInput (funext fun x => congrArg ψ (moved_eq_shift n positive xs x))

/-- A one-hot catalyst register acquires exactly the specified signed
shift, with its controls and clean scratch preserved. -/
theorem basis_action (positive : Bool) (xs : List C) (v : C → Bool) (q : ZMod n) :
    run (program n positive xs) (cleanInput (NativeBank.basis (Sum.elim v (hot n q)))) =
      cleanInput (NativeBank.basis (Sum.elim v (hot n (nextLabel n positive xs v q)))) := by
  rw [exact_action]
  apply congrArg cleanInput
  funext x
  have eq : shiftWord n positive xs x = Sum.elim v (hot n q) ↔
      x = Sum.elim v (hot n (nextLabel n positive xs v q)) := by
    rw [← shiftWord_hot n positive xs v q]
    exact (shiftWord_injective n positive xs).eq_iff
  simp [NativeBank.basis, eq]

theorem program_depth (positive : Bool) (xs : List C) :
    depth (program n positive xs) = 26 := by
  rw [program, onSharedData_depth, ControlledInvolution.compile_depth, ControlledInvolution.compile_depth]

end DepthReduction.Efficient.BellInvolution
