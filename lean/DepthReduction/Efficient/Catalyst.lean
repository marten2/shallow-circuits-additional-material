module

public import DepthReduction.Efficient.Factory
public import DepthReduction.SubsetShifts
public import DepthReduction.Junction

/-! # Translation of the optimized catalyst

The phase uses the canonical residue of the total one-hot label. In oriented
coordinates a subset control increments a word by one. The low-plane degree
conditions are preserved by the binary carry recurrence.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open Circuit Bank Catalyst

noncomputable def totalPhase (k : ℕ) (total : ZMod (2^k)) : ℂ :=
  eighthRoot ^ exponent k (total.val / 2^lowPlanes k)

private theorem split_half (k u : ℕ) (lo : 3 ≤ k) :
    ((u+2^(k-1)) % 2^k)/2^lowPlanes k =
      (u/2^lowPlanes k + 2^(quotientBits k-1))%2^quotientBits k := by
  have hp : lowPlanes k ≤ k - 3 := Nat.min_le_left _ _
  have modulus : (2:ℕ)^k = 2^lowPlanes k * 2^quotientBits k := by
    rw [← pow_add, quotientBits, Nat.add_sub_of_le (by omega : lowPlanes k ≤ k)]
  have half : (2:ℕ)^(k-1) = 2^lowPlanes k * 2^(quotientBits k-1) := by
    rw [← pow_add, quotientBits]
    congr 1
    omega
  rw [half, modulus, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

theorem totalPhase_half (k : ℕ) (lo : 3 ≤ k) (u : ZMod (2^k)) :
    totalPhase k (u+(2^(k-1) : ℕ)) = -totalPhase k u := by
  have h := split_half k u.val lo
  have less : 2^(k-1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [totalPhase,totalPhase,ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt less,h]
  simp only [exponent,Nat.mod_mod]
  change eighthRoot ^ exponent k (u.val/2^lowPlanes k+2^(quotientBits k-1)) = _
  rw [exponent_half k _ lo,← pow_eq_pow_mod _ root_eight,pow_add,root_four]
  simp [exponent]

/-- All actual signed subset shifts impart the desired phase to the
optimized coefficient on every tuple of physical one-hot words. -/
theorem subset_phase (x : Bool) (xs : List Bool) (lo : 3 ≤ xs.length+1)
    (r : Mask (x::xs) → ZMod (2^(xs.length+1))) :
    totalPhase (xs.length+1) (∑ m, registerStep (x::xs) m (r m)) =
      (if (x::xs).all id then -1 else 1) * totalPhase (xs.length+1) (∑ m,r m) := by
  simp only [registerStep_eq,Finset.sum_add_distrib,← Int.cast_sum,sum_weight,signed_shifts]
  cases h : (x::xs).all id
  · simp
  · simpa using totalPhase_half (xs.length+1) lo (∑ m,r m)

/-- A Boolean plane with an ANF of the given degree, vanishing at the empty mask. -/
def Plane (d : ℕ) (f : (α → Bool) → Bool) :=
  ∃ p : Poly α, degreeLE p d ∧ (∀ v, eval p v = f v) ∧ f (fun _ => false) = false

theorem Plane.xor {f g : (α → Bool) → Bool} (h : Plane d f) (h' : Plane d g) :
    Plane d (fun s => xor (f s) (g s)) := by
  obtain ⟨p,hp,ep,fp⟩ := h
  obtain ⟨q,hq,eq,fq⟩ := h'
  exact ⟨p++q,degree_add hp hq,fun v => by rw [eval_add,ep,eq],by simp [fp,fq]⟩

theorem Plane.and {f g : (α → Bool) → Bool} (h : Plane d f) (h' : Plane e g) :
    Plane (d+e) (fun s => f s && g s) := by
  obtain ⟨p,hp,ep,fp⟩ := h
  obtain ⟨q,hq,eq,_⟩ := h'
  exact ⟨mul p q,degree_mul hp hq,fun v => by rw [eval_mul,ep,eq],by simp [fp]⟩

/-- Parity of the selected coordinates of a subset mask is a degree-one control. -/
theorem subset_control (xs : List α) :
    Plane 1 (fun s => Junction.parity (xs.map s)) := by
  refine ⟨sum (xs.map lit),?_,?_,?_⟩
  · apply degree_sum; intro q h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h; exact degree_lit w
  · intro v; simp [Junction.eval_sum,eval_lit,Function.comp_def]
  · induction xs with
    | nil => rfl
    | cons x xs ih => simpa [Junction.parity] using ih

def carry (bits : ℕ → (α → Bool) → Bool) (fire : (α → Bool) → Bool) : ℕ → (α → Bool) → Bool
  | 0 => fire
  | j+1 => fun s => bits j s && carry bits fire j s

def increment (bits : ℕ → (α → Bool) → Bool) (fire : (α → Bool) → Bool) (j : ℕ) :=
  fun s => xor (bits j s) (carry bits fire j s)

/-- Low bit planes of an oriented word remain in the code after a
degree-one subset control increments it. -/
theorem support_shift {bits : ℕ → (α → Bool) → Bool} {fire : (α → Bool) → Bool}
    (low : ∀ j < p, Plane (2^j) (bits j)) (ctrl : Plane 1 fire) :
    ∀ j < p, Plane (2^j) (increment bits fire j) := by
  have hc (j : ℕ) (hj : j ≤ p) : Plane (2^j) (carry bits fire j) := by
    induction j with
    | zero => exact ctrl
    | succ j ih =>
      simpa [pow_succ,Nat.mul_two,carry] using (low j (by omega)).and (ih (by omega))
  intro j hj
  exact (low j hj).xor (hc j hj.le)

/-- The bit recursion used in the support proof is actual modular increment. -/
def lowValue (bits : ℕ → (α → Bool) → Bool) (s : α → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => lowValue bits s j + 2^j*(bits j s).toNat

theorem increment_value (bits : ℕ → (α → Bool) → Bool) (fire : (α → Bool) → Bool)
    (s : α → Bool) (j : ℕ) :
    lowValue (increment bits fire) s j + 2^j*(carry bits fire j s).toNat =
      lowValue bits s j + (fire s).toNat := by
  induction j with
  | zero => simp [lowValue,carry]
  | succ j ih =>
    simp only [lowValue,increment,carry,pow_succ]
    cases h : bits j s <;> cases c : carry bits fire j s <;>
      simp [c] at ih ⊢ <;> omega

end DepthReduction.Efficient.Factory
