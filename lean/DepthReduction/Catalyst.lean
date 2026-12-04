module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # Signed subset shifts and catalyst Bell readout -/

@[expose] public section

namespace DepthReduction.Catalyst

/-- Sum over subsets with coefficient (-1)^|S|. The second recursive call
includes the head in the subset. Its bit is accumulated in the subset parity. -/
def alternating : List Bool → Bool → ℤ
  | [], c => if c then 1 else 0
  | x :: xs, c => alternating xs c - alternating xs (xor c x)

private theorem difference (xs : List Bool) :
    alternating xs true - alternating xs false =
      if xs.all id then (2 : ℤ) ^ xs.length else 0 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [alternating, pow_succ] at *
    split at ih <;> simp_all; omega

/-- The negative alternating sum counts exactly the signed shifts. The empty
subset has parity zero, so it contributes nothing. -/
theorem signed_shifts (x : Bool) (xs : List Bool) :
    -alternating (x :: xs) false =
      if (x :: xs).all id then (2 : ℤ) ^ xs.length else 0 := by
  cases x <;> simp [alternating]
  simpa [sub_eq_add_neg, add_comm] using difference xs

variable {N : ℕ}

/-- First involution for each of the two signs of a shift. -/
def A (positive : Bool) (j : ZMod N) := (if positive then 0 else 2) - j

/-- Common second involution. -/
def B (j : ZMod N) := 1 - j

theorem A_involution (p : Bool) : Function.Involutive (A (N := N) p) := by
  intro j; simp [A]

theorem B_involution : Function.Involutive (B (N := N)) := by
  intro j; simp [B]

theorem shift (p : Bool) (j : ZMod N) :
    B (A p j) = j + (if p then 1 else -1) := by
  cases p <;> simp [A, B] <;> ring

/-- Unnormalized amplitude of the difference of the two uniform sum sectors. -/
def amplitude (half total : ZMod N) : ℤ :=
  (if total = 0 then 1 else 0) - (if total = half then 1 else 0)

theorem half_shift {half : ZMod N} (orderTwo : half + half = 0) (s : ZMod N) :
    amplitude half (s + half) = -amplitude half s := by
  have hz : s + half = 0 ↔ s = half := by
    rw [← orderTwo, add_left_inj]
  simp only [amplitude, hz, add_eq_right, neg_sub]

/-- The actual tensor of subset registers picks up the product sign. Each
coordinate is translated independently, so only its contribution to the sum matters. -/
theorem catalyst_action {ι : Type*} [Fintype ι] {half : ZMod N}
    (orderTwo : half + half = 0) (r shifts : ι → ZMod N) (g : Bool)
    (total : ∑ i, shifts i = if g then half else 0) :
    amplitude half (∑ i, (r i + shifts i)) =
      (if g then -1 else 1) * amplitude half (∑ i, r i) := by
  rw [Finset.sum_add_distrib, total]
  cases g <;> simp [half_shift orderTwo]

/-- Omitting the final matching in a Bell eigenbra leaves its full eigenvalue
as a factor. Here A and B are the selected products over subset registers. -/
theorem bell_readout {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : V →ₗ[ℂ] V) (bra : V →ₗ[ℂ] ℂ) (κ : V) (s m : ℂ)
    (sign : B (A κ) = s • κ) (eigen : ∀ v, bra (B v) = m * bra v) (hm : m * m = 1) :
    bra (A κ) = (s * m) * bra κ := by
  have h := eigen (A κ)
  rw [sign, map_smul, smul_eq_mul] at h
  calc
    _ = (m * m) * bra (A κ) := by rw [hm, one_mul]
    _ = m * (s * bra κ) := by rw [mul_assoc, ← h]
    _ = _ := by ring

end DepthReduction.Catalyst
