module

public import Mathlib.Tactic

/-! # Iterating the shared-wire bounds -/

@[expose] public section

namespace DepthReduction

/-- The worst-case number of banks after pairing, including the terminal write. -/
def pairCount (m : ℕ) := (m + 1) / 2 + 1

/-- Number of passes, stopping as soon as at most four banks remain. -/
def passes (m : ℕ) : ℕ :=
  if m ≤ 4 then 0 else passes (pairCount m) + 1
termination_by m
decreasing_by unfold pairCount; omega

theorem final_banks (m : ℕ) : pairCount^[passes m] m ≤ 4 := by
  induction m using passes.induct with
  | case1 m h => simp [passes, h]
  | case2 m h ih => rw [passes, ite_eq_right h, Function.iterate_succ_apply]; exact ih

/-- Subtracting three absorbs both the ceiling and the write-only bank. -/
theorem passes_power (m : ℕ) : 2 ^ passes m ≤ max 1 (m - 3) := by
  induction m using passes.induct with
  | case1 m h => simp [passes, h]
  | case2 m h ih =>
    rw [passes, ite_eq_right h, pow_succ]
    unfold pairCount at ih ⊢
    omega

theorem passes_square (m : ℕ) : 4 ^ passes m ≤ (m + 1) ^ 2 := by
  calc
    4 ^ passes m = (2 ^ passes m) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by have := passes_power m; omega) _

/-- Exact recurrence for the number of occurrences needed to unfold a marked site.
Each child of the occurrence tree shares a pinned edge with its parent. -/
theorem support_bound (N : ℕ → ℕ) (base : N 0 ≤ 1)
    (step : ∀ j, N (j+1) ≤ 4 * N j + 2) (j : ℕ) :
    3 * N j + 2 ≤ 5 * 4 ^ j := by
  induction j with
  | zero => simpa using (show 3 * N 0 + 2 ≤ 5 by omega)
  | succ j ih => rw [pow_succ]; have := step j; omega

/-- The counting lemma's two conclusions at one pass. -/
structure Counts (K : ℕ) where
  incidence : ℕ → ℕ
  sites : ℕ → ℕ
  pair_incidence : ∀ j, incidence (j+1) ≤ K * incidence j ^ 4
  pair_sites : ∀ j, sites (j+1) ≤ K * sites j * incidence j ^ 5

namespace Counts

/-- Absorb the per-pass constant into the base. Keeping a spare factor of K
in the incidence envelope avoids compounding an extra exponent at each pass. -/
theorem envelopes {K : ℕ} (c : Counts K) (hK : 1 ≤ K) (j : ℕ) :
    let B := K * (c.incidence 0 + 1)
    K * c.incidence j ≤ B ^ (4 ^ j) ∧
      c.sites j ≤ c.sites 0 * B ^ (2 * (4 ^ j - 1)) := by
  let B := K * (c.incidence 0 + 1)
  change K * c.incidence j ≤ B ^ (4 ^ j) ∧ _
  induction j with
  | zero => simp [B, Nat.mul_add]
  | succ j ih =>
    obtain ⟨ha, hL⟩ := ih
    have hB : 1 ≤ B := by dsimp [B]; exact Nat.mul_pos (by omega) (by omega)
    have hK2 : K * K ≤ K ^ 4 := by
      simpa [pow_two] using (Nat.pow_le_pow_right hK (show 2 ≤ 4 by decide))
    constructor
    · calc
        K * c.incidence (j+1) ≤ K * (K * c.incidence j ^ 4) :=
          Nat.mul_le_mul_left _ (c.pair_incidence j)
        _ ≤ (K * c.incidence j) ^ 4 := by rw [mul_pow, ← Nat.mul_assoc]; gcongr
        _ ≤ (B ^ (4 ^ j)) ^ 4 := Nat.pow_le_pow_left ha _
        _ = B ^ (4 ^ (j+1)) := by rw [← pow_mul, pow_succ 4]
    · have hK5 : K ≤ K ^ 5 := by simpa using Nat.pow_le_pow_right hK (show 1 ≤ 5 by decide)
      calc
        c.sites (j+1) ≤ K * c.sites j * c.incidence j ^ 5 := c.pair_sites j
        _ ≤ c.sites j * (K * c.incidence j) ^ 5 := by rw [mul_pow]; calc
            _ = c.sites j * (K * c.incidence j ^ 5) := by ring
            _ ≤ _ := by gcongr
        _ ≤ (c.sites 0 * B ^ (2 * (4 ^ j - 1))) * (B ^ (4 ^ j)) ^ 5 :=
          Nat.mul_le_mul hL (Nat.pow_le_pow_left ha _)
        _ ≤ _ := by
          simp only [mul_assoc, ← pow_mul, ← pow_add]
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right hB
          rw [pow_succ 4]
          have := Nat.one_le_pow j 4 (by decide)
          omega

/-- Explicit polynomial-times-exponential estimate at the stopping pass. -/
theorem final_sites {K : ℕ} (c : Counts K) (hK : 1 ≤ K) (m : ℕ) :
    c.sites (passes m) ≤ c.sites 0 * (K * (c.incidence 0 + 1)) ^ (2 * (m+1)^2) := by
  apply (c.envelopes hK (passes m)).2.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
  have := passes_square m
  omega

end Counts
end DepthReduction
