module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Rectangular branching counts for wide value comparison

The branching pattern of Vasconcelos, arXiv:2609.34659v1, Lemma 4 is
rounded using a common power-of-two radix. This file accounts for the
padded address, parallel merge sites and copied controls at each level.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWidePlan

/-- Total exponent of the radix at level `k`. -/
def exponent (k : ℕ) : ℕ := 2^k-1

/-- A power-of-two radix chosen by ceiling division of the bit precision. -/
def radix (m k : ℕ) : ℕ := 2^((Nat.clog 2 m+exponent k-1)/exponent k)

/-- The number of address bits spanned by a level's summary. -/
def blockSize (r i : ℕ) : ℕ := r^exponent i

/-- The number of children of a node merging summaries at level `i`. -/
def branch (r i : ℕ) : ℕ := r^(2^i)

/-- The number of nodes merging children at level `i`. -/
def nodes (r k i : ℕ) : ℕ := r^(2^k-2^(i+1))

private theorem exponent_pos {k : ℕ} (hk : 1 ≤ k) : 0 < exponent k := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  unfold exponent
  norm_num at h
  omega

theorem radix_pos (m k : ℕ) : 0 < radix m k := by
  unfold radix
  positivity

/-- Padding to the rectangular schedule increases the address length
by a factor bounded in terms of the fixed number of levels. -/
theorem padded_bounds (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    m ≤ blockSize (radix m k) k ∧ blockSize (radix m k) k ≤ 2^exponent k*m := by
  let a := exponent k
  let l := Nat.clog 2 m
  have a0 : 0 < a := exponent_pos hk
  let b := (l+a-1)/a
  have qb : b*a ≤ l+a-1 := Nat.div_mul_le_self _ _
  have lba : l ≤ b*a := by
    have h := Nat.mod_add_div (l+a-1) a
    have rem := Nat.mod_lt (l+a-1) a0
    change _ + a*b = _ at h
    rw [Nat.mul_comm a b] at h
    omega
  have eq : blockSize (radix m k) k = 2^(b*a) := by
    change (2^b)^a = _
    rw [pow_mul]
  rw [eq]
  refine ⟨(Nat.le_pow_clog (by decide) m).trans (Nat.pow_le_pow_right (by decide) lba), ?_⟩
  by_cases h : m = 1
  · subst m
    have bl : b*a ≤ a := by
      have z : l = 0 := Nat.clog_one_right _
      omega
    simpa only [Nat.mul_one] using Nat.pow_le_pow_right (by decide : 2 > 0) bl
  · have m1 : 1 < m := by omega
    have l0 : 0 < l := Nat.clog_pos (by decide) m1
    have ub : b*a ≤ a+(l-1) := by omega
    calc
      _ ≤ 2^(a+(l-1)) := Nat.pow_le_pow_right (by decide) ub
      _ = 2^a*2^(l-1) := by rw [pow_add]
      _ ≤ 2^a*m := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 m1).le

theorem blockSize_succ (r i : ℕ) : blockSize r (i+1) = blockSize r i * branch r i := by
  rw [blockSize, blockSize, branch, ←pow_add]
  congr 1
  have h := Nat.two_pow_pos i
  simp only [exponent, pow_succ]
  omega

/-- The level partitions the padded words into consecutive blocks. -/
theorem level_partition (r k i : ℕ) (hi : i < k) :
    nodes r k i * blockSize r (i+1) = blockSize r k := by
  rw [nodes, blockSize, blockSize, ←pow_add]
  congr 1
  have hi' : 2^(i+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have nz := Nat.two_pow_pos (i+1)
  unfold exponent
  omega

/-- Linear work at every level. The number of nodes times the number
of clause outputs per node is at most the padded length. -/
theorem level_sites (r k i : ℕ) (hr : 1 ≤ r) (hi : i < k) :
    nodes r k i * branch r i ≤ blockSize r k := by
  have p : 1 ≤ blockSize r i := Nat.one_le_pow _ _ hr
  calc
    _ = nodes r k i * (1*branch r i) := by rw [one_mul]
    _ ≤ nodes r k i * (blockSize r i*branch r i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)
    _ = _ := by rw [←blockSize_succ, level_partition r k i hi]

/-- A quadratic copy bank per node needs exactly one additional radix
factor relative to the padded length. -/
theorem level_copy_slots (r k i : ℕ) (hi : i < k) :
    nodes r k i * (branch r i)^2 = blockSize r k*r := by
  have oneMore : branch r i = blockSize r i*r := by
    rw [branch, blockSize, ←pow_succ]
    have h := Nat.two_pow_pos i
    unfold exponent
    congr 1
    omega
  calc
    _ = (nodes r k i * blockSize r (i+1))*r := by
      rw [blockSize_succ, pow_two]
      nth_rw 1 [oneMore]
      ac_rfl
    _ = _ := by rw [level_partition r k i hi]

/-- One radix factor has the real exponent (1/(2^k-1)). -/
theorem radix_rpow_bound (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (radix m k : ℝ) ≤ 2*(m : ℝ)^((exponent k : ℝ)⁻¹) := by
  let a := exponent k
  let r := radix m k
  have a0 : (0 : ℝ) < a := by exact_mod_cast exponent_pos hk
  have p : (r : ℝ)^a ≤ (2:ℝ)^a*(m : ℝ) := by exact_mod_cast (padded_bounds m k hm hk).2
  have bound := Real.rpow_le_rpow (by positivity : 0 ≤ (r : ℝ)^a) p (inv_nonneg.mpr a0.le)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_natCast (r : ℝ), ←Real.rpow_natCast (2 : ℝ),
    ←Real.rpow_mul (by positivity : 0 ≤ (r : ℝ)),
    ←Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    mul_inv_cancel₀ a0.ne', Real.rpow_one, Real.rpow_one] at bound
  exact bound

/-- The fanout of one control bank is governed by the current branch
factor. The largest exponent is at the final level. -/
theorem branch_rpow_bound (m k i : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (branch (radix m k) i : ℝ) ≤
      (2 : ℝ)^(2^i : ℕ)*(m : ℝ)^((2^i : ℕ)/(exponent k : ℝ)) := by
  let b := (2 : ℕ)^i
  let a := exponent k
  let r := radix m k
  change ((r^b : ℕ) : ℝ) ≤ (2 : ℝ)^b*(m : ℝ)^((b : ℝ)/(a : ℝ))
  rw [Nat.cast_pow]
  calc
    _ ≤ (2*(m : ℝ)^((a : ℝ)⁻¹))^b :=
      pow_le_pow_left₀ (by positivity) (radix_rpow_bound m k hm hk) _
    _ = _ := by
      rw [mul_pow, ←Real.rpow_natCast ((m : ℝ)^((a : ℝ)⁻¹)) b,
        ←Real.rpow_mul (by positivity), div_eq_mul_inv, mul_comm ((a : ℝ)⁻¹)]

/-- A whole level's private copied-control bank satisfies the desired
space exponent. Stage-dependent constants can depend on the fixed `k`. -/
theorem level_copy_rpow_bound (m k i : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hi : i < k) :
    (↑(nodes (radix m k) k i * (branch (radix m k) i)^2) : ℝ) ≤
      (2 : ℝ)^(exponent k+1)*(m : ℝ)^(1+(exponent k : ℝ)⁻¹) := by
  rw [level_copy_slots _ _ _ hi, Nat.cast_mul]
  have p : (blockSize (radix m k) k : ℝ) ≤ (2:ℝ)^exponent k*(m : ℝ) := by
    exact_mod_cast (padded_bounds m k hm hk).2
  calc
    _ ≤ ((2 : ℝ)^exponent k*(m : ℝ)) * (2*(m : ℝ)^((exponent k : ℝ)⁻¹)) :=
      mul_le_mul p (radix_rpow_bound m k hm hk) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_succ, Real.rpow_add (by exact_mod_cast Nat.zero_lt_of_lt hm), Real.rpow_one]
      ring

end DepthReduction.Exact.VasconcelosWidePlan
