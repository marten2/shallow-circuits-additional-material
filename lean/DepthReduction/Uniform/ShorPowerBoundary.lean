module

public import DepthReduction.Exact.ShorModExp

/-! # Repeated-square tables and binary modular exponentiation

These are numerical reductions. The bound for a product of supplied
factors allows ordinary iterated integer multiplication. A generator
for the factor table from the binary base and modulus is a separate
computational input.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorPowerBoundary

open DepthReduction.Exact.ShorModExp DepthReduction.Exact.DyadicCatalysis

/-- Select either one given factor per bit or the integer one. This
bound applies to the integer product before taking any remainder. -/
theorem selectedProduct_width (r n : ℕ) (hr : 0 < r) (hn : 0 < n) (a : Fin r → ℕ)
    (small : ∀ j, a j < 2^n) (x : Fin r → Bool) :
    selectedProduct a x < 2^(n*r) := by
  have lt (j : Fin r) : (if x j then a j else 1) < 2^n := by
    cases h : x j
    · simpa only [h,Bool.false_eq_true,ite_false] using
        Nat.one_lt_pow (by omega : n ≠ 0) (by decide : 1 < 2)
    · simpa only [h,ite_true] using small j
  have pointwise (j : Fin r) (_hj : j ∈ Finset.univ) :
      (if x j then a j else 1) ≤ 2^n-1 := by have h := lt j; omega
  calc
    _ ≤ (2^n-1)^r := by
      simpa only [selectedProduct,Finset.prod_const,Fintype.card_fin,Finset.card_univ] using
        (Finset.prod_le_prod pointwise :
          (∏ j : Fin r, if x j then a j else 1) ≤ (∏ _ : Fin r, (2^n-1)))
    _ < (2^n)^r := Nat.pow_lt_pow_left (by have := Nat.two_pow_pos n; omega) (by omega)
    _ = _ := (pow_mul ..).symm

/-- The supplied factor table allows evaluating every binary exponent
of the given width by one selected integer product and one remainder. -/
theorem modularPower_from_table (r a N : ℕ) (table : Fin r → ℕ)
    (correct : ∀ j, table j = a^(2^j.val) % N) (x : Fin r → Bool) :
    selectedProduct table x % N = a^(wordValue x).toNat % N := by
  rw [show table = _ from funext correct]
  exact selected_squares r a N x

/-- The row at index `j` is the modular-power answer on the one-hot
binary exponent at that index. -/
theorem table_from_modularPower {r : ℕ} (a N : ℕ) (j : Fin r) :
    a^(wordValue (fun i : Fin r => decide (i = j))).toNat % N = a^(2^j.val) % N := by
  have value : (wordValue (fun i : Fin r => decide (i = j))).toNat = 2^j.val := by
    rw [DepthReduction.Exact.PhaseGradientBlock.bitvec_toNat_sum]
    have bits (i : Fin r) :
        (wordValue (fun z : Fin r => decide (z = j))).getLsbD i.val = decide (i = j) :=
      congrFun ((wordEquiv r).apply_symm_apply (fun z : Fin r => decide (z = j))) i
    simp only [bits,decide_eq_true_eq]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    · simp
  rw [value]

end DepthReduction.Uniform.ShorPowerBoundary
