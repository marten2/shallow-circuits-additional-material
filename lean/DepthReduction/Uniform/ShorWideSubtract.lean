module

public import DepthReduction.Uniform.ShorColumnSum

/-! # Wide subtraction and comparison using column carry

The two operands are encoded as zero-extended minuend, complemented
subtrahend and the constant one. The carry out of the original word
is the comparison answer. The lower columns give the difference
whenever the minuend is at least the subtrahend.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideSubtract

open ShorColumnSum ShorPowerTape

def subtractionRows {w : ℕ} (x y : BitVec w) : Fin 3 → BitVec (w+1) :=
  ![x.setWidth (w+1), (~~~y).setWidth (w+1), BitVec.ofNat (w+1) 1]

def subtractionTape {w : ℕ} (x y : BitVec w) : Input :=
  sumTape (subtractionRows x y) []

theorem subtractionRows_sum {w : ℕ} (x y : BitVec w) :
    (∑ j, (subtractionRows x y j).toNat) = 2^w+x.toNat-y.toNat := by
  have fit (z : BitVec w) : z.toNat < 2^(w+1) :=
    z.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have fitNeg : 2^w-1-y.toNat < 2^(w+1) := by
    rw [← BitVec.toNat_not]
    exact fit (~~~y)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, subtractionRows, Matrix.cons_val_zero,
    Matrix.cons_val_succ, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (fit _), BitVec.toNat_not,
    Nat.mod_eq_of_lt fitNeg, BitVec.toNat_ofNat, Nat.one_mod_two_pow (Nat.succ_pos _), Nat.add_zero]
  have b := y.isLt
  omega

private theorem subtractionIndex_fits {w : ℕ} (x y : BitVec w) (i : ℕ) (h : i ≤ w) :
    i ≤ (subtractionTape x y).length := by
  unfold subtractionTape sumTape
  rw [factorTape_length]
  omega

theorem differenceBit_eval {w : ℕ} (x y : BitVec w) (i : Fin w) (order : y.toNat ≤ x.toNat) :
    (sumBitQuery.eval (subtractionTape x y) i.val).testBit 0 =
      (x.toNat-y.toNat).testBit i.val := by
  rw [subtractionTape, sumBitQuery_eval _ _ _ (subtractionIndex_fits x y _ i.isLt.le),
    subtractionRows_sum, Nat.add_sub_assoc order]
  have diffLt : x.toNat-y.toNat < 2^w := (Nat.sub_le ..).trans_lt x.isLt
  have low : (2^w+(x.toNat-y.toNat)).testBit i.val = (x.toNat-y.toNat).testBit i.val := by
    have bit := Nat.testBit_mod_two_pow (2^w+(x.toNat-y.toNat)) w i.val
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt diffLt] at bit
    simpa [i.isLt] using bit.symm
  rw [low]
  cases (x.toNat-y.toNat).testBit i.val <;> rfl

/-- Inspecting the carry column computes the comparison before any
difference bits are used. -/
theorem compare_eval {w : ℕ} (x y : BitVec w) :
    (sumBitQuery.eval (subtractionTape x y) w).testBit 0 = decide (y.toNat ≤ x.toNat) := by
  rw [subtractionTape, sumBitQuery_eval _ _ _ (subtractionIndex_fits x y _ le_rfl),
    subtractionRows_sum]
  have boolBit (v : Bool) : v.toNat.testBit 0 = v := by cases v <;> rfl
  rw [boolBit]
  have powPos : 0 < 2^w := by positivity
  by_cases order : y.toNat ≤ x.toNat
  · rw [Nat.add_sub_assoc order]
    have quotient : (2^w+(x.toNat-y.toNat))/2^w = 1 := by
      rw [Nat.add_div_left _ powPos, Nat.div_eq_of_lt ((Nat.sub_le ..).trans_lt x.isLt)]
    rw [Nat.testBit_eq_decide_div_mod_eq, quotient]
    simp [order]
  · have below : 2^w+x.toNat-y.toNat < 2^w := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt below]
    simp [order]

end DepthReduction.Uniform.ShorWideSubtract
