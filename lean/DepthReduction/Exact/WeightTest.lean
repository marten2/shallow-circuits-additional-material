module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

/-! # The distinguishing probe for an exact Hamming-weight test -/

@[expose] public section

namespace DepthReduction.Exact.WeightTest

/-- For unequal weights, the probe whose width is one more than the 2-adic
valuation sees a half-modulus shift. The signed remainder also covers `w < j`. -/
theorem distinguishing_probe {u w j : ℕ} (hw : w ≤ u) (hj : j ≤ u) (hne : w ≠ j) :
    let v := ((w : ℤ) - j).natAbs.factorization 2
    1 ≤ v + 1 ∧ v + 1 ≤ Nat.clog 2 (u + 1) ∧
      ((w : ℤ) - j) % (2 : ℤ) ^ (v + 1) = (2 : ℤ) ^ v := by
  let delta : ℤ := (w : ℤ) - j
  let m := delta.natAbs
  let v := m.factorization 2
  change 1 ≤ v + 1 ∧ v + 1 ≤ Nat.clog 2 (u + 1) ∧
    delta % (2 : ℤ) ^ (v + 1) = (2 : ℤ) ^ v
  have hpos : m ≠ 0 := by dsimp [m, delta]; omega
  have hsmall : m ≤ u := by dsimp [m, delta]; omega
  have hdvd : 2 ^ v ∣ m :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hpos).2 le_rfl
  have hnot : ¬2 ^ (v + 1) ∣ m := Nat.pow_succ_factorization_not_dvd hpos Nat.prime_two
  have hpow := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd
  have hlt : 2 ^ v < u + 1 := by omega
  refine ⟨by omega, Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).2 hlt), ?_⟩
  obtain ⟨a, ha⟩ := hdvd
  have haodd : a % 2 = 1 := by
    by_contra h
    apply hnot
    have haeven : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := haeven
    exact ⟨t, by rw [ha, ht, pow_succ, mul_assoc]⟩
  have hm : m % 2 ^ (v + 1) = 2 ^ v := by
    rw [ha, pow_succ, Nat.mul_mod_mul_left, haodd, mul_one]
  have hmCast : ((m : ℕ) : ZMod (2 ^ (v + 1))) =
      ((2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) := by
    rw [← ZMod.natCast_mod m (2 ^ (v + 1)), hm]
  have htwice : (2 : ZMod (2 ^ (v + 1))) ^ v + 2 ^ v = 0 := by
    rw [← two_mul, ← pow_succ']
    exact_mod_cast ZMod.natCast_self (2 ^ (v + 1))
  have hdelta : (delta : ZMod (2 ^ (v + 1))) = 2 ^ v := by
    rcases Int.natAbs_eq delta with hp | hn
    · rw [hp]
      simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using hmCast
    · rw [hn, Int.cast_neg, Int.cast_natCast, hmCast, Nat.cast_pow, Nat.cast_ofNat]
      exact neg_eq_of_add_eq_zero_right htwice
  have hval := congrArg ZMod.val hdelta
  rw [show (2 : ZMod (2 ^ (v + 1))) ^ v = ((2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) by
    push_cast; rfl, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v))] at hval
  calc
    delta % (2 : ℤ) ^ (v + 1) = ((delta : ZMod (2 ^ (v + 1))).val : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (ZMod.val_intCast (n := 2 ^ (v + 1)) delta).symm
    _ = (2 : ℤ) ^ v := by exact_mod_cast hval

/-- The arithmetic probe marked by a half-modulus shift, indexed by width minus one. -/
def halfShiftBit (w j k : ℕ) : Bool :=
  decide (((w : ℤ) - j) % (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k)

/-- All candidate half-shift flags are clear exactly when the weights agree.
This is the classical decision rule for the probes. -/
theorem probes_all_clear_iff {u w j : ℕ} (hw : w ≤ u) (hj : j ≤ u) :
    (∀ k : Fin (Nat.clog 2 (u + 1)), halfShiftBit w j k.val = false) ↔ w = j := by
  constructor
  · intro clear
    by_contra ne
    obtain ⟨_, cap, half⟩ := distinguishing_probe hw hj ne
    let v := ((w : ℤ) - j).natAbs.factorization 2
    have flag := clear ⟨v, Nat.lt_of_succ_le cap⟩
    simp [halfShiftBit, v, half] at flag
  · rintro rfl k
    simp [halfShiftBit, (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)).symm]
