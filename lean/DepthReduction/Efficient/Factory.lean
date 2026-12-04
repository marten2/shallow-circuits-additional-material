module

public import DepthReduction.NativeToffoli
public import Mathlib.Data.Nat.Choose.Factorization

/-! # Arithmetic used by the optimized resource factory

The residue phase is defined on canonical representatives. All finite-arity
checks here reduce in the kernel. Local degree budgets are added over an
arbitrary product of coefficient selections.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open Circuit Slots

def lowPlanes (k : ℕ) := min (k-3) ((k-1).log2 + 1)
def quotientBits (k : ℕ) := k-lowPlanes k
def lookupOrder (k : ℕ) := 2^(quotientBits k-3)

/-- Representatives 0 through 2^K-1 give the cyclic coefficient table. -/
def exponent (k u : ℕ) := ((u % 2^quotientBits k).choose (lookupOrder k)) % 8

theorem exponent_period (k u : ℕ) : exponent k (u+2^quotientBits k) = exponent k u := by
  simp [exponent]

theorem quotientBits_ge (k : ℕ) (lo : 3 ≤ k) : 3 ≤ quotientBits k := by
  have hp : lowPlanes k ≤ k - 3 := Nat.min_le_left _ _
  unfold quotientBits
  omega

private theorem factorization_two_le {n a : ℕ} (hn : n ≠ 0) (h : n ≤ 2^a) :
    n.factorization 2 ≤ a := by
  by_contra! hlarge
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hlarge
  exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans h))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a))

private theorem pow_choose_zero {a h : ℕ} (hn : h ≠ 0) (hb : h ≤ 2^a)
    (hv : h.factorization 2 + 3 ≤ a) : ((2^a).choose h : ZMod 8) = 0 := by
  have hval := Nat.factorization_choose_prime_pow Nat.prime_two hb hn
  rw [ZMod.natCast_eq_zero_iff]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hb)).mpr
    (by omega : 3 ≤ ((2^a).choose h).factorization 2)

private theorem choose_shift (a m u : ℕ) (hm : 0 < m)
    (hz : ∀ h, 0 < h → h < m → ((2^a).choose h : ZMod 8) = 0) :
    ((2^a + u).choose m : ZMod 8) =
      (u.choose m : ZMod 8) + ((2^a).choose m : ZMod 8) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.cast_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  have hs : ∑ j ∈ Finset.range n,
      ((2^a).choose (j+1) : ZMod 8) * (u.choose (n+1-(j+1)) : ZMod 8) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz (j+1) (by omega) (by simpa using Finset.mem_range.mp hj), zero_mul]
  rw [hs, zero_add, add_comm]

/-- The raw binomial phase repeats after one full quotient register. -/
theorem choose_add_period (k u : ℕ) (lo : 3 ≤ k) :
    ((2^quotientBits k + u).choose (lookupOrder k) : ZMod 8) =
      (u.choose (lookupOrder k) : ZMod 8) := by
  have hK := quotientBits_ge k lo
  have hz (h : ℕ) (hp : 0 < h) (hh : h ≤ lookupOrder k) :
      ((2^quotientBits k).choose h : ZMod 8) = 0 := by
    have hval := factorization_two_le hp.ne' hh
    exact pow_choose_zero hp.ne' (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (by omega)
  have last := hz (lookupOrder k) (Nat.two_pow_pos _) le_rfl
  rw [choose_shift (quotientBits k) (lookupOrder k) u (Nat.two_pow_pos _)
    (fun h hp hh => hz h hp hh.le), last, add_zero]

theorem choose_mod_period (k u : ℕ) (lo : 3 ≤ k) :
    (u.choose (lookupOrder k) : ZMod 8) =
      ((u % 2^quotientBits k).choose (lookupOrder k) : ZMod 8) := by
  let period := 2^quotientBits k
  have shift (r q : ℕ) :
      ((period * q + r).choose (lookupOrder k) : ZMod 8) =
        (r.choose (lookupOrder k) : ZMod 8) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_right_comm, show period * q + r + period =
        period + (period * q + r) by ac_rfl, choose_add_period k _ lo, ih]
  exact (congrArg (fun n : ℕ => (n.choose (lookupOrder k) : ZMod 8))
    (Nat.div_add_mod u period).symm).trans (shift (u % period) (u / period))

private theorem choose_half_period (k u : ℕ) (lo : 3 ≤ k) :
    ((2^(quotientBits k-1) + u).choose (lookupOrder k) : ZMod 8) =
      (u.choose (lookupOrder k) : ZMod 8) + 4 := by
  have hK := quotientBits_ge k lo
  have hz (h : ℕ) (hp : 0 < h) (hh : h < lookupOrder k) :
      ((2^(quotientBits k-1)).choose h : ZMod 8) = 0 := by
    have hval : h.factorization 2 < quotientBits k-3 := by
      by_contra! hlarge
      have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr hlarge
      exact (not_le_of_gt hh) (Nat.le_of_dvd hp hd)
    exact pow_choose_zero hp.ne' (hh.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (by omega)
  have hm : lookupOrder k ≤ 2^(quotientBits k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hval := Nat.factorization_choose_prime_pow Nat.prime_two hm (Nat.two_pow_pos _).ne'
  have order : (lookupOrder k).factorization 2 = quotientBits k-3 :=
    Nat.factorization_pow_self Nat.prime_two
  have valuation : ((2^(quotientBits k-1)).choose (lookupOrder k)).factorization 2 = 2 := by
    omega
  have hd (a : ℕ) := Nat.prime_two.pow_dvd_iff_le_factorization (k := a) (Nat.choose_ne_zero hm)
  have h4 : 4 ∣ (2^(quotientBits k-1)).choose (lookupOrder k) := (hd 2).mpr valuation.ge
  have h8 : ¬ 8 ∣ (2^(quotientBits k-1)).choose (lookupOrder k) := by
    exact (hd 3).not.mpr (by omega)
  rw [choose_shift (quotientBits k-1) (lookupOrder k) u (Nat.two_pow_pos _) hz]
  congr 1
  rw [show (4 : ZMod 8) = (4 : ℕ) by decide, ZMod.natCast_eq_natCast_iff']
  have r4 := Nat.dvd_iff_mod_eq_zero.mp h4
  have r8 := mt Nat.dvd_iff_mod_eq_zero.mpr h8
  omega

/-- A half turn adds four eighth turns to the quotient phase. -/
theorem exponent_half (k u : ℕ) (lo : 3 ≤ k) :
    exponent k (u+2^(quotientBits k-1)) = (exponent k u+4)%8 := by
  have h := choose_half_period k u lo
  rw [add_comm (2^(quotientBits k-1)) u, choose_mod_period k (u+_) lo,
    choose_mod_period k u lo] at h
  unfold exponent
  apply (ZMod.natCast_eq_natCast_iff' _ _ 8).mp
  simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat] using h

/-- Exact signed phase of one temporary AND before any branch is discarded. -/
def andPower (r a b : Bool) :=
  r.toNat + 7*(xor r a).toNat + 7*(xor r b).toNat + (xor (xor r a) b).toNat

theorem and_branch (r a b : Bool) :
    andPower r a b % 8 = (if a && b then if r then 2 else 6 else 0) := by decide +revert

noncomputable def andAmplitude (r a b : Bool) := eighthRoot^(andPower r a b % 8)

theorem and_eigen (r a b : Bool) :
    andAmplitude (!r) a b = phase (a && b) * andAmplitude r a b := by
  have h : eighthRoot^6 = -eighthRoot^2 := by rw [show 6=4+2 by decide,pow_add,root_four]; ring
  cases r <;> cases a <;> cases b <;> simp [andAmplitude,and_branch,phase,h]

structure Selection where
  power : ℕ
  cost : ℕ
  degree : ℕ

/-- In this factory h ranges from one to eight, so three divisibility
tests give its full two-adic valuation. -/
def order8 (h : ℕ) := if h % 8 = 0 then 3 else if h % 4 = 0 then 2 else if h % 2 = 0 then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem budget_table : ∀ (i : Fin 8) (j : Fin 4) (t : Fin 11) (h : Fin 9),
    let k := i.val+3
    let p := lowPlanes k
    let cost := (j.val+t.val-1-p)-order8 h.val
    j.val < p → k ≤ 2^j.val*t.val → t.val+j.val ≤ k →
    0 < h.val → h.val ≤ lookupOrder k → cost ≤ 2 → t.val ≤ 3*h.val+2*cost := by decide

/-- The lookup degree for a single surviving low-plane coefficient. -/
theorem low_degree (k j t h : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (plane : j < lowPlanes k) (support : k ≤ 2^j*t) (weight : t+j ≤ k)
    (pos : 0 < h) (cap : h ≤ lookupOrder k) (survives : j+t-1-lowPlanes k-order8 h ≤ 2) :
    t ≤ 3*h+2*(j+t-1-lowPlanes k-order8 h) := by
  let i : Fin 8 := ⟨k-3,by omega⟩
  have key : i.val+3 = k := by dsimp [i]; omega
  have caps : ∀ i : Fin 8, lowPlanes (i.val+3) ≤ 4 ∧ lookupOrder (i.val+3) ≤ 8 := by decide
  have hc := caps i
  rw [key] at hc
  have b := budget_table i ⟨j,by omega⟩ ⟨t,by omega⟩ ⟨h,by omega⟩
  rw [key] at b
  exact b plane support weight pos cap survives

theorem lookup_degree (xs : List Selection)
    (localBound : ∀ x ∈ xs, x.degree ≤ 3*x.power+2*x.cost)
    (order : (xs.map Selection.power).sum ≤ 8) (survives : (xs.map Selection.cost).sum ≤ 2) :
    (xs.map Selection.degree).sum ≤ 28 := by
  have budget : (xs.map Selection.degree).sum ≤ 3*(xs.map Selection.power).sum+2*(xs.map Selection.cost).sum := by
    clear order survives
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have a := localBound x (by simp)
      have b := ih (fun q h => localBound q (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  omega

end DepthReduction.Efficient.Factory
