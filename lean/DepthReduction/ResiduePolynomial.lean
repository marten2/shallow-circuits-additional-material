module

public import DepthReduction.Banks
public import Mathlib.Data.Nat.Choose.Lucas

/-! # Boolean polynomials for binary weighted residues

A weighted bit of weight `2^j` contributes either `1` or `1 + X^(2^j)`
to the binomial generating polynomial over `ZMod 2`. Its coefficient at
degree `r` is a Boolean polynomial of degree at most `r`.
-/

@[expose] public section

namespace DepthReduction.Bank.ResiduePolynomial

open Polynomial

variable {A : Type*}

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by decide
private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide
private theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

def weight (xs : List (A × ℕ)) (x : A → Bool) : ℕ :=
  (xs.map fun (a,j) => if x a then 2^j else 0).sum

/-- The entries give a variable and the binary place of its weight. -/
def coefficient (offset : ℕ) : List (A × ℕ) → ℕ → Poly A
  | [], r => if offset.choose r % 2 = 1 then [[]] else []
  | (a,j)::xs, r => coefficient offset xs r ++
      if 2^j ≤ r then mul (lit a) (coefficient offset xs (r-2^j)) else []

theorem degree (offset r : ℕ) (xs : List (A × ℕ)) :
    degreeLE (coefficient offset xs r) r := by
  induction xs generalizing r with
  | nil => simp only [coefficient]; split <;> simp [degreeLE]
  | cons v xs ih =>
    obtain ⟨a,j⟩ := v
    simp only [coefficient]
    apply degree_add (ih r)
    split
    · rename_i h
      exact degree_mono (degree_mul (degree_lit a) (ih (r-2^j)))
        (by have := Nat.two_pow_pos j; omega)
    · simp [degreeLE]

/-- A top-degree monomial can use only unit-weight variables. If there
are too few, every monomial has degree strictly below the order. -/
theorem degree_lt_if_fewer_units (offset r : ℕ) (xs : List (A × ℕ))
    (h : xs.countP (fun v => decide (v.2 = 0)) < r) :
    degreeLE (coefficient offset xs r) (r-1) := by
  induction xs generalizing r with
  | nil => simp only [coefficient]; split <;> simp [degreeLE]
  | cons v xs ih =>
    obtain ⟨a,j⟩ := v
    have tail : xs.countP (fun v : A × ℕ => decide (v.2 = 0)) < r :=
      lt_of_le_of_lt (by simp [List.countP_cons]) h
    simp only [coefficient]
    apply degree_add (ih _ tail)
    split
    · rename_i le
      cases j with
      | zero =>
        simp at h
        have less : xs.countP (fun v : A × ℕ => decide (v.2 = 0)) < r-1 := by omega
        refine degree_mono (degree_mul (degree_lit a) (ih _ less)) ?_
        simp only [pow_zero]
        omega
      | succ j =>
        have h₂ : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
        apply degree_mono (degree_mul (degree_lit a) (degree offset _ xs))
        omega
    · simp [degreeLE]

theorem degree_length (offset r : ℕ) (xs : List (A × ℕ)) :
    degreeLE (coefficient offset xs r) xs.length := by
  induction xs generalizing r with
  | nil => simp only [coefficient]; split <;> simp [degreeLE]
  | cons v xs ih =>
    obtain ⟨a,j⟩ := v
    simp only [coefficient,List.length_cons]
    apply degree_add (degree_mono (ih r) (Nat.le_succ _))
    split
    · simpa only [Nat.add_comm] using degree_mul (degree_lit a) (ih (r-2^j))
    · simp [degreeLE]

theorem terms (offset r : ℕ) (xs : List (A × ℕ)) :
    (coefficient offset xs r).length ≤ 2^xs.length := by
  induction xs generalizing r with
  | nil => simp only [coefficient]; split <;> simp
  | cons v xs ih =>
    obtain ⟨a,j⟩ := v
    simp only [coefficient,List.length_append,List.length_cons,pow_succ]
    split
    · have left := ih r
      have right := ih (r-2^j)
      simpa [mul,lit,Nat.mul_two] using Nat.add_le_add left right
    · simpa [Nat.mul_two] using (ih r).trans (Nat.le_add_right ..)

private theorem cast_odd (n : ℕ) : bit (decide (n % 2 = 1)) = (n : ZMod 2) := by
  have cast : ((n % 2 : ℕ) : ZMod 2) = n := ZMod.natCast_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h,bit] at cast ⊢ <;> exact cast

private theorem coefficient_value (offset r : ℕ) (xs : List (A × ℕ)) (x : A → Bool) :
    bit (eval (coefficient offset xs r) x) = (((X : (ZMod 2)[X])+1)^(offset+weight xs x)).coeff r := by
  induction xs generalizing r with
  | nil =>
    simp [weight,coefficient,eval,coeff_X_add_one_pow]
    by_cases h : offset.choose r % 2 = 1 <;> simpa [h,bit] using cast_odd (offset.choose r)
  | cons v xs ih =>
    obtain ⟨a,j⟩ := v
    simp only [coefficient,eval_add,bit_xor,weight,List.map_cons,List.sum_cons] at ⊢
    change bit (eval (coefficient offset xs r) x) + _ =
      (((X : (ZMod 2)[X])+1)^(offset+((if x a then 2^j else 0) + weight xs x))).coeff r
    have pow2 : (((X : (ZMod 2)[X])+1) ^ (2^j)) = X^(2^j)+1 := by
      simpa using (add_pow_char_pow (X : (ZMod 2)[X]) 1 2 j)
    by_cases ha : x a
    · have e : offset+(2^j+weight xs x) = 2^j+(offset+weight xs x) := by omega
      rw [ite_eq_left ha,e,pow_add,pow2,add_mul,one_mul,coeff_add,coeff_X_pow_mul']
      rw [add_comm]
      rw [show bit (eval (coefficient offset xs r) x) =
        (((X : (ZMod 2)[X])+1)^(offset+weight xs x)).coeff r from ih r]
      congr 1
      split
      · rw [eval_mul,eval_lit,bit_and,show bit (x a) = 1 by simp [ha,bit],one_mul]
        exact ih _
      · rfl
    · have no : x a = false := Bool.eq_false_iff.mpr ha
      simp only [no,Bool.false_eq_true,ite_false,zero_add]
      rw [show bit (eval (coefficient offset xs r) x) =
        (((X : (ZMod 2)[X])+1)^(offset+weight xs x)).coeff r from ih r]
      split
      · simp [eval_mul,eval_lit,no,bit]
      · simp [eval,bit]

theorem exact_coefficient (offset r : ℕ) (xs : List (A × ℕ)) (x : A → Bool) :
    eval (coefficient offset xs r) x = decide ((offset+weight xs x).choose r % 2 = 1) := by
  apply bit_injective
  rw [coefficient_value, coeff_X_add_one_pow, cast_odd]

private theorem mod_split (n m : ℕ) (hm : 0 < m) :
    n % (2*m) = n%2 + 2*((n/2)%m) := by
  have eq : n % 2 + 2 * (n / 2 % m) + (2*m) * (n / 2 / m) = n := by
    calc
      _ = n%2 + 2*(n/2%m + m*(n/2/m)) := by ring
      _ = n := by rw [Nat.mod_add_div,Nat.mod_add_div]
  nth_rw 1 [← eq]
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt n (by decide : 0 < 2); have := Nat.mod_lt (n/2) hm; omega)

private theorem choose_top (n w : ℕ) :
    n.choose (2^w-1) % 2 = if n % 2^w = 2^w-1 then 1 else 0 := by
  induction w generalizing n with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    let m := 2^w
    have hm : 0 < m := Nat.two_pow_pos w
    have prod : (2*m-1)%2 = 1 := by omega
    have quot : (2*m-1)/2 = m-1 := by omega
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have lucas := (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := n) (k := 2*m-1))
    unfold Nat.ModEq at lucas
    rw [prod,quot,Nat.choose_one_right,Nat.mul_mod,ih] at lucas
    rw [pow_succ',lucas,mod_split n m hm]
    have right : n % 2 + 2 * (n / 2 % m) = 2 * m - 1 ↔
        n % 2 = 1 ∧ n / 2 % m = m-1 := by
      have := Nat.mod_lt n (by decide : 0 < 2)
      omega
    change (n%2%2 * (if n/2%m = m-1 then 1 else 0))%2 =
      (if n%2 + 2*(n/2%m) = 2*m-1 then 1 else 0)
    simp only [right, Nat.mod_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;>
      by_cases q : n/2%m = m-1 <;> simp [h,q]

/-- The coefficient at `2^w - 1` tests whether every low bit is one. -/
theorem exact_top (offset w : ℕ) (xs : List (A × ℕ)) (x : A → Bool) :
    eval (coefficient offset xs (2^w-1)) x =
      decide ((offset + weight xs x) % 2^w = 2^w-1) := by
  rw [exact_coefficient,choose_top]
  split <;> simp_all

/-- Shift a chosen residue to the word whose low bits are all one. -/
def residue (w : ℕ) (xs : List (A × ℕ)) (q : ZMod (2^w)) : Poly A :=
  coefficient (2^w-1-q.val) xs (2^w-1)

theorem residue_degree (w : ℕ) (xs : List (A × ℕ)) (q : ZMod (2^w)) :
    degreeLE (residue w xs q) (2^w-1) := degree _ _ _

theorem residue_degree_length (w : ℕ) (xs : List (A × ℕ)) (q : ZMod (2^w)) :
    degreeLE (residue w xs q) xs.length := degree_length _ _ _

theorem residue_terms (w : ℕ) (xs : List (A × ℕ)) (q : ZMod (2^w)) :
    (residue w xs q).length ≤ 2^xs.length := terms _ _ _

theorem exact_residue (w : ℕ) (xs : List (A × ℕ)) (q : ZMod (2^w)) (x : A → Bool) :
    eval (residue w xs q) x = decide ((weight xs x : ZMod (2^w)) = q) := by
  unfold residue
  rw [exact_top]
  congr 1
  apply propext
  let r := 2^w-1
  have pos : 0 < 2^w := Nat.two_pow_pos w
  have hr : r < 2^w := by dsimp [r]; omega
  have hq := ZMod.val_lt q
  have cast (a : ℕ) : a % 2^w = r ↔ (a : ZMod (2^w)) = (r : ℕ) := by
    rw [ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  have sum : ((r-q.val : ℕ) : ZMod (2^w)) + q = (r : ℕ) := by
    calc
      _ = ((r-q.val : ℕ) : ZMod (2^w)) + q.val := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← Nat.cast_add,Nat.sub_add_cancel (by omega)]
  change (r-q.val + weight xs x) % 2^w = r ↔ _
  rw [cast,Nat.cast_add,← sum,add_right_inj]

end DepthReduction.Bank.ResiduePolynomial
