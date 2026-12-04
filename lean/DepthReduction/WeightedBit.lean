module

public import DepthReduction.ResiduePolynomial

/-! # Boolean polynomials for bits of weighted sums

A Boolean polynomial of degree at most the weight of its term can be
substituted into a binomial coefficient without increasing the coefficient's
degree bound. Applying Lucas's theorem at a power of two recovers one bit of
the weighted sum.
-/

@[expose] public section

namespace DepthReduction.Bank.WeightedBit
variable {A : Type*}

/-- The exponent of each term specifies its binary place. -/
def coefficient (offset : ℕ) : List (Poly A × ℕ) → ℕ → Poly A
  | [], r => if offset.choose r % 2 = 1 then [[]] else []
  | (p,j)::ps, r => coefficient offset ps r ++
      if 2^j ≤ r then mul p (coefficient offset ps (r-2^j)) else []

theorem degree (offset r : ℕ) (ps : List (Poly A × ℕ))
    (h : ∀ q ∈ ps, degreeLE q.1 (2^q.2)) : degreeLE (coefficient offset ps r) r := by
  induction ps generalizing r with
  | nil => simp only [coefficient]; split <;> simp [degreeLE]
  | cons v ps ih =>
    obtain ⟨p,j⟩ := v
    have hd : degreeLE p (2^j) := h (p,j) (by simp)
    have rest := fun r => ih r (fun q hq => h q (by simp [hq]))
    simp only [coefficient]
    apply degree_add (rest r)
    split
    · rename_i le
      exact degree_mono (degree_mul hd (rest (r-2^j))) (by omega)
    · simp [degreeLE]

def weight (ps : List (Poly A × ℕ)) (x : A → Bool) : ℕ :=
  ResiduePolynomial.weight ps (fun p => eval p x)

@[simp] theorem weight_nil (x : A → Bool) : weight [] x = 0 := rfl

theorem weight_cons (p : Poly A) (j : ℕ) (ps : List (Poly A × ℕ)) (x : A → Bool) :
    weight ((p,j)::ps) x = (if eval p x then 2^j else 0) + weight ps x := rfl

theorem weight_append (ps qs : List (Poly A × ℕ)) (x : A → Bool) :
    weight (ps++qs) x = weight ps x + weight qs x := by
  simp [weight, ResiduePolynomial.weight]

theorem weight_flatMap {B : Type*} (xs : List B) (p : B → List (Poly A × ℕ)) (x : A → Bool) :
    weight (xs.flatMap p) x = (xs.map (fun q => weight (p q) x)).sum := by
  induction xs with
  | nil => rfl
  | cons q qs ih => rw [List.flatMap_cons, weight_append, ih]; rfl

private theorem coefficient_subst (offset r : ℕ) (ps : List (Poly A × ℕ)) (x : A → Bool) :
    eval (coefficient offset ps r) x =
      eval (ResiduePolynomial.coefficient offset ps r) (fun p => eval p x) := by
  induction ps generalizing r with
  | nil => simp only [coefficient, ResiduePolynomial.coefficient]; split <;> rfl
  | cons v ps ih =>
    obtain ⟨p,j⟩ := v
    simp only [coefficient, ResiduePolynomial.coefficient, eval_add, ih]
    split
    · rw [eval_mul, eval_mul, eval_lit, ih]
    · rfl

theorem exact_coefficient (offset r : ℕ) (ps : List (Poly A × ℕ)) (x : A → Bool) :
    eval (coefficient offset ps r) x = decide ((offset+weight ps x).choose r % 2 = 1) := by
  rw [coefficient_subst, ResiduePolynomial.exact_coefficient]
  rfl

private theorem choose_binary (n j : ℕ) : n.choose (2^j) % 2 = (n / 2^j) % 2 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : 2^(j+1) % 2 = 0 := by rw [pow_succ]; simp
    have hd : 2^(j+1) / 2 = 2^j := by rw [pow_succ]; omega
    have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := n) (k := 2^(j+1))
    unfold Nat.ModEq at lucas
    rw [hp, hd, Nat.choose_zero_right, one_mul, ih] at lucas
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using lucas

/-- Extract the bit in binary place `j` from the weighted sum. -/
def extract (ps : List (Poly A × ℕ)) (j : ℕ) : Poly A :=
  coefficient 0 ps (2^j)

theorem exact_extract (ps : List (Poly A × ℕ)) (j : ℕ) (x : A → Bool) :
    eval (extract ps j) x = (weight ps x).testBit j := by
  rw [extract, exact_coefficient, zero_add, choose_binary, Nat.testBit_eq_decide_div_mod_eq]

theorem degree_extract (ps : List (Poly A × ℕ)) (j : ℕ)
    (h : ∀ q ∈ ps, degreeLE q.1 (2^q.2)) : degreeLE (extract ps j) (2^j) :=
  degree _ _ _ h

end DepthReduction.Bank.WeightedBit
