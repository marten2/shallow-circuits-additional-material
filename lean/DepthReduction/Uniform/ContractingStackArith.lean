module

public import DepthReduction.Uniform.Logspace
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range

/-! # Layer 1: Geometric-radix contracting stack arithmetic and framed tapes

Provides the elementary arithmetic bounds for a self-delimiting contracting stack:
- `halfCeil` and `levelBits`, with exact closed form `levelBits (m + 1) d = m / 2 ^ d + 1`,
- quadratic contraction `levelBits_contract`,
- depth bound `depth_lt_clog_of_contract` and geometric bit-sum bound `sum_levelBits_le`,
- polynomial stack capacity `prod_radix_le` and step-count recurrence `contracting_budget_step`,
- word-packing `encodeWords` and its strict capacity bound `encodeWords_lt`,
- unary-framed tape encodings `unaryInput`, `headerInput`, and `framedInput`.
-/

@[expose] public section

namespace DepthReduction.Uniform.ContractingStack

open Finset

/-! ## Geometric-radix level bit-widths -/

/-- Halving with upward rounding. -/
def halfCeil (h : ℕ) : ℕ := (h + 1) / 2

/-- Bit-width schedule at stack depth `d` starting from root bit-width `k₀`. -/
def levelBits (k₀ d : ℕ) : ℕ := halfCeil^[d] k₀

@[simp] theorem levelBits_zero (k₀ : ℕ) : levelBits k₀ 0 = k₀ := rfl

theorem levelBits_succ (k₀ d : ℕ) : levelBits k₀ (d + 1) = halfCeil (levelBits k₀ d) := by
  simp [levelBits, Function.iterate_succ_apply']

@[simp] theorem levelBits_zero_left (d : ℕ) : levelBits 0 d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [levelBits_succ, ih, halfCeil]

/-- Exact closed form for positive root bit-width. -/
theorem levelBits_succ_eq (m d : ℕ) : levelBits (m + 1) d = m / 2 ^ d + 1 := by
  induction d with
  | zero => simp [levelBits]
  | succ d ih =>
    rw [levelBits_succ, ih]
    unfold halfCeil
    have h1 : (m / 2 ^ d + 1 + 1) / 2 = (m / 2 ^ d) / 2 + 1 := by
      rw [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, Nat.add_div_right _ (by decide)]
    rw [h1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

theorem levelBits_le (k₀ d : ℕ) : levelBits k₀ d ≤ k₀ / 2 ^ d + 1 := by
  cases k₀ with
  | zero => simp
  | succ m =>
    rw [levelBits_succ_eq]
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_succ m)) 1

theorem levelBits_pos {k₀ : ℕ} (hk : 0 < k₀) (d : ℕ) : 0 < levelBits k₀ d := by
  cases k₀ with
  | zero => omega
  | succ m => rw [levelBits_succ_eq]; exact Nat.succ_pos _

theorem levelBits_le_self (k₀ d : ℕ) : levelBits k₀ d ≤ k₀ := by
  cases k₀ with
  | zero => simp
  | succ m =>
    rw [levelBits_succ_eq]
    exact Nat.succ_le_succ (Nat.div_le_self m _)

/-- Quadratic contraction halves the bit-width (rounded up). -/
theorem levelBits_contract {M M' h : ℕ}
    (hcontract : (M' + 2) ^ 2 ≤ M + 2) (hM : M + 2 ≤ 2 ^ h) :
    M' + 2 ≤ 2 ^ halfCeil h := by
  have h2 : h ≤ 2 * halfCeil h := by unfold halfCeil; omega
  have hsq : (M' + 2) ^ 2 ≤ (2 ^ halfCeil h) ^ 2 := by
    calc
      (M' + 2) ^ 2 ≤ M + 2 := hcontract
      _ ≤ 2 ^ h := hM
      _ ≤ 2 ^ (2 * halfCeil h) := Nat.pow_le_pow_right (by decide) h2
      _ = (2 ^ halfCeil h) ^ 2 := by rw [Nat.mul_comm 2, Nat.pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

/-- Quadratic contraction strictly decreases scale. -/
theorem lt_of_sq_add_two_le {M M' : ℕ} (hcontract : (M' + 2) ^ 2 ≤ M + 2) : M' < M := by
  have h2 : 2 * (M' + 2) ≤ (M' + 2) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right (M' + 2) (by omega)
  omega

/-- If a contracting child exists at depth `d`, then `levelBits k₀ d ≥ 2`,
forcing `d < Nat.clog 2 k₀`. -/
theorem depth_lt_clog_of_contract {k₀ d M M' : ℕ}
    (hk : 0 < k₀)
    (hcontract : (M' + 2) ^ 2 ≤ M + 2)
    (hM : M + 2 ≤ 2 ^ levelBits k₀ d) :
    d < Nat.clog 2 k₀ := by
  have hge : 4 ≤ (M' + 2) ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ (M' + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : 4 ≤ 2 ^ levelBits k₀ d := hge.trans (hcontract.trans hM)
  have hlb2 : 2 ≤ levelBits k₀ d := by
    by_contra hlt
    have hle : levelBits k₀ d ≤ 1 := by omega
    have : 2 ^ levelBits k₀ d ≤ 2 := by
      calc 2 ^ levelBits k₀ d ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle
        _ = 2 := by decide
    omega
  cases k₀ with
  | zero => omega
  | succ m =>
    rw [levelBits_succ_eq] at hlb2
    have hdiv : 1 ≤ m / 2 ^ d := by omega
    have hpow : 2 ^ d ≤ m := by
      have hmul := Nat.mul_le_mul_left (2 ^ d) hdiv
      have hle := Nat.mul_div_le m (2 ^ d)
      omega
    have hlt : 2 ^ d < m + 1 := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt

private theorem sum_div_two_pow_le (n d : ℕ) :
    (∑ i ∈ range (d + 1), n / 2 ^ i) ≤ 2 * n := by
  induction d generalizing n with
  | zero => simp; omega
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.pow_zero, Nat.div_one]
    have hshift :
        (∑ k ∈ range (d + 1), n / 2 ^ (k + 1)) = ∑ k ∈ range (d + 1), (n / 2) / 2 ^ k := by
      apply sum_congr rfl
      intro k _
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift]
    have hrec := ih (n / 2)
    omega

private theorem le_two_pow_self (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem clog_succ_le_self (k : ℕ) : Nat.clog 2 (k + 1) ≤ k :=
  Nat.clog_le_of_le_pow (le_two_pow_self k)

/-- Geometric sum of level bit-widths along any contracting stack path. -/
theorem sum_levelBits_le {k₀ d : ℕ} (hd : d ≤ Nat.clog 2 (k₀ + 1) + 1) :
    (∑ i ∈ range (d + 1), levelBits k₀ i) ≤ 3 * k₀ + 2 := by
  have h1 : (∑ i ∈ range (d + 1), levelBits k₀ i) ≤
      ∑ i ∈ range (d + 1), (k₀ / 2 ^ i + 1) :=
    Finset.sum_le_sum fun i _ => levelBits_le k₀ i
  have hconst : (∑ _i ∈ range (d + 1), (1 : ℕ)) = d + 1 := by simp
  rw [sum_add_distrib, hconst] at h1
  have h2 := sum_div_two_pow_le k₀ d
  have h3 := clog_succ_le_self k₀
  omega

/-- Root bit-width `k₀ = Nat.clog 2 (M₀ + 2)` satisfies `2 ^ k₀ ≤ 2 * (M₀ + 2)`. -/
theorem two_pow_clog_le (M₀ : ℕ) : 2 ^ Nat.clog 2 (M₀ + 2) ≤ 2 * (M₀ + 2) := by
  have hpos : 0 < Nat.clog 2 (M₀ + 2) := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.clog 2 (M₀ + 2) ≠ 0)
  rw [hk, Nat.pow_succ']
  have hlt : 2 ^ k < M₀ + 2 := by
    have : k < Nat.clog 2 (M₀ + 2) := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp this
  omega

/-- Polynomial bound on the product of all level radices up to depth `d`. -/
theorem prod_radix_le {M₀ R d : ℕ}
    (hd : d ≤ Nat.clog 2 (Nat.clog 2 (M₀ + 2) + 1) + 1) :
    (∏ i ∈ range (d + 1), 2 ^ (R * levelBits (Nat.clog 2 (M₀ + 2)) i)) ≤
      (M₀ + 2) ^ (8 * R) := by
  let k₀ := Nat.clog 2 (M₀ + 2)
  have hprod :
      (∏ i ∈ range (d + 1), 2 ^ (R * levelBits k₀ i)) =
        2 ^ (R * ∑ i ∈ range (d + 1), levelBits k₀ i) := by
    rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hsum : ∑ i ∈ range (d + 1), levelBits k₀ i ≤ 3 * k₀ + 2 := sum_levelBits_le hd
  have hbase : 2 ^ (3 * k₀ + 2) ≤ (M₀ + 2) ^ 8 := by
    have hc : 2 ^ k₀ ≤ 2 * (M₀ + 2) := two_pow_clog_le M₀
    have hpow3 : (2 ^ k₀) ^ 3 ≤ (2 * (M₀ + 2)) ^ 3 := Nat.pow_le_pow_left hc 3
    have h32 : 32 ≤ (M₀ + 2) ^ 5 := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ (M₀ + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h2 : 2 ^ (3 * k₀ + 2) = 4 * (2 ^ k₀) ^ 3 := by
      rw [Nat.pow_add, Nat.mul_comm 3 k₀, Nat.pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm]
    have hmul3 : 4 * (2 * (M₀ + 2)) ^ 3 = 32 * (M₀ + 2) ^ 3 := by
      rw [Nat.mul_pow, show (2 : ℕ) ^ 3 = 8 from rfl, ← Nat.mul_assoc]
    calc
      2 ^ (3 * k₀ + 2) = 4 * (2 ^ k₀) ^ 3 := h2
      _ ≤ 4 * (2 * (M₀ + 2)) ^ 3 := Nat.mul_le_mul_left 4 hpow3
      _ = 32 * (M₀ + 2) ^ 3 := hmul3
      _ ≤ (M₀ + 2) ^ 5 * (M₀ + 2) ^ 3 := Nat.mul_le_mul_right _ h32
      _ = (M₀ + 2) ^ 8 := by rw [← Nat.pow_add]
  calc
    2 ^ (R * ∑ i ∈ range (d + 1), levelBits k₀ i)
      ≤ 2 ^ (R * (3 * k₀ + 2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R hsum)
    _ = (2 ^ (3 * k₀ + 2)) ^ R := by rw [Nat.mul_comm R, Nat.pow_mul]
    _ ≤ ((M₀ + 2) ^ 8) ^ R := Nat.pow_le_pow_left hbase R
    _ = (M₀ + 2) ^ (8 * R) := by rw [← Nat.pow_mul]

/-- Stack-product inequality in power-of-sum form (useful directly in driver bounds). -/
theorem pow_sum_levelBits_le {M₀ R d : ℕ}
    (hd : d ≤ Nat.clog 2 (Nat.clog 2 (M₀ + 2) + 1) + 1) :
    2 ^ (R * ∑ i ∈ range (d + 1), levelBits (Nat.clog 2 (M₀ + 2)) i) ≤
      (M₀ + 2) ^ (8 * R) := by
  have h := prod_radix_le (M₀ := M₀) (R := R) hd
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  exact h

/-- Step-count recurrence for contracting recursion:
if `H ≥ T + 1` and `(M' + 2)^2 ≤ M + 2`, then
`(M + 2)^T * (2 + (M' + 2)^(2 * H)) ≤ (M + 2)^(2 * H)`. -/
theorem contracting_budget_step {M M' T H : ℕ}
    (hcontract : (M' + 2) ^ 2 ≤ M + 2) (hH : T + 1 ≤ H) :
    (M + 2) ^ T * (2 + (M' + 2) ^ (2 * H)) ≤ (M + 2) ^ (2 * H) := by
  have hchild : (M' + 2) ^ (2 * H) ≤ (M + 2) ^ H := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hcontract H
  have h1 : 1 ≤ H := by omega
  have htwo : 2 ≤ (M + 2) ^ H := by
    calc 2 ≤ M + 2 := by omega
      _ = (M + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (M + 2) ^ H := Nat.pow_le_pow_right (by omega) h1
  have hinner : 2 + (M' + 2) ^ (2 * H) ≤ (M + 2) ^ (H + 1) := by
    rw [Nat.pow_succ]
    have hmul : 2 * (M + 2) ^ H ≤ (M + 2) ^ H * (M + 2) := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc
    (M + 2) ^ T * (2 + (M' + 2) ^ (2 * H))
      ≤ (M + 2) ^ T * (M + 2) ^ (H + 1) := Nat.mul_le_mul_left _ hinner
    _ = (M + 2) ^ (T + (H + 1)) := (Nat.pow_add ..).symm
    _ ≤ (M + 2) ^ (2 * H) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Base-`B` word packing for stack frames -/

/-- Pack a list of words onto an accumulator `S` in base `B`. -/
def encodeWords (B : ℕ) (S : ℕ) : List ℕ → ℕ
  | [] => S
  | v :: vs => encodeWords B (S * B + v) vs

theorem encodeWords_lt {B S capS : ℕ} {vs : List ℕ}
    (hS : S < capS) (hvs : ∀ v ∈ vs, v < B) :
    encodeWords B S vs < capS * B ^ vs.length := by
  induction vs generalizing S capS with
  | nil => simpa [encodeWords] using hS
  | cons v vs ih =>
    simp only [encodeWords, List.length_cons, Nat.pow_succ']
    have hv : v < B := hvs v (by simp)
    have hnext : S * B + v < capS * B := by
      calc S * B + v < S * B + B := Nat.add_lt_add_left hv _
        _ = (S + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ capS * B := Nat.mul_le_mul_right B hS
    have hrec := ih hnext (fun x hx => hvs x (by simp [hx]))
    simpa [Nat.mul_assoc] using hrec

/-! ## Unary and framed tape encodings -/

/-- Unary encoding of `n : ℕ`: `n` ones followed by a single terminating zero. -/
def unaryInput (n : ℕ) : Input :=
  ⟨n + 1, fun i => decide (i.val < n)⟩

@[simp] theorem unaryInput_length (n : ℕ) : (unaryInput n).length = n + 1 := rfl

theorem unaryInput_read (n i : ℕ) : (unaryInput n).read i = decide (i < n) := by
  unfold unaryInput Input.read
  by_cases h : i < n
  · have hlt : i < n + 1 := by omega
    simp [h, hlt]
  · by_cases hlt : i < n + 1 <;> simp [h, hlt]

theorem unaryInput_toList (n : ℕ) :
    (unaryInput n).toList = List.replicate n true ++ [false] := by
  rw [← Input.toList_ofList (List.replicate n true ++ [false])]
  congr 1
  apply Input.eq_of_read
  · simp [Input.ofList]
  · intro i
    rw [unaryInput_read]
    unfold Input.read Input.ofList
    have hlen : (List.replicate n true ++ [false]).length = n + 1 := by simp
    by_cases h : i < n
    · have hlt : i < n + 1 := by omega
      simp [h, hlt, List.getElem_append_left]
    · by_cases hlt : i < n + 1
      · have heq : i = n := by omega
        subst heq
        simp [List.getElem_append_right]
      · simp [h, hlt]

/-- Two-field unary header encoding `(scale, aux)`. -/
def headerInput (scale aux : ℕ) : Input :=
  (unaryInput scale).append (unaryInput aux)

@[simp] theorem headerInput_length (scale aux : ℕ) :
    (headerInput scale aux).length = scale + aux + 2 := by
  simp only [headerInput, Input.append, unaryInput_length]
  omega

theorem headerInput_read (scale aux i : ℕ) :
    (headerInput scale aux).read i =
      if i < scale + 1 then decide (i < scale)
      else decide (i - (scale + 1) < aux) := by
  simp [headerInput, Input.read_append, unaryInput_length, unaryInput_read]

/-- Append a list of tapes in order. -/
def appendInputs : List Input → Input
  | [] => ⟨0, fun i => nomatch i⟩
  | t :: ts => t.append (appendInputs ts)

@[simp] theorem appendInputs_nil_length : (appendInputs []).length = 0 := rfl

@[simp] theorem appendInputs_cons_length (t : Input) (ts : List Input) :
    (appendInputs (t :: ts)).length = t.length + (appendInputs ts).length := rfl

theorem appendInputs_length (ts : List Input) :
    (appendInputs ts).length = (ts.map Input.length).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [appendInputs, Input.append, ih]

theorem appendInputs_read_nil (i : ℕ) : (appendInputs []).read i = false := by
  simp [appendInputs, Input.read]

theorem appendInputs_read_cons (t : Input) (ts : List Input) (i : ℕ) :
    (appendInputs (t :: ts)).read i =
      if i < t.length then t.read i else (appendInputs ts).read (i - t.length) :=
  Input.read_append t (appendInputs ts) i

/-- One length-prefixed child block: `unaryInput child.length ++ child`. -/
def framedChild (child : Input) : Input :=
  (unaryInput child.length).append child

@[simp] theorem framedChild_length (child : Input) :
    (framedChild child).length = 2 * child.length + 1 := by
  simp only [framedChild, Input.append, unaryInput_length]
  omega

theorem framedChild_read (child : Input) (i : ℕ) :
    (framedChild child).read i =
      if i < child.length + 1 then decide (i < child.length)
      else child.read (i - (child.length + 1)) := by
  simp [framedChild, Input.read_append, unaryInput_length, unaryInput_read]

/-- Framed virtual input tape carrying `(scale, aux)` followed by `C` length-prefixed children. -/
def framedInput {C : ℕ} (scale aux : ℕ) (children : Fin C → Input) : Input :=
  (headerInput scale aux).append (appendInputs (List.ofFn fun c => framedChild (children c)))

theorem framedInput_length {C : ℕ} (scale aux : ℕ) (children : Fin C → Input) :
    (framedInput scale aux children).length =
      scale + aux + 2 + (List.ofFn fun c => 2 * (children c).length + 1).sum := by
  unfold framedInput
  change (headerInput scale aux).length +
    (appendInputs (List.ofFn fun c => framedChild (children c))).length = _
  rw [headerInput_length, appendInputs_length, List.map_ofFn]
  congr 3
  funext c
  exact framedChild_length (children c)

theorem framedInput_read {C : ℕ} (scale aux : ℕ) (children : Fin C → Input) (i : ℕ) :
    (framedInput scale aux children).read i =
      if i < scale + aux + 2 then (headerInput scale aux).read i
      else (appendInputs (List.ofFn fun c => framedChild (children c))).read
        (i - (scale + aux + 2)) := by
  unfold framedInput
  rw [Input.read_append, headerInput_length]

end DepthReduction.Uniform.ContractingStack
