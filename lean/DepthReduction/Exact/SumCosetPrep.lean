module

public import DepthReduction.Exact.SumCoset
public import DepthReduction.Scatter
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.BitIndices

/-! # State identity and recurrence used in recursive sum-coset preparation -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit BigOperators

noncomputable section

/-- Subtract the sum of all nonpivot words in the pivot word. -/
def subtractTail (s k : ℕ) : Equiv.Perm (Fin (s + 1) → ZMod (2 ^ k)) where
  toFun x := Fin.cons (x 0 - ∑ i : Fin s, x i.succ) (fun i => x i.succ)
  invFun x := Fin.cons (x 0 + ∑ i : Fin s, x i.succ) (fun i => x i.succ)
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def perm (s k : ℕ) : Equiv.Perm ((Fin (s + 1) × Fin k) → Bool) :=
  (SumCoset.words (s + 1) k).trans ((subtractTail s k).trans (SumCoset.words (s + 1) k).symm)

/-- Uniform nonpivot words with the pivot in a specified basis residue. -/
def seed {s k : ℕ} (q : ZMod (2 ^ k)) : Ket (Fin (s + 1) × Fin k) :=
  fun v => if SumCoset.words (s + 1) k v 0 = q then (SumCoset.coefficient (s + 1) k : ℂ) else 0

theorem prepare_sector {s k : ℕ} (q : ZMod (2 ^ k)) :
    seed (s := s) q ∘ (perm s k).symm = SumCoset.state q := by
  funext v
  have h : SumCoset.words (s + 1) k ((perm s k).symm v) 0 = SumCoset.total v := by
    simp [perm, subtractTail, SumCoset.total, Fin.sum_univ_succ]
  simp [seed, SumCoset.state, h]

/-- The pivot starts in the signed superposition of zero and half the
modulus, independently of the uniform nonpivot words. -/
def signedSeed (s k : ℕ) : Ket (Fin (s + 1) × Fin (k + 1)) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (seed 0 - seed (Catalyst.Encoding.half k))

theorem prepare_signed (s k : ℕ) :
    signedSeed s k ∘ (perm s (k + 1)).symm = SumCoset.signed (s + 1) k := by
  have h₀ := prepare_sector (s := s) (k := k + 1) 0
  have h₁ := prepare_sector (s := s) (Catalyst.Encoding.half k)
  funext v
  have at₀ := congrFun h₀ v
  have at₁ := congrFun h₁ v
  simpa only [signedSeed, SumCoset.signed, Pi.smul_apply, Pi.sub_apply, Function.comp_apply] using
    congrArg₂ (fun x y : ℂ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (x - y)) at₀ at₁

end

/-- Close the width recurrence once the two compression stages and
a child shrinkage bound have been established. An integer formulation
of the shrinkage condition is `child n ^ (2 * F) ≤ n`. -/
theorem width_induction (W child : ℕ → ℕ) (F A E cutoff : ℕ)
    (base : ∀ n, 0 < n → n < cutoff → W n ≤ n ^ (2 * F * E))
    (small : ∀ n, 0 < n → cutoff ≤ n → 0 < child n ∧ child n < n ∧ child n ^ (2 * F) ≤ n)
    (step : ∀ n, 0 < n → cutoff ≤ n → W n ≤ (n ^ A * W (child n)) ^ F) :
    ∀ n, 0 < n → W n ≤ n ^ (2 * F * (A + E)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro positive
    by_cases h : n < cutoff
    · exact (base n positive h).trans (Nat.pow_le_pow_right positive (by gcongr; omega))
    · have hc := small n positive (Nat.le_of_not_gt h)
      have hw := ih (child n) hc.2.1 hc.1
      have hchild : (child n) ^ (2 * F * (A + E)) ≤ n ^ (A + E) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left hc.2.2 _
      refine (step n positive (Nat.le_of_not_gt h)).trans ?_
      calc
        _ ≤ (n ^ A * n ^ (A + E)) ^ F := by
          gcongr
          exact hw.trans hchild
        _ = n ^ ((A + (A + E)) * F) := by rw [← pow_add, ← pow_mul]
        _ ≤ _ := by
          apply Nat.pow_le_pow_right positive
          calc
            _ = F * (2 * A + E) := by ring
            _ ≤ F * (2 * (A + E)) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by ring

/-- Each bit position has exactly its positional weight many unary copies. -/
abbrev DigitCopies (b : ℕ) := (i : Fin b) × Fin (2 ^ i.val)

theorem digitCopies_card (b : ℕ) : Fintype.card (DigitCopies b) = 2^b - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have positive : 0 < 2^b := by positivity
    omega

def unaryDigit {b : ℕ} (d : Fin (2^b)) (z : DigitCopies b) : Bool :=
  d.val.testBit z.1.val

/-- The Hamming weight of the unary copies is the original digit. -/
theorem unaryDigit_weight {b : ℕ} (d : Fin (2^b)) :
    ∑ z : DigitCopies b, (unaryDigit d z).toNat = d.val := by
  rw [Fintype.sum_sigma]
  simp only [unaryDigit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ i : Fin b, (2 ^ i.val) * (d.val.testBit i.val).toNat) = d.val
  have lookup (i : Fin b) :
      (2 ^ i.val) * (d.val.testBit i.val).toNat = if d.val.testBit i.val then 2 ^ i.val else 0 := by
    cases d.val.testBit i.val <;> simp
  simp only [lookup]
  rw [← Finset.sum_filter]
  let chosen := (Finset.univ : Finset (Fin b)).filter (fun i => d.val.testBit i.val)
  let embed : Fin b ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have mapped : chosen.map embed = d.val.bitIndices.toFinset := by
    ext i
    simp only [chosen, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, Nat.mem_bitIndices]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      have lt : i < b := by
        by_contra not
        have big : 2^b ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt not)
        have no := Nat.testBit_lt_two_pow (d.isLt.trans_le big)
        simp_all
      exact ⟨⟨i, lt⟩, hi, rfl⟩
  change (∑ i ∈ chosen, 2 ^ embed i) = d.val
  rw [← Finset.sum_map chosen embed (fun i : ℕ => 2^i), mapped,
    List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

/-- An arity-`B` column with one incoming carry has exactly `B²-1`
unary positions, and its count splits into one digit and one carry. -/
theorem radix_column (b : ℕ) (d : Fin (2^b + 1) → Fin (2^b)) :
    let B := 2^b
    let n := ∑ r : Fin (B + 1), ∑ z : DigitCopies b, (unaryDigit (d r) z).toNat
    Fintype.card (Fin (B + 1) × DigitCopies b) = B^2 - 1 ∧
      n = ∑ r : Fin (B + 1), (d r).val ∧
      n < B^2 ∧ n % B < B ∧ n / B < B ∧ n % B + B * (n / B) = n := by
  intro B n
  have pos : 0 < B := by dsimp [B]; positivity
  have cap : (B + 1) * (B - 1) = B^2 - 1 := by
    have eq : (B - 1) + 1 = B := by omega
    have h : (B + 1) * (B - 1) + 1 = B^2 := by nlinarith
    omega
  have value : n = ∑ r : Fin (B + 1), (d r).val := by simp [n, unaryDigit_weight]
  have lt : n < B^2 := by
    rw [value]
    have sub : (∑ r : Fin (2^b+1), (d r).val) ≤ ∑ _ : Fin (2^b+1), (2^b - 1) :=
      by apply Finset.sum_le_sum; intro r _; exact Nat.le_sub_one_of_lt (d r).isLt
    have lim : (∑ r : Fin (B + 1), (d r).val) ≤ (B + 1) * (B - 1) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using sub
    rw [cap] at lim
    have : 0 < B^2 := by positivity
    omega
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, digitCopies_card]; exact cap, value, lt, Nat.mod_lt _ pos,
    ?_, Nat.mod_add_div n B⟩
  exact (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [pow_two] using lt)

theorem child_probe_width (b : ℕ) :
    Nat.clog 2 ((2^b)^2 - 1 + 1) = 2 * b := by
  have pos : 0 < (2^b : ℕ)^2 := by positivity
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt pos), ← pow_mul, Nat.mul_comm,
    Nat.clog_pow 2 _ (by decide)]

/-- One radix step for an arity-`B` node. Strip the low digit from
every operand, use the unary column count for the new digit and carry,
and leave the high digits for the next step. -/
theorem radix_step (B : ℕ) (pos : 0 < B) (v : Fin B → ℕ) (carry : ℕ) (hc : carry < B) :
    let low := (∑ i : Fin B, v i % B) + carry
    low / B < B ∧
    (∑ i : Fin B, v i) + carry =
      low % B + B * ((∑ i : Fin B, v i / B) + low / B) := by
  intro low
  have bound : ∑ i : Fin B, v i % B ≤ B * (B - 1) := by
    calc
      _ ≤ ∑ _ : Fin B, (B - 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have low_lt : low < B * B := by
    change (∑ i : Fin B, v i % B) + carry < B * B
    have hpred : B * (B - 1) + B = B * B := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr low_lt, ?_⟩
  have words : (∑ i : Fin B, v i) =
      (∑ i : Fin B, v i % B) + B * (∑ i : Fin B, v i / B) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Nat.mod_add_div (v i) B).symm)
  rw [words, Nat.mul_add]
  have split := Nat.mod_add_div low B
  change low % B + B * (low / B) = (∑ i : Fin B, v i % B) + carry at split
  omega

abbrev ColumnInput (b : ℕ) := Fin (2^b + 1) × Fin b
abbrev ColumnUnary (b : ℕ) := Fin (2^b + 1) × DigitCopies b

def source {b : ℕ} (j : ColumnUnary b) : ColumnInput b := (j.1, j.2.1)

noncomputable def unaryLayer (b : ℕ) : Layer (ColumnInput b ⊕ ColumnUnary b) :=
  Scatter.layer (some ∘ source)

def unaryInput {b : ℕ} (ψ : Ket (ColumnInput b)) : Ket (ColumnInput b ⊕ ColumnUnary b) := fun v =>
  if ∀ j, v (.inr j) = v (.inl (source j)) then ψ (v ∘ Sum.inl) else 0

/-- The weighted digits become unary copies in one native clock. This
holds on arbitrary superpositions of the input digits. -/
theorem unary_load {b : ℕ} (ψ : Ket (ColumnInput b)) :
    run [unaryLayer b] (cleanInput ψ) = unaryInput ψ := by
  funext v
  rw [run_singleton, unaryLayer, Scatter.layer_act]
  have compare (a c : Bool) : xor a c = false ↔ a = c := by cases a <;> cases c <;> decide
  simp only [cleanInput, unaryInput, Scatter.copyWord, Function.comp_def, Sum.elim_inr,
    Sum.elim_inl, Option.map_some, Option.getD_some, compare]

theorem unary_erase {b : ℕ} (ψ : Ket (ColumnInput b)) :
    run [unaryLayer b] (unaryInput ψ) = cleanInput ψ := by
  rw [← unary_load]
  funext v
  simp only [run_singleton, unaryLayer, Scatter.layer_act, Scatter.copy_twice]

/-- Every unary copy reads the original digit bit, so the count is
exactly the arithmetic sum of the radix digits and the carry. -/
theorem unary_load_count {b : ℕ} (d : Fin (2^b+1) → Fin (2^b)) :
    ∑ j : ColumnUnary b, ((d (source j).1).val.testBit (source j).2.val).toNat =
      ∑ r : Fin (2^b+1), (d r).val := by
  rw [Fintype.sum_prod_type]
  change (∑ r : Fin (2^b+1), ∑ z : DigitCopies b, (unaryDigit (d r) z).toNat) = _
  exact Finset.sum_congr rfl (fun r _ => unaryDigit_weight (d r))

/-- The natural output width of the unary count is exactly two radix digits. -/
theorem split_count_bits (b n : ℕ) (q : Fin b) :
    (n % 2^b).testBit q.val = n.testBit q.val ∧
      (n / 2^b).testBit q.val = n.testBit (b + q.val) := by
  constructor
  · simp [Nat.testBit_mod_two_pow, q.isLt]
  · rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

noncomputable def unaryNumbering (b : ℕ) : ColumnUnary b ≃ Fin ((2^b)^2 - 1) := by
  let e := Fintype.equivFin (ColumnUnary b)
  have card : Fintype.card (ColumnUnary b) = (2^b)^2 - 1 := by
    let d : Fin (2^b + 1) → Fin (2^b) := fun _ => ⟨0, Nat.two_pow_pos _⟩
    exact (radix_column b d).1
  exact e.trans (finCongr card)

theorem numbered_count {b : ℕ} (d : Fin (2^b+1) → Fin (2^b)) :
    ∑ i : Fin ((2^b)^2 - 1),
      ((d (source ((unaryNumbering b).symm i)).1).val.testBit
        (source ((unaryNumbering b).symm i)).2.val).toNat =
      ∑ r : Fin (2^b+1), (d r).val := by
  rw [← unary_load_count]
  apply Fintype.sum_equiv (unaryNumbering b).symm
  intro i
  rfl

/-- A power-of-two radix with strictly smaller children and a uniform
height cap. The given exponent is the outer compilation exponent. -/
theorem safe_radix (F N : ℕ) (positive : 0 < F) (large : 4*F + 1 ≤ N.log2) :
    let B := 2^(N.log2 / (4*F + 1))
    2 ≤ B ∧ (B^2)^(2*F) ≤ N ∧ B^2 < N ∧ N ≤ B^(2*(4*F+1)) := by
  intro B
  let q := 4*F+1
  let L := N.log2
  let t := L/q
  have qpos : 0 < q := by dsimp [q]; omega
  have hq : q ≤ L := large
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le qpos).mpr (by simpa using hq)
  have hB : 2 ≤ B := by
    change 2 ≤ 2^t
    exact Nat.one_lt_two_pow (by omega : t ≠ 0)
  have dq : t*q ≤ L := Nat.div_mul_le_self _ _
  have small : (B^2)^(2*F) ≤ N := by
    change ((2^t)^2)^(2*F) ≤ N
    rw [← pow_mul, ← pow_mul]
    have exponent : t * 2 * (2*F) ≤ L := by
      calc
        _ = t * (4*F) := by ring
        _ ≤ t * q := Nat.mul_le_mul_left _ (by dsimp [q]; omega)
        _ ≤ _ := dq
    rw [← Nat.mul_assoc]
    apply (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) exponent).trans
    exact Nat.log2_self_le (by
      intro hz
      subst N
      simp at large)
  have shrink : B^2 < N := by
    have bs : 1 < B^2 := by
      have le : 2^2 ≤ B^2 := Nat.pow_le_pow_left hB _
      omega
    have exp : 1 < 2*F := by omega
    have lt := Nat.pow_lt_pow_right bs exp
    rw [pow_one] at lt
    exact lt.trans_le small
  refine ⟨hB, small, shrink, ?_⟩
  have div : L < (t+1)*q := (Nat.div_lt_iff_lt_mul qpos).mp (by omega : L/q < t+1)
  have enough : L + 1 ≤ t * (2*q) := by nlinarith
  change N ≤ (2^t)^(2*q)
  rw [← pow_mul]
  exact (Nat.lt_log2_self (n := N)).le.trans (Nat.pow_le_pow_right (by decide) enough)

/-- Evaluate the radix columns from least significant to most significant.
The carry flows through the digit loop and high digits are truncated. -/
def radixLoop (B : ℕ) : ℕ → (Fin B → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, v, c =>
    let low := (∑ i : Fin B, v i % B) + c
    low % B + B * radixLoop B r (fun i => v i / B) (low / B)

private theorem radix_mod (B M a x : ℕ) (ha : a < B) (hm : 0 < M) :
    (a + B*x) % (B*M) = a + B*(x%M) := by
  have less : a + B * (x%M) < B*M := by
    have h := Nat.mod_lt x hm
    have le : B * (x%M + 1) ≤ B*M := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, Nat.mul_one] at le
    omega
  calc
    _ = (a + B*(x%M) + (B*M)*(x/M)) % (B*M) := by
      congr 1
      conv_lhs => rw [← Nat.mod_add_div x M]
      ring
    _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt less]

/-- The loop computes the sum modulo the number of represented digits. -/
theorem radixLoop_correct (B r : ℕ) (pos : 0 < B) (v : Fin B → ℕ) (c : ℕ) (hc : c < B) :
    radixLoop B r v c = ((∑ i : Fin B, v i) + c) % B^r := by
  induction r generalizing v c with
  | zero => simp [radixLoop, Nat.mod_one]
  | succ r ih =>
    obtain ⟨carry, exactSum⟩ := radix_step B pos v c hc
    let low := (∑ i : Fin B, v i % B) + c
    change low / B < B at carry
    change ((∑ i : Fin B, v i) + c) =
      low % B + B*((∑ i : Fin B, v i / B) + low / B) at exactSum
    change low % B + B * radixLoop B r (fun i => v i / B) (low / B) = _
    rw [ih _ _ carry, exactSum, pow_succ', radix_mod _ _ _ _ (Nat.mod_lt _ pos) (by positivity)]

end DepthReduction.Exact.SumCosetPrep
