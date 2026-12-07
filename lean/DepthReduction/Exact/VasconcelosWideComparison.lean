module

public import DepthReduction.Exact.IntervalFlags

/-! # Little-endian block comparisons

Consecutive groups of bits are digits in radix `2^m`. A comparison is
decided by the most significant unequal digit. This verifies the data
invariant used by the wide comparison merge.
-/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideComparison

open SmallRegister.IntervalFlags

/-- The low-order `m` bits are block zero. -/
def blockWord {b m : ℕ} (x : Fin (b*m) → Bool) (s : Fin b) (t : Fin m) : Bool :=
  x (finProdFinEquiv (s,t))

private theorem addressValue_as_sum (n : ℕ) (x : Fin n → Bool) :
    addressValue n x = ∑ i : Fin n, (x i).toNat * 2^i.val := by
  induction n with
  | zero => simp [addressValue]
  | succ n ih =>
    rw [addressValue, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Group the binary positional weight sum into equal-width blocks. -/
theorem addressValue_blocks {b m : ℕ} (x : Fin (b*m) → Bool) :
    addressValue (b*m) x = ∑ s : Fin b, addressValue m (blockWord x s) * (2^m)^s.val := by
  rw [addressValue_as_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [addressValue_as_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  change (x (finProdFinEquiv (s,t))).toNat * 2^(t.val+m*s.val) =
    (x (finProdFinEquiv (s,t))).toNat * 2^t.val * (2^m)^s.val
  rw [pow_add, pow_mul, mul_assoc]

/-- Appending a word places it on the more significant wires. -/
theorem addressValue_append {n k : ℕ} (lo : Fin n → Bool) (hi : Fin k → Bool) :
    addressValue (n+k) (Fin.addCases lo hi) =
      addressValue n lo + 2^n * addressValue k hi := by
  rw [addressValue_as_sum, Fin.sum_univ_add, addressValue_as_sum, addressValue_as_sum,
    Finset.mul_sum]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_natAdd, pow_add]
  ring

/-- Fresh zero padding on the high side preserves the integer address. -/
theorem addressValue_zero_pad {n k : ℕ} (x : Fin n → Bool) :
    addressValue (n+k) (Fin.addCases x (fun _ : Fin k => false)) = addressValue n x := by
  rw [addressValue_append, addressValue_as_sum k]
  simp

/-- Radix-weighted value of bounded digits, with the least significant
digit at index zero. -/
private def digitValue {b : ℕ} (B : ℕ) (a : Fin b → ℕ) : ℕ :=
  ∑ s : Fin b, a s * B^s.val

private theorem digitValue_succ {b B : ℕ} (a : Fin (b+1) → ℕ) :
    digitValue B a = a 0 + B*digitValue B (a ∘ Fin.succ) := by
  rw [digitValue, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one]
  congr 1
  rw [digitValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.val_succ, pow_succ, Function.comp_apply]
  ring

private theorem pair_eq {B a c p q : ℕ} (ha : a < B) (hc : c < B) :
    a+B*p = c+B*q ↔ a = c ∧ p = q := by
  constructor
  · intro h
    have ap : (a+B*p) % B = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have cq : (c+B*q) % B = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have ac : a = c := ap.symm.trans ((congrArg (· % B) h).trans cq)
    have hp : (a+B*p)/B = p := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    have hq : (c+B*q)/B = q := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
    exact ⟨ac, hp.symm.trans ((congrArg (· / B) h).trans hq)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem pair_lt {B a c p q : ℕ} (ha : a < B) (hc : c < B) :
    a+B*p < c+B*q ↔ p < q ∨ p = q ∧ a < c := by
  have lo (h : p < q) : a+B*p < c+B*q := by
    have H := Nat.mul_le_mul_left B (show p+1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  have hi (h : q < p) : c+B*q < a+B*p := by
    have H := Nat.mul_le_mul_left B (show q+1 ≤ p by omega)
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  rcases lt_trichotomy p q with h | rfl | h
  · exact iff_of_true (lo h) (Or.inl h)
  · simp
  · exact iff_of_false (by have := hi h; omega) (by omega)

private theorem digitValue_eq_iff {b B : ℕ} (a c : Fin b → ℕ)
    (ha : ∀ s, a s < B) (hc : ∀ s, c s < B) :
    digitValue B a = digitValue B c ↔ ∀ s, a s = c s := by
  induction b with
  | zero => simp [digitValue]
  | succ b ih =>
    rw [digitValue_succ, digitValue_succ, pair_eq (ha 0) (hc 0),
      ih (a ∘ Fin.succ) (c ∘ Fin.succ) (fun i => ha i.succ) (fun i => hc i.succ)]
    exact ⟨fun ⟨h0, hs⟩ => Fin.cases h0 hs, fun h => ⟨h 0, fun s => h s.succ⟩⟩

private theorem digitValue_lt_iff {b B : ℕ} (a c : Fin b → ℕ)
    (ha : ∀ s, a s < B) (hc : ∀ s, c s < B) :
    digitValue B a < digitValue B c ↔
      ∃ s, a s < c s ∧ ∀ t, s < t → a t = c t := by
  induction b with
  | zero => simp [digitValue]
  | succ b ih =>
    have A (s : Fin b) : (a ∘ Fin.succ) s < B := ha s.succ
    have C (s : Fin b) : (c ∘ Fin.succ) s < B := hc s.succ
    rw [digitValue_succ, digitValue_succ, pair_lt (ha 0) (hc 0),
      ih _ _ A C, digitValue_eq_iff _ _ A C]
    constructor
    · rintro (⟨s, hs, h⟩ | ⟨he, h0⟩)
      · refine ⟨s.succ, hs, Fin.cases ?_ (fun t ht => h t (Fin.succ_lt_succ_iff.mp ht))⟩
        exact fun h0 => (Fin.not_lt_zero _ h0).elim
      · refine ⟨0, h0, Fin.cases ?_ (fun t _ => he t)⟩
        simp
    · rintro ⟨s, hs, h⟩
      refine Fin.cases (motive := fun s =>
        a s < c s → (∀ t, s < t → a t = c t) → _) ?_ ?_ s hs h
      · exact fun h0 he => Or.inr ⟨fun t => he t.succ (by simp), h0⟩
      · exact fun t hl he =>
          Or.inl ⟨t, hl, fun u hu => he u.succ (Fin.succ_lt_succ_iff.mpr hu)⟩

/-- Child equality flag at index `s`. -/
def equalFlag {b m : ℕ} (x z : Fin (b*m) → Bool) (s : Fin b) : Bool :=
  decide (addressValue m (blockWord x s) = addressValue m (blockWord z s))

/-- Child unsigned less-than flag at index `s`. -/
def lessFlag {b m : ℕ} (x z : Fin (b*m) → Bool) (s : Fin b) : Bool :=
  decide (addressValue m (blockWord x s) < addressValue m (blockWord z s))

/-- The clause choosing block `s` as the most significant disagreement. -/
def clause {b m : ℕ} (x z : Fin (b*m) → Bool) (s : Fin b) : Bool :=
  lessFlag x z s && decide (∀ t, s < t → equalFlag x z t = true)

/-- Parent equality is the conjunction of all child equalities. -/
theorem merge_eq {b m : ℕ} (x z : Fin (b*m) → Bool) :
    decide (addressValue (b*m) x = addressValue (b*m) z) =
      decide (∀ s, equalFlag x z s = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, equalFlag]
  rw [addressValue_blocks, addressValue_blocks]
  exact digitValue_eq_iff _ _ (fun _ => addressValue_lt _ _) (fun _ => addressValue_lt _ _)

/-- Parent less-than is the disjunction of the most-significant-disagreement
clauses. This also covers zero blocks or zero-width children. -/
theorem merge_lt {b m : ℕ} (x z : Fin (b*m) → Bool) :
    decide (addressValue (b*m) x < addressValue (b*m) z) =
      decide (∃ s, lessFlag x z s = true ∧ ∀ t, s < t → equalFlag x z t = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, lessFlag, equalFlag]
  rw [addressValue_blocks, addressValue_blocks]
  exact digitValue_lt_iff _ _ (fun _ => addressValue_lt _ _) (fun _ => addressValue_lt _ _)

/-- At most one child can be strictly smaller with all higher children equal. -/
theorem clause_unique {b m : ℕ} (x z : Fin (b*m) → Bool) {s t : Fin b}
    (hs : clause x z s = true) (ht : clause x z t = true) : s = t := by
  simp only [clause, Bool.and_eq_true, decide_eq_true_eq, lessFlag, equalFlag] at hs ht
  rcases lt_trichotomy s t with hr | rfl | hr
  · exact (ht.1.ne (hs.2 t hr)).elim
  · rfl
  · exact (hs.1.ne (ht.2 s hr)).elim

/-- The XOR of the clause bits equals the parent less-than bit. XOR is
expressed as the low bit of the number of true clauses. -/
theorem merge_lt_xor {b m : ℕ} (x z : Fin (b*m) → Bool) :
    decide (addressValue (b*m) x < addressValue (b*m) z) =
      (Finset.univ.filter (fun s => clause x z s = true)).card.testBit 0 := by
  let S := Finset.univ.filter (fun s => clause x z s = true)
  have atMost : S.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro s t hs ht
    exact clause_unique x z (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  have h0 : S.card = 0 ↔ ¬ ∃ s, clause x z s = true := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp [S]
  rw [merge_lt, Nat.testBit_zero]
  change _ = decide (S.card % 2 = 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := not_congr h0
  rw [not_not] at h
  have form : (∃ s, lessFlag x z s = true ∧ ∀ t, s < t → equalFlag x z t = true) ↔
      ∃ s, clause x z s = true := by simp [clause]
  rw [form, ← h]
  omega

end DepthReduction.Exact.VasconcelosWideComparison
