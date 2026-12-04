module

public import DepthReduction.CoherentWrite
public import Init.Data.BitVec.Bitblast

/-! # The polynomial write for controlled modular increment -/

@[expose] public section

namespace DepthReduction.Exact.ControlledIncrement

open Circuit

/-- The control followed by a little-endian word. -/
abbrev Wire (k : ℕ) := Unit ⊕ Fin k

/-- Add one when the control is set, with wraparound at the register width. -/
def increment (c : Bool) (x : BitVec k) : BitVec k :=
  x + (BitVec.ofBool c).setWidth k

/-- The increment is exactly addition modulo the word size, also at width zero. -/
theorem increment_toNat (c : Bool) (x : BitVec k) :
    (increment c x).toNat = (x.toNat + c.toNat) % 2 ^ k := by
  simp [increment, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.add_mod_mod]

/-- Complementing the input and result implements controlled subtraction. -/
theorem decrement_via_complement (c : Bool) (x : BitVec k) :
    ~~~(increment c (~~~x)) = x - (BitVec.ofBool c).setWidth k := by
  simp [increment, BitVec.not_add_eq_not_neg]

/-- Word coordinates in order of increasing significance. -/
def encode (c : Bool) (x : BitVec k) : Wire k → Bool :=
  Sum.elim (fun _ => c) (fun i => x.getLsbD i.val)

private def prefixOnes (x : BitVec k) (i : ℕ) : Bool := (List.range i).all x.getLsbD

private theorem carry_prefix (c : Bool) (x : BitVec k) (i : ℕ) :
    BitVec.carry i x 0#k c = (c && prefixOnes x i) := by
  induction i with
  | zero => simp [prefixOnes]
  | succ i ih =>
    rw [BitVec.carry_succ, ih]
    simp only [prefixOnes, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, BitVec.getLsbD_zero]
    cases c <;> cases x.getLsbD i <;> simp [Bool.atLeastTwo, Bool.and_comm]

private theorem increment_bit (c : Bool) (x : BitVec k) (i : Fin k) :
    (increment c x).getLsbD i.val = xor (x.getLsbD i.val) (c && prefixOnes x i.val) := by
  simpa only [increment, BitVec.add_zero, BitVec.getLsbD_zero, Bool.false_xor, carry_prefix] using
    (BitVec.getLsbD_add_add_bool i.isLt x 0#k c)

/-- The control and the lower input bits in a carry monomial. -/
def carryTerm (i : Fin k) : List (Wire k) :=
  .inl () :: List.ofFn (fun j : Fin i.val => .inr ⟨j.val, j.isLt.trans i.isLt⟩)

/-- Each output bit contributes an identity literal and one carry monomial. -/
def rows (k : ℕ) : Wire k → Bank.Poly (Wire k)
  | .inl u => [[.inl u]]
  | .inr i => [[.inr i], carryTerm i]

private theorem carryTerm_eval (c : Bool) (x : BitVec k) (i : Fin k) :
    (carryTerm i).all (encode c x) = (c && prefixOnes x i.val) := by
  simp only [carryTerm, List.all_cons, encode, Sum.elim_inl]
  congr 1
  apply Bool.eq_iff_iff.mpr
  -- Both lists enumerate precisely the indices strictly below the output bit.
  simp only [List.all_eq_true, List.mem_ofFn, prefixOnes, List.mem_range]
  constructor
  · intro h j hj
    exact h (.inr ⟨j, hj.trans i.isLt⟩) ⟨⟨j, hj⟩, rfl⟩
  · intro h j hj
    obtain ⟨v, rfl⟩ := hj
    exact h v.val v.isLt

/-- The polynomial table computes the controlled increment and keeps the
control, as an equality of all output bits. -/
theorem rows_correct (c : Bool) (x : BitVec k) :
    CoherentWrite.values (rows k) (encode c x) = encode c (increment c x) := by
  funext j
  cases j with
  | inl u => simp [CoherentWrite.values, rows, Bank.eval, encode]
  | inr i =>
    simp only [CoherentWrite.values, rows, Bank.eval, List.foldr_cons, List.foldr_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false]
    rw [carryTerm_eval]
    simp only [encode, Sum.elim_inr, increment_bit]


theorem rows_degree (k : ℕ) (j : Wire k) : Bank.degreeLE (rows k j) (k + 1) := by
  intro t ht
  cases j with
  | inl u =>
    obtain rfl := List.mem_singleton.mp ht
    simp
  | inr i =>
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp
    · simp [carryTerm]

/-- A logarithmic-depth exact XOR write of the incremented word into a
separate arbitrary target register. The workspace used by the polynomial
write is clean. -/
theorem increment_write (k : ℕ) :
    let p := CoherentWrite.compile (rows k)
    depth p ≤ 20 * (Nat.clog 2 (k + 2) - 1) + 7 ∧
      ∀ ψ, run p (cleanInput ψ) =
        cleanInput (fun x => ψ (CoherentWrite.move (CoherentWrite.values (rows k)) CoherentWrite.controls x)) :=
  ⟨CoherentWrite.depth_tree (rows k) (k + 1) (rows_degree k),
    CoherentWrite.write_exact (rows k)⟩


/-- The extra wire count for the increment write is quadratic. -/
theorem write_scratch_bound (k : ℕ) :
    Fintype.card (NativeBank.Work (CoherentWrite.polynomial (rows k) CoherentWrite.controls)) ≤
      2 * (k + 1) * (2 * (k + 2) + 1) := by
  have count (ls : List (Wire k)) :
      (ls.map (fun j => (rows k j).length)).sum ≤ 2 * ls.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      have h : (rows k j).length ≤ 2 := by cases j <;> simp [rows]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h := count (CoherentWrite.controls (B := Wire k))
  simp only [CoherentWrite.controls, Finset.length_toList, Finset.card_univ, Wire,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
  have hs : (CoherentWrite.controls.map (fun j => (rows k j).length)).sum ≤ 2 * (k + 1) := by
    simpa only [CoherentWrite.controls, Nat.add_comm 1 k] using h
  exact ((CoherentWrite.resources (rows k) (k + 1) (rows_degree k)).2).trans
    (Nat.mul_le_mul_right _ hs)

end DepthReduction.Exact.ControlledIncrement
