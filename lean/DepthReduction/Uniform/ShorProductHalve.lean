module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Binary digits via odd CRT blocks

Hesse, Allender and Barrington use products of disjoint short odd
primes as approximate halving denominators. This file verifies the
integer inequality, the correction test and the quotient's residue.
The wide products in the statement describe the arithmetic, while a
residue generator only needs the small residues of the blocks.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductHalve

def inflatedProduct (blocks : List ℕ) : ℕ := (blocks.map (·+1)).prod

def halvedProduct (blocks : List ℕ) : ℕ := (blocks.map (fun a => (a+1)/2)).prod

theorem blockProduct_pos (blocks : List ℕ) (positive : ∀ a ∈ blocks, 0 < a) : 0 < blocks.prod := by
  induction blocks with
  | nil => decide
  | cons a tail ih =>
    exact Nat.mul_pos (positive a (by simp)) (ih (fun b hb => positive b (List.mem_cons_of_mem _ hb)))

theorem inflatedProduct_lower (blocks : List ℕ) : blocks.prod ≤ inflatedProduct blocks := by
  induction blocks with
  | nil => rfl
  | cons a tail ih =>
    exact Nat.mul_le_mul (Nat.le_succ a) ih

theorem halvedProduct_identity (blocks : List ℕ) (odd : ∀ a ∈ blocks, Odd a) :
    2^blocks.length * halvedProduct blocks = inflatedProduct blocks := by
  induction blocks with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨k, f⟩ := odd a (by simp)
    have h : 2*((a+1)/2) = a+1 := by omega
    have step := ih (fun b hb => odd b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, halvedProduct, inflatedProduct, List.map_cons, List.prod_cons]
    rw [pow_succ]
    calc
      _ = (2*((a+1)/2))*(2^tail.length * (List.map (fun a => (a+1)/2) tail).prod) := by ring
      _ = _ := by
        rw [h]
        exact congrArg ((a+1)*·) step

/-- Multiplying by the inflated blocks changes the scaled quotient by
less than one. The error bound uses only that every block is positive
and at least the dividend. -/
theorem inflatedProduct_error (x : ℕ) (blocks : List ℕ)
    (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    x*inflatedProduct blocks ≤ x*blocks.prod+(2^blocks.length-1)*blocks.prod := by
  induction blocks with
  | nil => simp [inflatedProduct]
  | cons a tail ih =>
    obtain ⟨pos, ha⟩ := large a (by simp)
    have next := ih (fun b hb => large b (List.mem_cons_of_mem _ hb))
    have scale : 2*(2^tail.length-1)+1 = 2^(tail.length+1)-1 := by
      rw [pow_succ]
      have : 0 < 2^tail.length := by positivity
      omega
    calc
      _ = (a+1)*(x*inflatedProduct tail) := by
        simp only [inflatedProduct, List.map_cons, List.prod_cons]
        ring
      _ ≤ (a+1)*(x*tail.prod+(2^tail.length-1)*tail.prod) :=
        Nat.mul_le_mul_left (a+1) next
      _ = x*(a*tail.prod)+(x*tail.prod+(a+1)*((2^tail.length-1)*tail.prod)) := by ring
      _ ≤ x*(a*tail.prod)+(a*tail.prod+(2*a)*((2^tail.length-1)*tail.prod)) := by
        apply Nat.add_le_add_left
        exact Nat.add_le_add (Nat.mul_le_mul_right _ ha)
          (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by
        simp only [List.length_cons, List.prod_cons]
        rw [← scale]
        ring

def approximateQuotient (x : ℕ) (blocks : List ℕ) : ℕ :=
  x*halvedProduct blocks / blocks.prod

theorem approximateQuotient_bounds (x : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    x/2^blocks.length ≤ approximateQuotient x blocks ∧
      approximateQuotient x blocks ≤ x/2^blocks.length+1 := by
  let scale := 2^blocks.length
  let product := blocks.prod
  let half := halvedProduct blocks
  let inflated := inflatedProduct blocks
  let quot := x/scale
  have scalePos : 0 < scale := by dsimp [scale]; positivity
  have productPos : 0 < product := blockProduct_pos blocks (fun a ha => (large a ha).1)
  have relation : scale*half = inflated := halvedProduct_identity blocks odd
  have rearrange : (x*half)*scale = x*inflated := by
    calc
      _ = x*(scale*half) := by ring
      _ = _ := by rw [relation]
  have lower : quot*scale ≤ x := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have upper : x < (quot+1)*scale :=
    (Nat.div_lt_iff_lt_mul scalePos).mp (Nat.lt_succ_self _)
  have lo : (quot*product)*scale ≤ (x*half)*scale := by
    calc
      _ = (quot*scale)*product := by ring
      _ ≤ x*product := Nat.mul_le_mul_right _ lower
      _ ≤ x*inflated := Nat.mul_le_mul_left _ (inflatedProduct_lower blocks)
      _ = _ := rearrange.symm
  have hi : (x*half)*scale < ((quot+2)*product)*scale := by
    rw [rearrange]
    calc
      _ ≤ x*product+(scale-1)*product := inflatedProduct_error x blocks large
      _ < ((quot+1)*scale)*product+scale*product :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right upper productPos)
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = _ := by ring
  exact ⟨(Nat.le_div_iff_mul_le productPos).mpr (Nat.le_of_mul_le_mul_right lo scalePos),
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul productPos).mpr (Nat.lt_of_mul_lt_mul_right hi))⟩

def quotientFromBlocks (x : ℕ) (blocks : List ℕ) : ℕ :=
  let q := approximateQuotient x blocks
  if q*2^blocks.length ≤ x then q else q-1

theorem quotientFromBlocks_eq (x : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    quotientFromBlocks x blocks = x/2^blocks.length := by
  obtain ⟨lo,hi⟩ := approximateQuotient_bounds x blocks odd large
  have pos : 0 < 2^blocks.length := by positivity
  change (if approximateQuotient x blocks * 2^blocks.length ≤ x
      then approximateQuotient x blocks else approximateQuotient x blocks-1) = _
  by_cases fits : approximateQuotient x blocks * 2^blocks.length ≤ x
  · rw [ite_eq_left fits]
    exact le_antisymm ((Nat.le_div_iff_mul_le pos).mpr fits) lo
  · rw [ite_eq_right fits]
    have less : x/2^blocks.length < approximateQuotient x blocks :=
      (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_not_ge fits)
    exact le_antisymm (Nat.sub_le_iff_le_add.mpr hi) (Nat.le_sub_one_of_lt less)

theorem bitFromBlocks (x : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    decide (quotientFromBlocks x blocks % 2 = 1) = x.testBit blocks.length := by
  rw [quotientFromBlocks_eq x blocks odd large, Nat.testBit_eq_decide_div_mod_eq]

/-- The shifted tentative quotient is at most one scale above the
dividend. This is the size check for comparing in an enlarged CRT basis. -/
theorem approximateProduct_bound (x : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    approximateQuotient x blocks * 2^blocks.length ≤ x+2^blocks.length := by
  have upper := (approximateQuotient_bounds x blocks odd large).2
  calc
    _ ≤ (x/2^blocks.length+1)*2^blocks.length := Nat.mul_le_mul_right _ upper
    _ = (x/2^blocks.length)*2^blocks.length+2^blocks.length := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem comparisonOperands_lt (x product : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a)
    (small : x < product) (scaleBound : 2^blocks.length ≤ product) (blocksBound : 2 ≤ blocks.prod) :
    x < product*blocks.prod ∧
      approximateQuotient x blocks * 2^blocks.length < product*blocks.prod := by
  have room : x + 2^blocks.length < product*blocks.prod := calc
    _ < product+product := Nat.add_lt_add_of_lt_of_le small scaleBound
    _ = product*2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ blocksBound
  exact ⟨(Nat.le_add_right ..).trans_lt room, (approximateProduct_bound x blocks odd large).trans_lt room⟩

/-- The comparison flag corrects the parity of the tentative quotient.
Thus binary extraction only needs its residue modulo two after the
small-residue division and basis extension. -/
theorem bitFromTentativeParity (x : ℕ) (blocks : List ℕ)
    (odd : ∀ a ∈ blocks, Odd a) (large : ∀ a ∈ blocks, 1 ≤ a ∧ x ≤ a) :
    xor (decide (approximateQuotient x blocks % 2 = 1))
      (decide (x < approximateQuotient x blocks*2^blocks.length)) = x.testBit blocks.length := by
  rw [← bitFromBlocks x blocks odd large]
  let q := approximateQuotient x blocks
  change xor (decide (q%2 = 1)) (decide (x < q*2^blocks.length)) =
    decide ((if q*2^blocks.length ≤ x then q else q-1)%2 = 1)
  by_cases fits : q*2^blocks.length ≤ x
  · simp [fits, not_lt_of_ge fits]
  · have pos : 0 < q := by
      by_contra! h
      have hz : q = 0 := by omega
      simp [hz] at fits
    have gap : q-1+1 = q := by omega
    have half : (q-1)%2 < 2 := Nat.mod_lt _ (by decide)
    have switched : q%2 = ((q-1)%2+1)%2 := by
      conv_lhs => rw [← gap]
      rw [Nat.add_mod]
    have late := Nat.lt_of_not_ge fits
    rcases (show (q-1)%2 = 0 ∨ (q-1)%2 = 1 by omega) with even | oddBit
    · simp [fits, late, switched, even]
    · simp [fits, late, switched, oddBit]

/-- Every lifted block factor is computable in an odd short coordinate.
Only the block residue and the local inverse of two occur here. -/
theorem halvedBlockResidue (a p : ℕ) (oddA : Odd a) (oddP : Odd p) :
    (((a+1)/2 : ℕ) : ZMod p) = ((a : ZMod p)+1)*(((p+1)/2 : ℕ) : ZMod p) := by
  have double (n : ℕ) (h : Odd n) :
      (2 : ZMod p)*(((n+1)/2 : ℕ) : ZMod p) = (n : ZMod p)+1 := by
    obtain ⟨k,hk⟩ := h
    have eq : 2*((n+1)/2) = n+1 := by omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ZMod p)) eq
  have inv : (2 : ZMod p)*(((p+1)/2 : ℕ) : ZMod p) = 1 := by simpa using double p oddP
  rw [← double a oddA, mul_comm (2 : ZMod p), mul_assoc, inv, mul_one]

/-- CRT division by a block product can be computed in each coprime
short coordinate from its remainder and a local modular inverse. -/
theorem quotientResidue (x divisor p : ℕ) (inverse : ZMod p)
    (h : (divisor : ZMod p)*inverse = 1) :
    (((x/divisor : ℕ) : ZMod p)) =
      ((x : ZMod p) - ((x%divisor : ℕ) : ZMod p))*inverse := by
  have split : ((x%divisor : ℕ) : ZMod p) + (divisor : ZMod p)*((x/divisor : ℕ) : ZMod p) =
      (x : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      (congrArg (fun n : ℕ => (n : ZMod p)) (Nat.mod_add_div x divisor))
  rw [← split, add_sub_cancel_left, mul_comm (divisor : ZMod p), mul_assoc, h, mul_one]

end DepthReduction.Uniform.ShorProductHalve
