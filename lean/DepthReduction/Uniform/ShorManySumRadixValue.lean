module

public import DepthReduction.Uniform.ShorManySumRadixPack

/-! # Exact many-word sum from the emitted radix layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySumRadixValue

open ShorUniform ShorManySum ShorManySumRadixScatter
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.ShorModExp
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem digitBits_pos {r : ℕ} (hr : 0 < r) : 0 < digitBits r :=
  Nat.clog_pos (by decide) (by omega)

theorem sourceRows_pos (subtotal : Bool) (src : Source) : 0 < rows subtotal src := by
  have K : 3 ≤ src.crtBound := by unfold Source.crtBound; omega
  have pos : 0 < sourceArms src :=
    Fintype.card_pos_iff.mpr ⟨⟨3,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨K,by decide⟩⟩⟩⟩
  cases subtotal <;> simp [rows,pos]

/-- The ceiling number of digit blocks covers every input bit. -/
theorem digitWidth_fits {r n : ℕ} (hr : 0 < r) : n ≤ digitBits r*digitCount r n := by
  let b := digitBits r
  have pos : 0 < b := digitBits_pos hr
  have size := Nat.mod_add_div (n+b-1) b
  have rest := Nat.mod_lt (n+b-1) pos
  change n ≤ b*((n+b-1)/b)
  omega

theorem packedWidth_fits {r n : ℕ} (hr : 0 < r) : n ≤ PackedWidth (digitCount r n) (digitBits r) :=
  (digitWidth_fits hr).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- The actual trimmed digit layout, with high padding determined by the
word boundary. -/
def digits {r n : ℕ} (x : Fin (r*n) → Bool) : DigitInputs (digitCount r n) r (digitBits r) → Bool :=
  fun p => digitWord x p.1 p.2.1 p.2.2

/-- Summing the emitted digit words at their radix weights gives the
original row-major sum, including a partial final digit. -/
theorem digits_total {r n : ℕ} (hr : 0 < r) (x : Fin (r*n) → Bool) :
    radixTotal (digitCount r n) r (digitBits r) (digits x) =
      prefixNat (x ∘ finProdFinEquiv) r := by
  rw [prefixNat_all]
  let b := digitBits r
  let c := digitCount r n
  simp only [radixTotal,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  let f (ij : Fin c × Fin b) := digitWord x ij.1 row ij.2
  change (∑ i : Fin c, (wordValue (fun j => f (i,j))).toNat*(2^b)^i.val) = _
  rw [← mask_word_binary_index]
  let a := rowValue (x ∘ finProdFinEquiv) row
  let e := Exact.SumTree.bitIndex b c
  have bits : f ∘ e.symm = fun i => a.toNat.testBit i.val := by
    funext i
    have addr : (e.symm i).1.val*b+(e.symm i).2.val = i.val := by
      rw [Nat.mul_comm (e.symm i).1.val b]
      exact (Exact.SumTree.bitIndex_val (e.symm i)).symm.trans (congrArg Fin.val (e.apply_symm_apply i))
    have eq (j : Fin n) : x (finProdFinEquiv (row,j)) = a.toNat.testBit j.val :=
      (congrFun ((wordEquiv n).apply_symm_apply (fun j => x (finProdFinEquiv (row,j)))) j).symm
    change digitWord x (e.symm i).1 row (e.symm i).2 = _
    unfold digitWord
    rw [addr]
    split
    · apply eq
    · symm
      apply Nat.testBit_lt_two_pow
      exact a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (wordValue (f ∘ e.symm)).toNat = a.toNat
  rw [bits,mask_word_ofNat_testBit,Nat.mod_eq_of_lt]
  exact a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (digitWidth_fits hr))

/-- Split the Hamming count on each loaded occurrence bank into its low
radix digit and carry. -/
def countedDigits {r n : ℕ} (x : Fin (r*n) → Bool) : DigitOutputs (digitCount r n) (digitBits r) → Bool :=
  fun p =>
    let total := ∑ row : Fin r, ∑ j : Fin (digitBits r), ∑ q : Fin (2^digitBits r),
      (((origin r n (occurrenceIndex p.1 row j q)).map x).getD false).toNat
    (if p.2.1 then total/2^digitBits r else total%2^digitBits r).testBit p.2.2.val

theorem countedDigits_eq {r n : ℕ} (x : Fin (r*n) → Bool) :
    countedDigits x = radixSplit (digitCount r n) r (digitBits r) (digits x) := by
  funext p
  simp only [countedDigits,radixSplit,digitWeight_eq,radixRows,digits]

/-- An exact addition of the two emitted packed words returns the low
bits of the sequential accumulator's full sum. -/
theorem packedAddition_bit_eq {r n : ℕ} (hr : 0 < r) (x : Fin (r*n) → Bool) (j : Fin n) :
    Exact.Subtraction.addition (radixPacked (digitCount r n) (digitBits r) (countedDigits x))
        (.inr (Fin.castLE (packedWidth_fits hr) j)) =
      (prefixNat (x ∘ finProdFinEquiv) r).testBit j.val := by
  have radix : r < 2^digitBits r := (Nat.lt_succ_self r).trans_le (Nat.le_pow_clog (by decide) _)
  rw [countedDigits_eq,packedAddition_bit _ _ _ _ _ radix (packedWidth_fits hr),digits_total hr]

end
end DepthReduction.Uniform.ShorManySumRadixValue
