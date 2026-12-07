module

public import DepthReduction.Uniform.ShorWideArithmetic
public import DepthReduction.Uniform.ShorColumnSum

/-! # Remainder from iterated products

A normalized binary divisor admits a truncated geometric reciprocal.
The exact integer identities below reduce division to products, sums,
shifts, a comparison and subtraction. The recurrence defines the
numerical specification. The finite-sum expansion gives the parallel
operands for a bit emitter.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideArithmetic

def scaledReciprocal (base gap : ℕ) : ℕ → ℕ
  | 0 => 0
  | steps+1 => base^steps + gap * scaledReciprocal base gap steps

theorem scaledReciprocal_sum (base gap steps : ℕ) :
    scaledReciprocal base gap steps =
      ∑ i ∈ Finset.range steps, gap^i * base^(steps-1-i) := by
  induction steps with
  | zero => simp [scaledReciprocal]
  | succ steps ih =>
    rw [scaledReciprocal, ih, Finset.sum_range_succ', Finset.mul_sum]
    have first : gap^0*base^(steps+1-1-0) = base^steps := by simp
    rw [first, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ]
    have idx : steps+1-1-(i+1) = steps-1-i := by omega
    rw [idx]
    ac_rfl

/-- Use a direct bit shift to place each power of the gap in its
geometric-series row. The layout has polynomial width in the
normalized divisor bit length and the number of terms. -/
def reciprocalTerm (width gap steps : ℕ) (row : Fin steps) : BitVec (width*steps) :=
  BitVec.ofNat _ (gap^row.val <<< (width*(steps-1-row.val)))

theorem reciprocalTerm_toNat (width gap steps : ℕ) (row : Fin steps)
    (widthPositive : 0 < width) (small : gap < 2^width) :
    (reciprocalTerm width gap steps row).toNat = gap^row.val * (2^width)^(steps-1-row.val) := by
  have exponent : row.val+(steps-1-row.val) = steps-1 := by have := row.isLt; omega
  have bound : gap^row.val * (2^width)^(steps-1-row.val) < 2^(width*steps) := by
    calc
      _ ≤ (2^width)^row.val * (2^width)^(steps-1-row.val) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small.le _)
      _ = (2^width)^(steps-1) := by rw [← Nat.pow_add, exponent]
      _ < (2^width)^steps := by
        have base : 1 < 2^width := by
          simpa using (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) widthPositive)
        exact Nat.pow_lt_pow_right base (by have := row.isLt; omega)
      _ = 2^(width*steps) := by rw [Nat.pow_mul]
  simp only [reciprocalTerm, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_mul]
  apply Nat.mod_eq_of_lt
  simpa only [Nat.pow_mul] using bound

theorem reciprocalTerm_bit (width gap steps : ℕ) (row : Fin steps) (j : Fin (width*steps)) :
    (reciprocalTerm width gap steps row).getLsbD j.val =
      (decide (width*(steps-1-row.val) ≤ j.val) &&
        (gap^row.val).testBit (j.val-width*(steps-1-row.val))) := by
  rw [reciprocalTerm, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  simp [j.isLt]

/-- Once the powers of the gap are supplied by arithmetic bit queries,
the checked column adder consumes their shifted rows and streams the
geometric reciprocal bits. -/
theorem scaledReciprocal_sumBit (width gap steps : ℕ) (widthPositive : 0 < width) (small : gap < 2^width)
    (tail : List Bool) (i : ℕ)
    (smallIndex : i ≤ (ShorColumnSum.sumTape (reciprocalTerm width gap steps) tail).length) :
    ShorColumnSum.sumBitQuery.eval (ShorColumnSum.sumTape (reciprocalTerm width gap steps) tail) i =
      ((scaledReciprocal (2^width) gap steps).testBit i).toNat := by
  have sum : (∑ j, (reciprocalTerm width gap steps j).toNat) =
      scaledReciprocal (2^width) gap steps := by
    rw [scaledReciprocal_sum]
    simp only [reciprocalTerm_toNat _ _ _ _ widthPositive small]
    exact Fin.sum_univ_eq_sum_range (fun j => gap^j*(2^width)^(steps-1-j)) steps
  rw [ShorColumnSum.sumBitQuery_eval _ _ _ smallIndex, sum]

theorem scaledReciprocal_exact (divisor gap steps : ℕ) :
    divisor * scaledReciprocal (divisor+gap) gap steps + gap^steps = (divisor+gap)^steps := by
  induction steps with
  | zero => simp [scaledReciprocal]
  | succ steps ih =>
    calc
      _ = divisor*(divisor+gap)^steps +
          gap*(divisor*scaledReciprocal (divisor+gap) gap steps + gap^steps) := by
            rw [scaledReciprocal,pow_succ]
            ring
      _ = (divisor+gap)^(steps+1) := by rw [ih,pow_succ]; ring

/-- Use a base twice the divisor's leading power of two. Using the
storage width instead would fail the half-base gap bound for a word
with leading zeroes. -/
def reciprocalBase (divisor : ℕ) : ℕ := 2^(divisor.log2+1)

theorem reciprocalBase_normalized (divisor : ℕ) (positive : 0 < divisor) :
    divisor ≤ reciprocalBase divisor ∧ 2*(reciprocalBase divisor-divisor) ≤ reciprocalBase divisor := by
  have head : 2^divisor.log2 ≤ divisor := Nat.log2_self_le (by omega)
  have top : divisor < 2^(divisor.log2+1) := Nat.lt_log2_self
  unfold reciprocalBase
  rw [pow_succ] at top ⊢
  -- The two inequalities follow from the leading bit of the divisor.
  omega

def approximateQuotient (dividend divisor bitWidth : ℕ) : ℕ :=
  let base := reciprocalBase divisor
  let steps := bitWidth+1
  dividend * scaledReciprocal base (base-divisor) steps / base^steps

theorem reciprocalError_twice (dividend divisor bitWidth : ℕ)
    (positive : 0 < divisor) (fits : dividend < 2^bitWidth) :
    2*(dividend * (reciprocalBase divisor-divisor)^(bitWidth+1)) <
      reciprocalBase divisor^(bitWidth+1) := by
  let base := reciprocalBase divisor
  let gap := base-divisor
  let steps := bitWidth+1
  obtain ⟨dle, gle⟩ := reciprocalBase_normalized divisor positive
  change 2*(dividend*gap^steps) < base^steps
  have gapPower : 2^steps * gap^steps ≤ base^steps := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left gle _
  by_cases zg : gap^steps = 0
  · simpa [zg] using (Nat.pow_pos (positive.trans_le dle) : 0 < base^steps)
  have twice : 2*dividend < 2^steps := by
    dsimp [steps]
    rw [pow_succ, Nat.mul_comm (2^bitWidth)]
    omega
  rw [← Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right twice (Nat.pos_of_ne_zero zg)).trans_le gapPower

theorem approximateQuotient_bounds (dividend divisor bitWidth : ℕ)
    (positive : 0 < divisor) (fits : dividend < 2^bitWidth) :
    approximateQuotient dividend divisor bitWidth ≤ dividend/divisor ∧
      dividend/divisor ≤ approximateQuotient dividend divisor bitWidth + 1 := by
  let base := reciprocalBase divisor
  let gap := base-divisor
  let steps := bitWidth+1
  let den := base^steps
  let sum := scaledReciprocal base gap steps
  let approx := approximateQuotient dividend divisor bitWidth
  have dle := (reciprocalBase_normalized divisor positive).1
  have bg : divisor+gap = base := by dsimp [gap, base] at *; omega
  have denpos : 0 < den := by
    exact Nat.pow_pos (positive.trans_le dle)
  have approxDef : approx = dividend*sum/den := rfl
  have geom : divisor*sum + gap^steps = den := by
    simpa only [bg] using scaledReciprocal_exact divisor gap steps
  have geom' : (dividend*sum)*divisor + dividend*gap^steps = dividend*den := by
    calc
      _ = dividend*(divisor*sum+gap^steps) := by ring
      _ = dividend*den := by rw [geom]
  have tiny : dividend * gap^steps < den := by
    have h : 2*(dividend*gap^steps) < den := reciprocalError_twice dividend divisor bitWidth positive fits
    omega
  have lower : approx*den ≤ dividend*sum := by
    rw [approxDef, Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have upper : dividend*sum < (approx+1)*den := by
    rw [approxDef]
    exact (Nat.div_lt_iff_lt_mul denpos).mp (Nat.lt_succ_self _)
  have lowMul := Nat.mul_le_mul_right divisor lower
  have lowCanc : (approx*divisor)*den ≤ dividend*den := by
    rw [Nat.mul_right_comm] at lowMul
    omega
  have upMul := Nat.mul_lt_mul_of_pos_right upper positive
  rw [Nat.mul_right_comm (approx+1)] at upMul
  have denLe : den ≤ divisor*den := by
    simpa using Nat.mul_le_mul_right den (show 1 ≤ divisor by omega)
  have upCanc : dividend*den < ((approx+2)*divisor)*den := by
    rw [show (approx+2)*divisor*den = ((approx+1)*divisor)*den + divisor*den by ring]
    omega
  refine ⟨(Nat.le_div_iff_mul_le positive).mpr (Nat.le_of_mul_le_mul_right lowCanc denpos), ?_⟩
  have top := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_mul_lt_mul_right upCanc)
  change dividend/divisor ≤ approx+1
  omega

def quotientFromProducts (dividend divisor bitWidth : ℕ) : ℕ :=
  let q := approximateQuotient dividend divisor bitWidth
  if (q+1)*divisor ≤ dividend then q+1 else q

theorem quotientFromProducts_eq (dividend divisor bitWidth : ℕ)
    (positive : 0 < divisor) (fits : dividend < 2^bitWidth) :
    quotientFromProducts dividend divisor bitWidth = dividend/divisor := by
  obtain ⟨low,high⟩ := approximateQuotient_bounds dividend divisor bitWidth positive fits
  simp only [quotientFromProducts]
  split
  · rename_i increment
    exact le_antisymm ((Nat.le_div_iff_mul_le positive).mpr increment) high
  · rename_i stays
    have := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_not_ge stays)
    omega

/-- After the tentative product is subtracted, one further subtraction
is enough to normalize the remainder. This avoids forming the
incremented quotient or multiplying it by the divisor. -/
theorem tentativeDifference_mod (dividend divisor bitWidth : ℕ)
    (positive : 0 < divisor) (fits : dividend < 2^bitWidth) :
    let q := approximateQuotient dividend divisor bitWidth
    let difference := dividend-q*divisor
    q*divisor ≤ dividend ∧ difference < 2*divisor ∧
      (if divisor ≤ difference then difference-divisor else difference) = dividend%divisor := by
  let q := approximateQuotient dividend divisor bitWidth
  let difference := dividend-q*divisor
  obtain ⟨low, high⟩ := approximateQuotient_bounds dividend divisor bitWidth positive fits
  have product : q*divisor ≤ dividend := (Nat.le_div_iff_mul_le positive).mp low
  have upper : dividend < (q+2)*divisor :=
    (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le high)
  have small : difference < 2*divisor := by
    rw [Nat.add_mul] at upper
    dsimp [difference]
    omega
  have congruent : difference%divisor = dividend%divisor := by
    have sum : difference+q*divisor = dividend := Nat.sub_add_cancel product
    exact (Nat.add_mul_mod_self_right difference q divisor).symm.trans
      (congrArg (·%divisor) sum)
  refine ⟨product, small, ?_⟩
  rw [← congruent]
  by_cases h : divisor ≤ difference
  · have upper' : difference-divisor < divisor := by omega
    have split : difference = difference-divisor+divisor := (Nat.sub_add_cancel h).symm
    have reduced : difference%divisor = (difference-divisor)%divisor := by
      conv_lhs => rw [split]
      exact Nat.add_mod_right _ _
    rw [ite_eq_left h, reduced, Nat.mod_eq_of_lt upper']
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

theorem signedResidue_fromProducts (dividend divisor bitWidth : ℕ) (negative : Bool)
    (positive : 0 < divisor) (fits : dividend < 2^bitWidth) :
    let residue := dividend - quotientFromProducts dividend divisor bitWidth * divisor
    signedResidue dividend divisor negative =
      if negative && residue != 0 then divisor-residue else residue := by
  rw [quotientFromProducts_eq _ _ _ positive fits]
  have eq : dividend % divisor = dividend - (dividend/divisor)*divisor := by
    have := Nat.mod_add_div dividend divisor
    rw [Nat.mul_comm divisor] at this
    omega
  simp only [signedResidue, ← eq]

/-- Use a bit width determined by the operand tape when evaluating
the wide CRT kernel by its division-free numerical specification. -/
theorem wideSignedResidue_fromProducts {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (deleted scale : ℕ) (negative : Bool)
    (positive : 0 < divisor.toNat) (fits : scale ≤ (operandTape factors divisor).length) :
    let dividend := scale * ∏ i, selectedFactors factors deleted i
    let bits := (operandTape factors divisor).length.log2+1+r*w
    let residue := dividend - quotientFromProducts dividend divisor.toNat bits * divisor.toNat
    signedResidue dividend divisor.toNat negative =
      if negative && residue != 0 then divisor.toNat-residue else residue :=
  signedResidue_fromProducts _ _ _ negative positive (scaledProduct_bound factors divisor deleted scale fits)

end DepthReduction.Uniform.ShorWideArithmetic
