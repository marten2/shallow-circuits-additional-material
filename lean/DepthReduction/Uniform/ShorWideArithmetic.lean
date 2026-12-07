module

public import DepthReduction.Uniform.ShorCorrection
public import DepthReduction.Uniform.ShorPowerTape

/-! # Wide product and remainder bits

The arithmetic boundary takes a rectangular matrix of binary factors
and a positive binary divisor. A request omits at most one factor
and scales the remaining product by a bounded nonnegative integer.
The same bit query serves the unsigned arm and the negative correction.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideArithmetic

open CircuitCode ShorPowerTape

/-- The tape carries just the encoded operands. The deleted index,
multiplier, sign and output bit belong to the query position. -/
def operandTape {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) : Input :=
  factorTape (n := w) (fun ij => (factors ij.1).getLsbD ij.2.val)
    (putNat b ++ List.ofFn (fun j : Fin b => divisor.getLsbD j.val))

theorem operandTape_length {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b) :
    (operandTape factors divisor).length = r+w+3+r*w+2*b := by
  rw [operandTape, factorTape_length]
  simp only [List.length_append, putNat, List.length_replicate, List.length_cons,
    List.length_ofFn,List.length_nil]
  omega

/-- Indices below the row count omit the corresponding factor. The
row count itself is the request for the full product. -/
def selectedFactors {r w : ℕ} (factors : Fin r → BitVec w) (deleted : ℕ) : Fin r → ℕ :=
  fun i => if i.val = deleted then 1 else (factors i).toNat

theorem selectedProduct_all {r w : ℕ} (factors : Fin r → BitVec w) :
    (∏ i, selectedFactors factors r i) = ∏ i, (factors i).toNat := by
  apply Finset.prod_congr rfl
  intro i _
  exact ite_eq_right (Nat.ne_of_lt i.isLt)

theorem selectedProduct_erase {r w : ℕ} (factors : Fin r → BitVec w) (deleted : Fin r) :
    (∏ i, selectedFactors factors deleted.val i) =
      ∏ i ∈ Finset.univ.erase deleted, (factors i).toNat := by
  rw [show Finset.univ.erase deleted = Finset.univ.filter (fun i => i ≠ deleted) by ext; simp,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = deleted
  · subst i
    simp [selectedFactors]
  · simp [selectedFactors, h, Fin.val_ne_of_ne h]

theorem selectedProduct_bound {r w : ℕ} (factors : Fin r → BitVec w) (deleted : ℕ) :
    (∏ i, selectedFactors factors deleted i) ≤ 2^(r*w) := by
  calc
    _ ≤ ∏ _ : Fin r, 2^w := by
      apply Finset.prod_le_prod
      intro i _
      unfold selectedFactors
      split
      · exact Nat.succ_le_of_lt (Nat.pow_pos (by decide))
      · exact (factors i).isLt.le
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm]

theorem scaledProduct_bound {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (fits : scale ≤ (operandTape factors divisor).length) :
    scale * (∏ i, selectedFactors factors deleted i) <
      2^((operandTape factors divisor).length.log2+1+r*w) := by
  rw [Nat.pow_add]
  exact (Nat.mul_le_mul_left scale (selectedProduct_bound factors deleted)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (fits.trans_lt Nat.lt_log2_self) (by positivity))

def requestPosition (t : Input) (deleted scale : ℕ) (negative : Bool) (bit : ℕ) : ℕ :=
  ((deleted*(t.length+1)+scale)*2+negative.toNat)*(t.length+1)+bit

theorem requestPosition_lt (t : Input) (deleted scale bit : ℕ) (negative : Bool)
    (omitFits : deleted ≤ t.length) (scaleFits : scale ≤ t.length) (bitFits : bit ≤ t.length) :
    requestPosition t deleted scale negative bit < (t.length+2)^4 := by
  let d := t.length+1
  have sign : negative.toNat ≤ 1 := by cases negative <;> decide
  have first : deleted*d+scale < d*d := by
    have h := Nat.mul_le_mul_right d omitFits
    dsimp only [d] at *
    nlinarith
  have second : (deleted*d+scale)*2+negative.toNat < 2*(d*d) := by omega
  have third := Nat.mul_le_mul_right d (show (deleted*d+scale)*2+negative.toNat+1 ≤ 2*(d*d) by omega)
  have req : requestPosition t deleted scale negative bit < 2*(d*d)*d := by
    unfold requestPosition
    dsimp only [d] at *
    rw [Nat.add_mul] at third
    omega
  have pow : 2*(d*d)*d ≤ (d+1)^4 := by
    calc
      2*(d*d)*d = 2*d^3 := by ring
      _ ≤ (d+1)*(d+1)^3 :=
        Nat.mul_le_mul (by dsimp [d]; omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (d+1)^4 := by ring
  exact req.trans_le pow

/-- Normalize the optional negative sign after the unsigned
remainder. This operation only compares with zero and subtracts. -/
def signedResidue (dividend divisor : ℕ) (negative : Bool) : ℕ :=
  let residue := dividend % divisor
  if negative && residue != 0 then divisor-residue else residue

theorem signedResidue_negative (dividend divisor : ℕ) (pos : 0 < divisor) :
    signedResidue dividend divisor true = (-(dividend : ZMod divisor)).val := by
  have : NeZero divisor := ⟨Nat.ne_of_gt pos⟩
  by_cases h : (dividend : ZMod divisor) = 0
  · have z : dividend % divisor = 0 := by simpa only [ZMod.val_natCast, ZMod.val_zero] using
      (congrArg ZMod.val h)
    simp [signedResidue, z, h]
  · have : NeZero (dividend : ZMod divisor) := ⟨h⟩
    have z : dividend % divisor ≠ 0 := by
      rw [← ZMod.val_natCast]
      exact fun hz => h (ZMod.val_injective divisor (by simpa only [ZMod.val_zero] using hz))
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast]
    simp [signedResidue, z]

/-- The only arithmetic realization used at this boundary. It is a
fixed bounded query on binary operands with no supplied products,
inverses, circuit layouts or output bits. -/
structure ProductRemainderBits where
  query : Query
  correct : ∀ {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (negative : Bool) (bit : Fin b),
    0 < divisor.toNat → deleted ≤ r → scale ≤ (operandTape factors divisor).length →
    (query.eval (operandTape factors divisor)
      (requestPosition (operandTape factors divisor) deleted scale negative bit.val)).testBit 0 =
      (signedResidue (scale * ∏ i, selectedFactors factors deleted i) divisor.toNat negative).testBit bit.val

theorem ProductRemainderBits.workspace (kernel : ProductRemainderBits) :
    ∃ C : ℕ, ∀ n, kernel.query.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, kernel.query.workspaceBits_le⟩

end DepthReduction.Uniform.ShorWideArithmetic
