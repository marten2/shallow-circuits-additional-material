module

public import DepthReduction.Uniform.ShorWideSubtractStream
public import DepthReduction.Uniform.ShorWideArithmetic

/-! # Streamed sign normalization of an unsigned remainder

The first word is the divisor and the second is the unsigned
remainder. The existing comparison against a virtual zero word
tests whether the remainder is zero before choosing the signed
correction.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideSubtractStreamSigned

open ShorWideSubtractStream ShorWideArithmetic ShorRemainderRows

def rightBit : Query :=
  .counter ⟨0,1,.set 0 (.bit (.arith .add widthExpr .position))⟩

theorem rightBit_value {w : ℕ} (x y : BitVec w) (j : Fin w) :
    rightBit.eval (pairTape x y) j.val = (y.getLsbD j.val).toNat := by
  let t := pairTape x y
  let cap := (t.length+2)^2
  let h : 0 < cap := by positivity
  let z : Fin 1 → Fin cap := fun _ => ⟨0,h⟩
  have len : t.length = w+w := pairTape_length x y
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have wEq : (widthExpr.eval h t j.val z).val = w := pairWidth_eval x y j.val
  have source : t.read (w+j.val) = y.getLsbD j.val := pairTape_right x y j
  have index := j.isLt
  change ((t.read (((widthExpr.eval h t j.val z).val + j.val%cap)%cap)).toNat)%cap = _
  rw [wEq,Nat.mod_eq_of_lt (show j.val < cap by omega),Nat.mod_eq_of_lt (show w+j.val < cap by omega),
    source]
  exact Nat.mod_eq_of_lt (by cases y.getLsbD j.val <;> simp <;> omega)

def rightWord : Transducer := ⟨pairWidth,rightBit⟩
def zeroWord : Transducer := ⟨pairWidth,.counter ⟨0,1,.skip⟩⟩

private theorem wordOutput {w : ℕ} (reader : Transducer) (t : Input) (v : BitVec w)
    (length : (reader.output t).length = w)
    (bit : ∀ j : Fin w, (reader.bitQuery.eval t j.val).testBit 0 = v.getLsbD j.val) :
    reader.output t = wordInput v [] := by
  have size : (wordInput v []).length = w := by simp [wordInput_length]
  apply Input.eq_of_read (length.trans size.symm)
  intro j
  by_cases hi : j < w
  · have left : j < (reader.output t).length := by rwa [length]
    rw [Input.read,dite_eq_left left]
    change (reader.bitQuery.eval t j).testBit 0 = (wordInput v []).read j
    rw [wordInput_read v [] ⟨j,hi⟩]
    exact bit ⟨j,hi⟩
  · rw [Input.read,dite_eq_right (by rwa [length]),Input.read,dite_eq_right (by rwa [size])]

theorem rightWord_output {w : ℕ} (x y : BitVec w) :
    rightWord.output (pairTape x y) = wordInput y [] := by
  apply wordOutput rightWord _ y (pairWidth_eval x y 0)
  intro j
  change (rightBit.eval (pairTape x y) j.val).testBit 0 = _
  rw [rightBit_value]
  cases y.getLsbD j.val <;> rfl

theorem zeroWord_output {w : ℕ} (x y : BitVec w) :
    zeroWord.output (pairTape x y) = wordInput (0#w) [] := by
  apply wordOutput zeroWord _ (0#w) (pairWidth_eval x y 0)
  intro j
  rw [BitVec.getLsbD_zero]
  change (0 : ℕ).testBit 0 = false
  rfl

def zeroComparisonPair : Transducer := zeroWord.append rightWord

def remainderIsZero : Query :=
  .pullback compare zeroComparisonPair.lengthQuery zeroComparisonPair.bitQuery

theorem remainderIsZero_value {w : ℕ} (x y : BitVec w) (position : ℕ) :
    remainderIsZero.eval (pairTape x y) position = (decide (y.toNat = 0)).toNat := by
  have tape : zeroComparisonPair.output (pairTape x y) = pairTape (0#w) y := by
    rw [zeroComparisonPair,Transducer.append_output,zeroWord_output,rightWord_output]
    rfl
  change compare.eval (zeroComparisonPair.output (pairTape x y)) position = _
  rw [tape,compare_value,BitVec.toNat_zero]
  simp

def signedBitPosition (j : ℕ) (negative : Bool) : ℕ := j*2+negative.toNat

def signedIndex : Query := .counter ⟨0,1,.set 0 (.arith .div .position (.const 2))⟩
def signedFlag : Query := .counter ⟨0,1,.set 0 (.arith .mod .position (.const 2))⟩

def oneQuery : Query := .counter ⟨0,1,.set 0 (.const 1)⟩

private theorem oneQuery_eval (t : Input) (position : ℕ) : oneQuery.eval t position = 1 := by
  change 1%(t.length+2)^2 = 1
  exact Nat.mod_eq_of_lt (by rw [pow_two]; nlinarith)

private theorem signedPosition_decode {w : ℕ} (x y : BitVec w) (j : Fin w) (negative : Bool) :
    let t := pairTape x y
    let pos := signedBitPosition j.val negative
    signedIndex.eval t pos = j.val ∧ signedFlag.eval t pos = negative.toNat := by
  let t := pairTape x y
  let pos := signedBitPosition j.val negative
  let cap := (t.length+2)^2
  have len : t.length = w+w := pairTape_length x y
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have jlt := j.isLt
  have sign : negative.toNat < 2 := by cases negative <;> decide
  have pCap : pos < cap := by dsimp [pos,signedBitPosition]; omega
  have d : pos/2 = j.val := by
    change (j.val*2+negative.toNat)/2 = j.val
    rw [Nat.mul_comm j.val,Nat.mul_add_div (by decide),Nat.div_eq_of_lt sign,Nat.add_zero]
  have m : pos%2 = negative.toNat := by
    change (j.val*2+negative.toNat)%2 = negative.toNat
    rw [Nat.mul_comm j.val,Nat.mul_add_mod,Nat.mod_eq_of_lt sign]
  change (((pos%cap)/(2%cap))%cap = _) ∧ (((pos%cap)%(2%cap))%cap = _)
  rw [Nat.mod_eq_of_lt pCap,Nat.mod_eq_of_lt (show 2 < cap by omega),d,m,
    Nat.mod_eq_of_lt (show j.val < cap by omega),Nat.mod_eq_of_lt (show negative.toNat < cap by omega)]
  exact ⟨rfl,rfl⟩

def selectNegative : Query :=
  .arithAt .mul signedFlag (.arithAt .sub oneQuery remainderIsZero)

def signedCorrectionBit : Query :=
  .arithAt .add
    (.arithAt .mul (.arithAt .sub oneQuery selectNegative) (.reindex rightBit signedIndex))
    (.arithAt .mul selectNegative (.reindex differenceBit signedIndex))

theorem signedCorrectionBit_eval {w : ℕ} (divisor remainder : BitVec w)
    (j : Fin w) (negative : Bool) (fits : remainder.toNat < divisor.toNat) :
    (signedCorrectionBit.eval (pairTape divisor remainder) (signedBitPosition j.val negative)).testBit 0 =
      (if negative && remainder.toNat != 0 then divisor.toNat-remainder.toNat
        else remainder.toNat).testBit j.val := by
  let t := pairTape divisor remainder
  let pos := signedBitPosition j.val negative
  obtain ⟨idx,sign⟩ := signedPosition_decode divisor remainder j negative
  have z := remainderIsZero_value divisor remainder pos
  have choose : selectNegative.eval t pos =
      (negative && remainder.toNat != 0).toNat := by
    change signedFlag.eval t pos*(oneQuery.eval t pos-remainderIsZero.eval t pos) = _
    rw [sign,oneQuery_eval,z]
    cases negative
    · simp
    · by_cases zero : remainder.toNat = 0
      · simp [zero]
      · have nz : (remainder.toNat != 0) = true := bne_iff_ne.mpr zero
        simp [zero,nz]
  have read : rightBit.eval t j.val = (remainder.toNat.testBit j.val).toNat :=
    rightBit_value divisor remainder j
  change (((oneQuery.eval t pos-selectNegative.eval t pos)*
    rightBit.eval t (signedIndex.eval t pos))+
      selectNegative.eval t pos*differenceBit.eval t (signedIndex.eval t pos)).testBit 0 = _
  rw [idx,oneQuery_eval,choose,read]
  cases cond : negative && remainder.toNat != 0
  · simp only [Bool.toNat_false,Nat.sub_zero,Nat.one_mul,Nat.zero_mul,Nat.add_zero,
      Bool.false_eq_true,ite_false]
    cases remainder.toNat.testBit j.val <;> rfl
  · simp only [Bool.toNat_true,Nat.sub_self,Nat.zero_mul,Nat.one_mul,Nat.zero_add,ite_true]
    exact differenceBit_eval divisor remainder j fits.le

/-- Recover the signed residue bit when the second stream is the unsigned remainder. -/
theorem signedResidueBit_eval {w : ℕ} (divisor remainder : BitVec w) (X : ℕ)
    (j : Fin w) (negative : Bool) (positive : 0 < divisor.toNat)
    (rem : remainder.toNat = X%divisor.toNat) :
    (signedCorrectionBit.eval (pairTape divisor remainder) (signedBitPosition j.val negative)).testBit 0 =
      (signedResidue X divisor.toNat negative).testBit j.val := by
  rw [signedCorrectionBit_eval divisor remainder j negative (rem.trans_lt (Nat.mod_lt _ positive)),rem]
  rfl

theorem signedCorrectionBit_workspace (n : ℕ) :
    signedCorrectionBit.workspaceBits n ≤
      signedCorrectionBit.workWords*signedCorrectionBit.workDegree*Nat.clog 2 (n+2) :=
  signedCorrectionBit.workspaceBits_le n

end DepthReduction.Uniform.ShorWideSubtractStreamSigned
