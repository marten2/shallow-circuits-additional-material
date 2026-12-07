module

public import DepthReduction.Uniform.ShorProductBitSource
public import DepthReduction.Uniform.ShorWideBatch
public import DepthReduction.Uniform.ShorWideSubtractStream

/-! # Multiplication of two streamed binary words -/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideMultiplyStream

open CircuitCode ShorPowerTape ShorWideArithmetic ShorWideBatch
open ShorProductCandidateTape (smallConstant smallConstant_eval)
open ShorProductCoefficientStream ShorProductBitSource

open ShorWideSubtractStream ShorArithmeticTape ShorRemainderRows

private def unaryField (n : Query) : Transducer :=
  (unaryLengthOutput 0).comp ⟨n, smallConstant 0⟩

private theorem unaryField_output (n : Query) (t : Input) :
    (unaryField n).output t = Input.ofList (putNat (n.eval t 0)) := by
  rw [unaryField, Transducer.comp_output, unaryLengthOutput_correct 0 (by decide)]
  rfl

private def header : Transducer := (unaryField (smallConstant 2)).append (unaryField pairWidth)

private theorem header_output {w : ℕ} (x y : BitVec w) :
    header.output (pairTape x y) = Input.ofList (putNat 2 ++ putNat w) := by
  rw [header, Transducer.append_output, unaryField_output, unaryField_output,
    pairWidth_eval, smallConstant_eval _ _ _ (by decide), Input.append_ofList]

private def zeroDivisor : Transducer := unaryField (smallConstant 0)

private theorem zeroDivisor_output (t : Input) :
    zeroDivisor.output t = Input.ofList (putNat 0) := by
  rw [zeroDivisor, unaryField_output, smallConstant_eval _ _ _ (by decide)]

/-- Format exactly the two-factor row matrix expected by the wide
product query, using a zero-width divisor field. -/
@[no_expose] def factorFrame : Transducer := (header.append keepTape).append zeroDivisor

def pairFactors {w : ℕ} (x y : BitVec w) : Fin 2 → BitVec w := Fin.cases x (fun _ => y)

theorem factorFrame_output {w : ℕ} (x y : BitVec w) :
    factorFrame.output (pairTape x y) = operandTape (pairFactors x y) (0 : BitVec 0) := by
  rw [factorFrame, Transducer.append_output, Transducer.append_output,
    header_output, keepTape_output, zeroDivisor_output, pairTape]
  simp only [wordInput, List.append_nil, Input.append_ofList]
  have flat :
      List.ofFn (fun j : Fin (2*w) => (pairFactors x y (finProdFinEquiv.symm j).1).getLsbD
        (finProdFinEquiv.symm j).2.val) =
      List.ofFn (fun i : Fin w => x.getLsbD i.val) ++
        List.ofFn (fun i : Fin w => y.getLsbD i.val) := by
    apply List.ext_getElem
    · simp; omega
    · intro i il ir
      have inside : i < 2*w := by simpa using il
      by_cases first : i < w
      · let j : Fin w := ⟨i,first⟩
        have row : finProdFinEquiv ((0 : Fin 2),j) = (⟨i,inside⟩ : Fin (2*w)) := by rfl
        rw [List.getElem_append_left (by simpa using first), List.getElem_ofFn, List.getElem_ofFn]
        change (pairFactors x y (finProdFinEquiv.symm (⟨i,inside⟩ : Fin (2*w))).1).getLsbD
          (finProdFinEquiv.symm (⟨i,inside⟩ : Fin (2*w))).2.val = _
        rw [← row, Equiv.symm_apply_apply]
        rfl
      · let j : Fin w := ⟨i-w,by omega⟩
        have row : finProdFinEquiv ((1 : Fin 2),j) = (⟨i,inside⟩ : Fin (2*w)) := by
          apply Fin.ext
          change i-w+w*1 = i
          omega
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt first),
          List.getElem_ofFn, List.getElem_ofFn]
        simp only [List.length_ofFn]
        change (pairFactors x y (finProdFinEquiv.symm (⟨i,inside⟩ : Fin (2*w))).1).getLsbD
          (finProdFinEquiv.symm (⟨i,inside⟩ : Fin (2*w))).2.val = y.getLsbD j.val
        rw [← row, Equiv.symm_apply_apply]
        rfl
  change Input.ofList _ = Input.ofList
    (putNat 2 ++ putNat w ++ List.ofFn (fun j : Fin (2*w) =>
      (pairFactors x y (finProdFinEquiv.symm j).1).getLsbD (finProdFinEquiv.symm j).2.val) ++
      (putNat 0 ++ List.ofFn (fun j : Fin 0 => (0 : BitVec 0).getLsbD j.val)))
  rw [flat]
  simp [List.append_assoc]

/-- The binary product stream is obtained by feeding that matrix to the
verified full-product transducer. -/
def multiplyWords : Transducer := allFactors.comp factorFrame

theorem multiplyWords_read {w : ℕ} (x y : BitVec w) (i : ℕ) :
    (multiplyWords.output (pairTape x y)).read i = (x.toNat*y.toNat).testBit i := by
  rw [multiplyWords, Transducer.comp_output, factorFrame_output,
    allFactors_output (pairFactors x y) (0 : BitVec 0)]
  let t := operandTape (pairFactors x y) (0 : BitVec 0)
  let W := t.length.log2+1+2*w
  have product : (∏ j, (pairFactors x y j).toNat) = x.toNat*y.toNat := by
    rw [Fin.prod_univ_two]
    rfl
  rw [product]
  by_cases hi : i < W
  · rw [Input.read, dite_eq_left hi]
  · rw [Input.read, dite_eq_right hi]
    symm
    have width : x.toNat*y.toNat < 2^(2*w) := by
      rw [two_mul, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le x.isLt y.isLt.le (by positivity)
    exact Nat.testBit_eq_false_of_lt (width.trans_le (Nat.pow_le_pow_right (by decide)
      (show 2*w ≤ i by dsimp [W] at hi; omega)))

end DepthReduction.Uniform.ShorWideMultiplyStream
