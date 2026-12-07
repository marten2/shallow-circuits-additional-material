module

public import DepthReduction.Uniform.ShorProductResidueBits
public import DepthReduction.Uniform.ShorProductExtraction

/-! # Covering the full auxiliary-prime range with virtual padding

The nested CRT blocks can require primes larger than the square of
the unpadded operand-tape length. Appending a deterministic zero
trailer raises the bound for the same residue machine. Factor bytes
are unchanged and the tape remains virtual.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductResidueRange

open ShorWideArithmetic ShorWideBatch ShorProductResidues ShorProductResidueBits ShorProductPrimePool
open ShorProductExtraction ShorPowerTape CircuitCode

def longZeros : Transducer := ⟨gridLength,.counter ⟨0,1,.skip⟩⟩

private theorem longZeros_output (t : Input) :
    longZeros.output t = Input.ofList (List.replicate (gridSize t) false) := by
  have size : (longZeros.output t).length = gridSize t := gridLength_eval t
  apply Input.eq_of_read (by simpa only [Input.ofList,List.length_replicate] using size)
  intro i
  by_cases fits : i < gridSize t
  · have l : i < (longZeros.output t).length := by rwa [size]
    have r : i < (Input.ofList (List.replicate (gridSize t) false)).length := by
      simpa only [Input.ofList,List.length_replicate] using fits
    rw [Input.read,dite_eq_left l,Input.read,dite_eq_left r]
    simp [longZeros,Transducer.output,Query.eval,CounterMachine.eval,Code.run,Input.ofList]
  · have l : ¬ i < (longZeros.output t).length := by rwa [size]
    have r : ¬ i < (Input.ofList (List.replicate (gridSize t) false)).length := by
      simpa only [Input.ofList,List.length_replicate] using fits
    rw [Input.read,dite_eq_right l,Input.read,dite_eq_right r]

def expandedOperands : Transducer := keepTape.append longZeros

theorem expandedOperands_output {r w : ℕ} (bits : Fin r × Fin w → Bool) (tail : List Bool) :
    expandedOperands.output (factorTape bits tail) =
      factorTape bits (tail ++ List.replicate (gridSize (factorTape bits tail)) false) := by
  rw [expandedOperands,Transducer.append_output,keepTape_output,longZeros_output]
  simp only [factorTape,Input.append_ofList,List.append_assoc]

def expandedProductResidue : Query :=
  .pullback productResidue expandedOperands.lengthQuery expandedOperands.bitQuery

def expandedResiduePosition (t : Input) (deleted q : ℕ) : ℕ :=
  productResiduePosition (expandedOperands.output t) deleted q

theorem expandedProductResidue_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted q : ℕ) (valid : deleted ≤ r) (qpos : 0 < q)
    (qmax : q ≤ (gridSize (operandTape factors divisor))^2) :
    let t := operandTape factors divisor
    expandedProductResidue.eval t (expandedResiduePosition t deleted q) =
      (∏ i, selectedFactors factors deleted i)%q := by
  dsimp only
  change productResidue.eval (expandedOperands.output (operandTape factors divisor))
    (productResiduePosition (expandedOperands.output (operandTape factors divisor)) deleted q) = _
  let bits : Fin r × Fin w → Bool := fun ij => (factors ij.1).getLsbD ij.2.val
  let t := operandTape factors divisor
  let tail := putNat b ++ List.ofFn (fun j : Fin b => divisor.getLsbD j.val)
  let extended := tail ++ List.replicate (gridSize t) false
  have padded : expandedOperands.output t = factorTape bits extended :=
    expandedOperands_output bits tail
  change productResidue.eval (expandedOperands.output t) _ = _
  rw [padded]
  have len : gridSize t ≤ (factorTape bits extended).length := by
    rw [factorTape_length]
    simp only [extended,List.length_append,List.length_replicate]
    omega
  have bound : q ≤ auxiliaryBound (factorTape bits extended) :=
    qmax.trans (Nat.pow_le_pow_left (len.trans (Nat.le_add_right _ _)) _)
  rw [productResidue_eval _ _ deleted q valid qpos bound]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [selectedFactors]
  rw [show DepthReduction.Exact.DyadicCatalysis.wordValue (fun j : Fin w => bits (i,j)) =
      factors i from (DepthReduction.Exact.DyadicCatalysis.wordEquiv w).symm_apply_apply (factors i)]

/-- The expanded operand tape covers every short coordinate in the
HAB basis, even for the largest in-range bit request. -/
theorem primePool_fits_expanded {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (lower bit : ℕ) (lowerFits : lower ≤ (operandTape factors divisor).length)
    (bitFits : bit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let width := (operandTape factors divisor).length.log2+1+r*w
    primePoolBound lower ((bit+1)*width) ≤ (gridSize (operandTape factors divisor))^2 := by
  let t := operandTape factors divisor
  let L := t.length
  let width := L.log2+1+r*w
  have size : L = r+w+3+r*w+2*b := operandTape_length factors divisor
  have Lpos : 1 ≤ L := by omega
  have logle : L.log2 ≤ L := Nat.log2_le_self L
  have ws : width ≤ 2*L+1 := by dsimp [width]; omega
  have term : (bit+1)*width ≤ (2*L+2)*(2*L+2) := by
    have hd : bit ≤ width := bitFits
    exact Nat.mul_le_mul (by omega) (by omega)
  have before : 2*(lower+(bit+1)*width+2) ≤ 8*(L+2)^2 := by
    have cut : lower ≤ L := lowerFits
    nlinarith
  have cap : 8*(L+2)^2 ≤ (L+2)^4 := by
    have atLeast : 8 ≤ (L+2)^2 := by nlinarith
    calc
      _ ≤ (L+2)^2*(L+2)^2 := Nat.mul_le_mul_right _ atLeast
      _ = _ := by ring
  change primePoolBound lower ((bit+1)*width) ≤ ((L+2)^4)^2
  rw [show primePoolBound lower ((bit+1)*width) = (2*(lower+(bit+1)*width+2))^2 by
    unfold primePoolBound; ring]
  exact Nat.pow_le_pow_left (before.trans cap) _

theorem expandedProductResidue_workspace :
    ∃ C : ℕ, ∀ n, expandedProductResidue.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, expandedProductResidue.workspaceBits_le⟩

def expandedProductResidueBit : Query :=
  .pullback productResidueBit expandedOperands.lengthQuery expandedOperands.bitQuery

theorem expandedProductResidueBit_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (deleted q j : ℕ)
    (valid : deleted ≤ r) (qpos : 0 < q)
    (qmax : q ≤ (gridSize (operandTape factors divisor))^2)
    (bitFits : j < (operandTape factors divisor).length+2) :
    let t := operandTape factors divisor
    (expandedProductResidueBit.eval t
      (bitPosition (expandedOperands.output t) (expandedResiduePosition t deleted q) j)).testBit 0 =
      (((∏ i, selectedFactors factors deleted i)%q).testBit j) := by
  dsimp only
  let t := operandTape factors divisor
  let padded := expandedOperands.output t
  change q ≤ (gridSize t)^2 at qmax
  change j < t.length+2 at bitFits
  have lg : padded.length = t.length+gridSize t := by
    change ((keepTape.append longZeros).output t).length = _
    rw [Transducer.append_output,keepTape_output,longZeros_output]
    simp [Input.append,Input.ofList]
  have len : r ≤ t.length := by
    have sizes : t.length = _ := operandTape_length factors divisor
    omega
  have qFit : q ≤ auxiliaryBound padded := by
    unfold auxiliaryBound
    exact qmax.trans (Nat.pow_le_pow_left (show gridSize t ≤ padded.length+2 by omega) _)
  change (productResidueBit.eval padded (bitPosition padded
    (productResiduePosition padded deleted q) j)).testBit 0 = _
  rw [productResidueBit_eval padded deleted q j (by omega) qFit (by omega)]
  have sem := expandedProductResidue_eval factors divisor deleted q valid qpos qmax
  change productResidue.eval padded (productResiduePosition padded deleted q) = _ at sem
  rw [sem]

theorem expandedProductResidueBit_workspace :
    ∃ C : ℕ, ∀ n, expandedProductResidueBit.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, expandedProductResidueBit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductResidueRange
