module

public import DepthReduction.Uniform.ShorProductPrimePool
public import DepthReduction.Uniform.ShorProductHalve
public import DepthReduction.Uniform.ShorWideArithmetic

/-! # Uniformly indexed CRT bases for binary extraction

The first prime block is the reference basis. The remaining blocks
serve the requested bit's approximate halving. The cutoff depends on
the output width and bit number and has an explicit polynomial bound.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductExtraction

open ShorProductPrimePool ShorProductHalve ShorWideArithmetic

/-- Block zero is reserved for the reference CRT basis. -/
def extractionBlocks (lower width bit : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin bit => ∏ j, auxiliaryBlock lower (bit+1) width i.succ j)

theorem extractionBlocks_odd (lower width bit : ℕ) :
    ∀ a ∈ extractionBlocks lower width bit, Odd a := by
  intro a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  have product (names : Finset (Fin width)) :
      Odd (∏ j ∈ names, auxiliaryBlock lower (bit+1) width i.succ j) := by
    induction names using Finset.induction_on with
    | empty => simp
    | insert j names notMem ih =>
      rw [Finset.prod_insert notMem]
      exact (auxiliaryBlock_odd lower (bit+1) width i.succ j).mul ih
  exact product Finset.univ

theorem extractionBlocks_large (lower width bit x : ℕ) (fits : x < 2^width) :
    ∀ a ∈ extractionBlocks lower width bit, 1 ≤ a ∧ x ≤ a := by
  intro a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  have size := auxiliaryBlock_product_large lower (bit+1) width i.succ
  exact ⟨(by positivity : 0 < 2^width).trans_le size, fits.le.trans size⟩

theorem extractionBit_eq (lower width bit x : ℕ) (fits : x < 2^width) :
    decide (quotientFromBlocks x (extractionBlocks lower width bit) % 2 = 1) =
      x.testBit bit := by
  have h := bitFromBlocks x (extractionBlocks lower width bit)
    (extractionBlocks_odd lower width bit) (extractionBlocks_large lower width bit x fits)
  simpa only [extractionBlocks, List.length_ofFn] using h

/-- Covers the selected product and its scaled variants with a width
derived from the original binary operand tape. -/
theorem selectedProduct_extractionBit {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (deleted scale lower bit : ℕ)
    (fits : scale ≤ (operandTape factors divisor).length) :
    let x := scale * ∏ i, selectedFactors factors deleted i
    let width := (operandTape factors divisor).length.log2+1+r*w
    decide (quotientFromBlocks x (extractionBlocks lower width bit) % 2 = 1) =
      x.testBit bit :=
  extractionBit_eq _ _ _ _ (scaledProduct_bound factors divisor deleted scale fits)

end DepthReduction.Uniform.ShorProductExtraction
