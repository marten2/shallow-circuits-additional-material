module

public import DepthReduction.Uniform.ShorProductTrialSource
public import DepthReduction.Uniform.ShorProductNumeratorSource

/-! # Source-driven extension of the denominator remainder -/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductRemainderExtension

open ShorProductTrialSource ShorProductCandidateTape ShorProductDenominatorCofactor
open ShorProductNumeratorSource ShorProductExtensionPacking ShorProductCoefficientStream
open ShorProductPrimePool ShorWideArithmetic ShorProductGrid ShorProductReconstruct
open ShorProductExtraction ShorProductHalve

/-- The old-basis remainder at the requested reference prime. All trial
coefficients and the one-hot comparison are computed from the operands. -/
def remainder : Query :=
  contextualExtension 6 9 extensionCount
    (candidateTape sourceNumerator augmentedShortCofactor) benchmarkTape

theorem remainder_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale digit : ℕ) (ref : Fin ((operandTape factors divisor).length.log2+1+r*w))
    (hd : deleted ≤ r) (hs : scale ≤ (operandTape factors divisor).length)
    (hb : digit ≤ (operandTape factors divisor).length.log2+1+r*w) :
    let t := operandTape factors divisor
    let W := t.length.log2+1+r*w
    let A := extractionBlocks 0 W digit
    let X := scale*∏ i, selectedFactors factors deleted i
    let p := auxiliaryPrime 0 W ref
    remainder.eval t (contextPosition t deleted scale digit ref.val) =
      ((X*halvedProduct A)%A.prod)%p := by
  let t := operandTape factors divisor
  let W := t.length.log2+1+r*w
  let A := extractionBlocks 0 W digit
  let X := scale*∏ i, selectedFactors factors deleted i
  let Y := X*halvedProduct A
  let p := auxiliaryPrime 0 W ref
  let q := denominatorBasis digit W
  let B := product q
  let request := contextPosition t deleted scale digit ref.val
  let pair := augmentedBasis_pairwise digit W ref
  let d := trialPrecision t (digit*W+1)
  have nBound (i : Fin (digit*W)) : q i ≤ primePoolBound 0 ((digit+1)*W) :=
    trialPrime_bound factors divisor digit ref i.succ
  have obs (i : Fin (digit*W)) :
      sourceNumerator.eval t (addressOf t 9 (digitPosition t deleted scale digit) (q i)) = Y%q i := by
    have odd : Odd (q i) := Nat.odd_iff.mpr (augmentedBasis_odd digit W ref i.succ)
    exact sourceNumerator_eval factors divisor deleted scale digit (q i) hd hs hb
      (augmentedBasis_positive digit W ref i.succ) odd (nBound i)
  have obsEq (i : Fin (digit*W)) : Y%q i = (Y%B)%q i :=
    (Nat.mod_mod_of_dvd Y (Finset.dvd_prod_of_mem q (Finset.mem_univ i))).symm
  have tape (c : Fin p) := candidateTapes_output factors divisor deleted scale digit Y ref c hd hs hb
    sourceNumerator obs
  obtain ⟨ctxFits, _, _, _⟩ :=
    contextPosition_fields factors divisor deleted scale digit ref.val hd hs hb ref.isLt
  have pCount := (trialMetadata_eval factors divisor deleted scale digit ref 0 hd hs hb
    (Nat.pow_pos (by omega))).2.1
  have bpos : 0 < B := product_pos q (fun i => augmentedBasis_positive digit W ref i.succ)
  have proper : 1 < p := (auxiliaryPrime_bounds 0 W ref).2.2.1.two_le
  have result := contextualExtension_eval 6 9 extensionCount
    (candidateTape sourceNumerator augmentedShortCofactor) benchmarkTape t request ctxFits q p d (Y%B)
    pair (augmentedBasis_odd digit W ref) (trialPrecision_enough factors divisor digit ref hb)
    proper (denominatorProduct_coprime digit W ref) (Nat.mod_lt _ bpos) pCount
    (fun c => by
      have left := (tape c).1
      change indexedOutput 15 (candidateTape sourceNumerator augmentedShortCofactor) t (addressOf t 9 request c.val) =
        coefficientTape d (coefficientRows (augmentedBasis digit W ref)
          (coefficients (augmentedBasis digit W ref) pair
            (Fin.cases c.val (fun i => Y%q i)))) at left
      have rows : (fun i => Y%q i) = (fun i => (Y%B)%q i) := funext obsEq
      rw [rows] at left
      exact left)
    (fun c => (tape c).2)
  change remainder.eval t request = (Y % A.prod)%p
  rw [← denominatorProduct_eq_blocks digit W]
  exact result

theorem remainder_workspace (n : ℕ) :
    remainder.workspaceBits n ≤ remainder.workWords*remainder.workDegree*Nat.clog 2 (n+2) :=
  remainder.workspaceBits_le n

end DepthReduction.Uniform.ShorProductRemainderExtension
