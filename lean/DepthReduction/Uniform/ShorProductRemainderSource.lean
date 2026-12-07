module

public import DepthReduction.Uniform.ShorWideDivisionSource
public import DepthReduction.Uniform.ShorProductReciprocalSum
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Exact binary product remainder query on the original operands -/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductRemainderSource

open ShorWideArithmetic ShorWideDivisionSource ShorProductReciprocalSum

/-- The fixed signed product remainder query, with all CRT and
reciprocal streams recomputed from its binary operand tape. -/
def productRemainderQuery : Query := signedAfterTrial (tentativeQuotient reciprocal)

theorem productRemainderQuery_eval {r w b : ℕ} (factors : Fin r → BitVec w) (divisor : BitVec b)
    (deleted scale : ℕ) (negative : Bool) (bit : Fin b) (positive : 0 < divisor.toNat)
    (valid : deleted ≤ r) (fits : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    let X := scale * ∏ i, selectedFactors factors deleted i
    (productRemainderQuery.eval t (requestPosition t deleted scale negative bit.val)).testBit 0 =
      (signedResidue X divisor.toNat negative).testBit bit.val := by
  exact signedAfterTrial_eval factors divisor deleted scale negative bit valid fits positive
    (tentativeQuotient reciprocal)
    (tentativeQuotient_output factors divisor deleted scale valid fits positive reciprocal
      (reciprocal_output factors divisor positive))

def productRemainderBits : ProductRemainderBits :=
  ⟨productRemainderQuery, productRemainderQuery_eval⟩

theorem productRemainderQuery_workspace :
    ∃ C : ℕ, ∀ n, productRemainderQuery.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  productRemainderBits.workspace

open ShorUniform ShorWideCorrectionTape DepthReduction.Exact.ShorModExp

/-- Emit the source reconstruction correction table from the agreed
Shor input tape, using the proved binary remainder algorithm. -/
def correctionTape : Transducer := sourceCorrectionTape productRemainderQuery

theorem correctionTape_output (src : Source) (positive : 0 < src.modulus.toNat) :
    correctionTape.output src.tape =
      ShorCorrection.correctionTape (Nat.clog 2 (oddBankSize src.crtBound+1)+1) src.residueWidth
        (∏ i, oddBankModulus src.crtBound i) src.modulus.toNat :=
  sourceCorrectionTape_output productRemainderBits src positive

end DepthReduction.Uniform.ShorProductRemainderSource
