module

public import DepthReduction.Uniform.ShorCRTFullAction
public import DepthReduction.Uniform.ShorCRTTruthBankSiteAction

/-! # The prepared bank slices in the full emitted CRT circuit -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit ShorUniform ShorManySum ShorResidueSource TerminalSeedSerialize
open ShorSubtotalRemainderBridge (ArmInput)
open ShorCRTReconstructionCircuit (tailWord_row correctionColumn)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

private theorem rounded_substitution (src : Source) (x : Fin src.exponentWidth → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool) (w : ArmInput src → Bool)
    (out : Answer src → Bool) :
    let ψ := numberedBasis src (frame src x (residueBankBit src x) r w out)
    run (ShorCRTTruthBankSiteAction.numberedProgram false src) ψ = run (numberedRoundSelector src) ψ := by
  dsimp only
  refine ShorCRTTruthBankSiteAction.numberedProgram_substitution false src _ (residueBankBit src x) r ?_
  funext i
  rcases i with (i|i)|i <;> rfl

private theorem wide_substitution (src : Source) (x : Fin src.exponentWidth → Bool)
    (r : Inputs (sourceArms src) (roundedWordWidth src) → Bool)
    (w : ShorCRTTruthBank.Output true src → Bool) (out : Answer src → Bool) :
    let ψ := numberedBasis src (frame src x (residueBankBit src x) r (expanded src w) out)
    run (ShorCRTTruthBankSiteAction.numberedProgram true src) ψ = run (numberedWideSelector src) ψ := by
  dsimp only
  refine ShorCRTTruthBankSiteAction.numberedProgram_substitution true src _ (residueBankBit src x) w ?_
  funext i
  rcases i with (i|i)|i
  · rfl
  · change ShorCRTReconstructionCircuit.tailWord src (expanded src w) out
      (ShorCRTReconstructionCircuit.tailRowWire src (i.1.succ,correctionColumn src i.2)) = w i
    rw [tailWord_row]
    obtain ⟨a,j⟩ := i
    simp [expanded,correctionColumn]
  · rfl

/-- The synchronized CRT selector banks, placed over the same numbered
wires as residue Stage, rounded sum and remainder. -/
def emittedProgram (src : Source) : Program (Fin (numberedWidth src)) :=
  withEmittedSelectors src (ShorCRTTruthBankSiteAction.numberedProgram false src)
    (ShorCRTTruthBankSiteAction.numberedProgram true src)

theorem emittedProgram_basis (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (emittedProgram src) (numberedBasis src (inputFrame src x out)) =
      numberedBasis src (inputFrame src x (fun j => xor (out j)
        (Exact.ShorModExp.modExpBits src.residueWidth src.modulus.toNat base x j))) :=
  withEmittedSelectors_basis src base valid _ _ (rounded_substitution src) (wide_substitution src) x out

theorem emittedProgram_exact (src : Source) (base : ℕ) (valid : src.ValidFor base) (ψ : Ket (Logical src)) :
    run (emittedProgram src) (relabel (numberedChart src) (embed src ψ)) =
      relabel (numberedChart src) (embed src (ψ ∘ outputMove src base)) :=
  withEmittedSelectors_exact src base valid _ _ (rounded_substitution src) (wide_substitution src) ψ

theorem emittedProgram_width (src : Source) : numberedWidth src ≤ 2200*(src.tape.length+2)^21 :=
  numberedProgram_width src

/-- Polynomial circuit width in the two binary register sizes. -/
theorem emittedProgram_register_width (src : Source) :
    numberedWidth src ≤ 2200*4^21*(src.exponentWidth+src.residueWidth+4)^42 := by
  let m := src.exponentWidth
  let n := src.residueWidth
  have size : src.tape.length+2 ≤ 4*(m+n+4)^2 := by
    rw [src.tape_length]
    change 3*(m*n)+m+2*n+11+2 ≤ 4*(m+n+4)^2
    nlinarith [Nat.zero_le m,Nat.zero_le n,Nat.zero_le (m*m),Nat.zero_le (n*n),Nat.zero_le (m*n)]
  calc
    _ ≤ 2200*(src.tape.length+2)^21 := emittedProgram_width src
    _ ≤ 2200*(4*(m+n+4)^2)^21 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]

/-- Both sequential rounded accumulators occur in the emitted circuit. -/
theorem emittedProgram_rounded_cost (src : Source) :
    2*(126*sourceArms src*roundedWordWidth src+1) ≤ depth (emittedProgram src) := by
  have one : (numberedRoundSum src).length = 126*sourceArms src*roundedWordWidth src+1 :=
    numberedRoundSum_depth_exact src
  simp only [emittedProgram,withEmittedSelectors,depth,List.length_append,one]
  omega

theorem emittedProgram_depth (src : Source) : depth (emittedProgram src) ≤
    2*(46+130*Nat.clog 2 (src.tape.length+2)) + 4*(40*ShorCountingReadout.height (ShorRawCRTArm.addressWidth src)+65) +
    2*(126*sourceArms src*roundedWordWidth src+1) +
    2*(40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65) +
    depth (ShorSubtotalRemainderBridge.program src) := by
  have d := withEmittedSelectors_depth src (ShorCRTTruthBankSiteAction.numberedProgram false src)
    (ShorCRTTruthBankSiteAction.numberedProgram true src)
  rw [← emittedProgram,ShorCRTTruthBankSiteAction.numberedProgram_depth,
    ShorCRTTruthBankSiteAction.numberedProgram_depth] at d
  change depth (emittedProgram src) ≤ _ + 2*(40*ShorCountingReadout.height (ShorRawCRTArm.addressWidth src)+65) +
    2*(40*ShorCountingReadout.height (ShorRawCRTArm.addressWidth src)+65) + _ + _ + _ at d
  omega

end
end DepthReduction.Uniform.ShorCRTNativePipeline
