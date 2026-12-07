module

public import DepthReduction.Uniform.ShorCRTCorrectionPlacement
public import DepthReduction.Uniform.ShorCRTFullSerial

/-! # Exact semantics of the numbered stages with the emitted selectors -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit NativeBank ShorUniform ShorManySum ShorRawCRTArm ShorResidueSource
open ShorSubtotalRemainderBridge (ArmInput)
open ShorCRTReconstructionCircuit (roundedRows withoutCorrection)
open Exact.ShorModExp
open Manuscript.Pair (placeProg placeEquiv placeProg_run)
open Exact.VasconcelosWideCircuit (relabel_basis)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

noncomputable section

/-- The basis frame used throughout the physical selector and reconstruction sequence. -/
def numberedBasis (src : Source) (f : Wires src → Bool) : Ket (Fin (numberedWidth src)) :=
  relabel (numberedChart src) (basis f)

private theorem numbered_step (src : Source) (p : Program (Wires src)) {x y : Wires src → Bool}
    (h : run p (basis x) = basis y) :
    run (p.map (Layer.rename (numberedChart src).toEmbedding)) (numberedBasis src x) = numberedBasis src y := by
  rw [numberedBasis,numberedBasis,rename_run,h]

private theorem recon_step (src : Source) (p : Program (Recon src))
    (l : BankFrame src → Bool) (s : BankSelectors src → Bool) {x y : Recon src → Bool}
    (h : run p (basis x) = basis y) :
    run ((placeProg (reconPorts src) p).map (Layer.rename (numberedChart src).toEmbedding))
      (numberedBasis src (Sum.elim l (Sum.elim x s))) = numberedBasis src (Sum.elim l (Sum.elim y s)) := by
  apply numbered_step
  apply residuePlaced_basis
  · exact h
  · rintro (z|(z|z)) off
    · rfl
    · exact (off ⟨z,rfl⟩).elim
    · rfl

/-- Circuit returned by the emitter after insertion of physical table selectors. -/
def withEmittedSelectors (src : Source) (round wide : Program (Fin (numberedWidth src))) :
    Program (Fin (numberedWidth src)) :=
  numberedResidueStage src ++ round ++ wide ++ numberedRoundSum src ++
    ShorCRTCorrectionPlacement.program src ++ numberedRemainderTail src ++ ShorCRTCorrectionPlacement.program src ++
    numberedRoundSum src ++ wide ++ round ++ numberedResidueStage src

/-- On the exact frame reached by each selector, the emitted circuit has the
same phase-one clean XOR as the original typed modular exponentiation program. -/
theorem withEmittedSelectors_basis (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (round wide : Program (Fin (numberedWidth src)))
    (roundEq : ∀ x r w out, run round
      (numberedBasis src (frame src x (residueBankBit src x) r w out)) =
      run (numberedRoundSelector src) (numberedBasis src (frame src x (residueBankBit src x) r w out)))
    (wideEq : ∀ x r w out, run wide
      (numberedBasis src (frame src x (residueBankBit src x) r (expanded src w) out)) =
      run (numberedWideSelector src)
        (numberedBasis src (frame src x (residueBankBit src x) r (expanded src w) out)))
    (x : Fin src.exponentWidth → Bool) (out : Answer src → Bool) :
    run (withEmittedSelectors src round wide) (numberedBasis src (inputFrame src x out)) =
      numberedBasis src (inputFrame src x (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat base x j))) := by
  let rs := residueBankBit src x
  let r := roundedRows src x
  let w := ShorCRTTruthBank.result true src rs
  let z := fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat base x j)
  have selected : expanded src w = withoutCorrection src x := expanded_selected src base valid x
  have res (b : ResidueOutput src → Bool) (v : Answer src → Bool) :=
    numbered_step src (residueStage src) (residue_basis src x b (fun _ => false) (fun _ => false) v)
  have roundStep (a : Inputs (sourceArms src) (roundedWordWidth src) → Bool)
      (b : ArmInput src → Bool) (v : Answer src → Bool) :
      run round (numberedBasis src (frame src x rs a b v)) =
        numberedBasis src (frame src x rs (fun i => xor (a i) (r i)) b v) := by
    rw [roundEq]
    exact numbered_step src (roundStage src) (round_basis src x a b v)
  have wideStep (b : ShorCRTTruthBank.Output true src → Bool) (v : Answer src → Bool) :
      run wide (numberedBasis src (frame src x rs r (expanded src b) v)) =
        numberedBasis src (frame src x rs r (expanded src (fun i => xor (b i) (w i))) v) := by
    rw [wideEq]
    exact numbered_step src (wideStage src) (wide_basis src x r b v)
  have loadWide := wideStep (fun _ => false) out
  have eraseWide := wideStep w z
  simp only [Bool.false_xor,expanded_zero,selected] at loadWide
  simp only [Bool.xor_self,expanded_zero,selected] at eraseWide
  have sumIn := recon_step src (ShorCRTReconstructionCircuit.sumStage src) (bankWord src x rs (fun _ => false)) (fun _ => false)
    (ShorCRTReconstructionCircuit.sumStage_load src base valid x (withoutCorrection src x) out)
  have sumOut := recon_step src (ShorCRTReconstructionCircuit.sumStage src) (bankWord src x rs (fun _ => false)) (fun _ => false)
    (ShorCRTReconstructionCircuit.sumStage_erase src base valid x (withoutCorrection src x) z)
  have correctIn := recon_step src (ShorCRTReconstructionCircuit.correctionStage src) (bankWord src x rs (fun _ => false)) (fun _ => false)
    (ShorCRTReconstructionCircuit.correctionStage_load src base valid x out)
  have correctOut := recon_step src (ShorCRTReconstructionCircuit.correctionStage src) (bankWord src x rs (fun _ => false)) (fun _ => false)
    (ShorCRTReconstructionCircuit.correctionStage_erase src base valid x z)
  have tail := recon_step src (ShorCRTReconstructionCircuit.tailStage src) (bankWord src x rs (fun _ => false)) (fun _ => false)
    (ShorCRTReconstructionCircuit.tailStage_basis src base valid x
      (ShorCRTReconstructionCircuit.roundedAnswer src x) out)
  let f (sum : Fin (roundedWordWidth src) → Bool) (a : ArmInput src → Bool) (v : Answer src → Bool) : Wires src → Bool :=
    Sum.elim (bankWord src x rs (fun _ => false))
      (Sum.elim (ShorCRTReconstructionCircuit.frame src x sum a v) (fun _ => false))
  let acc := ShorCRTReconstructionCircuit.roundedAnswer src x
  let w₀ := withoutCorrection src x
  let w₁ := ShorSubtotalReconstruction.rows src x
  have emptyFrame (a : ArmInput src → Bool) (v : Answer src → Bool) :
      f (fun _ => false) a v = frame src x rs r a v := rfl
  have loadSum : run (numberedRoundSum src) (numberedBasis src (f (fun _ => false) w₀ out)) =
      numberedBasis src (f acc w₀ out) := sumIn
  have eraseSum : run (numberedRoundSum src) (numberedBasis src (f acc w₀ z)) =
      numberedBasis src (f (fun _ => false) w₀ z) := sumOut
  have rest : run (numberedRemainderTail src) (numberedBasis src (f acc w₁ out)) =
      numberedBasis src (f acc w₁ z) := tail
  have loadCorrection : run (ShorCRTCorrectionPlacement.program src) (numberedBasis src (f acc w₀ out)) =
      numberedBasis src (f acc w₁ out) :=
    (ShorCRTCorrectionPlacement.substitute_basis src x rs w₀ out).trans correctIn
  have eraseCorrection : run (ShorCRTCorrectionPlacement.program src) (numberedBasis src (f acc w₁ z)) =
      numberedBasis src (f acc w₀ z) :=
    (ShorCRTCorrectionPlacement.substitute_basis src x rs w₁ z).trans correctOut
  have loadResidue : run (numberedResidueStage src) (numberedBasis src (inputFrame src x out)) =
      numberedBasis src (frame src x rs (fun _ => false) (fun _ => false) out) := by
    simpa only [numberedResidueStage,inputFrame,Bool.false_xor,rs] using res (fun _ => false) out
  have eraseResidue : run (numberedResidueStage src)
      (numberedBasis src (frame src x rs (fun _ => false) (fun _ => false) z)) =
        numberedBasis src (inputFrame src x z) := by
    have h : (fun i => xor (rs i) (residueBankBit src x i)) = fun _ => false := by
      funext i
      exact Bool.xor_self (rs i)
    simpa only [numberedResidueStage,inputFrame,h] using res rs z
  simp only [withEmittedSelectors,run_append]
  rw [loadResidue,roundStep]
  simp only [Bool.false_xor]
  rw [loadWide,← emptyFrame w₀ out,loadSum,loadCorrection,rest,eraseCorrection,eraseSum,
    emptyFrame w₀ z,eraseWide,roundStep]
  simp only [Bool.xor_self]
  exact eraseResidue

/-- Extend the verified update by linearity, retaining arbitrary exponent
and dirty-target entanglement and zeroing all workspace. -/
theorem withEmittedSelectors_exact (src : Source) (base : ℕ) (valid : src.ValidFor base)
    (round wide : Program (Fin (numberedWidth src)))
    (roundEq : ∀ x r w out, run round
      (numberedBasis src (frame src x (residueBankBit src x) r w out)) =
      run (numberedRoundSelector src) (numberedBasis src (frame src x (residueBankBit src x) r w out)))
    (wideEq : ∀ x r w out, run wide
      (numberedBasis src (frame src x (residueBankBit src x) r (expanded src w) out)) =
      run (numberedWideSelector src)
        (numberedBasis src (frame src x (residueBankBit src x) r (expanded src w) out)))
    (ψ : Ket (Logical src)) :
    run (withEmittedSelectors src round wide) (relabel (numberedChart src) (embed src ψ)) =
      relabel (numberedChart src) (embed src (ψ ∘ outputMove src base)) := by
  let e := numberedChart src
  have extend (p : Program (Fin (numberedWidth src))) (u : Ket (Logical src)) :
      run p (relabel e (embed src u)) =
        ∑ q : (Fin src.exponentWidth → Bool) × (Answer src → Bool),
          u (Sum.elim q.1 q.2) • run p (numberedBasis src (inputFrame src q.1 q.2)) := by
    have split : relabel e (embed src u) =
        ∑ q : (Fin src.exponentWidth → Bool) × (Answer src → Bool),
          u (Sum.elim q.1 q.2) • numberedBasis src (inputFrame src q.1 q.2) := by
      funext y
      simp [e,relabel,embed,numberedBasis,Finset.sum_apply]
    rw [split,← linearRun_apply,map_sum]
    simp only [map_smul,linearRun_apply]
  rw [← numberedProgram_exact src base valid ψ,extend,extend]
  apply Finset.sum_congr rfl
  intro q _
  rw [withEmittedSelectors_basis src base valid round wide roundEq wideEq,
    numberedProgram,numbered_step src (program src) (program_basis src base valid q.1 q.2)]

theorem numberedRoundSum_depth_exact (src : Source) :
    depth (numberedRoundSum src) = 126*sourceArms src*roundedWordWidth src+1 := by
  simp only [numberedRoundSum,depth,List.length_map]
  rw [show (placeProg (reconPorts src) (ShorCRTReconstructionCircuit.sumStage src)).length =
    depth (ShorCRTReconstructionCircuit.sumStage src) from Manuscript.Pair.placeProg_depth _ _,
    ShorCRTReconstructionCircuit.sumStage,Manuscript.Pair.placeProg_depth,ShorManySum.program_depth]

/-- The synchronized selectors do not remove the two sequential sum passes
or the sequential subtotal/remainder implementation. -/
theorem withEmittedSelectors_depth (src : Source)
    (round wide : Program (Fin (numberedWidth src))) :
    depth (withEmittedSelectors src round wide) ≤
      2*(46+130*Nat.clog 2 (src.tape.length+2)) + 2*depth round+2*depth wide +
      2*(126*sourceArms src*roundedWordWidth src+1) +
      2*(40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65) +
      depth (ShorSubtotalRemainderBridge.program src) := by
  have book : (numberedResidueStage src).length ≤ 46+130*Nat.clog 2 (src.tape.length+2) := by
    change depth (numberedResidueStage src) ≤ _
    simp only [numberedResidueStage,depth,List.length_map,residueStage]
    rw [show (placeProg (residuePorts src) (physicalResidueBankProgram src)).length =
      depth (physicalResidueBankProgram src) from Manuscript.Pair.placeProg_depth _ _]
    exact (physicalResidueBankProgram_resources src).1
  have sum : (numberedRoundSum src).length = 126*sourceArms src*roundedWordWidth src+1 :=
    numberedRoundSum_depth_exact src
  have corr : (ShorCRTCorrectionPlacement.program src).length =
      40*ShorCountingReadout.height (ShorCRTCorrectionSelect.quotientWidth src)+65 := by
    change depth (ShorCRTCorrectionPlacement.program src) = _
    rw [ShorCRTCorrectionPlacement.program,Manuscript.Pair.placeProg_depth,ShorCRTCorrectionSiteEmit.program_depth]
  have tail : (numberedRemainderTail src).length = depth (ShorSubtotalRemainderBridge.program src) := by
    change depth (numberedRemainderTail src) = _
    simp only [numberedRemainderTail,depth,List.length_map]
    rw [show (placeProg (reconPorts src) (ShorCRTReconstructionCircuit.tailStage src)).length =
      depth (ShorCRTReconstructionCircuit.tailStage src) from Manuscript.Pair.placeProg_depth _ _,
      ShorCRTReconstructionCircuit.tailStage,Manuscript.Pair.placeProg_depth]
    rfl
  simp only [withEmittedSelectors,depth,List.length_append,sum,corr] at *
  omega

end
end DepthReduction.Uniform.ShorCRTNativePipeline
