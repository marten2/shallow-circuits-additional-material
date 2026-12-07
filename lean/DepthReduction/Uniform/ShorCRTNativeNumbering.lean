module

public import DepthReduction.Uniform.ShorCRTNativePipeline

/-! # Explicit wire numbers for the clean supplied-square circuit -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTNativePipeline

open Circuit ShorUniform ShorManySum ShorRawCRTArm ShorResidueSource
open ShorSubtotalRemainderBridge (sumW remW)
open ShorCRTReconstructionCircuit (Tail)
open ShorCRTTruthBank (workWidth workChart)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev roundWidth (src : Source) := ShorManySum.width (sourceArms src) (roundedWordWidth src)
abbrev tailWidth (src : Source) := sumW src+remW src
abbrev correctionWidth (src : Source) := workWidth (ShorCRTCorrectionSelect.quotientWidth src) src.residueWidth
abbrev selectorWidth (wide : Bool) (src : Source) := sourceArms src*workWidth (addressWidth src) (digits wide src)
abbrev reconstructionWidth (src : Source) := roundWidth src+(tailWidth src+correctionWidth src)
abbrev suffixWidth (src : Source) := reconstructionWidth src+(selectorWidth false src+selectorWidth true src)
abbrev numberedWidth (src : Source) := residueNumberedWidth src+suffixWidth src

def tailAndCorrectionChart (src : Source) :
    Tail src ⊕ ShorCRTCorrectionSelect.Scratch src ≃ Fin (tailWidth src+correctionWidth src) :=
  (Equiv.sumCongr (Equiv.refl _) (workChart (ShorCRTCorrectionSelect.quotientWidth src) src.residueWidth)).trans
    finSumFinEquiv

def reconstructionChart (src : Source) : Recon src ≃ Fin (reconstructionWidth src) :=
  (Equiv.sumCongr (ShorManySum.chart (sourceArms src) (roundedWordWidth src))
    (tailAndCorrectionChart src)).trans finSumFinEquiv

def selectorWorkChart (wide : Bool) (src : Source) :
    ShorCRTTruthBank.BankWork wide src ≃ Fin (selectorWidth wide src) :=
  (Equiv.prodCongr (Equiv.refl _) (workChart (addressWidth src) (digits wide src))).trans finProdFinEquiv

def selectorChart (src : Source) :
    BankSelectors src ≃ Fin (selectorWidth false src+selectorWidth true src) :=
  (Equiv.sumCongr (selectorWorkChart false src) (selectorWorkChart true src)).trans finSumFinEquiv

def suffixChart (src : Source) : Recon src ⊕ BankSelectors src ≃ Fin (suffixWidth src) :=
  (Equiv.sumCongr (reconstructionChart src) (selectorChart src)).trans finSumFinEquiv

def numberedChart (src : Source) : Wires src ≃ Fin (numberedWidth src) :=
  (Equiv.sumCongr (residueBankNumbering src) (suffixChart src)).trans finSumFinEquiv

theorem numberedChart_residue (src : Source) (u : Fin (residueNumberedWidth src)) :
    numberedChart src (residuePorts src u) = Fin.castAdd (suffixWidth src) u := by
  simp only [numberedChart,residuePorts,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Function.Embedding.inl_apply,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.apply_symm_apply,finSumFinEquiv_apply_left]

def numberedProgram (src : Source) : Program (Fin (numberedWidth src)) :=
  (program src).map (Layer.rename (numberedChart src).toEmbedding)

theorem numberedProgram_exact (src : Source) (a : ℕ) (valid : src.ValidFor a) (ψ : Ket (Logical src)) :
    run (numberedProgram src) (relabel (numberedChart src) (embed src ψ)) =
      relabel (numberedChart src) (embed src (ψ ∘ outputMove src a)) := by
  rw [numberedProgram,rename_run,program_exact src a valid]

theorem numberedProgram_depth (src : Source) : depth (numberedProgram src) = depth (program src) := by
  rw [numberedProgram,depth,List.length_map]
  rfl

theorem numberedProgram_width (src : Source) : numberedWidth src ≤ 2200*(src.tape.length+2)^21 := by
  have w := Fintype.card_congr (numberedChart src)
  rw [Fintype.card_fin] at w
  rw [← w]
  exact program_width src

end

end DepthReduction.Uniform.ShorCRTNativePipeline
