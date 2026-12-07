module

public import DepthReduction.Uniform.ShorCRTTruthSiteChart
public import DepthReduction.Uniform.ShorCRTNativeSumEmit

/-! # Route the correction selector to the rounded sum and the remainder frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTCorrectionNumbering

open Circuit ShorUniform ShorManySum ShorResidueSource TerminalSeedSerialize
open ShorCRTNativePipeline ShorCRTCorrectionSelect ShorCRTTruthSiteEmit ShorCRTTruthSitePorts
open ShorWideCorrectionTape ShorProductCoefficientStream
open ShorCRTReconstructionCircuit (correctionPorts tailRowWire correctionColumn)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

abbrev localWidth (src : Source) := ShorCRTTruthSiteEmit.width (quotientWidth src) src.residueWidth

def embedding (src : Source) : Fin (localWidth src) ↪ Fin (numberedWidth src) :=
  ((ShorCRTTruthSiteEmit.chart _ _).symm.toEmbedding.trans
    ((ShorCRTCorrectionSelect.ports src).trans (correctionPorts src))).trans
    ((reconPorts src).trans (numberedChart src).toEmbedding)

private def highStart (src : Source) : ℕ :=
  residueNumberedWidth src+sourceArms src*roundedWordWidth src+scaleWidth src

private def outputStart (src : Source) : ℕ := residueNumberedWidth src+roundWidth src

private def workStart (src : Source) : ℕ := outputStart src+tailWidth src

/-- The arithmetic address is clipped outside the typed local register. -/
@[no_expose] def address (src : Source) (j : ℕ) : ℕ :=
  let q := quotientWidth src
  let stop := q+correctionWidth src
  if j < q then highStart src+j
  else if j < stop then workStart src+(j-q)
  else if j < stop+src.residueWidth then outputStart src+(j-stop)
  else 0

private theorem width_eq (src : Source) : localWidth src =
    quotientWidth src+correctionWidth src+src.residueWidth := by
  have p := privateWidth (quotientWidth src) src.residueWidth
  change quotientWidth src+correctionWidth src = _ at p
  unfold localWidth ShorCRTTruthSiteEmit.width readWidth
  omega

private theorem embedding_at (src : Source)
    (u : ShorCRTTruthSelect.Wires (quotientWidth src) src.residueWidth) :
    embedding src (ShorCRTTruthSiteEmit.chart _ _ u) =
      numberedChart src (reconPorts src (correctionPorts src ((ShorCRTCorrectionSelect.ports src) u))) := by
  simp only [embedding,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]

private theorem embed_input (src : Source) (j : Fin (quotientWidth src)) :
    (embedding src (ShorCRTTruthSiteEmit.chart _ _ (.inl (.inl j)))).val = highStart src+j.val := by
  let q := (highPort src j).cast (roundedWidth_eq src)
  let u := ShorManySum.chart (sourceArms src) (roundedWordWidth src) (ShorManySum.output q)
  have rename : roundChartPort src u =
      numberedChart src (reconPorts src (Sum.inl (ShorManySum.output q))) := by
    simp only [roundChartPort,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,u,
      Equiv.symm_apply_apply,ShorCRTReconstructionCircuit.sumPorts,Function.Embedding.inl_apply]
  rw [embedding_at]
  change (numberedChart src (reconPorts src (.inl (ShorManySum.output q)))).val = _
  rw [← rename,roundChartPort_val]
  change residueNumberedWidth src+(sourceArms src*roundedWordWidth src+(j.val+scaleWidth src)) = _
  unfold highStart
  omega

private theorem embed_output (src : Source) (j : ShorCRTCorrectionSelect.Answer src) :
    (embedding src (ShorCRTTruthSiteEmit.chart _ _ (.inl (.inr j)))).val = outputStart src+j.val := by
  rw [embedding_at]
  change (tailChartPort src (tailRowWire src (0,correctionColumn src j))).val = _
  rw [tailChartPort_val]
  change residueNumberedWidth src+roundWidth src+(j.val+subtotalWordWidth src*0) = _
  simp [outputStart]

private theorem embed_work (src : Source) (j : Scratch src) :
    (embedding src (ShorCRTTruthSiteEmit.chart _ _ (.inr j))).val =
      workStart src+(ShorCRTTruthBank.workChart _ _ j).val := by
  rw [embedding_at]
  change (numberedChart src (reconPorts src (.inr (.inr j)))).val = _
  simp only [numberedChart,reconPorts,suffixChart,reconstructionChart,tailAndCorrectionChart,
    Function.Embedding.trans_apply,Function.Embedding.inl_apply,Function.Embedding.inr_apply,
    Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd,workStart,outputStart,Nat.add_assoc]

theorem embedding_val (src : Source) (j : Fin (localWidth src)) :
    (embedding src j).val = address src j.val := by
  obtain ⟨x,rfl⟩ := (ShorCRTTruthSiteEmit.chart (quotientWidth src) src.residueWidth).surjective j
  rcases x with (u|u)|u
  · rw [embed_input,siteAddress_input,address,if_pos u.isLt]
  · rw [embed_output,siteAddress_output,address,← privateWidth]
    change _ = if quotientWidth src+correctionWidth src+u.val<quotientWidth src then _
      else if quotientWidth src+correctionWidth src+u.val<quotientWidth src+correctionWidth src then _
      else if quotientWidth src+correctionWidth src+u.val<quotientWidth src+correctionWidth src+src.residueWidth then _ else _
    have small := u.isLt
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    change outputStart src+u.val = outputStart src+
      (quotientWidth src+correctionWidth src+u.val-(quotientWidth src+correctionWidth src))
    omega
  · rw [embed_work,siteAddress_work,address]
    have small := (ShorCRTTruthBank.workChart (quotientWidth src) src.residueWidth u).isLt
    rw [if_neg (by omega),if_pos (by exact Nat.add_lt_add_left small _)]
    omega

theorem address_le (src : Source) (j : ℕ) : address src j ≤ numberedWidth src := by
  by_cases h : j < localWidth src
  · rw [← embedding_val src ⟨j,h⟩]
    exact (embedding src ⟨j,h⟩).isLt.le
  · rw [width_eq] at h
    unfold address
    dsimp
    rw [if_neg (by omega),if_neg (by omega),if_neg h]
    exact Nat.zero_le _

private def k := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def fixed (q : Query) : Query := .reindex q (k 0)
private def branch (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) : (fixed q).eval t i = q.eval t 0 := by
  change q.eval t ((k 0).eval t i) = _
  rw [show (k 0).eval t i = 0 from smallQuery_eval 0 _ _]

private theorem branch_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (branch a b yes no).eval t i = if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [branch,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

@[no_expose] def widthQuery : Query := fixed sourceNumberedWidth

theorem widthQuery_eval (src : Source) (i : ℕ) : widthQuery.eval src.tape i = numberedWidth src := by
  rw [widthQuery,fixed_eval,sourceNumberedWidth_eval]

@[no_expose] def port (wire : Query) : Query :=
  let q := fixed correctionAddress
  let stop := add q (fixed correctionWidthQuery)
  let high := add (add (fixed sourceResidueBankWidth) (mul (fixed sourceCRTCount) (fixed roundedWidthQuery)))
    (add q (k 1))
  let out := fixed sourceTailStart
  let work := add out (fixed sourceTailLength)
  branch wire q (add high wire) (branch wire stop (add work (sub wire q))
    (branch wire (add stop (fixed sourceCorrectionWidth)) (add out (sub wire stop)) (k 0)))

theorem port_eval (src : Source) (wire : Query) (i : ℕ) :
    (port wire).eval src.tape i = address src (wire.eval src.tape i) := by
  simp only [port,branch_eval,add,sub,mul,Query.eval,Arith.eval,fixed_eval,smallQuery_eval,
    correctionAddress_eval,correctionWidthQuery_eval,residueNumberedWidth_eval,sourceCRTCount_eval,
    roundedWidthQuery_eval,sourceTailStart_eval,sourceTailLength_eval,sourceCorrectionWidth_eval]
  rfl

end
end DepthReduction.Uniform.ShorCRTCorrectionNumbering
