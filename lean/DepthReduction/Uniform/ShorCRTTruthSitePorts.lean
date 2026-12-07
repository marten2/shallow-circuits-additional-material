module

public import DepthReduction.Uniform.ShorCRTTruthSiteChart
public import DepthReduction.Uniform.ShorCRTNativeResidueEmit

/-! # Explicit addresses of round and wide selector wires in the Shor frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthSitePorts

open Circuit ShorUniform ShorCRTNativePipeline ShorResidueSource
open ShorManySum (sourceArms roundedWordWidth subtotalWordWidth subtotalWidthQuery subtotalWidthQuery_eval
  roundedWidthQuery roundedWidthQuery_eval)
open ShorCRTTruthSiteEmit ShorCRTTruthSelect
open ShorCRTEqualityLeavesEmit (localWidth treeWidth)
open ShorCRTReconstructionCircuit (tailRowWire correctionColumn)
open ShorRawCRTArm ShorWideCorrectionTape TerminalSeedSerialize
open ShorProductCoefficientStream

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

noncomputable section

def bankPorts (wide : Bool) (src : Source) :
    ShorCRTTruthBank.BankWires wide src ↪ ShorCRTNativePipeline.Wires src := by
  cases wide
  · exact roundPorts src
  · exact widePorts src

/-- Site embedding into the same shared chart as the emitted residue,
sums and remainder stages. -/
def siteEmbedding (wide : Bool) (src : Source) (s : Fin (sourceArms src)) :
    Fin (width (addressWidth src) (digits wide src)) ↪ Fin (numberedWidth src) :=
  ((chart (addressWidth src) (digits wide src)).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMk s).trans
      ((ShorCRTTruthBank.sitePorts wide src).trans (bankPorts wide src)))).trans
    (numberedChart src).toEmbedding

theorem siteEmbedding_chart (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (x : ShorCRTTruthSelect.Wires (addressWidth src) (digits wide src)) :
    siteEmbedding wide src s (chart _ _ x) =
      numberedChart src (bankPorts wide src (ShorCRTTruthBank.sitePorts wide src ⟨s,x⟩)) := by
  simp only [siteEmbedding,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rfl

def beforeWork (wide : Bool) (src : Source) :=
  residueNumberedWidth src+reconstructionWidth src+(if wide then selectorWidth false src else 0)

def beforeOutput (wide : Bool) (src : Source) (s : ℕ) :=
  if wide then residueNumberedWidth src+roundWidth src+(s+1)*subtotalWordWidth src
  else residueNumberedWidth src+s*roundedWordWidth src

/-- Source-address, output and private-work blocks are routed separately. -/
def numberedAddress (wide : Bool) (src : Source) (s j : ℕ) : ℕ :=
  let n := addressWidth src
  let d := digits wide src
  let answer := localWidth n+(2^n*d+2^n*d)
  if j < n then src.exponentWidth+s*lookupColumns src+j
  else if j < answer then beforeWork wide src+s*ShorCRTTruthBank.workWidth n d+(j-n)
  else beforeOutput wide src s+(j-answer)

private theorem numAddr_input (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (j : Fin (addressWidth src)) :
    (siteEmbedding wide src s (chart _ _ (.inl (.inl j)))).val =
      src.exponentWidth+s.val*lookupColumns src+j.val := by
  rw [siteEmbedding_chart]
  let k := Fin.castLE (addressWidth_le src) j
  have value := residueBankNumbering_output src s k
  cases wide <;> change (residueBankNumbering src (.inl (.inr (s,k)))).val = _
  all_goals exact value

private theorem numAddr_output (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (j : Fin (digits wide src)) :
    (siteEmbedding wide src s (chart _ _ (.inl (.inr j)))).val =
      beforeOutput wide src s.val+j.val := by
  rw [siteEmbedding_chart]
  cases wide
  · change residueNumberedWidth src+(j.val+roundedWordWidth src*s.val) =
      residueNumberedWidth src+s.val*roundedWordWidth src+j.val
    ring
  · change residueNumberedWidth src+(roundWidth src+(j.val+subtotalWordWidth src*(s.val+1))) =
      residueNumberedWidth src+roundWidth src+(s.val+1)*subtotalWordWidth src+j.val
    ring

private theorem numAddr_work (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (w : Work (addressWidth src) (digits wide src)) :
    (siteEmbedding wide src s (chart _ _ (.inr w))).val =
      beforeWork wide src+s.val*ShorCRTTruthBank.workWidth (addressWidth src) (digits wide src)+
        (ShorCRTTruthBank.workChart _ _ w).val := by
  rw [siteEmbedding_chart]
  cases wide
  · change residueNumberedWidth src+(reconstructionWidth src+
      ((ShorCRTTruthBank.workChart _ _ w).val+ShorCRTTruthBank.workWidth _ _*s.val)) = _
    dsimp [beforeWork]
    ring
  · change residueNumberedWidth src+(reconstructionWidth src+(selectorWidth false src+
      ((ShorCRTTruthBank.workChart _ _ w).val+ShorCRTTruthBank.workWidth _ _*s.val))) = _
    dsimp [beforeWork]
    ring

theorem siteEmbedding_numbered (wide : Bool) (src : Source) (s : Fin (sourceArms src))
    (j : Fin (width (addressWidth src) (digits wide src))) :
    (siteEmbedding wide src s j).val = numberedAddress wide src s.val j.val := by
  obtain ⟨w,rfl⟩ := (chart _ _).surjective j
  let n := addressWidth src
  let d := digits wide src
  let answer := localWidth n+(2^n*d+2^n*d)
  rcases w with (u|u)|u
  · rw [numAddr_input,siteAddress_input,numberedAddress]
    rw [ite_eq_left u.isLt]
  · rw [numAddr_output,siteAddress_output,numberedAddress]
    change _ = if answer+u.val<n then _ else if answer+u.val<answer then _ else _
    have h : n ≤ answer := by
      unfold answer
      rw [← privateWidth]
      exact Nat.le_add_right _ _
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    omega
  · rw [numAddr_work,siteAddress_work,numberedAddress]
    let k := (ShorCRTTruthBank.workChart n d u).val
    change _ = if n+k<n then _ else if n+k<answer then _ else _
    have up : n+k<answer := by
      unfold answer
      rw [← privateWidth]
      exact Nat.add_lt_add_left (ShorCRTTruthBank.workChart n d u).isLt _
    rw [ite_eq_right (by omega),ite_eq_left up]
    simp

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def fixed (q : Query) : Query := .reindex q (N 0)
private def branch (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem fixed_eval (q : Query) (t : Input) (i : ℕ) :
    (fixed q).eval t i = q.eval t 0 := by
  change q.eval t ((N 0).eval t i) = _
  rw [show (N 0).eval t i=0 from smallQuery_eval 0 _ _]

private theorem branch_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (branch a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [branch,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

@[no_expose] def sourceWorkWidth (wide : Bool) : Query :=
  add ShorCRTEqualityCopyEmit.sourceTailWidth (add (cells wide) (cells wide))

theorem sourceWorkWidth_eval (wide : Bool) (src : Source) (i : ℕ) :
    (sourceWorkWidth wide).eval src.tape i =
      ShorCRTTruthBank.workWidth (addressWidth src) (digits wide src) := by
  simp only [sourceWorkWidth,add,Query.eval,Arith.eval,ShorCRTEqualityCopyEmit.sourceTailWidth_eval,cells_eval]
  rfl

private def allWork (wide : Bool) : Query := mul sourceBankSites (sourceWorkWidth wide)
private def workStart (wide : Bool) : Query :=
  let round := allWork false
  let full := add round (allWork true)
  add (sub (fixed sourceNumberedWidth) full) (if wide then round else N 0)

private theorem allWork_eval (wide : Bool) (src : Source) (i : ℕ) :
    (allWork wide).eval src.tape i = selectorWidth wide src := by
  simp only [allWork,mul,Query.eval,Arith.eval,sourceBankSites_eval,sourceWorkWidth_eval]

private theorem workStart_eval (wide : Bool) (src : Source) (i : ℕ) :
    (workStart wide).eval src.tape i = beforeWork wide src := by
  cases wide <;> simp only [workStart,add,sub,Query.eval,Arith.eval,fixed_eval,sourceNumberedWidth_eval,
    allWork_eval,N,smallQuery_eval,ite_true,ite_false,Bool.false_eq_true,beforeWork] <;>
    dsimp [numberedWidth,suffixWidth] <;> omega

private def outputStart (wide : Bool) (site : Query) : Query :=
  if wide then add (add sourceResidueBankWidth (fixed roundWidthQuery))
    (mul (add site (N 1)) (fixed subtotalWidthQuery))
  else add sourceResidueBankWidth (mul site (fixed roundedWidthQuery))

private theorem outputStart_eval (wide : Bool) (src : Source) (site : Query) (i : ℕ) :
    (outputStart wide site).eval src.tape i = beforeOutput wide src (site.eval src.tape i) := by
  cases wide <;> simp only [outputStart,add,mul,N,Query.eval,Arith.eval,fixed_eval,residueNumberedWidth_eval,
    roundWidthQuery_eval,roundedWidthQuery_eval,subtotalWidthQuery_eval,beforeOutput,smallQuery_eval,
    Bool.false_eq_true,ite_true,ite_false]

/-- Recover any relocated selector wire using just raw source dimensions,
site rank and the emitted gate's local wire ordinal. -/
@[no_expose] def port (wide : Bool) (site wire : Query) : Query :=
  let n := ShorCRTEqualityCopyEmit.sourceAddressWidth
  let answer := add compareWidthQuery (add (cells wide) (cells wide))
  branch wire n (add (add factorCount (mul site sourceBankColumns)) wire)
    (branch wire answer (add (add (workStart wide) (mul site (sourceWorkWidth wide))) (sub wire n))
      (add (outputStart wide site) (sub wire answer)))

theorem port_eval (wide : Bool) (src : Source) (site wire : Query) (i : ℕ) :
    (port wide site wire).eval src.tape i =
      numberedAddress wide src (site.eval src.tape i) (wire.eval src.tape i) := by
  simp only [port,branch_eval,add,sub,mul,Query.eval,Arith.eval,ShorCRTEqualityCopyEmit.sourceAddressWidth_eval,
    factorCount_eval,sourceBankColumns_eval,compareWidthQuery_eval,cells_eval,workStart_eval,outputStart_eval,
    sourceWorkWidth_eval,numberedAddress]

theorem port_workspace (wide : Bool) (site wire : Query) :
    ∃ C, ∀ n, (port wide site wire).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(port wide site wire).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorCRTTruthSitePorts
