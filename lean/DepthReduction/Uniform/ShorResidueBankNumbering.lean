module

public import DepthReduction.Uniform.ShorResidueSiteLeafAddress

/-! # Row-major numbering for the physical CRT residue bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open ShorUniform ShorCountTree ShorWideCorrectionTape ShorProductCandidateTape TerminalSeedSerialize
open Exact.ShorModExp

noncomputable section

abbrev sitePrivateWidth (src : Source) : ℕ :=
  physicalWidth (siteHeight src)+(lookupCells src+lookupCells src)

abbrev residueNumberedWidth (src : Source) : ℕ :=
  (src.exponentWidth+oddBankSize src.crtBound*lookupColumns src)+
    (oddBankSize src.crtBound*src.exponentWidth+
      oddBankSize src.crtBound*sitePrivateWidth src)

noncomputable def sitePrivateNumbering (src : Source) : SitePrivate src ≃ Fin (sitePrivateWidth src) :=
  (Equiv.sumCongr (numbering (siteHeight src)) finSumFinEquiv).trans finSumFinEquiv

/-- Exponent, sorted row-major residues, exponent copies, and site
private blocks, in that physical order. -/
noncomputable def residueBankNumbering (src : Source) : BankFrame src ≃ Fin (residueNumberedWidth src) :=
  let logical := (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let work := ((Equiv.prodCongr (Equiv.refl _) (sitePrivateNumbering src)).trans finProdFinEquiv)
  let privateChart := (Equiv.sumCongr finProdFinEquiv work).trans finSumFinEquiv
  (Equiv.sumCongr logical privateChart).trans finSumFinEquiv

theorem residueNumberedWidth_eval (src : Source) (i : ℕ) :
    sourceResidueBankWidth.eval src.tape i = residueNumberedWidth src := by
  rw [sourceResidueBankWidth_eval]
  simpa using Fintype.card_congr (residueBankNumbering src)

theorem residueBankNumbering_exp (src : Source) (q : Fin src.exponentWidth) :
    (residueBankNumbering src (.inl (.inl q))).val = q.val := rfl

theorem residueBankNumbering_output (src : Source) (j : SiteIndex src) (q : Fin (lookupColumns src)) :
    (residueBankNumbering src (.inl (.inr (j,q)))).val = src.exponentWidth+j.val*lookupColumns src+q.val := by
  change src.exponentWidth+(q.val+lookupColumns src*j.val) = _
  rw [Nat.mul_comm]
  omega

theorem residueBankNumbering_copy (src : Source) (j : SiteIndex src) (q : Fin src.exponentWidth) :
    (residueBankNumbering src (.inr (.inl (j,q)))).val =
      src.exponentWidth+oddBankSize src.crtBound*lookupColumns src+j.val*src.exponentWidth+q.val := by
  change src.exponentWidth+oddBankSize src.crtBound*lookupColumns src+(q.val+src.exponentWidth*j.val) = _
  rw [Nat.mul_comm src.exponentWidth j.val]
  omega

theorem residueBankNumbering_private (src : Source) (j : SiteIndex src) (q : SitePrivate src) :
    (residueBankNumbering src (.inr (.inr (j,q)))).val =
      src.exponentWidth+oddBankSize src.crtBound*lookupColumns src+oddBankSize src.crtBound*src.exponentWidth+
        j.val*sitePrivateWidth src+(sitePrivateNumbering src q).val := by
  change src.exponentWidth+oddBankSize src.crtBound*lookupColumns src+
    (oddBankSize src.crtBound*src.exponentWidth+
      ((sitePrivateNumbering src q).val+sitePrivateWidth src*j.val)) = _
  rw [Nat.mul_comm (sitePrivateWidth src) j.val]
  omega

/-- The arithmetic placement used by all source site clocks. -/
def siteBankAddress (src : Source) (site wire : ℕ) : ℕ :=
  let m := src.exponentWidth
  let cols := lookupColumns src
  let sites := oddBankSize src.crtBound
  if wire < m then m+sites*cols+site*m+wire
  else if wire < m+cols then m+site*cols+(wire-m)
  else m+sites*cols+sites*m+site*sitePrivateWidth src+(wire-(m+cols))

theorem siteBankAddress_number (src : Source) (j : SiteIndex src) (q : SiteFrame src) :
    (residueBankNumbering src (bankPlace src ⟨j,q⟩)).val =
      siteBankAddress src j.val (siteFrameNumbering src q).val := by
  rcases q with (a|a)|a
  · rw [show bankPlace src ⟨j,.inl (.inl a)⟩ = .inr (.inl (j,a)) from rfl,
      residueBankNumbering_copy]
    change _ = siteBankAddress src j.val a.val
    simp [siteBankAddress,a.isLt]
  · rw [show bankPlace src ⟨j,.inl (.inr a)⟩ = .inl (.inr (j,a)) from rfl,
      residueBankNumbering_output]
    change _ = siteBankAddress src j.val (src.exponentWidth+a.val)
    simp [siteBankAddress,a.isLt]
  · rw [show bankPlace src ⟨j,.inr a⟩ = .inr (.inr (j,a)) from rfl,
      residueBankNumbering_private]
    change _ = siteBankAddress src j.val
      (src.exponentWidth+lookupColumns src+(sitePrivateNumbering src a).val)
    simp [siteBankAddress,show ¬ src.exponentWidth+lookupColumns src+(sitePrivateNumbering src a).val <
      src.exponentWidth by omega]

private def k := smallConstant
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul

/-- Bounded site count and row stride, recomputed from the original tape. -/
@[no_expose] def sourceBankSites : Query := .reindex sourceCRTCount (k 0)
@[no_expose] def sourceBankColumns : Query := add (.reindex sourceCRTBound (k 0)) (k 1)
@[no_expose] def sourceBankSiteWork : Query :=
  let cells := mul (add sourceOccurrenceCount (k 1)) sourceBankColumns
  add sourceSiteTreeWidth (add cells cells)

theorem sourceBankSites_eval (src : Source) (i : ℕ) :
    sourceBankSites.eval src.tape i = oddBankSize src.crtBound := by
  simp [sourceBankSites,k,Query.eval,smallConstant_eval _ _ _ (by decide : 0 < 32),sourceCRTCount_eval]

theorem sourceBankColumns_eval (src : Source) (i : ℕ) :
    sourceBankColumns.eval src.tape i = lookupColumns src := by
  simp [sourceBankColumns,k,add,Query.eval,Arith.eval,smallConstant_eval _ _ _ (by decide : 0 < 32),
    smallConstant_eval _ _ _ (by decide : 1 < 32),sourceCRTBound_eval,lookupColumns]

theorem sourceBankSiteWork_eval (src : Source) (i : ℕ) :
    sourceBankSiteWork.eval src.tape i = sitePrivateWidth src := by
  change sourceSiteTreeWidth.eval src.tape i+
    ((sourceOccurrenceCount.eval src.tape i + (k 1).eval src.tape i)*sourceBankColumns.eval src.tape i+
      (sourceOccurrenceCount.eval src.tape i + (k 1).eval src.tape i)*sourceBankColumns.eval src.tape i) = _
  rw [sourceSiteTreeWidth_eval,sourceOccurrenceCount_eval,show (k 1).eval src.tape i = 1 from smallConstant_eval _ _ _ (by decide),
    sourceBankColumns_eval]
  rfl

private theorem choose_lt (a b yes no : Query) (t : Input) (i : ℕ) :
    (chooseQuery (lessQuery a b) yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

/-- Read any named site wire directly in the global row-major bank chart. -/
@[no_expose] def sourceSiteBankAddress (site wire : Query) : Query :=
  let m := factorCount
  let c := sourceBankColumns
  let s := sourceBankSites
  let outputs := add m (mul s c)
  let copies := add outputs (mul s m)
  let logical := add m c
  chooseQuery (lessQuery wire m) (add (add outputs (mul site m)) wire)
    (chooseQuery (lessQuery wire logical) (add (add m (mul site c)) (sub wire m))
      (add (add copies (mul site sourceBankSiteWork)) (sub wire logical)))

theorem sourceSiteBankAddress_eval (src : Source) (site wire : Query) (i : ℕ) :
    (sourceSiteBankAddress site wire).eval src.tape i =
      siteBankAddress src (site.eval src.tape i) (wire.eval src.tape i) := by
  simp only [sourceSiteBankAddress,choose_lt,add,sub,mul,Query.eval,Arith.eval,sourceBankSites_eval,
    sourceBankColumns_eval,sourceBankSiteWork_eval,factorCount_eval,siteBankAddress]

theorem sourceSiteBankAddress_workspace (site wire : Query) :
    ∃ C, ∀ n, (sourceSiteBankAddress site wire).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(sourceSiteBankAddress site wire).workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorResidueSource
