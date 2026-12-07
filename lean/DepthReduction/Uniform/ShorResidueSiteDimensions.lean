module

public import DepthReduction.Uniform.ShorResidueBankNative
public import DepthReduction.Uniform.ShorCountTreeAddress
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Numeric frame widths from the Shor source alone -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open ShorUniform ShorCountTree
open ShorWideCorrectionTape ShorProductCandidateTape

set_option backward.isDefEq.respectTransparency false

def sourceOccurrenceCount : Query :=
  let bound : Query := .reindex sourceCRTBound (smallConstant 0)
  .arithAt .mul factorCount (.arithAt .add bound (.arithAt .mul sourceRadix bound))

theorem sourceOccurrenceCount_eval (src : Source) (i : ℕ) :
    sourceOccurrenceCount.eval src.tape i = siteOccurrences src := by
  let bound := sourceCRTBound.eval src.tape ((smallConstant 0).eval src.tape i)
  change factorCount.eval src.tape i * (bound+sourceRadix.eval src.tape i*bound) = _
  have boundEq : bound = src.crtBound := by
    dsimp only [bound]
    rw [smallConstant_eval _ _ _ (by decide),sourceCRTBound_eval]
  rw [factorCount_eval,sourceRadix_eval,boundEq]
  rfl

def sourcePaddedLeaves : Query :=
  let pre := Query.arithAt .sub sourceOccurrenceCount (smallConstant 1)
  .arithAt .div (.pullback (.reindex rowCountPower (smallConstant 0)) pre (blankLength pre).bitQuery) (smallConstant 2)

theorem sourcePaddedLeaves_eval (src : Source) (i : ℕ) :
    sourcePaddedLeaves.eval src.tape i = size (siteHeight src) := by
  let n := siteOccurrences src
  let pre := Query.arithAt .sub sourceOccurrenceCount (smallConstant 1)
  let t := (blankLength pre).output src.tape
  have len : t.length = n-1 := by
    change sourceOccurrenceCount.eval src.tape 0 - (smallConstant 1).eval src.tape 0 = _
    rw [sourceOccurrenceCount_eval,smallConstant_eval _ _ _ (by decide)]
  change rowCountPower.eval t ((smallConstant 0).eval t i) / (smallConstant 2).eval src.tape i = _
  rw [smallConstant_eval _ _ _ (by decide), rowCountPower_eval,len,smallConstant_eval _ _ _ (by decide),pow_succ,Nat.mul_div_left _ (by decide),size_pow]
  by_cases z : n = 0
  · have zz : siteOccurrences src = 0 := z
    simp [z,zz,paddedHeight]
  · have nz : n-1+1 = n := by omega
    rw [nz]
    rfl

def sourceSiteHeight : Query :=
  .arithAt .mul (.arithAt .less (smallConstant 1) sourcePaddedLeaves)
    (.reindex (.pullback ShorCRTBankQuery.maximalExponentQuery sourcePaddedLeaves (blankLength sourcePaddedLeaves).bitQuery)
      (smallConstant 2))

theorem sourceSiteHeight_eval (src : Source) (i : ℕ) :
    sourceSiteHeight.eval src.tape i = siteHeight src := by
  let t := (blankLength sourcePaddedLeaves).output src.tape
  have len : t.length = 2^siteHeight src := by
    change sourcePaddedLeaves.eval src.tape 0 = _
    rw [sourcePaddedLeaves_eval,size_pow]
  have c1 : (smallConstant 1).eval src.tape i = 1 := smallConstant_eval _ _ _ (by decide)
  have c2 : (smallConstant 2).eval src.tape i = 2 := smallConstant_eval _ _ _ (by decide)
  change (if (smallConstant 1).eval src.tape i < sourcePaddedLeaves.eval src.tape i then 1 else 0) *
    ShorCRTBankQuery.maximalExponentQuery.eval t ((smallConstant 2).eval src.tape i) = _
  rw [c1,c2,sourcePaddedLeaves_eval,size_pow]
  by_cases zero : siteHeight src = 0
  · simp [zero]
  · have pos : 1 < 2 ^ siteHeight src := Nat.one_lt_two_pow (by omega)
    rw [ite_eq_left pos,one_mul,ShorCRTBankQuery.maximalExponentQuery_eval _ _ le_rfl (by omega),
      len,Nat.log_pow (by decide : 1 < 2)]

private def heightPosition : Query := .counter ⟨0,2,.set 0 .position⟩

/-- Count-tree work ordinal size from the actual source header and
the bounded CRT occurrence weights. No layout advice is consumed. -/
@[no_expose] def sourceSiteTreeWidth : Query :=
  .reindex
    (.pullback (physicalWidthQuery heightPosition) sourcePaddedLeaves (blankLength sourcePaddedLeaves).bitQuery)
    sourceSiteHeight

theorem sourceSiteTreeWidth_eval (src : Source) (i : ℕ) :
    sourceSiteTreeWidth.eval src.tape i = physicalWidth (siteHeight src) := by
  let t := (blankLength sourcePaddedLeaves).output src.tape
  let h := siteHeight src
  have len : t.length = 2^h := by
    change sourcePaddedLeaves.eval src.tape 0 = _
    rw [sourcePaddedLeaves_eval,size_pow]
  change (physicalWidthQuery heightPosition).eval t (sourceSiteHeight.eval src.tape i) = _
  rw [sourceSiteHeight_eval]
  have cap : h < (t.length+2)^3 := by
    have basic : h < t.length := by rw [len]; exact Nat.lt_two_pow_self
    exact basic.trans_le (le_trans (by omega) (Nat.le_self_pow (by decide) _))
  have p : heightPosition.eval t h = h := Nat.mod_eq_of_lt cap
  rw [physicalWidthQuery_eval _ _ _ (by rw [p,len]; omega),p]

theorem sourceSiteTreeWidth_workspace : ∃ C, ∀ n,
    sourceSiteTreeWidth.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,sourceSiteTreeWidth.workspaceBits_le⟩

/-- Physical width of the complete residue bank, including the
exponent backup for each parallel CRT site and its lookup work. -/
def sourceResidueBankWidth : Query :=
  let atZero := smallConstant 0
  let sites := Query.reindex sourceCRTCount atZero
  let cols := Query.arithAt .add (.reindex sourceCRTBound atZero) (smallConstant 1)
  let cells := Query.arithAt .mul (.arithAt .add sourceOccurrenceCount (smallConstant 1)) cols
  .arithAt .add (.arithAt .add factorCount (.arithAt .mul sites cols))
    (.arithAt .add (.arithAt .mul sites factorCount)
      (.arithAt .mul sites (.arithAt .add sourceSiteTreeWidth (.arithAt .add cells cells))))

theorem sourceResidueBankWidth_eval (src : Source) (i : ℕ) :
    sourceResidueBankWidth.eval src.tape i = Fintype.card (BankFrame src) := by
  let s := sourceCRTCount.eval src.tape ((smallConstant 0).eval src.tape i)
  let c := sourceCRTBound.eval src.tape ((smallConstant 0).eval src.tape i) + (smallConstant 1).eval src.tape i
  let m := (sourceOccurrenceCount.eval src.tape i + (smallConstant 1).eval src.tape i)*c
  change factorCount.eval src.tape i + s*c + (s*factorCount.eval src.tape i +
    s*(sourceSiteTreeWidth.eval src.tape i+(m+m))) = _
  have cs : s = Exact.ShorModExp.oddBankSize src.crtBound := by
    dsimp only [s]
    rw [smallConstant_eval _ _ _ (by decide),sourceCRTCount_eval]
  have cc : c = lookupColumns src := by
    dsimp only [c]
    rw [smallConstant_eval _ _ _ (by decide),smallConstant_eval _ _ _ (by decide),sourceCRTBound_eval]
    rfl
  have cm : m = lookupCells src := by
    dsimp only [m]
    rw [sourceOccurrenceCount_eval,smallConstant_eval _ _ _ (by decide),cc]
    rfl
  have w := Fintype.card_congr (numbering (siteHeight src))
  rw [Fintype.card_fin] at w
  rw [factorCount_eval,cs,cc,cm,sourceSiteTreeWidth_eval,← w]
  have p : Fintype.card (SitePrivate src) = Fintype.card (Wires (siteHeight src)) +
      (lookupCells src+lookupCells src) := by
    rw [Fintype.card_sum]
    congr 1
    simp only [Fintype.card_sum,Fintype.card_fin]
  have l : Fintype.card (BankLogical src) =
      src.exponentWidth+Exact.ShorModExp.oddBankSize src.crtBound*lookupColumns src := by
    rw [Fintype.card_sum]
    simp only [Fintype.card_prod,Fintype.card_fin]
  have r : Fintype.card (BankPrivate src) =
      Exact.ShorModExp.oddBankSize src.crtBound*src.exponentWidth +
        Exact.ShorModExp.oddBankSize src.crtBound*(Fintype.card (Wires (siteHeight src))+
          (lookupCells src+lookupCells src)) := by
    rw [Fintype.card_sum]
    simp only [Fintype.card_prod,Fintype.card_fin,p]
  rw [show Fintype.card (BankFrame src) = Fintype.card (BankLogical src) +
      Fintype.card (BankPrivate src) from Fintype.card_sum,l,r]

theorem sourceResidueBankWidth_workspace :
    ∃ C, ∀ n, sourceResidueBankWidth.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,sourceResidueBankWidth.workspaceBits_le⟩

/-- Recover any short canonical CRT coordinate from the checked sorted
source bank by the inverse bank permutation. -/
theorem residueBankBit_canonical (src : Source) (x : Fin src.exponentWidth → Bool) (b : ℕ)
    (fit : b ≤ lookupColumns src) (i : SiteIndex src) (k : Fin b) :
    residueBankBit src x ((ShorCRTBankRank.sortedPermutation src.crtBound).symm i,Fin.castLE fit k) =
      Exact.ShorModExp.selectedResidueBits src.factor (Exact.ShorModExp.oddBankModulus src.crtBound) b x (i,k) := by
  unfold residueBankBit residueBit Exact.ShorModExp.selectedResidueBits
  simp only [Equiv.apply_symm_apply,Fin.val_castLE]

end DepthReduction.Uniform.ShorResidueSource
