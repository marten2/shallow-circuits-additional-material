module

public import DepthReduction.Uniform.ShorResidueSiteDimensions
public import DepthReduction.Uniform.ShorCountTreeLeafQuery

/-! # Source-derived leaf and weighted-scatter port ordinals -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open ShorUniform ShorCountTree ShorWideCorrectionTape ShorProductCandidateTape TerminalSeedSerialize

/-- Turn an occurrence ordinal on the original source into its exact
physical leaf ordinal in the padded balanced count tree. -/
def sourcePaddedLeafAt (rank : Query) : Query :=
  let request := Query.arithAt .add (.arithAt .mul
      (.arithAt .add sourcePaddedLeaves (smallConstant 2)) sourceSiteHeight) rank
  .reindex (.pullback leafAddressAt sourcePaddedLeaves (blankLength sourcePaddedLeaves).bitQuery) request

theorem sourcePaddedLeafAt_eval (src : Source) (rank : Query) (i : ℕ)
    (room : rank.eval src.tape i < size (siteHeight src)) :
    (sourcePaddedLeafAt rank).eval src.tape i = inputIndex (siteHeight src) (rank.eval src.tape i) := by
  let t := (blankLength sourcePaddedLeaves).output src.tape
  have n : t.length = size (siteHeight src) := sourcePaddedLeaves_eval src 0
  change leafAddressAt.eval t ((sourcePaddedLeaves.eval src.tape i + (smallConstant 2).eval src.tape i) *
      sourceSiteHeight.eval src.tape i + rank.eval src.tape i) = _
  rw [sourcePaddedLeaves_eval,smallConstant_eval _ _ _ (by decide),sourceSiteHeight_eval,← n]
  exact leafAddressAt_eval t _ _ (n.trans (size_pow _)) (room.trans_le (size_pow _).le)

theorem sourcePaddedLeafAt_workspace (rank : Query) :
    ∃ C, ∀ n, (sourcePaddedLeafAt rank).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(sourcePaddedLeafAt rank).workspaceBits_le⟩

/-- The gate numbering keeps all logical wires first, followed by
the counted tree and the two row-major incidence banks. -/
noncomputable def siteFrameNumbering (src : Source) :
    SiteFrame src ≃ Fin ((src.exponentWidth+lookupColumns src)+
      (physicalWidth (siteHeight src)+(lookupCells src+lookupCells src))) :=
  (Equiv.sumCongr finSumFinEquiv ((Equiv.sumCongr (numbering (siteHeight src)) finSumFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

theorem siteScatterPorts_numberedSource (src : Source) (j : Fin src.exponentWidth) :
    (siteFrameNumbering src (siteScatterPorts src (.inl j))).val = j.val := rfl

theorem siteScatterPorts_numberedLeaf (src : Source) (j : Fin (siteOccurrences src)) :
    (siteFrameNumbering src (siteScatterPorts src (.inr j))).val =
      src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) j.val := by
  change src.exponentWidth+lookupColumns src+
    (numbering (siteHeight src) (inputWire (siteHeight src) (Fin.castLE (paddedHeight_fits _) j))).val = _
  rw [numbering_input]
  rfl

/-- Relabel the ordinal of any weighted-scatter wire to the balanced
count frame. In particular the fanout targets are tree leaves, while
the exponent-control ordinals are preserved. -/
def sourceScatterPortAt (wire : Query) : Query :=
  let col := Query.arithAt .add (.reindex sourceCRTBound (smallConstant 0)) (smallConstant 1)
  let leaf := sourcePaddedLeafAt (.arithAt .sub wire factorCount)
  chooseQuery (lessQuery wire factorCount) wire
    (.arithAt .add (.arithAt .add factorCount col) leaf)

theorem sourceScatterPortAt_eval (src : Source) (wire : Query) (i : ℕ)
    (room : wire.eval src.tape i < copyWidth src) :
    (sourceScatterPortAt wire).eval src.tape i =
      (siteFrameNumbering src (siteScatterPorts src ((finSumFinEquiv :
        Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src)).symm
          ⟨wire.eval src.tape i,room⟩))).val := by
  let j := wire.eval src.tape i
  have bit : (lessQuery wire factorCount).eval src.tape i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [sourceScatterPortAt,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval,factorCount_eval]
  by_cases old : j < src.exponentWidth
  · have eq : ((finSumFinEquiv : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src)).symm
        ⟨j,room⟩) = .inl ⟨j,old⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    change (if (decide (j < src.exponentWidth)).toNat = 1 then j else _) = _
    rw [ite_eq_left (by simp [old]),eq,siteScatterPorts_numberedSource]
  · have leaf : j-src.exponentWidth < siteOccurrences src := by
      change j < src.exponentWidth+siteOccurrences src at room
      omega
    have eq : ((finSumFinEquiv : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src)).symm
        ⟨j,room⟩) = .inr ⟨j-src.exponentWidth,leaf⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change j = src.exponentWidth+(j-src.exponentWidth)
      omega
    have pad : (.arithAt .sub wire factorCount : Query).eval src.tape i < size (siteHeight src) := by
      change j - factorCount.eval src.tape i < _
      rw [factorCount_eval]
      exact leaf.trans_le (paddedHeight_fits _)
    change (if (decide (j < src.exponentWidth)).toNat = 1 then j else
      factorCount.eval src.tape i+
        (sourceCRTBound.eval src.tape ((smallConstant 0).eval src.tape i)+(smallConstant 1).eval src.tape i)+
          (sourcePaddedLeafAt (.arithAt .sub wire factorCount)).eval src.tape i) = _
    rw [eq,siteScatterPorts_numberedLeaf,ite_eq_right (by simp [old])]
    rw [sourcePaddedLeafAt_eval _ _ _ pad,factorCount_eval,smallConstant_eval _ _ _ (by decide),
      smallConstant_eval _ _ _ (by decide),sourceCRTBound_eval]
    change _ + inputIndex _ (j-factorCount.eval src.tape i) = _
    rw [factorCount_eval]
    rfl

theorem sourceScatterPortAt_workspace (wire : Query) :
    ∃ C, ∀ n, (sourceScatterPortAt wire).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(sourceScatterPortAt wire).workspaceBits_le⟩

end DepthReduction.Uniform.ShorResidueSource
