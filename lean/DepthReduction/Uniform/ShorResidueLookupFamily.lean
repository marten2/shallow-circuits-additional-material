module

public import DepthReduction.Uniform.ShorResidueLookupDecode
public import DepthReduction.Uniform.ShorIntervalTreeFrame
public import DepthReduction.Uniform.ShorResidueBankScatterPlacement

/-! # Lookup serializers on the common parallel site layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit ShorUniform Exact.ShorModExp ShorIntervalTreeClock

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The individual residue-site programs are placed on precisely the
same numbered bank used by the source gate queries. -/
def residueSiteFamily (src : Source) (p : SiteIndex src → Program (SiteFrame src)) :
    Program (Fin (residueNumberedWidth src)) :=
  FamilyPreparation.program (fun _ => SiteFrame src)
    ((bankPlace src).trans (residueBankNumbering src).toEmbedding)
    (List.finRange _) (List.nodup_finRange _) p

private theorem siteIndex_pos (src : Source) : 0 < oddBankSize src.crtBound := by
  have K : 3 ≤ src.crtBound := by unfold Source.crtBound; omega
  exact Fintype.card_pos_iff.mpr ⟨⟨3,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨K,by decide⟩⟩⟩⟩

private theorem parallel_length {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) : (parallel p q).length = max p.length q.length :=
  parallel_depth p q

private theorem residueSiteFamily_length (src : Source) (p : SiteIndex src → Program (SiteFrame src))
    (d : ℕ) (fits : ∀ i, (p i).length = d) : (residueSiteFamily src p).length = d := by
  classical
  have lower (is : List (SiteIndex src)) (ne : is ≠ []) :
      d ≤ depth (FamilyPreparation.runTogether (fun _ => SiteFrame src) p is) := by
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [FamilyPreparation.runTogether,parallel_depth]
      change d ≤ max (p i).length _
      rw [fits]
      exact le_max_left ..
  have ne : List.finRange (oddBankSize src.crtBound) ≠ [] := by
    intro eq
    have := congrArg List.length eq
    simp at this
    have p := siteIndex_pos src
    omega
  unfold residueSiteFamily FamilyPreparation.program
  rw [List.length_map]
  rw [parallel_length,List.length_nil,max_zero]
  exact le_antisymm (FamilyPreparation.runTogether_depth _ _ _ _ (fun i _ => (fits i).le)) (lower _ ne)

private theorem residueSiteFamily_gates (src : Source) (p : SiteIndex src → Program (SiteFrame src)) (k : ℕ) :
    gates (residueSiteFamily src p) k =
      (List.finRange _).flatMap (fun i => (gates (p i) k).map (Gate.rename (bankSitePorts src i))) := by
  rw [residueSiteFamily,family_gates]
  rfl

private theorem siteLookupPlaced_eq (src : Source) (i : SiteIndex src) :
    siteLookupPlaced src i = (siteLookup src i).map (Layer.rename (bankSitePorts src i)) := by
  rw [siteLookupPlaced,siteLookup,Manuscript.Pair.placeProg_eq,List.map_map]
  apply List.map_congr_left
  intro l _
  exact (Manuscript.Pair.layer_rename_rename ..).symm

/-- Exact program equality of the five emitted lookup clocks and the
typed parallel programs with checked local lookup semantics. -/
theorem bankLookupProgram_family (src : Source) :
    bankLookupProgram src = residueSiteFamily src (siteLookup src) := by
  have al : (bankLookupProgram src).length = 5 := List.length_ofFn
  have bl : (residueSiteFamily src (siteLookup src)).length = 5 :=
    residueSiteFamily_length src _ 5 (siteLookup_depth src)
  apply List.ext_getElem (al.trans bl.symm)
  intro j aj bj
  let tick : Fin 5 := ⟨j,al ▸ aj⟩
  apply Manuscript.Pair.layer_eq_of_gates
  have left : (bankLookupProgram src)[j] = bankLookupLayer src tick := List.getElem_ofFn ..
  have right : (residueSiteFamily src (siteLookup src))[j].gates =
      gates (residueSiteFamily src (siteLookup src)) j := by
    simp only [gates,List.getElem?_eq_getElem bj,Option.getD_some]
  rw [left,right,bankLookupLayer_gates,residueSiteFamily_gates]
  apply List.flatMap_congr
  intro i _
  have pos : j < (siteLookup src i).length := by
    change j < depth (siteLookup src i)
    rw [siteLookup_depth]
    exact tick.isLt
  simp only [siteLookupPlaced_eq,List.getElem_map,Layer.rename,gates]
  rw [List.getElem?_eq_getElem pos,Option.getD_some]

/-- The emitted one-tick flag broadcast is the parallel schedule of the
locally verified flag onset/erase action. -/
theorem bankFlagBroadcastLayer_family (src : Source) :
    [bankFlagBroadcastLayer src] = residueSiteFamily src (fun _ => [orderedSiteFlagLayer src]) := by
  have bl := residueSiteFamily_length src (fun _ => [orderedSiteFlagLayer src]) 1 (fun _ => rfl)
  have len : [bankFlagBroadcastLayer src].length = (residueSiteFamily src (fun _ => [orderedSiteFlagLayer src])).length := bl.symm
  apply List.ext_getElem len
  intro j aj bj
  have jz : j = 0 := by simpa using aj
  subst j
  apply Manuscript.Pair.layer_eq_of_gates
  have right : (residueSiteFamily src (fun _ => [orderedSiteFlagLayer src]))[0].gates =
      gates (residueSiteFamily src (fun _ => [orderedSiteFlagLayer src])) 0 := by
    simp only [gates,List.getElem?_eq_getElem bj,Option.getD_some]
  rw [List.getElem_cons_zero,right,bankFlagBroadcastLayer_gates,residueSiteFamily_gates]
  rfl

/-- The scatter layer in the parser is the common placement of the
actual site scatter clocks, with the same gate order at every site. -/
theorem bankScatterLayer_family (src : Source) :
    [bankScatterLayer src] = residueSiteFamily src (siteScatter src) := by
  have bl := residueSiteFamily_length src (siteScatter src) 1 (siteScatter_depth src)
  have len : [bankScatterLayer src].length = (residueSiteFamily src (siteScatter src)).length := bl.symm
  apply List.ext_getElem len
  intro j aj bj
  have jz : j = 0 := by simpa using aj
  subst j
  apply Manuscript.Pair.layer_eq_of_gates
  have right : (residueSiteFamily src (siteScatter src))[0].gates =
      gates (residueSiteFamily src (siteScatter src)) 0 := by
    simp only [gates,List.getElem?_eq_getElem bj,Option.getD_some]
  rw [List.getElem_cons_zero,right,bankScatterLayer_gates,residueSiteFamily_gates]
  apply List.flatMap_congr
  intro i _
  simp only [siteScatter,Manuscript.Pair.placeProg_eq,List.map_cons,List.map_nil,
    gates,List.getElem?_cons_zero,Option.getD_some]
  change _ = (((siteScatterClock src i).rename _).rename (bankSitePorts src i)).gates
  rw [Manuscript.Pair.layer_rename_rename,bankScatterPlace_eq]
  rfl

end
end DepthReduction.Uniform.ShorResidueSource
