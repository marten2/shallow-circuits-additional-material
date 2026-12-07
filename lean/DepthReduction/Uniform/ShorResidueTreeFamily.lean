module

public import DepthReduction.Uniform.ShorResidueTreePlacement
public import DepthReduction.Uniform.ShorResidueLookupFamily

/-! # The counted residue tree in the full per-site bank layout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit ShorCountTree ShorUniform Exact.ShorModExp ShorIntervalTreeClock
open Manuscript.Pair (gate_rename_rename layer_eq_of_gates placeProg placeProg_eq placeProg_depth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

noncomputable section

/-- Both source-emitted traversals are exactly the checked local replay
programs placed in parallel on the complete residue-site frame. -/
theorem bankTreePass_family (src : Source) (up : Bool) :
    bankTreePass src up = residueSiteFamily src
      (fun _ => placeProg (siteTreePorts src) (localTreePass up (siteHeight src))) := by
  let localPass := localTreePass up (siteHeight src)
  let perSite := fun (_ : SiteIndex src) => placeProg (siteTreePorts src) localPass
  change bankTreePass src up = residueSiteFamily src perSite
  have active : (List.finRange (oddBankSize src.crtBound)) ≠ [] := by
    have nonempty : 0 < oddBankSize src.crtBound := by
      have K : 3 ≤ src.crtBound := by unfold Source.crtBound; omega
      exact Fintype.card_pos_iff.mpr ⟨⟨3,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨K,by decide⟩⟩⟩⟩
    intro eq
    have len := congrArg List.length eq
    simp at len
    omega
  have shape {W : Type} [DecidableEq W] (p : Program W) (is : List (SiteIndex src)) (ne : is ≠ []) :
      depth (FamilyPreparation.runTogether (fun _ => W) (fun _ => p) is) = depth p := by
    cases is with
    | nil => contradiction
    | cons i rest =>
      rw [FamilyPreparation.runTogether,parallel_depth]
      exact max_eq_left (FamilyPreparation.runTogether_depth _ _ _ _ (fun j _ => le_rfl))
  have a : (bankTreePass src up).length = depth localPass := by
    unfold bankTreePass FamilyPreparation.program
    rw [List.length_map]
    change depth _ = _
    rw [parallel_depth]
    exact (Nat.max_zero _).trans (shape _ _ active)
  have b : (residueSiteFamily src perSite).length = depth localPass := by
    unfold residueSiteFamily FamilyPreparation.program
    rw [List.length_map]
    change depth _ = _
    rw [parallel_depth]
    exact (Nat.max_zero _).trans ((shape _ _ active).trans (placeProg_depth _ _))
  apply List.ext_getElem (a.trans b.symm)
  intro j aj bj
  apply layer_eq_of_gates
  have left : (bankTreePass src up)[j].gates = gates (bankTreePass src up) j := by
    simp only [gates,List.getElem?_eq_getElem aj,Option.getD_some]
  have right : (residueSiteFamily src perSite)[j].gates = gates (residueSiteFamily src perSite) j := by
    simp only [gates,List.getElem?_eq_getElem bj,Option.getD_some]
  rw [left,right,bankTreePass_gates,residueSiteFamily,family_gates]
  apply List.flatMap_congr
  intro i _
  change (gates localPass j).map (Gate.rename (portEmbedding (numberedTreeEmbedding src) i)) =
    (gates (placeProg (siteTreePorts src) localPass) j).map (Gate.rename (bankSitePorts src i))
  rw [placeProg_eq,rename_gates,List.map_map]
  apply List.map_congr_left
  intro g _
  rw [Function.comp_apply,gate_rename_rename]
  rfl

end

end DepthReduction.Uniform.ShorResidueSource
