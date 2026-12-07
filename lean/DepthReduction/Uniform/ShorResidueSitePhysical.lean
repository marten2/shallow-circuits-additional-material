module

public import DepthReduction.Uniform.ShorResidueSiteReplay
public import DepthReduction.Uniform.ShorResidueLookupLayout

/-! # Phase-one action of the source-side residue replay -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit NativeBank ShorUniform ShorWeightedCopy ShorCountTree Exact.ShorModExp
open Manuscript.Pair (placeProg placeProg_apply)
open ShorParityEmit

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The actual weighted scatter clock is an involution even with dirty
targets and arbitrary entanglement. -/
theorem siteScatter_replay (src : Source) (i : SiteIndex src) (ψ : Ket (SiteFrame src)) :
    run (siteScatter src i) (run (siteScatter src i) ψ) = ψ := by
  let e : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src) := finSumFinEquiv
  have act (φ : Ket (Fin (copyWidth src))) : run [siteScatterClock src i] (run [siteScatterClock src i] φ) = φ := by
    let χ := relabel e.symm φ
    have same : relabel e χ = φ := by
      funext y
      simp [χ,relabel,Function.comp_def]
    have law (χ : Ket (Fin src.exponentWidth ⊕ Fin (siteOccurrences src))) :
        run [siteScatterClock src i] (relabel e χ) =
          relabel e (run [Scatter.layer (siteOrigins src i)] χ) :=
      (Classical.choose_spec (emitSourceScatter_roundtrip src i)).2.2.2 χ
    rw [← same,law,law]
    congr 1
    funext y
    rw [run_singleton,Scatter.layer_act,run_singleton,Scatter.layer_act,Scatter.copy_twice]
  change run (placeProg (e.symm.toEmbedding.trans (siteScatterPorts src)) [siteScatterClock src i])
    (run (placeProg (e.symm.toEmbedding.trans (siteScatterPorts src)) [siteScatterClock src i]) ψ) = ψ
  let port := e.symm.toEmbedding.trans (siteScatterPorts src)
  funext y
  rw [placeProg_apply]
  have cut : (fun x => run (placeProg port [siteScatterClock src i]) ψ
        (Manuscript.Pair.glue port x y)) =
      run [siteScatterClock src i] (fun x => ψ (Manuscript.Pair.glue port x y)) := by
    funext x
    rw [placeProg_apply]
    have sameTest : Manuscript.Pair.glue port x y ∘ port = x := by
      funext a
      exact Manuscript.Pair.glue_e _ _ _ _
    rw [sameTest]
    congr 1
    funext z
    congr 1
    funext q
    by_cases h : q ∈ Set.range port
    · obtain ⟨a,rfl⟩ := h
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
    · rw [Manuscript.Pair.glue_out _ _ _ _ h,Manuscript.Pair.glue_out _ _ _ _ h,
        Manuscript.Pair.glue_out _ _ _ _ h]
  rw [cut,act]
  congr 1
  funext v
  by_cases h : v ∈ Set.range port
  · obtain ⟨q,rfl⟩ := h
    exact Manuscript.Pair.glue_e _ _ _ _
  · exact Manuscript.Pair.glue_out _ _ _ _ h

/-- The local site circuit that occurs in the serialized replica bank,
with exact forward-order clock pairs for the two fanouts. -/
def physicalResidueSite (src : Source) (i : SiteIndex src) : Program (SiteFrame src) :=
  siteScatter src i ++ placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)) ++
    [orderedSiteFlagLayer src] ++ siteLookup src i ++ [orderedSiteFlagLayer src] ++
    placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)) ++ siteScatter src i

theorem physicalResidueSite_basis (src : Source) (i : SiteIndex src)
    (x : Fin src.exponentWidth → Bool) (y : Fin (lookupColumns src) → Bool) :
    run (physicalResidueSite src i) (basis (siteWord x y (fun _ => false) (fun _ => false))) =
      basis (siteWord x (fun j => xor (y j) (residueBit src i x j)) (fun _ => false) (fun _ => false)) := by
  let u := paddedAssignment (siteOccurrencesWord src i x)
  let y' := fun j => xor (y j) (residueBit src i x j)
  have asc : run (placeProg (siteTreePorts src) (emittedCountUp (siteHeight src)))
      (basis (siteWord x y (startWord _ u) (fun _ => false))) =
      basis (siteWord x y (readyWord _ u) (fun _ => false)) := by
    apply residuePlaced_basis
    · exact emittedCountUp_basis _ _
    · intro j off
      rcases j with (j|j)|(j|(j|j))
      · rfl
      · rfl
      · exact False.elim (off ⟨j,rfl⟩)
      · rfl
      · rfl
  have desc : run (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)))
      (basis (siteWord x y' (readyWord _ u) (fun _ => false))) =
      basis (siteWord x y' (startWord _ u) (fun _ => false)) := by
    apply residuePlaced_basis
    · exact emittedCountDown_basis _ _
    · intro j off
      rcases j with (j|j)|(j|(j|j))
      · rfl
      · rfl
      · exact False.elim (off ⟨j,rfl⟩)
      · rfl
      · rfl
  simp only [physicalResidueSite,run_append]
  rw [siteScatter_basis,asc,orderedSiteFlagLayer_forward,siteLookup_basis]
  change run (siteScatter src i) (run (placeProg (siteTreePorts src) (emittedCountDown (siteHeight src)))
    (run [orderedSiteFlagLayer src] (basis (siteWord x y' (readyWord _ u) (siteFlags u))))) = _
  rw [orderedSiteFlagLayer_reverse,desc,← siteScatter_basis,siteScatter_replay]

end

end DepthReduction.Uniform.ShorResidueSource
