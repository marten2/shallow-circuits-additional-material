module

public import DepthReduction.Uniform.ShorCRTTruthSiteAction
public import DepthReduction.Uniform.ShorCRTTruthSitePorts
public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # Synchronized numbered schedule for the emitted CRT sites -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBankSiteAction

open Circuit ShorUniform ShorRawCRTArm ShorCRTNativePipeline
open ShorManySum (sourceArms)
open ShorIntervalTreeClock (gates family_gates)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

abbrev Site (src : Source) := Fin (sourceArms src)
abbrev Local (wide : Bool) (src : Source) :=
  Fin (ShorCRTTruthSiteEmit.width (addressWidth src) (digits wide src))

/-- The unnumbered bank placement from the modular-exponentiation frame. -/
def bankPlacement (wide : Bool) (src : Source) : ShorCRTTruthBank.BankWires wide src ↪ Wires src :=
  ShorCRTTruthSitePorts.bankPorts wide src

private def globalEmbedding (wide : Bool) (src : Source) :
    (Σ _ : Site src, Local wide src) ↪ Fin (numberedWidth src) :=
  ((Equiv.sigmaCongrRight (fun _ => (ShorCRTTruthSiteEmit.chart (addressWidth src) (digits wide src)).symm)).toEmbedding.trans (ShorCRTTruthBank.sitePorts wide src)).trans
    ((bankPlacement wide src).trans (numberedChart src).toEmbedding)

/-- Per-clock gate lists use sorted sites and the exact native site order
within each site on the final numbered circuit. -/
@[no_expose] def numberedProgram (wide : Bool) (src : Source) : Program (Fin (numberedWidth src)) :=
  FamilyPreparation.program (fun _ => Local wide src) (globalEmbedding wide src)
    (List.finRange _) (List.nodup_finRange _) (ShorCRTTruthSiteEmit.program wide src)

theorem numberedProgram_gates (wide : Bool) (src : Source) (i : ℕ) :
    gates (numberedProgram wide src) i = (List.finRange (sourceArms src)).flatMap (fun s =>
      (gates (ShorCRTTruthSiteEmit.program wide src s) i).map
        (Gate.rename (ShorCRTTruthSitePorts.siteEmbedding wide src s))) := by
  rw [numberedProgram,family_gates]
  rfl

abbrev clockCount (src : Source) := 40*ShorCountingReadout.height (addressWidth src)+65

private theorem parallel_length {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) : (parallel p q).length = max p.length q.length := parallel_depth p q

theorem family_length {A B : Type} [DecidableEq A] [DecidableEq B] (src : Source)
    (p : Site src → Program A) (e : (Σ _ : Site src, A) ↪ B) (fit : ∀ s, depth (p s) = clockCount src) :
    (FamilyPreparation.program (fun _ => A) e (List.finRange _) (List.nodup_finRange _) p).length = clockCount src := by
  classical
  have lower (is : List (Site src)) (ne : is ≠ []) : clockCount src ≤
      depth (FamilyPreparation.runTogether (fun _ => A) p is) := by
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [FamilyPreparation.runTogether,parallel_depth,fit]
      exact le_max_left ..
  have ne : List.finRange (sourceArms src) ≠ [] := by
    have K : 3 ≤ src.crtBound := by unfold Source.crtBound; omega
    have pos : 0 < sourceArms src :=
      Fintype.card_pos_iff.mpr ⟨⟨3,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨K,by decide⟩⟩⟩⟩
    intro eq
    have size := congrArg List.length eq
    simp at size
    omega
  unfold FamilyPreparation.program
  rw [List.length_map,parallel_length,List.length_nil,max_zero]
  exact le_antisymm (FamilyPreparation.runTogether_depth _ _ _ _ (fun s _ => (fit s).le)) (lower _ ne)

theorem numberedProgram_depth (wide : Bool) (src : Source) : depth (numberedProgram wide src) = clockCount src := by
  rw [numberedProgram]
  exact family_length src _ _ (ShorCRTTruthSiteEmit.program_depth wide src)

end
end DepthReduction.Uniform.ShorCRTTruthBankSiteAction
