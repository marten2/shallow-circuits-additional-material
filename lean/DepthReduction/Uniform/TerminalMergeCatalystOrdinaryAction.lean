module

public import DepthReduction.Uniform.TerminalMergeCatalystOrdinary
public import DepthReduction.Uniform.TerminalMergeCatalystNativeAction

/-! # Exact clean catalyst preparation from the original ordinary encoding -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The actual native output prepares every required catalyst, with exact
phase and clean private workspace in the presence of arbitrary spectators. -/
theorem ordinaryCanonicalCatalystProgram_exact {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let old := fun a : s.chain.Register => ordinaryBodyName p a.val
    let oldInj := (ordinaryBodyName_injective p).comp Subtype.val_injective
    let cap := (graphKeyLimitQuery 4).eval (ordinaryBodyOperand.output t) 0
    let sites := catalystSiteRoster old cap
    let nd := catalystSiteRoster_nodup old oldInj cap
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let order := factorExpandedBanks_perm h
      let place := canonicalSiteFamilyPlace s h rows order old oldInj
      let layout := FamilyPreparation.layout CanonicalSiteWires place sites nd
      let program := canonicalCatalystNativeProgram 4 s h rows order old oldInj cap
      read (ordinaryCanonicalCatalystProgram.output t).toList = some ⟨CanonicalMergeWidth s,program⟩ ∧
      depth program = catDepth 5 ∧
      CanonicalMergeWidth s ≤ CanonicalMergeOldWidth s + Fintype.card (Res s.chain) * canonicalCatalystPrivateWidthBound 4 ∧
      ∀ φ : Ket (FamilyPreparation.Unused CanonicalSiteWires place sites nd),
        run program (relabel layout (tensor (FamilyPreparation.product CanonicalSiteWires canonicalCatalystFamilyInput sites) φ)) =
          relabel layout (tensor (FamilyPreparation.product CanonicalSiteWires canonicalCatalystFamilyOutput sites) φ) := by
  obtain ⟨bs,h,readable,covers⟩ := ordinaryCanonicalCatalystProgram_read p ordinary
  let s := ordinaryBodyState p
  let t := Input.ofList (encode p).bits
  let old := fun a : s.chain.Register => ordinaryBodyName p a.val
  let oldInj : Function.Injective old := (ordinaryBodyName_injective p).comp Subtype.val_injective
  let cap := (graphKeyLimitQuery 4).eval (ordinaryBodyOperand.output t) 0
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  have degree : DegreeLE s.chain 4 := ordinaryEliminated_degree p ordinary
  refine ⟨bs,h,readable,canonicalCatalystNativeProgram_depth 4 s h rows order old oldInj cap,?_,?_⟩
  · exact (canonicalCatalystFamilyWidth s 4 degree).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (canonicalCatalystSites_count_le s.chain)) _)
  · intro φ
    rw [canonicalCatalystNativeProgram_action s h rows order old oldInj 4 cap degree covers]
    exact canonicalCatalystFamilyProgram_exact s h rows order old oldInj cap φ

end

end DepthReduction.Uniform.TerminalMergeReceiver
