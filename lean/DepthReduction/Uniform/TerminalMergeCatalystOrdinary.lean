module

public import DepthReduction.Uniform.TerminalMergeCatalystRead
public import DepthReduction.Uniform.TerminalMergeOrdinaryBody

/-! # Canonical catalyst preparation directly from an ordinary source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks TerminalOrdinaryElimination SerializedSeedNames

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The ordinary encoding alone supplies the catalyst roster, widths and
physical addresses. The actual arity-four raw merge queries do the work. -/
@[no_expose] def ordinaryCanonicalCatalystProgram : Transducer :=
  (rawCanonicalCatalystProgram 4 (rawExteriorBanks 4) exteriorOldCount retiredWidthQuery
    (.addLengths exteriorOldCount (rawExteriorFreshWidth 4))).comp ordinaryBodyOperand

theorem ordinaryCanonicalCatalystProgram_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let t := Input.ofList (encode p).bits
    let s := ordinaryBodyState p
    let old := fun a : s.chain.Register => ordinaryBodyName p a.val
    let oldInj := (ordinaryBodyName_injective p).comp Subtype.val_injective
    let cap := (graphKeyLimitQuery 4).eval (ordinaryBodyOperand.output t) 0
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      read (ordinaryCanonicalCatalystProgram.output t).toList = some ⟨CanonicalMergeWidth s,
        canonicalCatalystNativeProgram 4 s h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj cap⟩ ∧
      ∀ a : CatalystSite s.chain, a ∈ catalystSiteRoster old cap := by
  let s := ordinaryBodyState p
  let name := ordinaryBodyName p
  let inj := ordinaryBodyName_injective p
  let cuts := emittedEliminatedCuts p
  let source := Input.ofList (encode p).bits
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  let oldInj : Function.Injective old := inj.comp Subtype.val_injective
  have actual : ordinaryBodyOperand.output source = t := ordinaryEliminatedRaw_output p ordinary
  have hd : IsHD s.chain := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly s.chain := orderedEliminated_noReadOnly p
  have degree : DegreeLE s.chain 4 := ordinaryEliminated_degree p ordinary
  have table : CutTable s.chain name cuts := emittedEliminatedCuts_valid p ordinary
  have oldExact : exteriorOldCount.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire := by
    rw [← actual,ordinaryBodyOperand_width p ordinary,show Fintype.card s.spectators.Wire = 0 from Fintype.card_pempty,Nat.add_zero]
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output 4 s.chain name inj cuts table hd hro degree
  have banks : (rawExteriorBanks 4).output t = nestedNameTape
      (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,show (rawMergedBanks 4).output t = _ from symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have fresh := rawExteriorFreshWidth_eval 4 s.chain name inj cuts table hd hro degree h banks
  have base : (Query.addLengths exteriorOldCount (rawExteriorFreshWidth 4)).eval t 0 = CanonicalMergeOldWidth s := by
    change exteriorOldCount.eval t 0 + (rawExteriorFreshWidth 4).eval t 0 = _
    rw [oldExact,fresh]
  refine ⟨bs,h,?_,?_⟩
  · simp only [ordinaryCanonicalCatalystProgram,Transducer.comp_output]
    rw [show ordinaryBodyOperand.output (Input.ofList (encode p).bits) = t from actual]
    exact rawCanonicalCatalystProgram_read 4 (rawExteriorBanks 4) exteriorOldCount retiredWidthQuery _
      s name inj cuts table hd hro degree h _ (factorExpandedBanks_perm h) banks oldExact
      (retiredWidthQuery_eval s.chain name inj cuts table) base
  · intro a
    apply (catalystSiteRoster_mem old oldInj _ a).mpr
    rw [actual]
    exact graphKeyLimitQuery_covers 4 s.chain name cuts hd hro degree 0 (catalystSiteEdge a)

theorem ordinaryCanonicalCatalystProgram_workspace :
    ∃ C, ∀ n, ordinaryCanonicalCatalystProgram.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,ordinaryCanonicalCatalystProgram.workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
