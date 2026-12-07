module

public import DepthReduction.Uniform.TerminalMergeSingleSector
public import DepthReduction.Uniform.TerminalMergeCollectedSeedLift

/-! # Exact source action through one collected merge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten ExitCompile TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
attribute [local instance] Merge.decRes

theorem ordinarySingleRoundSource_action {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (ψ : Ket (Fin n)) :
    let i : Fin 1 := 0
    let a := ordinaryRoundOriginOperand p ord 0
    let h := (ordinaryRoundOriginStep p ord 0).permutation
    let g := selectedReceiverGadget a.state h
    let η := (g.physical (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).records
    let ops := ordinaryPreparationSet p ord 1
    let pre := collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord 1) (batchResourceTransfer ops n)
    let exit := (ordinaryExitChronology 1).flatMap (ordinaryPlacedExit p ord 1)
    run (ordinaryCollectedSeedExit p ord 1) (run exit (ordinaryParentNamedAction p ord 1 i
      (run pre (run (ordinaryCollectedSeedEntrance p ord 1) (ordinaryCollectedPrepared p ord 1 ψ))))) =
      ordinarySingleSector p ord (relabel (ordinarySeedPhysicalLayout p ord)
        (tensor (run p ψ) (ordinaryCollectedSeedPass p ord).transcript)) η := by
  intro i a h g η ops pre exit
  let ξ := run (ordinaryCollectedSeedEntrance p ord 1) (ordinaryCollectedPrepared p ord 1 ψ)
  have he := (collectedEntryProduct_exact ops n (ordinaryCollectedRoundOrigins p ord 1)
    (batchResourceTransfer ops n) (fun _ => rfl)).2 ξ
  have one : List.finRange 1 = [i] := rfl
  simp only [one,List.flatMap_cons,List.flatMap_nil,List.append_nil,run_append] at he
  rw [he]
  simp only [exit,ordinaryExitChronology,one,List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  dsimp only [ξ]
  change run ((ordinaryCollectedSeedLeave p ord).map _) (run (ordinaryPlacedExit p ord 1 i) (ordinaryParentNamedAction p ord 1 i (run (collectedEntryProgram ops n i (ordinaryCollectedRoundOrigins p ord 1 i)) (run (ordinaryCollectedTransfer p ord 1) (run ((ordinaryCollectedSeedEnter p ord).map (Layer.rename (ordinaryCollectedSeedFrame p ord 1))) _))))) = _
  rw [ordinarySingleSeedTransfer_commute p ord (ordinaryCollectedSeedEnter p ord),
    ordinarySingleSector_prepared,ordinarySingleSector_seedRun,
    ordinarySingleSector_round p ord _ (ordinarySeedFirstOld p ord (k:=1) (by decide))
      (ordinarySeedFirstOld_ambient p ord (k:=1) (by decide)),
    ordinarySeedFirstOld_action,ordinarySingleSector_seedRun,ordinaryCollectedSeedPhysical_action]

end
end DepthReduction.Uniform.TerminalMergeReceiver
