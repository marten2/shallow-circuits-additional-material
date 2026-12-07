module

public import DepthReduction.Uniform.TerminalMergeSingleRoundSourceAction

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

/-- The placed parsed entry, framed terminal and exit, together with the
physical seed wrappers and preparation, act on the original input. Both
transcripts are fixed independently of that input. -/
theorem ordinarySingleRoundPhysical_of_fits (C E : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root)
    (base : (ordinaryOriginChildChain p ord 0).banks.length ≤ 4) :
    let a := ordinaryRoundOriginOperand p ord 0
    let N := CanonicalMergeOldWidth a.state
    let w := ordinaryCollectedDenseWidth p ord 1
    let h := (ordinaryRoundOriginStep p ord 0).permutation
    let η := ((selectedReceiverGadget a.state h).physical
      (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).records
    ∃ (M m : ℕ) (q : Program (OrdinaryEntryAmbient p ord 1 ⊕ (Fin (M-N) ⊕ SourceWork w m))),
      LinearExitCircuit.width w+m ≤ 2*w+(1+w)*w^2 ∧
      depth q ≤ collectedPreparationDepth + 8 + (6 + (4*bankDepthBound+3) + 22) + 9 ∧
      ∀ ψ : Ket (Fin n), run q (cleanInput (relabel (ordinaryCollectedInitLayout p ord 1) (cleanInput ψ))) =
        cleanInput (ordinarySingleSector p ord (relabel (ordinarySeedPhysicalLayout p ord)
          (tensor (run p ψ) (ordinaryCollectedSeedPass p ord).transcript)) η) := by
  intro a N w h η
  let i : Fin 1 := 0
  let ops := ordinaryPreparationSet p ord 1
  let parent := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord 1 i)
  obtain ⟨M,fit,P,_,pd,ma⟩ := ordinaryFramedTerminal_ambient p ord 1 i base
  let placeM := (writePrefixLayout N M fit).symm.toEmbedding.trans (parent.sumMap (Function.Embedding.refl (Fin (M-N))))
  let mid := P.map (Layer.rename placeM)
  obtain ⟨m,_,_,_,entry,exit,_,_,_,_,_,dep,width,act⟩ :=
    ordinaryCollectedCore_of_fits C E 1 p ord (by omega) fits mid (ordinaryParentNamedAction p ord 1 i) ma
  let chart := ordinaryDenseCollectedChart p ord 1
  let placeX := (sourceFrame w m).symm.toEmbedding.trans (chart.sumMap (Function.Embedding.refl (SourceWork w m)))
  let core := collectedCore (A := OrdinaryEntryAmbient p ord 1) (entry.map (Layer.rename chart)) mid (exit.map (Layer.rename placeX))
  let pre := ordinaryCollectedPreparation p ord 1 ++ ordinaryCollectedSeedEntrance p ord 1
  let post := ordinaryCollectedSeedExit p ord 1
  let idle : Program (Fin (M-N) ⊕ SourceWork w m) := []
  refine ⟨M,m,parallel pre idle ++ core ++ parallel post idle,width,?_,?_⟩
  · have dpre := ordinaryCollectedPreparation_depth p ord 1
    have denter := ordinaryCollectedSeedEntrance_depth p ord 1
    have dpost := ordinaryCollectedSeedExit_depth p ord 1
    have dm : depth mid = depth P := by simp only [mid,depth,List.length_map]
    change depth core = _ at dep
    change depth post ≤ _ at dpost
    simp only [depth,List.length_append] at *
    change (parallel pre idle).length + core.length + (parallel post idle).length ≤ _
    have dp : (parallel pre idle).length = pre.length := by simpa [depth,idle] using parallel_depth pre idle
    have ds : (parallel post idle).length = post.length := by simpa [depth,idle] using parallel_depth post idle
    rw [dp,ds]
    simp only [pre,List.length_append]
    omega
  · intro ψ
    rw [run_append,run_append,logical_action,act,logical_action]
    simp only [pre,post,run_append,ordinaryCollectedPreparation_exact]
    exact congrArg cleanInput (ordinarySingleRoundSource_action p ord ψ)

end
end DepthReduction.Uniform.TerminalMergeReceiver
