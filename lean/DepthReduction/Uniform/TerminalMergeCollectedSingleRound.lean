module

public import DepthReduction.Uniform.TerminalMergeCollectedTerminalContract

/-! # The source-emitted one-merge core on its supplied-resource sector -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten ExitCompile TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
attribute [local instance] Merge.decRes

/-- All three parsed pieces implement one full merge of the current
chain when its eliminated child is terminal. The test on the transferred
resource is stated slice by slice to permit entangled retained spectators. -/
theorem ordinarySingleMergeCore_of_fits (C E : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root)
    (base : (ordinaryOriginChildChain p ord 0).banks.length ≤ 4) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let i : Fin 1 := 0
    let a := ordinaryRoundOriginOperand p ord 0
    let N := CanonicalMergeOldWidth a.state
    let w := ordinaryCollectedDenseWidth p ord 1
    let ops := ordinaryPreparationSet p ord 1
    let fr := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord 1 i)
    let parent := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord 1 i)
    let chart := ordinaryDenseCollectedChart p ord 1
    let h := (ordinaryRoundOriginStep p ord 0).permutation
    let g := selectedReceiverGadget a.state h
    let η := (g.physical (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).records
    let transfer := (batchResourceTransfer ops n).map (Layer.rename (Function.Embedding.inl :
      Fin (routedPreparationWidth ops n) ↪ OrdinaryEntryAmbient p ord 1))
    ∃ (M : ℕ) (fit : N ≤ M) (P : Program (Fin M)) (m : ℕ) (eb xb : List Bool)
      (last : RuntimeEntryOverlay.Control) (entry : Program (Fin w)) (exit : Program (Fin (LinearExitCircuit.width w+m))),
      let placeM := (writePrefixLayout N M fit).symm.toEmbedding.trans (parent.sumMap (Function.Embedding.refl (Fin (M-N))))
      let placeX := (sourceFrame w m).symm.toEmbedding.trans (chart.sumMap (Function.Embedding.refl (SourceWork w m)))
      let q := collectedCore (A := OrdinaryEntryAmbient p ord 1) (entry.map (Layer.rename chart))
        (P.map (Layer.rename placeM)) (exit.map (Layer.rename placeX))
      Runs (ordinaryOverlayTick C E 1 root) (.ready .start) eb (.ready last) ∧
      ordinaryOverlayTick C E 1 root (.ready last) = none ∧ read eb = some ⟨_,entry⟩ ∧
      read ((rawFramedSuccessorTerminal 12 exteriorOldCount).output a.tape).toList = some ⟨M,P⟩ ∧
      ExitBytes.complete (ExitBytes.ordinaryWriter C E j 1 root) xb ∧ read xb = some ⟨_,exit⟩ ∧
      depth q ≤ 6 + (4*bankDepthBound+3) + 22 ∧ LinearExitCircuit.width w+m ≤ 2*w+(1+w)*w^2 ∧
      ∀ (ξ : Ket (OrdinaryEntryAmbient p ord 1)) (ψ : (OrdinaryEntryAmbient p ord 1 → Bool) → Ket a.state.old.Wire),
        (∀ y, (fun z => run transfer ξ (glue fr z y)) = tensor (ψ y) a.outputResource) →
        run q (cleanInput ξ) = cleanInput (fun y => tensor (execute a.state.steps (ψ y)) η (y ∘ fr)) := by
  intro root j i a N w ops fr parent chart h g η transfer
  obtain ⟨M,fit,P,rp,pd,ma⟩ := ordinaryFramedTerminal_ambient p ord 1 i base
  let placeM := (writePrefixLayout N M fit).symm.toEmbedding.trans (parent.sumMap (Function.Embedding.refl (Fin (M-N))))
  let mid := P.map (Layer.rename placeM)
  obtain ⟨m,eb,xb,last,entry,exit,et,halt,er,xt,xr,dep,width,act⟩ :=
    ordinaryCollectedCore_of_fits C E 1 p ord (by omega) fits mid (ordinaryParentNamedAction p ord 1 i) ma
  refine ⟨M,fit,P,m,eb,xb,last,entry,exit,et,halt,er,rp,xt,xr,?_,width,?_⟩
  · rw [dep]
    have same : depth mid = depth P := by simp only [mid,depth,List.length_map]
    rw [same]
    omega
  · intro ξ ψ ready
    rw [act]
    apply congrArg cleanInput
    have inEq := (collectedEntryProduct_exact ops n (ordinaryCollectedRoundOrigins p ord 1) (batchResourceTransfer ops n)
      (fun _ => rfl)).2 ξ
    have one : List.finRange 1 = [i] := rfl
    simp only [one,List.flatMap_cons,List.flatMap_nil,List.append_nil,run_append] at inEq
    rw [inEq]
    simp only [ordinaryExitChronology,one,List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    funext y
    exact ordinarySelectedRound_transcript p ord 1 i (run transfer ξ) y (ψ y) (ready y)

end
end DepthReduction.Uniform.TerminalMergeReceiver
