module

public import DepthReduction.Uniform.TerminalMergeRuntimeOverlayExact
public import DepthReduction.Uniform.TerminalMergeExitSourceExact

/-! # Exact composition on the collected layout

The entry and exit below are the emitted merge exteriors. The middle
has a separate private workspace. Read-only elimination wrappers are a
separate component of the manuscript transcript.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode ExitCompile TransferExecutor Manuscript

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Merge.decRes
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

/-- Place a dense entry on the common data prefix, run the terminal with
fresh work and finish with the exit on its own work register. -/
def collectedCore {A T X : Type} [DecidableEq A] [DecidableEq T] [DecidableEq X]
    (entry : Program A) (mid : Program (A ⊕ T)) (exit : Program (A ⊕ X)) :
    Program (A ⊕ (T ⊕ X)) :=
  parallel entry ([] : Program (T ⊕ X)) ++ onSharedData mid exit

theorem collectedCore_depth {A T X : Type} [DecidableEq A] [DecidableEq T] [DecidableEq X]
    (entry : Program A) (mid : Program (A ⊕ T)) (exit : Program (A ⊕ X)) :
    depth (collectedCore entry mid exit) = depth entry + depth mid + depth exit := by
  simp only [collectedCore,depth,List.length_append]
  change depth (parallel entry ([] : Program (T ⊕ X))) + depth (onSharedData mid exit) = _
  rw [parallel_depth,onSharedData_depth]
  simp [depth,Nat.add_assoc]

theorem collectedCore_action {A T X : Type} [DecidableEq A] [DecidableEq T] [DecidableEq X]
    [Fintype T] [Fintype X] (entry : Program A) (mid : Program (A ⊕ T)) (exit : Program (A ⊕ X))
    (M Z : Ket A → Ket A) (hm : ∀ ψ, run mid (cleanInput ψ) = cleanInput (M ψ))
    (hz : ∀ ψ, run exit (cleanInput ψ) = cleanInput (Z ψ)) (ψ : Ket A) :
    run (collectedCore entry mid exit) (cleanInput ψ) = cleanInput (Z (M (run entry ψ))) := by
  rw [collectedCore,run_append,logical_action,onSharedData_exact mid exit M Z hm hz]

/-- Consume the actual six-clock and 22-clock source writers on their shared
chart. Any exact terminal on this chart can use a separate zeroed suffix. -/
theorem ordinaryCollectedCore_of_fits (C E k : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (valid : k ≤ ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 + 1)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits (ordinaryMergeRoundCount.eval root 0) (paddingSize C E root.length) root)
    {T : Type} [Fintype T] [DecidableEq T]
    (mid : Program (OrdinaryEntryAmbient p ord k ⊕ T))
    (M : Ket (OrdinaryEntryAmbient p ord k) → Ket (OrdinaryEntryAmbient p ord k))
    (hm : ∀ ψ, run mid (cleanInput ψ) = cleanInput (M ψ)) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let tick := ordinaryOverlayTick C E k root
    let w := ordinaryCollectedDenseWidth p ord k
    let chart := ordinaryDenseCollectedChart p ord k
    let ops := ordinaryPreparationSet p ord k
    ∃ (m : ℕ) (entryBytes exitBytes : List Bool) (last : RuntimeEntryOverlay.Control)
      (entry : Program (Fin w)) (exit : Program (Fin (LinearExitCircuit.width w+m))),
      let place := (sourceFrame w m).symm.toEmbedding.trans
        (chart.sumMap (Function.Embedding.refl (SourceWork w m)))
      let q := collectedCore (A := OrdinaryEntryAmbient p ord k) (entry.map (Layer.rename chart)) mid (exit.map (Layer.rename place))
      Runs tick (.ready .start) entryBytes (.ready last) ∧ tick (.ready last) = none ∧
      read entryBytes = some ⟨_,entry⟩ ∧ ExitBytes.complete (ExitBytes.ordinaryWriter C E j k root) exitBytes ∧
      read exitBytes = some ⟨_,exit⟩ ∧ depth q = 6 + depth mid + 22 ∧
      LinearExitCircuit.width w+m ≤ 2*w+(1+w)*w^2 ∧
      ∀ ξ, run q (cleanInput ξ) = cleanInput
        (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k))
          (M (run (collectedEntryProduct ops n (ordinaryCollectedRoundOrigins p ord k)
            (batchResourceTransfer ops n)) ξ))) := by
  intro root j tick w chart ops
  obtain ⟨entryBytes,last,entry,trace,halt,parsed,ed,ea⟩ := ordinaryRuntimeOverlay_exact_of_fits p ord C E k valid fits
  obtain ⟨m,exitBytes,exit,xt,xp,xd,xw,xa⟩ := ordinaryExitSource_exact_of_fits C E k p ord valid fits
  refine ⟨m,entryBytes,exitBytes,last,entry,exit,trace,halt,parsed,xt,xp,?_,xw,?_⟩
  · rw [collectedCore_depth]
    simpa only [depth,List.length_map] using congrArg₂ (fun d c => d + depth mid + c) ed xd
  · intro ξ
    rw [collectedCore_action _ _ _ M _ hm xa,ea]

end
end DepthReduction.Uniform.TerminalMergeReceiver
