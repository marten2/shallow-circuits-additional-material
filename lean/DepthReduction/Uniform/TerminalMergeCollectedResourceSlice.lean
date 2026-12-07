module

public import DepthReduction.Uniform.TerminalMergeCollectedSingleRound
public import DepthReduction.Uniform.TerminalMergeCollectedCleanup

/-! # The prepared resource on the first collected slice -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open Exact.ParallelKetFamilies TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Merge.decRes

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

def ordinaryTransferredSeed : Ket (ordinaryCollectedOriginExtra p k) :=
  tensor (tensor (run (Relay.prep (ofOrdinary p)) (NativeBank.basis fun _ => false))
      (NativeBank.basis fun _ : OrdinarySeedCopies p => false))
    (NativeBank.basis fun _ : OrdinarySuccessorCopies p k => false)

def ordinaryCollectedTransfer := (batchResourceTransfer (ordinaryPreparationSet p ord k) n).map
  (Layer.rename (Function.Embedding.inl : _ ↪ OrdinaryEntryAmbient p ord k))

/-- The actual transfer moves every prepared resource into its permanent slot
and clears the staging bank. Relay and elimination-copy wires retain their
prepared state. -/
theorem ordinaryTransferredPreparation (ψ : Ket (Fin n)) :
    let ops := ordinaryPreparationSet p ord k
    run (ordinaryCollectedTransfer p ord k) (ordinaryCollectedPrepared p ord k ψ) =
      tensor (relabel (collectedResourceLayout ops n)
        (tensor (tensor ψ (productKet fun i => (ops i).outputResource)) (NativeBank.basis fun _ => false)))
        (ordinaryTransferredSeed p k) := by
  intro ops
  rw [←ordinaryCollectedPreparation_exact,ordinaryCollectedInitLayout_zero,ordinaryCollectedPreparation,
    parallel_run,ordinaryCollectedTransfer,← parallel_nil_eq,parallel_run,run_nil]
  have front := batchPrepareAndRoute_exact ops n ψ
  rw [batchPrepareAndRoute,run_append] at front
  rw [show (run (batchResourceTransfer ops n) (run (ordinaryReadyRounds p ord k) _)) = _
    from (by simpa only [ordinaryReadyRounds,clean_tensor] using front)]
  congr 1
  unfold ordinaryReadySeed ordinaryTransferredSeed
  rw [parallel_run,parallel_run,run_nil,run_nil]

private theorem glue_off_fresh {O R B : Type} (f : O ⊕ R ↪ B) (z : O ⊕ R → Bool)
    (y : B → Bool) (v : B) (off : ∀ r, f (.inr r) ≠ v) :
    glue f z y v = glue f (Sum.elim (z ∘ Sum.inl) (fun _ => false)) y v := by
  by_cases hv : v ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hv
    cases x with
    | inl a => simp [glue_e]
    | inr r => exact (off r rfl).elim
  · rw [glue_out _ _ _ _ hv,glue_out _ _ _ _ hv]

/-- After physical preparation and transfer the slice at any single merge
has exactly the required resource factor. Its old ket can depend on the
other permanent resources, live data and spectator test. -/
theorem ordinaryTransferredPreparation_ready (ψ : Ket (Fin n)) (i : Fin k)
    (y : OrdinaryEntryAmbient p ord k → Bool) :
    let ops := ordinaryPreparationSet p ord k
    let a := ops i
    let fr := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
    ∃ φ : Ket a.state.old.Wire, (fun z => run (ordinaryCollectedTransfer p ord k)
      (ordinaryCollectedPrepared p ord k ψ) (glue fr z y)) = tensor φ a.outputResource := by
  classical
  intro ops a fr
  let layout := collectedResourceLayout ops n
  let data := fun u : Fin n => (Sum.inl (layout (.inl (.inl u))) : OrdinaryEntryAmbient p ord k)
  let res := fun (j : Fin k) (v : (ops j).resource) =>
    (Sum.inl (layout (.inl (.inr ⟨j,v⟩))) : OrdinaryEntryAmbient p ord k)
  let pad := fun v : StagedResource ops ⊕ StagedPad ops =>
    (Sum.inl (layout (.inr v)) : OrdinaryEntryAmbient p ord k)
  let other := (Sum.inr : ordinaryCollectedOriginExtra p k → OrdinaryEntryAmbient p ord k)
  let rest := fun b : OrdinaryEntryAmbient p ord k → Bool =>
    (ψ (b ∘ data) * ∏ j ∈ Finset.univ.erase i, (ops j).outputResource (b ∘ res j)) *
      NativeBank.basis (fun _ => false) (b ∘ pad) * ordinaryTransferredSeed p k (b ∘ other)
  have fresh (r : a.resource) : fr (.inr r) = res i r := rfl
  have separate {W : Type} (ports : W → OrdinaryEntryAmbient p ord k)
      (off : ∀ r w, res i r ≠ ports w) (z) :
      glue fr z y ∘ ports = glue fr (Sum.elim (z ∘ Sum.inl) (fun _ => false)) y ∘ ports := by
    funext w
    exact glue_off_fresh fr z y _ (fun r => fresh r ▸ off r w)
  have keep (z) : rest (glue fr z y) = rest (glue fr (Sum.elim (z ∘ Sum.inl) (fun _ => false)) y) := by
    dsimp only [rest]
    rw [separate data (by intro r w h; cases layout.injective (Sum.inl.inj h)) z,
      separate pad (by intro r w h; cases layout.injective (Sum.inl.inj h)) z,
      separate other (by intro r w h; cases h) z]
    congr 3
    apply Finset.prod_congr rfl
    intro j hj
    rw [separate (res j) (by
      intro r w he
      have neq := (Finset.mem_erase.mp hj).1
      exact neq (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj (layout.injective (Sum.inl.inj he))))).symm) z]
  refine ⟨fun v => rest (glue fr (Sum.elim v (fun _ => false)) y),?_⟩
  rw [ordinaryTransferredPreparation]
  funext z
  let b := glue fr z y
  change (ψ (b ∘ data) * (∏ j, (ops j).outputResource (b ∘ res j))) *
      NativeBank.basis (fun _ => false) (b ∘ pad) * ordinaryTransferredSeed p k (b ∘ other) =
    rest (glue fr (Sum.elim (z ∘ Sum.inl) (fun _ => false)) y) * a.outputResource (z ∘ Sum.inr)
  rw [← keep,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hit : b ∘ res i = z ∘ Sum.inr := by
    funext r
    exact glue_e fr z y (.inr r)
  rw [hit]
  dsimp only [rest,a]
  ring


end
end DepthReduction.Uniform.TerminalMergeReceiver
