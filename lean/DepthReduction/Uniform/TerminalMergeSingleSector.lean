module

public import DepthReduction.Uniform.TerminalMergeCollectedResourceSlice
public import DepthReduction.Uniform.TerminalMergeCollectedSeed

/-! # The single-round sector with the full relay and seed data retained -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open Exact.ParallelKetFamilies TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
attribute [local instance] Merge.decRes

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

abbrev OrdinarySingleIdle :=
  (StagedResource (ordinaryPreparationSet p ord 1) ⊕ StagedPad (ordinaryPreparationSet p ord 1)) ⊕
    OrdinarySuccessorCopies p 1

def ordinarySingleIdleSite : OrdinarySingleIdle p ord → OrdinaryEntryAmbient p ord 1 :=
  Sum.elim (fun v => .inl (collectedResourceLayout (ordinaryPreparationSet p ord 1) n (.inr v)))
    (fun c => .inr (.inr c))

def ordinarySingleResourceSite (r : (ordinaryRoundOriginOperand p ord 0).resource) : OrdinaryEntryAmbient p ord 1 :=
  ordinaryEntryResource p ord 1 0 r

def ordinarySingleSector (χ : Ket (Elim.NW (OrdinarySeedOrderedState p)))
    (ρ : Ket (ordinaryRoundOriginOperand p ord 0).resource) : Ket (OrdinaryEntryAmbient p ord 1) :=
  fun y => χ (y ∘ ordinaryCollectedSeedFrame p ord 1) * ρ (y ∘ ordinarySingleResourceSite p ord) *
    NativeBank.basis (fun _ => false) (y ∘ ordinarySingleIdleSite p ord)

private theorem seedSite_live (x : Fin n) : ordinaryCollectedSeedSites p ord 1 (.inl x) =
    .inl (collectedResourceLayout (ordinaryPreparationSet p ord 1) n (.inl (.inl x))) := by
  apply congrArg Sum.inl
  exact Fin.ext rfl

private theorem seedSite_away_resource (x : Elim.NW (OrdinarySeedOrderedState p)) (r) :
    ordinaryCollectedSeedFrame p ord 1 x ≠ ordinarySingleResourceSite p ord r := by
  obtain ⟨v,rfl⟩ := (ordinarySeedPhysicalLayout p ord).surjective x
  change ordinaryCollectedSeedSites p ord 1 ((ordinarySeedPhysicalLayout p ord).symm ((ordinarySeedPhysicalLayout p ord) v)) ≠ _
  rw [Equiv.symm_apply_apply]
  cases v with
  | inl v =>
    rw [seedSite_live]
    intro h
    cases (collectedResourceLayout (ordinaryPreparationSet p ord 1) n).injective (Sum.inl.inj h)
  | inr v => intro h; cases h

private theorem idle_away_seed (v : OrdinarySingleIdle p ord) (x : Elim.NW (OrdinarySeedOrderedState p)) :
    ordinarySingleIdleSite p ord v ≠ ordinaryCollectedSeedFrame p ord 1 x := by
  obtain ⟨j,rfl⟩ := (ordinarySeedPhysicalLayout p ord).surjective x
  change _ ≠ ordinaryCollectedSeedSites p ord 1 ((ordinarySeedPhysicalLayout p ord).symm ((ordinarySeedPhysicalLayout p ord) j))
  rw [Equiv.symm_apply_apply]
  rcases j with u|u
  · rw [seedSite_live]
    cases v with
    | inl b => intro h; cases (collectedResourceLayout (ordinaryPreparationSet p ord 1) n).injective (Sum.inl.inj h)
    | inr b => intro h; cases h
  · cases v <;> (intro h; cases h)

private theorem idle_away_resource (v : OrdinarySingleIdle p ord) (r) :
    ordinarySingleIdleSite p ord v ≠ ordinarySingleResourceSite p ord r := by
  cases v with
  | inl v => intro h; cases (collectedResourceLayout (ordinaryPreparationSet p ord 1) n).injective (Sum.inl.inj h)
  | inr v => intro h; cases h

/-- A seed-only program changes the logical seed ket without disturbing
the round resource or either zero bank. -/
theorem ordinarySingleSector_seedRun (q : Program (Elim.NW (OrdinarySeedOrderedState p)))
    (χ : Ket (Elim.NW (OrdinarySeedOrderedState p))) (ρ) :
    run (q.map (Layer.rename (ordinaryCollectedSeedFrame p ord 1))) (ordinarySingleSector p ord χ ρ) =
      ordinarySingleSector p ord (run q χ) ρ := by
  let f := ordinaryCollectedSeedFrame p ord 1
  funext y
  rw [← placeProg_eq,placeProg_apply]
  let scal := ρ (y ∘ ordinarySingleResourceSite p ord) * NativeBank.basis (fun _ => false) (y ∘ ordinarySingleIdleSite p ord)
  have slice : (fun a => ordinarySingleSector p ord χ ρ (glue f a y)) = scal • χ := by
    funext a
    have old : glue f a y ∘ f = a := funext (fun z => glue_e f a y z)
    have res : glue f a y ∘ ordinarySingleResourceSite p ord = y ∘ ordinarySingleResourceSite p ord := by
      funext r
      exact glue_out _ _ _ _ (by rintro ⟨w,hw⟩; exact seedSite_away_resource p ord w r hw)
    have idle : glue f a y ∘ ordinarySingleIdleSite p ord = y ∘ ordinarySingleIdleSite p ord := by
      funext v
      exact glue_out _ _ _ _ (by rintro ⟨w,hw⟩; exact idle_away_seed p ord v w hw.symm)
    change χ (glue f a y ∘ f) * ρ _ * _ = scal * χ a
    rw [old,res,idle]
    dsimp only [scal]
    ring
  change run q (fun a => ordinarySingleSector p ord χ ρ (glue f a y)) (y ∘ f) = _
  rw [slice,←linearRun_apply,map_smul,linearRun_apply]
  change scal * run q χ (y ∘ f) = run q χ (y ∘ f) * ρ _ * _
  dsimp only [scal]
  ring

/-- The state after the real preparation and its transfer is the single
sector with the original input and physically prepared relay register. -/
theorem ordinarySingleSector_prepared (ψ : Ket (Fin n)) :
    let a := ordinaryRoundOriginOperand p ord 0
    let seed := tensor (run (Relay.prep (ofOrdinary p)) (NativeBank.basis fun _ => false))
      (NativeBank.basis fun _ : OrdinarySeedCopies p => false)
    run (ordinaryCollectedTransfer p ord 1) (ordinaryCollectedPrepared p ord 1 ψ) =
      ordinarySingleSector p ord (relabel (ordinarySeedPhysicalLayout p ord) (tensor ψ seed)) a.outputResource := by
  intro a seed
  rw [ordinaryTransferredPreparation]
  funext y
  let ops := ordinaryPreparationSet p ord 1
  let l := collectedResourceLayout ops n
  let f := ordinaryCollectedSeedFrame p ord 1
  let e := ordinarySeedPhysicalLayout p ord
  have dataWord : ((y ∘ f) ∘ e) ∘ Sum.inl = fun j => y (.inl (l (.inl (.inl j)))) := by
    funext j
    change y ((ordinaryCollectedSeedSites p ord 1) (e.symm (e (.inl j)))) = _
    rw [e.symm_apply_apply,seedSite_live]
  have seedWord : ((y ∘ f) ∘ e) ∘ Sum.inr = fun j => y (.inr (.inl j)) := by
    funext j
    change y ((ordinaryCollectedSeedSites p ord 1) (e.symm (e (.inr j)))) = _
    rw [e.symm_apply_apply]
    rfl
  change ((ψ _ * (∏ i : Fin 1, (ops i).outputResource _)) * NativeBank.basis _ _) *
      (seed _ * NativeBank.basis _ _) =
    (ψ (((y ∘ f) ∘ e) ∘ Sum.inl) * seed (((y ∘ f) ∘ e) ∘ Sum.inr)) * a.outputResource _ *
      NativeBank.basis (fun _ : OrdinarySingleIdle p ord => false) (y ∘ ordinarySingleIdleSite p ord)
  rw [dataWord,seedWord,Fin.prod_univ_one,← tensor_zero_basis (X := StagedResource ops ⊕ StagedPad ops) (Y := OrdinarySuccessorCopies p 1)]
  dsimp only [tensor]
  let log := ψ (fun j => y (.inl (l (.inl (.inl j)))))
  let r := a.outputResource (y ∘ ordinarySingleResourceSite p ord)
  let pad := NativeBank.basis (fun _ : StagedResource ops ⊕ StagedPad ops => false)
    (fun t => y (.inl (l (.inr t))))
  let s := seed (fun j => y (.inr (.inl j)))
  let copies := NativeBank.basis (fun _ : OrdinarySuccessorCopies p 1 => false)
    (fun t => y (.inr (.inr t)))
  change (log*r*pad)*(s*copies) = (log*s)*r*(pad*copies)
  ring

/-- On the factored sector the actual one-round operator applies the old
chain to its slice of the seed and leaves the fixed selected transcript. -/
theorem ordinarySingleSector_round (χ : Ket (Elim.NW (OrdinarySeedOrderedState p)))
    (e : (ordinaryRoundOriginOperand p ord 0).state.old.Wire ↪ Elim.NW (OrdinarySeedOrderedState p))
    (align : ∀ w, collectedRoundFrame (ordinaryPreparationSet p ord 1) n 0 (ordinaryCollectedRoundOrigins p ord 1 0) (.inl w) =
        ordinaryCollectedSeedFrame p ord 1 (e w)) :
    let i : Fin 1 := 0
    let ops := ordinaryPreparationSet p ord 1
    let a := ordinaryRoundOriginOperand p ord 0
    let h := (ordinaryRoundOriginStep p ord 0).permutation
    let g := selectedReceiverGadget a.state h
    let η := (g.physical (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).records
    let front := collectedEntryProgram ops n i (ordinaryCollectedRoundOrigins p ord 1 i)
    run (ordinaryPlacedExit p ord 1 i) (ordinaryParentNamedAction p ord 1 i
      (run front (ordinarySingleSector p ord χ a.outputResource))) =
      ordinarySingleSector p ord (placedKetAction e (execute a.state.steps) χ) η := by
  intro i ops a h g η front
  let f := ordinaryCollectedSeedFrame p ord 1
  let fr := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord 1 i)
  funext y
  let κ := NativeBank.basis (fun _ : OrdinarySingleIdle p ord => false) (y ∘ ordinarySingleIdleSite p ord)
  let φ : Ket a.state.old.Wire := fun z => χ (glue e z (y ∘ f))
  have words (z) : glue fr z y ∘ f = glue e (z ∘ Sum.inl) (y ∘ f) := by
    funext t
    by_cases ht : t ∈ Set.range e
    · obtain ⟨w,rfl⟩ := ht
      change glue fr z y (f (e w)) = _
      rw [←align w,glue_e,glue_e]
      rfl
    · rw [glue_out _ _ _ _ ht]
      apply glue_out
      rintro ⟨w,hw⟩
      rcases w with o|r
      · exact ht ⟨o,f.injective ((align o).symm.trans hw)⟩
      · exact seedSite_away_resource p ord t r hw.symm
  have ready : (fun z => ordinarySingleSector p ord χ a.outputResource (glue fr z y)) = tensor (κ • φ) a.outputResource := by
    funext z
    have rr : glue fr z y ∘ ordinarySingleResourceSite p ord = z ∘ Sum.inr := funext (fun r => glue_e fr z y (.inr r))
    have idle : glue fr z y ∘ ordinarySingleIdleSite p ord = y ∘ ordinarySingleIdleSite p ord := by
      funext v
      apply glue_out
      rintro ⟨w,hw⟩
      rcases w with o|r
      · exact idle_away_seed p ord v (e o) (hw.symm.trans (align o))
      · exact idle_away_resource p ord v r hw.symm
    change χ (glue fr z y ∘ f) * a.outputResource _ * _ = (κ * φ (z ∘ Sum.inl)) * a.outputResource _
    rw [words,rr,idle]
    dsimp only [φ,κ]
    ring
  rw [ordinarySelectedRound_transcript p ord 1 i _ y (κ • φ) ready]
  have word : (y ∘ fr) ∘ Sum.inl = (y ∘ f) ∘ e := funext (fun o => congrArg y (align o))
  change execute a.state.steps (κ • φ) ((y ∘ fr) ∘ Sum.inl) * η _ = _
  rw [← executeLinear_apply,map_smul,executeLinear_apply,word]
  change κ * execute a.state.steps φ ((y ∘ f) ∘ e) * η _ =
    execute a.state.steps φ ((y ∘ f) ∘ e) * η _ * κ
  ring_nf
  rfl


/-- The transfer exchanges staging and permanent sites. A seed gate can run
on either side, since data and relay sites are outside that exchange. -/
theorem ordinarySingleSeedTransfer_commute (q : Program (Elim.NW (OrdinarySeedOrderedState p)))
    (ξ : Ket (OrdinaryEntryAmbient p ord 1)) :
    let seed := q.map (Layer.rename (ordinaryCollectedSeedFrame p ord 1))
    let transfer := ordinaryCollectedTransfer p ord 1
    run transfer (run seed ξ) = run seed (run transfer ξ) := by
  intro seed transfer
  symm
  apply Relay.run_comm
  intro v touched other
  change Relay.Touches (q.map _) v at touched
  obtain ⟨x,_,rfl⟩ := Relay.touches_rename _ _ touched
  let ops := ordinaryPreparationSet p ord 1
  let : DecidableEq (StagedResource ops) := Classical.decEq _
  let : DecidableEq (StagedPad ops) := Classical.decEq _
  let l := batchTransferLayout ops n
  let e := (Function.Embedding.inl : StagedResource ops ⊕ StagedResource ops ↪ _).trans
    (l.toEmbedding.trans (Function.Embedding.inl : _ ↪ OrdinaryEntryAmbient p ord 1))
  have split : transfer = (Reversible.swapRegisters (A := StagedResource ops)).map (Layer.rename e) := by
    change ((parallel _ ([] : Program (Fin n ⊕ StagedPad ops))).map (Layer.rename l.toEmbedding)).map _ = _
    rw [parallel_nil_eq,map_rename_rename,map_rename_rename]
  change Relay.Touches transfer _ at other
  rw [split] at other
  obtain ⟨j,_,hj⟩ := Relay.touches_rename _ _ other
  obtain ⟨w,rfl⟩ := (ordinarySeedPhysicalLayout p ord).surjective x
  change Sum.inl (l (.inl j)) = ordinaryCollectedSeedSites p ord 1
    ((ordinarySeedPhysicalLayout p ord).symm ((ordinarySeedPhysicalLayout p ord) w)) at hj
  rw [Equiv.symm_apply_apply] at hj
  cases w with
  | inl a =>
    rw [seedSite_live] at hj
    change Sum.inl (l (.inl j)) = (Sum.inl (l (.inr (.inl a))) : OrdinaryEntryAmbient p ord 1) at hj
    cases l.injective (Sum.inl.inj hj)
  | inr a => cases hj


end
end DepthReduction.Uniform.TerminalMergeReceiver
