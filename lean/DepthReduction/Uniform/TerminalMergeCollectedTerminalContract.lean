module

public import DepthReduction.Uniform.TerminalMergeCollectedCore
public import DepthReduction.Uniform.TerminalMergeSuccessorTerminalFrame

/-! # The framed terminal and its selected transcript on the collected layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Merge.decRes
local instance freshDec (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire := Merge.decRes s.chain
local instance wireDec (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire := (s.old.sum (mergeEmitter.fresh s)).decidable
local instance oldDec (s : RoundState) : DecidableEq s.old.Wire := s.old.decidable

/-- Apply the local ket operator on each slice of the unchanged wires. -/
def placedKetAction {A B : Type} (e : A ↪ B) (U : Ket A → Ket A) (ξ : Ket B) : Ket B :=
  fun y => U (fun x => ξ (glue e x y)) (y ∘ e)

private theorem local_slice {A B : Type} (e : A ↪ B) (U : Ket A → Ket A) (ξ : Ket B) (y : B → Bool) :
    (fun x => placedKetAction e U ξ (glue e x y)) = U (fun z => ξ (glue e z y)) := by
  classical
  funext x
  have eq (z : A → Bool) : glue e z (glue e x y) = glue e z y := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [glue_e]
    · simp only [glue_out _ _ _ _ hj]
  have restrict : glue e x y ∘ e = x := funext (fun a => glue_e e x y a)
  simp only [placedKetAction,eq,restrict]

private theorem placedRun {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (e : A ↪ B) (q : Program A) (ξ : Ket B) :
    run (q.map (Layer.rename e)) ξ = placedKetAction e (run q) ξ := by
  rw [← placeProg_eq]
  exact funext (placeProg_apply e q ξ)

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ) (i : Fin k)

def ordinaryParentNamedAction : Ket (OrdinaryEntryAmbient p ord k) → Ket (OrdinaryEntryAmbient p ord k) :=
  let ops := ordinaryPreparationSet p ord k
  let a := ops i
  let frame := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
  placedKetAction frame (execute (W := Wl a.state.chain a.state.spectators.Wire) (mergeEmitter.namedSteps a.state))

/-- The source-selected terminal, including the final elimination fanout
and its two-clock exit, implements the exact parent middle with clean work. -/
theorem ordinaryFramedTerminal_ambient
    (base : (ordinaryOriginChildChain p ord i.val).banks.length ≤ 4) :
    let a := ordinaryRoundOriginOperand p ord i.val
    let N := CanonicalMergeOldWidth a.state
    ∃ (M : ℕ) (fit : N ≤ M) (P : Program (Fin M)),
      let parent := collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)
      let place := (writePrefixLayout N M fit).symm.toEmbedding.trans (parent.sumMap (Function.Embedding.refl (Fin (M-N))))
      read ((rawFramedSuccessorTerminal 12 exteriorOldCount).output a.tape).toList = some ⟨M,P⟩ ∧
      depth P ≤ 4*bankDepthBound+3 ∧ ∀ ξ : Ket (OrdinaryEntryAmbient p ord k),
        run (P.map (Layer.rename place)) (cleanInput ξ) = cleanInput (ordinaryParentNamedAction p ord k i ξ) := by
  intro a N
  let h := (ordinaryRoundOriginStep p ord i.val).permutation
  let rows := factorExpandedBanks h
  let old := fun w : a.state.chain.Register => a.name w.val
  let inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let ext := extractionAmbient a.state h rows (factorExpandedBanks_perm h) old inj
  obtain ⟨M,fit,P,readP,dep,act⟩ := rawFramedSuccessorTerminal_exact 12 exteriorOldCount a.state
    a.name a.injectiveName a.cuts a.cutTable a.hadamard a.noReadOnly a.degree h
    (ordinaryRoundOriginStep p ord i.val).symbolic a.widthExact base
  let ops := ordinaryPreparationSet p ord k
  let f := collectedRoundFrame ops n i (ordinaryCollectedRoundOrigins p ord k i)
  let parent := collectedRoundPlacement ops n i (ordinaryCollectedRoundOrigins p ord k i)
  let L := writePrefixLayout N M fit
  let aux := Function.Embedding.refl (Fin (M-N))
  let D := (Equiv.sumCongr ext (Equiv.refl (Fin (M-N)))).trans L
  have state (φ : Ket (Wl a.state.chain a.state.spectators.Wire)) :
      relabel D (cleanInput φ) = cleanPrefix fit (relabel ext φ) := rfl
  let Q := P.map (Layer.rename D.symm.toEmbedding)
  have localAct (φ : Ket (Wl a.state.chain a.state.spectators.Wire)) :
      run Q (cleanInput φ) = cleanInput (execute (W := Wl a.state.chain a.state.spectators.Wire) (mergeEmitter.namedSteps a.state) φ) := by
    change run (P.map _) (cleanInput φ) = _
    conv_lhs => arg 2; rw [← Kernels.relabel_symm_relabel D (cleanInput φ)]
    rw [rename_run,state,act,← state,Kernels.relabel_symm_relabel]
  have parentEq (x : Fin N) : parent x = f (ext.symm x) := by
    change f ((a.extractionBase a.extracted.fresh).symm x) = _
    rw [ordinaryOriginResourceRank p ord i.val]
    rfl
  have eq : L.symm.toEmbedding.trans (parent.sumMap aux) = D.symm.toEmbedding.trans (f.sumMap aux) := by
    apply Function.Embedding.ext
    intro w
    obtain ⟨v,rfl⟩ := L.surjective w
    change (parent.sumMap aux) (L.symm (L v)) =
      (f.sumMap aux) ((Equiv.sumCongr ext (Equiv.refl (Fin (M-N)))).symm (L.symm (L v)))
    rw [L.symm_apply_apply]
    cases v with
    | inl v => exact congrArg Sum.inl (parentEq v)
    | inr v => rfl
  refine ⟨M,fit,P,readP,dep,?_⟩
  intro ξ
  change run (P.map (Layer.rename (L.symm.toEmbedding.trans (parent.sumMap aux)))) (cleanInput ξ) = _
  rw [eq,← map_rename_rename,← placeProg_eq]
  exact placeProg_clean (f.sumMap aux) f aux (fun _ => rfl) Q _ localAct ξ

/-- Per outside word, the physical entry, exact parent middle and selected
exit return the manuscript logical state tensored with a fixed transcript.
The input slice may depend arbitrarily on the outside word. -/
theorem ordinarySelectedRound_transcript
    (ξ : Ket (OrdinaryEntryAmbient p ord k)) (y : OrdinaryEntryAmbient p ord k → Bool)
    (ψ : Ket (ordinaryRoundOriginOperand p ord i.val).state.old.Wire)
    (ready : let f := collectedRoundFrame (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)
      (fun z => ξ (glue f z y)) = tensor ψ (ordinaryRoundOriginOperand p ord i.val).outputResource) :
    let a := ordinaryRoundOriginOperand p ord i.val
    let h := (ordinaryRoundOriginStep p ord i.val).permutation
    let g := selectedReceiverGadget a.state h
    let η := (g.physical (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).records
    let fr := collectedRoundFrame (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)
    let front := collectedEntryProgram (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)
    run (ordinaryPlacedExit p ord k i) (ordinaryParentNamedAction p ord k i (run front ξ)) y =
      tensor (execute a.state.steps ψ) η (y ∘ fr) := by
  intro a h g η fr front
  change run (g.leave.map (Layer.rename fr)) (placedKetAction fr (execute (mergeEmitter.namedSteps a.state))
    (run (g.enter.map (Layer.rename fr)) ξ)) y = _
  rw [placedRun,placedRun]
  change run g.leave (fun z => placedKetAction fr (execute (mergeEmitter.namedSteps a.state))
      (placedKetAction fr (run g.enter) ξ) (glue fr z y)) (y ∘ fr) = _
  rw [local_slice,local_slice]
  refine (congrArg (fun z : Ket (Wl a.state.chain a.state.spectators.Wire) =>
    run g.leave (execute (mergeEmitter.namedSteps a.state) (run g.enter z)) (y ∘ fr)) ready).trans ?_
  exact congrFun ((g.physical (selectedReceiverGadget_branches a.state a.hadamard a.noReadOnly h)).contract ψ) _


end
end DepthReduction.Uniform.TerminalMergeReceiver
