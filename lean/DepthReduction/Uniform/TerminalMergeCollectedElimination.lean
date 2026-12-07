module

public import DepthReduction.Uniform.TerminalMergeExitSignature
public import DepthReduction.Uniform.TerminalMergeSuccessorAction
public import DepthReduction.Uniform.TerminalMergeChildCopyEmit

/-! # Elimination-copy clocks on the permanent round chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Merge.decRes

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

def ordinaryCopySite (i : Fin k) (t : ordinaryOriginCopies p i.val) : OrdinaryEntryAmbient p ord k :=
  .inr (.inr ⟨i,t⟩)

/-- The parent has access to its permanent resources and older copies only. -/
theorem ordinaryParent_avoids_newCopy (i : Fin k)
    (w : Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state))
    (t : ordinaryOriginCopies p i.val) :
    collectedRoundPlacement (ordinaryPreparationSet p ord k) n i (ordinaryCollectedRoundOrigins p ord k i) w ≠
      ordinaryCopySite p ord k i t := by
  let ops := ordinaryPreparationSet p ord k
  let a := ops i
  let chart := a.extractionBase a.extracted.fresh
  obtain ⟨x,rfl⟩ := chart.surjective w
  cases x with
  | inr r =>
    rw [collectedRoundPlacement_resource]
    intro h
    cases h
  | inl x =>
    change collectedRoundFrame ops n i _ (chart.symm (chart (.inl x))) ≠ _
    rw [Equiv.symm_apply_apply]
    rcases i with ⟨_|j,h⟩
    · obtain ⟨v,hv⟩ := ordinaryEntryOld_seed p ord k h x
      rw [hv]
      intro he
      cases he
    · rcases ordinaryEntryOld_successor p ord k j h x with ⟨r,hr,_⟩ | ⟨s,hs⟩
      · rw [hr]
        intro he
        cases he
      · rw [hs]
        intro he
        have bad : j = j+1 := congrArg (fun z => z.1.val) (Sum.inr.inj (Sum.inr.inj he))
        omega

/-- Extend the concrete parent placement by this round's numbered copies. -/
def ordinaryEliminationPlacement (i : Fin k) :
    Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state) ⊕
      ordinaryOriginCopies p i.val ↪ OrdinaryEntryAmbient p ord k where
  toFun := Sum.elim (collectedRoundPlacement (ordinaryPreparationSet p ord k) n i
    (ordinaryCollectedRoundOrigins p ord k i)) (ordinaryCopySite p ord k i)
  inj' := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl ((collectedRoundPlacement (ordinaryPreparationSet p ord k) n i _).injective eq)
    · exact (ordinaryParent_avoids_newCopy p ord k i a b eq).elim
    · exact (ordinaryParent_avoids_newCopy p ord k i b a eq.symm).elim
    · exact congrArg Sum.inr (heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj eq))).2)

/-- The parent sources have allocation rank i or i+1, and its own copy
targets have rank i+1. This bound includes arbitrary gates on this frame. -/
theorem ordinaryEliminationPlacement_rank (i : Fin k)
    (w : Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state) ⊕ ordinaryOriginCopies p i.val) :
    let rank := ordinaryExitAllocation p ord k (ordinaryEliminationPlacement p ord k i w)
    rank = i.val ∨ rank = i.val+1 := by
  intro rank
  cases w with
  | inr r => exact Or.inr rfl
  | inl v =>
    let ops := ordinaryPreparationSet p ord k
    let a := ops i
    let f := a.extractionBase a.extracted.fresh
    obtain ⟨u,rfl⟩ := f.surjective v
    change ordinaryExitAllocation p ord k (collectedRoundFrame ops n i _ (f.symm (f u))) = _ ∨
      ordinaryExitAllocation p ord k (collectedRoundFrame ops n i _ (f.symm (f u))) = _
    rw [Equiv.symm_apply_apply]
    cases u with
    | inl x => exact Or.inl (ordinaryExitAllocation_old p ord k i x)
    | inr r => exact Or.inr (ordinaryExitAllocation_fresh p ord k i r)

/-- Elimination stages at distance at least two cannot touch the same wire. -/
theorem ordinaryElimination_nonadjacent (i j : Fin k) (separate : i.val+1 < j.val)
    (P : Program (Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state) ⊕ ordinaryOriginCopies p i.val))
    (Q : Program (Fin (CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord j.val).state) ⊕ ordinaryOriginCopies p j.val))
    (v : OrdinaryEntryAmbient p ord k)
    (touched : Relay.Touches (P.map (Layer.rename (ordinaryEliminationPlacement p ord k i))) v) :
    ¬ Relay.Touches (Q.map (Layer.rename (ordinaryEliminationPlacement p ord k j))) v := by
  intro other
  obtain ⟨x,_,hx⟩ := Relay.touches_rename _ _ touched
  obtain ⟨y,_,hy⟩ := Relay.touches_rename _ _ other
  have first := ordinaryEliminationPlacement_rank p ord k i x
  have second := ordinaryEliminationPlacement_rank p ord k j y
  dsimp only at first second
  rw [hx] at first
  rw [hy] at second
  omega

/-- Decode the actual parent tape and place the child elimination fanout
(or its two-clock exit) on the shared old coordinates and fresh copy sites. -/
theorem ordinaryEliminationExterior_read (i : Fin k) (leave : Bool) :
    let a := ordinaryRoundOriginOperand p ord i.val
    let h := (ordinaryRoundOriginStep p ord i.val).permutation
    let rows := factorExpandedBanks h
    let old := fun w : a.state.chain.Register => a.name w.val
    let inj := a.injectiveName.comp Subtype.val_injective
    let child := factorChildState a.state rows
    let chart := factorMiddleLayout a.state h rows (factorExpandedBanks_perm h) old inj
    let copies := eliminationPostCopyNumbering child.chain (factorPositionCode old)
      (factorPositionCode_injective old inj)
    let K := Fintype.card (Elim.roCopies child.chain)
    let copyPort := (finCongr (ordinaryOriginCopies_eq p ord i.val).symm).toEmbedding
    let ports := finSumFinEquiv.symm.toEmbedding.trans (((Function.Embedding.refl _).sumMap copyPort).trans
      (ordinaryEliminationPlacement p ord k i))
    let spec := if leave then successorLeave (a := child) chart copies else successorEnter (a := child) chart copies
    ∃ src : Program (Fin (CanonicalMergeOldWidth a.state+K)),
      read ((rawChildEliminationClocks leave 12 exteriorOldCount).output a.tape).toList = some ⟨_,src⟩ ∧
      depth src = (if leave then 2 else 1) ∧ ∀ ξ : Ket (OrdinaryEntryAmbient p ord k),
        run (src.map (Layer.rename ports)) ξ = run (spec.map (Layer.rename ports)) ξ := by
  intro a h rows old inj child chart copies K copyPort ports spec
  have act := rawChildEliminationClocks_read leave 12 exteriorOldCount a.state a.name a.injectiveName a.cuts
    a.cutTable a.hadamard a.noReadOnly a.degree a.widthExact h (ordinaryRoundOriginStep p ord i.val).symbolic
  exact ⟨_,act.1,by cases leave <;> rfl,renameRun_congr ports _ _ act.2⟩

end
end DepthReduction.Uniform.TerminalMergeReceiver
