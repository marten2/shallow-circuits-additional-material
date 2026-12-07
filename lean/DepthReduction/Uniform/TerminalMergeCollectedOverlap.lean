module

public import DepthReduction.Uniform.TerminalMergeOriginCut

/-! # Entry wires avoid every cut of their merged chain -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain Manuscript Merge Manuscript.Pair PairData Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
variable (k : ℕ)

local notation "ops" => ordinaryPreparationSet
abbrev OrdinaryEntryAmbient := CollectedAmbient (ops p ord k) n (Extra := ordinaryCollectedOriginExtra p k)

/-- Assign a unique entry round to a permanent resource according to whether the
next chain reads it. Copy slots belong to the successor of their allocation round. -/
noncomputable def ordinaryEntryRound : OrdinaryEntryAmbient p ord k → ℕ := by
  classical
  exact fun
    | .inr (.inl _) => 0
    | .inr (.inr ⟨i,_⟩) => i.val+1
    | .inl a => match (collectedResourceLayout (ops p ord k) n).symm a with
      | .inl (.inr ⟨i,r⟩) =>
        if ∃ b, mergeCut ((ops p ord k) i).state.chain b (.inr r) = true then i.val+1 else i.val
      | _ => 0

def ordinaryEntryResource (i : Fin k) (r : ((ops p ord k) i).resource) : OrdinaryEntryAmbient p ord k :=
  .inl (collectedResourceLayout (ops p ord k) n (.inl (.inr ⟨i,r⟩)))

attribute [local instance] Classical.propDecidable

private theorem round_resource (i : Fin k) (r : ((ops p ord k) i).resource) :
    ordinaryEntryRound p ord k (ordinaryEntryResource p ord k i r) =
      if ∃ b, mergeCut ((ops p ord k) i).state.chain b (.inr r) = true then i.val+1 else i.val := by
  classical
  simp [ordinaryEntryRound,ordinaryEntryResource]

theorem ordinaryEntryOld_seed (hk : 0 < k) (x : (ordinaryRoundOriginOperand p ord 0).state.old.Wire) :
    ∃ a : ordinarySeedExtra p,
      collectedRoundFrame (ops p ord k) n ⟨0,hk⟩ (ordinaryCollectedRoundOrigins p ord k ⟨0,hk⟩) (.inl x) =
        (.inr (.inl a) : OrdinaryEntryAmbient p ord k) := by
  cases h : ordinarySeedOldChart p ord hk x with
  | inl a =>
    refine ⟨ordinarySeedNameEmbedding p ord a.val,?_⟩
    have eq := (ordinarySeedOldChart p ord hk).symm_apply_apply x
    rw [h] at eq
    rw [← eq]
    change collectedPreviousChart (ops p ord k) n ⟨0,hk⟩
      (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega)))) (ordinaryRoundOriginPrefix p ord k 0 hk ((ordinarySeedOldChart p ord hk).symm (.inl a)))) = _
    rw [ordinaryRoundOriginPrefix_zero_apply,ordinarySeedOrigins_active]
    rfl
  | inr d => exact d.elim

theorem ordinaryEntryOld_successor (i : ℕ) (hk : i+1 < k)
    (x : (ordinaryRoundOriginOperand p ord (i+1)).state.old.Wire) :
    let dest := collectedRoundFrame (ops p ord k) n ⟨i+1,hk⟩ (ordinaryCollectedRoundOrigins p ord k ⟨i+1,hk⟩) (.inl x)
    (∃ r, dest = ordinaryEntryResource p ord k ⟨i,by omega⟩ r ∧
        ∃ b, mergeCut (ordinaryRoundOriginOperand p ord i).state.chain b (.inr r) = true) ∨
      ∃ s : ordinaryOriginCopies p i, dest = (.inr (.inr ⟨⟨i,by omega⟩,s⟩) : OrdinaryEntryAmbient p ord k) := by
  intro dest
  rcases ordinarySuccessorOrigin_live p ord i x with ⟨r,h,cut⟩ | ⟨s,h⟩
  · left
    refine ⟨r,?_,cut⟩
    change collectedPreviousChart (ops p ord k) n ⟨i+1,hk⟩
      (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega)))) (ordinaryRoundOriginPrefix p ord k (i+1) hk x)) = _
    rw [ordinaryRoundOriginPrefix_succ_apply,h]
    rfl
  · right
    refine ⟨s,?_⟩
    change collectedPreviousChart (ops p ord k) n ⟨i+1,hk⟩
      (((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap (roundOriginExtraPrefix (ordinarySeedExtra p) (ordinaryOriginCopies p) (by omega)))) (ordinaryRoundOriginPrefix p ord k (i+1) hk x)) = _
    rw [ordinaryRoundOriginPrefix_succ_apply,h]
    rfl

/-- All gates touching a given coordinate belong to its unique entry round. -/
theorem ordinaryEntryRound_of_touches (i : Fin k) (v : OrdinaryEntryAmbient p ord k)
    (touched : Relay.Touches
      (collectedEntryProgram (ops p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) v) :
    ordinaryEntryRound p ord k v = i.val := by
  classical
  obtain ⟨w,used,rfl⟩ := Relay.touches_rename _ _ touched
  cases w with
  | inl x =>
    rcases i with ⟨_ | j,hk⟩
    · obtain ⟨a,h⟩ := ordinaryEntryOld_seed p ord k hk x
      exact congrArg (ordinaryEntryRound p ord k) h
    · rcases ordinaryEntryOld_successor p ord k j hk x with ⟨r,h,cut⟩ | ⟨s,h⟩
      · exact (congrArg (ordinaryEntryRound p ord k) h).trans ((round_resource p ord k ⟨j,by omega⟩ r).trans (ite_eq_left cut))
      · exact congrArg (ordinaryEntryRound p ord k) h
  | inr r =>
    change ordinaryEntryRound p ord k (ordinaryEntryResource p ord k i r) = _
    rw [round_resource,ite_eq_right]
    rintro ⟨b,hb⟩
    rw [enterProg_resource_uncut _ _ r used b] at hb
    contradiction

/-- Entries of distinct merge rounds have disjoint support on the common physical layout. -/
theorem ordinaryCollectedEntries_disjoint (i j : Fin k) (hne : i ≠ j) (v : OrdinaryEntryAmbient p ord k)
    (hi : Relay.Touches (collectedEntryProgram (ops p ord k) n i (ordinaryCollectedRoundOrigins p ord k i)) v) :
    ¬ Relay.Touches (collectedEntryProgram (ops p ord k) n j (ordinaryCollectedRoundOrigins p ord k j)) v := by
  intro hj
  exact hne (Fin.ext ((ordinaryEntryRound_of_touches p ord k i v hi).symm.trans
    (ordinaryEntryRound_of_touches p ord k j v hj)))

end
end DepthReduction.Uniform.TerminalMergeReceiver
