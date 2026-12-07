module

public import DepthReduction.Uniform.TerminalMergeTransportTerminal
public import DepthReduction.Uniform.TerminalNamedCutPipeline

/-! # Number the actual spectators of a merge pass

The next layout puts the active positions first. The remaining positions
are ranked in the order of the incoming physical layout, including
spectators carried through earlier passes.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Bank Manuscript Paper.Composition TerminalInput
  TerminalNameFlatten TerminalNamedCut TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Incoming physical wires that the next active support does not use, in
physical order. The name and rank of an active wire do not affect this
order. -/
def spectatorSlots (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i => decide (ambient.symm i ∉ Set.range (E.placeOver s))

theorem spectatorSlots_nodup (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) :
    (spectatorSlots E s ambient).Nodup := by
  unfold spectatorSlots
  exact List.Nodup.filter _ (List.nodup_finRange n)

theorem spectatorSlots_mem (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) (i : Fin n) :
    i ∈ spectatorSlots E s ambient ↔ ambient.symm i ∉ Set.range (E.placeOver s) := by
  classical
  simp [spectatorSlots]

/-- The spectator chart is the increasing rank among the unused physical
positions. It is obtained from a physical layout by taking the complement
of the actual next active placement. -/
def spectatorNumbering (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) :
    (E.advance s).spectators.Wire ≃ Fin (spectatorSlots E s ambient).length :=
  (Equiv.subtypeEquiv ambient (fun x => by
    rw [spectatorSlots_mem, ambient.symm_apply_apply])).trans
    ((spectatorSlots_nodup E s ambient).getEquiv _).symm

theorem spectatorNumbering_val (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) (w : (E.advance s).spectators.Wire) :
    (spectatorNumbering E s ambient w).val =
      (spectatorSlots E s ambient).idxOf (ambient w.val) := rfl

theorem spectatorNumbering_symm_val (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n)
    (i : Fin (spectatorSlots E s ambient).length) :
    ambient ((spectatorNumbering E s ambient).symm i).val =
      (spectatorSlots E s ambient).get i := by
  change ambient (ambient.symm _) = _
  exact ambient.apply_symm_apply _

/-- No allocation is lost across the active/spectator split. The next
spectator count is computed from physical width and the size of the
actual active support. -/
theorem spectatorSlots_length (E : Emitter) (s : RoundState) {n : ℕ}
    (ambient : (s.old.sum (E.fresh s)).Wire ≃ Fin n) :
    (spectatorSlots E s ambient).length = n - (activeNames (E.next s.chain)).length := by
  have hw := Fintype.card_congr ((E.layout s).trans ambient)
  have hs := Fintype.card_congr (spectatorNumbering E s ambient)
  have ha := Fintype.card_congr (activeDepthLayout (E.next s.chain))
  change Fintype.card ((E.next s.chain).Register ⊕ (E.advance s).spectators.Wire) =
    Fintype.card (Fin n) at hw
  rw [Fintype.card_sum, Fintype.card_fin] at hw
  rw [Fintype.card_fin] at ha hs
  omega

/-- Standalone numbering for the physical merge register. The old data
use their last-occurrence chart, followed by carried spectators and then
the merge resource. -/
def mergeAmbientNumbering (s : RoundState) :
    (s.old.sum (Merge.mergeEmitter.fresh s)).Wire ≃
      Fin (((activeNames s.chain).length + Fintype.card s.spectators.Wire) +
        Fintype.card (Merge.Res s.chain)) :=
  (Equiv.sumCongr
    (retainedLayout s.chain s.spectators (Fintype.equivFin _))
    (Fintype.equivFin (Merge.Res s.chain))).trans finSumFinEquiv

abbrev mergeSpectatorNumbering (s : RoundState) :=
  spectatorNumbering Merge.mergeEmitter s (mergeAmbientNumbering s)

theorem mergeSpectatorNumbering_count (s : RoundState) :
    (spectatorSlots Merge.mergeEmitter s (mergeAmbientNumbering s)).length =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire +
        Fintype.card (Merge.Res s.chain) - (activeNames (Merge.mergeChain s.chain)).length :=
  spectatorSlots_length Merge.mergeEmitter s (mergeAmbientNumbering s)

end

end DepthReduction.Uniform.TerminalMergeReceiver
