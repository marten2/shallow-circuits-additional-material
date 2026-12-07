module

public import DepthReduction.Uniform.TerminalMergeCopyPhysicalSlot
public import DepthReduction.Uniform.TerminalMergeEndpointLayout

/-! # The aligned copy destinations on the exterior endpoint chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten

noncomputable section

/-- Refining the unused suffix for the exterior stages preserves every
physical copy slot, including the newly chosen live head. -/
theorem emittedCopyPhysicalSlot_endpoint (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (w : Copied s.chain) (j : Fin (nCopies s.chain w.val+1)) :
    emittedCopyPhysicalSlot s h rows w.val j =
      endpointAmbient s h rows old inj
        (.inr (copySlotResource w.val ((receiverSlotPerm h w.val).symm (finSuccEquiv _ j)))) := by
  let a := (receiverSlotPerm h w.val).symm (finSuccEquiv _ j)
  let r := copySlotResource w.val a
  have pos : (Sum.inr r : Pos s.chain) = slotPosition w.val a := by
    change (Sum.inr (copySlotResource w.val a) : Pos s.chain) = slotPosition w.val a
    cases a <;> rfl
  have positive : 0 < (receivers s.chain w.val).length := by
    have copies := w.property
    change 0 < (receivers s.chain w.val).length-1 at copies
    omega
  have liveBefore : (Sum.inr r : Pos s.chain) ∈ (mergeChain s.chain).wires := by
    rw [pos]
    exact familySlot_in_merge w.val positive a
  have live := (retireRoster_mem_of_transport h rows order r).mpr liveBefore
  change finSumFinEquiv (.inr (retireFreshNumbering h rows r)) =
    finSumFinEquiv (.inr (endpointFreshNumbering h rows old inj r))
  rw [endpointFreshNumbering_active h rows old inj r live]

end

end DepthReduction.Uniform.TerminalMergeReceiver
