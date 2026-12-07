module

public import DepthReduction.Uniform.TerminalMergeChildElimination
public import DepthReduction.Uniform.TerminalMergeFromZero

/-! # The next raw operand on the first physical merge's occurrence chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten TerminalMergeChildElimination TerminalOrdinaryElimination

noncomputable section

/-- Feed the actual factor banks and their derived cuts into read-only
elimination. The successor contains no separately supplied records. -/
@[no_expose] def rawFirstMergeSuccessor (bound : ℕ) : Transducer :=
  emitOperand.comp (numericMergeBody true (rawExteriorBanks bound))

/-- The witness returned by `rawFirstNativeMerge_read` also determines the
successor's exact occurrence order, names, and valid merge premises. -/
theorem rawFirstMergeSuccessor_output (bound : ℕ) (s : RoundState)
    (name : s.chain.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun a : s.chain.Register => name a.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun a : s.chain.Register => name a.val
    let child := Elim.elimChain (factorChildChain (factorExpandedBanks h))
    let childName := eliminatedName (factorPositionCode old)
    let childCuts := encodedCuts child childName
    (rawFirstMergeSuccessor bound).output t = mergeTape childCuts (encodedBanks child childName) ∧
      CutTable child childName childCuts ∧ IsHD child ∧ NoReadOnly child ∧ DegreeLE child 10 := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun a : s.chain.Register => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  have bank : (rawExteriorBanks bound).output t = nestedNameTape
      (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
    rw [rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  exact factorChild_noReadOnly_output h _ (factorExpandedBanks_perm h) old oldInj t _ bank

theorem rawFirstMergeSuccessor_workspace (bound : ℕ) :
    ∃ C, ∀ size, (rawFirstMergeSuccessor bound).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,(rawFirstMergeSuccessor bound).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
