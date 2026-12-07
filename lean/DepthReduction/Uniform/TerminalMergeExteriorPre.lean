module

public import DepthReduction.Uniform.TerminalMergeExteriorEnter
public import DepthReduction.Uniform.TerminalMergeExteriorOutAction

/-! # Emit the output Hadamards and physical swaps together -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Raw serialization of the first part of the output Clifford, using
the same physical swap endpoints as the input Clifford. -/
def rawPreSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  prependExteriorRow (outputIntervalRow bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery)
    (exteriorStageSerializer true banks oldWidth retiredWidthQuery)

set_option maxHeartbeats 800000 in
theorem rawPreSerializer_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let old := fun x : s.chain.Register => name x.val
      let oldInj := inj.comp Subtype.val_injective
      let order := factorExpandedBanks_perm h
      (rawPreSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
        Input.ofList (putList (putList putGate) (sortedBoundaryRow
          (physicalOutputHadamardCut s h rows order old oldInj) ::
          ((List.finRange _).flatMap (exteriorSiteClocks true s h rows old oldInj)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  obtain ⟨bs,h,symbolic⟩ := rawMergedBanks_output bound c name inj cuts table hd hro degree
  let rows := factorExpandedBanks h
  let banks := rawExteriorBanks bound
  have exactBanks : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have retired := retiredWidthQuery_eval c name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound c name inj cuts table hd hro degree h exactBanks
  have outputH := outputIntervalRow_output bound banks oldWidth (rawExteriorFreshWidth bound)
    retiredWidthQuery s name inj cuts table hd hro degree h rows exactBanks oldExact fresh retired
  rw [outputIntervalCut_eq s h rows (factorExpandedBanks_perm h) _ _] at outputH
  have swaps := exteriorStageSerializer_output true banks oldWidth retiredWidthQuery s name inj cuts table hd
    h rows exactBanks oldExact retired
  exact ⟨bs,h,prependExteriorRow_output _ _ t _ _ outputH swaps⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
