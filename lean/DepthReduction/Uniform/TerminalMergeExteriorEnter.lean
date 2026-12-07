module

public import DepthReduction.Uniform.TerminalMergeExteriorRaw
public import DepthReduction.Uniform.TerminalMergeExteriorStages

/-! # Emit all input Clifford rows on the shared physical chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSourceNamedFrame TerminalMergeSchedule TerminalNamedCut
  SerializedScan ShorProductCoefficientStream TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Prepend a native row to a counted clock stream and update the header. -/
@[no_expose] def prependExteriorRow (head tail : Transducer) : Transducer :=
  let clockCount := Query.addLengths (smallQuery 1) (queryThrough logicalWidthQuery tail)
  (unaryStream clockCount).append (head.append ((suffixSerializer (unary 0 1)).comp tail))

theorem prependExteriorRow_output (head tail : Transducer) (t : Input)
    (r : List GateCode) (rs : List (List GateCode))
    (headBytes : head.output t = Input.ofList (putList putGate r))
    (tailBytes : tail.output t = Input.ofList (putList (putList putGate) rs)) :
    (prependExteriorRow head tail).output t = Input.ofList (putList (putList putGate) (r::rs)) := by
  have frames : (queryThrough logicalWidthQuery tail).eval t 0 = rs.length := by
    change logicalWidthQuery.eval (tail.output t) 0 = _
    rw [tailBytes]
    exact readFirstUnary _ _
  have full : (Query.addLengths (smallQuery 1) (queryThrough logicalWidthQuery tail)).eval t 0 =
      (r::rs).length := by
    change (smallQuery 1).eval t 0 + (queryThrough logicalWidthQuery tail).eval t 0 = _
    rw [smallQuery_eval,frames,List.length_cons,Nat.add_comm]
  rw [prependExteriorRow,Transducer.append_output,Transducer.append_output,unaryStream_output,full,
    headBytes,Transducer.comp_output,tailBytes]
  change Input.append _ (Input.append _
    ((suffixSerializer (unary 0 1)).output (Input.ofList
      (putNat rs.length ++ rs.flatMap (putList putGate))))) = _
  rw [stripUnary_output,Input.append_ofList,Input.append_ofList]
  rfl

/-- The complete input Clifford schedule, in source pair order and with
the routing Hadamards before every Bell measurement. -/
def rawEnterSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  prependExteriorRow (rawInputRoutingRow bound oldWidth)
    (exteriorStageSerializer false (rawExteriorBanks bound) oldWidth retiredWidthQuery)

set_option maxHeartbeats 700000 in
theorem rawEnterSerializer_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    ∃ (bs : List (Poly (Merge.Sym s.chain))) (h : List.Forall₂ List.Perm bs (symBanks s.chain)),
      let rows := factorExpandedBanks h
      let old := fun x : s.chain.Register => name x.val
      let oldInj := inj.comp Subtype.val_injective
      (rawEnterSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
        Input.ofList (putList (putList putGate) (sortedBoundaryRow (physicalInputRoutingCut s h rows old oldInj) ::
          ((List.finRange _).flatMap (exteriorSiteClocks false s h rows old oldInj)))) := by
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
  have routing := resolvedInputRoutingRow_output banks oldWidth (rawExteriorFreshWidth bound)
    retiredWidthQuery s name inj cuts table hd h rows exactBanks oldExact fresh retired
  have bell := exteriorStageSerializer_output false banks oldWidth retiredWidthQuery s name inj cuts table hd
    h rows exactBanks oldExact retired
  exact ⟨bs,h,prependExteriorRow_output _ _ t _ _ routing bell⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
