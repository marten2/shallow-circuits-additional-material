module

public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystEmit
public import DepthReduction.Uniform.TerminalMergePrepSwapCatalystAction

/-! # The counted raw swap link clocks on the shared preparation chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- This counted stream contains the leading (or trailing) link row of the
outer or inner controlled-swap stage, as selected by `inner`. -/
@[no_expose] def rawCatalystSwapLinkClocks (inner : Bool) (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  (unaryStream (smallQuery 1)).append
    (catalystSwapLinkRowSerializer inner bound banks oldWidth retiredWidthQuery)

theorem rawCatalystSwapLinkClocks_output (inner : Bool) (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val))))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let rows := factorExpandedBanks h
    let old := fun x : s.chain.Register => name x.val
    let oldInj := inj.comp (Subtype.val_injective (p := fun x => x ∈ s.chain.wires))
    let place := Function.Embedding.inr.trans (alignedPrepAmbient s h rows (factorExpandedBanks_perm h)
      old oldInj).toEmbedding
    let cap := (graphKeyLimitQuery bound).eval t 0
    let p := [physicalCatalystSwapLinks place old oldInj bound cap inner]
    (rawCatalystSwapLinkClocks inner bound oldWidth).output t =
      Input.ofList (putList (putList putGate) (encode p).clocks) ∧
      (encode p).decode = some p ∧ depth p = 1 ∧
      ∀ ψ, run p ψ = sweep ((manuscriptSwapSites s.chain inner).map (manuscriptCatalystLink place)) ψ := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let rows := factorExpandedBanks h
  let order := factorExpandedBanks_perm h
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let place : Res c ↪ _ := Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old oldInj).toEmbedding
  let banks := rawExteriorBanks bound
  let cap := (graphKeyLimitQuery bound).eval t 0
  let l := physicalCatalystSwapLinks place old oldInj bound cap inner
  have bankExact : banks.output t =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have row : (catalystSwapLinkRowSerializer inner bound banks oldWidth retiredWidthQuery).output t =
      Input.ofList (putList putGate (l.gates.map GateCode.encode)) :=
    catalystSwapLinkRowSerializer_output inner bound banks oldWidth retiredWidthQuery s name inj cuts table hd hro
      bounded h rows order bankExact oldExact (retiredWidthQuery_eval c name inj cuts table)
  refine ⟨?_,decode_encode _,rfl,?_⟩
  · rw [rawCatalystSwapLinkClocks,Transducer.append_output,unaryStream_output,smallQuery_eval,row,Input.append_ofList]
    simp only [CircuitCode.encode,putList,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
      List.map_cons,List.map_nil,List.append_nil,Nat.zero_add] <;> rfl
  · intro ψ
    apply physicalCatalystSwapLinks_action place old oldInj bound cap bounded inner _ ψ
    intro a
    exact graphKeyLimitQuery_covers bound c name cuts hd hro bounded 0 (catalystSiteEdge a)

theorem rawCatalystSwapLinkClocks_workspace (inner : Bool) (bound : ℕ) (oldWidth : Query) :
    ∃ C, ∀ n, (rawCatalystSwapLinkClocks inner bound oldWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(rawCatalystSwapLinkClocks inner bound oldWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
