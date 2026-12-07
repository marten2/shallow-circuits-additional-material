module

public import DepthReduction.Uniform.TerminalMergeIndexedGraphPosition
public import DepthReduction.Uniform.TerminalMergeGraphMatching

/-! # Emit one native GraphPhase scatter gate at a live source edge -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Gate bytes for one edge, using the live catalyst control. The graph
matching has at most one target per control in each individual scatter. -/
@[no_expose] def graphLiveEdgePayload (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query) : Transducer :=
  let control := mergeFactorDescriptorPositionQuery k banks oldWidth (graphControlKey second edge)
  let port := indexedGraphPortPosition k bound banks oldWidth retiredWidth edge
  indexedJoin k (indexedUnaryValue k (smallQuery 4)) <|
    indexedJoin k (indexedUnaryValue k control) <|
      indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k port)

theorem graphLiveEdgePayload_output (second : Bool) (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth edge : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (e : GraphPort s.chain) (live : Sum.inl (graphControlHead second e) ∈ retireRoster rows)
    (code : edge.eval (mergeTape cuts (encodedBanks s.chain name)) r = graphPortKey (fun a : s.chain.Register => name a.val) e) :
    let q := alignedPrepAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
    indexedOutput k (graphLiveEdgePayload second k bound banks oldWidth retiredWidth edge)
      (mergeTape cuts (encodedBanks s.chain name)) r =
      Input.ofList (putGate (.fanout (q (.inr (.inl (graphControlHead second e)))).val
        [(q (.inr (graphPortRes e))).val])) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun a => name a.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  have ctrl : (mergeFactorDescriptorPositionQuery k banks oldWidth (graphControlKey second edge)).eval
      (mergeTape cuts (encodedBanks s.chain name)) r =
      (alignedPrepAmbient s h rows order (fun a : s.chain.Register => name a.val) (inj.comp Subtype.val_injective)
        (.inr (.inl (graphControlHead second e)))).val :=
    graphLiveControlPosition_eval second k edge s old oldInj h rows order banks oldWidth t r room
      bankExact oldExact e live code
  have port := indexedGraphPortPosition_eval k bound banks oldWidth retiredWidth edge s name inj cuts table hd hro
    bounded h rows order bankExact oldExact retExact r room e code
  dsimp only
  simp only [graphLiveEdgePayload,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,ctrl,port,putGate,putList,List.length_cons,List.length_nil,
    Nat.reduceAdd,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

end

end DepthReduction.Uniform.TerminalMergeReceiver
