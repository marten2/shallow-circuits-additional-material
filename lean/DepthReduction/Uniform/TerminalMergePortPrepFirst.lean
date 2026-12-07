module

public import DepthReduction.Uniform.TerminalMergeExteriorResolve
public import DepthReduction.Uniform.TerminalMergeSecondFlatten
public import DepthReduction.Manuscript.PairPrograms

/-! # Emit the first native teleportation-port clock at a source pair -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The extra work Hadamard is taken precisely for the shared Y₁ port. -/
@[no_expose] def sharedPortPrepQuery (pair wire : Query) : Query :=
  .reindex (andQuery (notQuery (atPairRow true false 0)) (atPairRow true false 1)) (clockWireAddress pair wire)

theorem sharedPortPrepQuery_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ)
    (jVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (aVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val.val) :
    (sharedPortPrepQuery pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      (decide (ySide c J a = .y1)).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let pos := mergePosition t J.val (name a.val.val)
  have addr : (clockWireAddress pair wire).eval t i = pos := by
    rw [clockWireAddress_eval,jVal,aVal]
    rfl
  have first : (atPairRow true false 0).eval t pos = (c.cut (2*J.val) a.val.val).toNat := by
    have raw := atPairRow_eval cuts (encodedBanks c name) true false 0 J.val (name a.val.val)
      (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a.val) (by decide)
    simpa [t,pos,pairRowIndex,table _ a.val] using raw
  have middle : (atPairRow true false 1).eval t pos = (c.cut (2*J.val+1) a.val.val).toNat := by
    have raw := atPairRow_eval cuts (encodedBanks c name) true false 1 J.val (name a.val.val)
      (encodedPairIndex_fits c name cuts J) (encodedName_fits c name cuts a.val) (by decide)
    simpa [t,pos,pairRowIndex,table _ a.val] using raw
  change (andQuery (notQuery (atPairRow true false 0)) (atPairRow true false 1)).eval t
    ((clockWireAddress pair wire).eval t i) = _
  rw [addr,andQuery_eval (notQuery_eval first) middle]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,ySide_y1]

private def portPrepHadamard (k : ℕ) (site : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k site)

private theorem portPrepHadamard_output (k : ℕ) (site : Query) (t : Input) (i q : ℕ)
    (room : i < (t.length+2)^k) (value : site.eval t i = q) :
    indexedOutput k (portPrepHadamard k site) t i = Input.ofList (putGate (.H q)) := by
  rw [portPrepHadamard,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,value,Input.append_ofList]
  rfl

/-- This is the first clock of the port subfamily of U_tel.
The port always receives H, and shared ports also receive H on work. -/
@[no_expose] def portPrepFirstAt (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) : Transducer :=
  let port := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorPortCode pair wire)
  let work := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode pair wire)
  let shared := sharedPortPrepQuery pair wire
  let one := indexedJoin k (indexedUnaryValue k (smallQuery 1)) (portPrepHadamard k port)
  let two := indexedJoin k (indexedUnaryValue k (smallQuery 2))
    (indexedJoin k (portPrepHadamard k port) (portPrepHadamard k work))
  indexedVariableChoice k shared two one

theorem portPrepFirstAt_output (k : ℕ) (banks : Transducer) (oldWidth retiredWidth pair wire : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldWidthExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retiredWidthExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J)
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) i = J.val)
    (aVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) i = name a.val.val) :
    let e := endpointAmbient s h rows (fun x : s.chain.Register => name x.val) (inj.comp Subtype.val_injective)
    let port := (e (.inr (endpointRes s.chain J a false))).val
    let work := (e (.inr (endpointRes s.chain J a true))).val
    indexedOutput k (portPrepFirstAt k banks oldWidth retiredWidth pair wire)
      (mergeTape cuts (encodedBanks s.chain name)) i =
      Input.ofList (putList putGate (if ySide s.chain J a = .y1 then [.H port,.H work] else [.H port])) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let e := endpointAmbient s h rows (fun x : s.chain.Register => name x.val) (inj.comp Subtype.val_injective)
  let p := (e (.inr (endpointRes s.chain J a false))).val
  let w := (e (.inr (endpointRes s.chain J a true))).val
  have portCode := exteriorPortCode_eval pair wire s.chain (fun x : s.chain.Register => name x.val) J a t i jVal aVal
  have workCode := exteriorWorkCode_eval pair wire s.chain (fun x : s.chain.Register => name x.val) J a t i jVal aVal
  have portVal := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth _ s name inj cuts table h rows
    bankExact oldWidthExact retiredWidthExact i room J a false portCode
  have workVal := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth _ s name inj cuts table h rows
    bankExact oldWidthExact retiredWidthExact i room J a true workCode
  have portOut := portPrepHadamard_output _ _ t i p room portVal
  have workOut := portPrepHadamard_output _ _ t i w room workVal
  have guard := sharedPortPrepQuery_eval pair wire s.chain name cuts table J a i jVal aVal
  dsimp only
  rw [portPrepFirstAt,indexedVariableChoice_output _ _ _ _ _ _ room _ guard]
  by_cases shared : ySide s.chain J a = .y1
  · rw [decide_eq_true shared,ite_eq_left rfl,ite_eq_left shared,
      indexedJoin_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
      indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,portOut,workOut,
      Input.append_ofList,Input.append_ofList]
    simp [putList,p,w,e]
  · rw [decide_eq_false shared,ite_eq_right (by decide),ite_eq_right shared,
      indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,
      portOut,Input.append_ofList]
    simp [putList,p,e]

/-- The selected Hadamards are the actual first clock of the manuscript's
Bell or shared teleportation-port preparation. -/
theorem portProg_first_gates (P : PairData) (a : P.Y) :
    ((P.portProg a).headD idle).gates =
      if P.side a = .y1 then [Gate.H (.inl false),Gate.H (.inl true)] else [Gate.H (.inl false)] := by
  unfold portProg
  split <;> simp_all [Teleport.bellPrep,Teleport.omegaPrep]


/-- The placed port subprogram uses the same physical ambient numbering as
the resolved exterior gates. -/
def placedTelPort (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    (pairData s.chain J).PortW a ↪
      Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) :=
  let P := pairData s.chain J
  let telSlot : P.PortW a ↪ (Σ i, P.TelW i) :=
    ⟨fun q => ⟨.inl a,q⟩,fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  let pairSlot : P.PWire ↪ (Σ I : Fin (nPairs s.chain), (pairData s.chain I).PWire) :=
    ⟨fun q => ⟨J,q⟩,fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2⟩
  telSlot.trans (P.telPlace.trans (pairSlot.trans ((pairPlace s.chain).trans
    (Function.Embedding.inr.trans (endpointAmbient s h rows old inj).toEmbedding))))

theorem placedTelPort_endpoints (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (b : Bool) :
    placedTelPort s h rows old inj J a (.inl b) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a b)) := by
  cases b <;> rfl

theorem placedPortProg_first_codes (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    ((((pairData s.chain J).portProg a).headD idle).gates.map
      (Gate.rename (placedTelPort s h rows old inj J a))).map GateCode.encode =
    if ySide s.chain J a = .y1 then
      [.H (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a false))).val,
       .H (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a true))).val]
    else [.H (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a false))).val] := by
  rw [portProg_first_gates]
  by_cases shared : ySide s.chain J a = .y1
  · rw [ite_eq_left (show (pairData s.chain J).side a = .y1 from shared),ite_eq_left shared]
    simp only [List.map_cons,List.map_nil,Gate.rename,GateCode.encode,placedTelPort_endpoints]
  · rw [ite_eq_right (show (pairData s.chain J).side a ≠ .y1 from shared),ite_eq_right shared]
    simp only [List.map_cons,List.map_nil,Gate.rename,GateCode.encode,placedTelPort_endpoints]

end

end DepthReduction.Uniform.TerminalMergeReceiver
