module

public import DepthReduction.Uniform.TerminalMergePrepHeadPosition
public import DepthReduction.Uniform.TerminalMergePortPrepPre

/-! # Exact CNOT and controlled-sign clocks for emitted teleportation ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- All five native teleportation-port clocks share this placement. -/
def placedAlignedTelPort (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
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
    (Function.Embedding.inr.trans (alignedPrepAmbient s h rows order old inj).toEmbedding))))

theorem placedAlignedTelPort_endpoints (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (b : Bool) :
    placedAlignedTelPort s h rows order old inj J a (.inl b) =
      endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a b)) := by
  have aligned (u : Bool) := alignedPrepAmbient_endpoint s h rows order old inj J a u
  cases b
  · change alignedPrepAmbient s h rows order old inj (.inr (endpointRes s.chain J a false)) = _
    exact aligned false
  · change alignedPrepAmbient s h rows order old inj (.inr (endpointRes s.chain J a true)) = _
    exact aligned true

theorem placedAlignedTelPort_pre (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (shared : ySide s.chain J a = .y1) :
    placedAlignedTelPort s h rows order old inj J a (.inr ⟨(),shared⟩) =
      alignedPrepAmbient s h rows order old inj (.inr (sharedPortPreRes s.chain J a shared)) := rfl

theorem alignedPortProg_first (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    (((pairData s.chain J).portProg a).headD idle).gates.map
      (Gate.rename (placedAlignedTelPort s h rows order old inj J a)) =
    (((pairData s.chain J).portProg a).headD idle).gates.map
      (Gate.rename (placedTelPort s h rows old inj J a)) := by
  rw [portProg_first_gates]
  split <;> simp only [List.map_cons,List.map_nil,Gate.rename,placedAlignedTelPort_endpoints,placedTelPort_endpoints]

private def cnotPayload (k : ℕ) (control target : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 3))
    (indexedJoin k (indexedUnaryValue k control) (indexedUnaryValue k target))

private theorem cnotPayload_output (k : ℕ) (control target : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (cnotPayload k control target) t i =
      Input.ofList (putGate (.cnot (control.eval t i) (target.eval t i))) := by
  simp only [cnotPayload,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putGate,List.append_assoc]

private def hPayload (k : ℕ) (target : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k target)

private theorem hPayload_output (k : ℕ) (target : Query) (t : Input) (i : ℕ)
    (room : i < (t.length+2)^k) :
    indexedOutput k (hPayload k target) t i = Input.ofList (putGate (.H (target.eval t i))) := by
  simp only [hPayload,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putGate]

/-- At clock 1 use the shared pre-hop CNOT or the Bell CNOT.
The remaining three clocks implement the shared port's CZ. This payload
is queried on a live site and a non-idle clock. -/
@[no_expose] def portPrepLaterAt (clock : Fin 4) (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) : Transducer :=
  let port := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorPortCode pair wire)
  let work := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode pair wire)
  let target := rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode pair wire)
  match clock.val with
  | 0 => cnotPayload k port (chooseQuery (sharedPortPrepQuery pair wire) target work)
  | 2 => cnotPayload k port work
  | _ => hPayload k work

def alignedPortLaterGates (clock : Fin 4) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) :
    List (Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :=
  (((pairData s.chain J).portProg a)[clock.val+1]?.getD idle).gates.map
    (Gate.rename (placedAlignedTelPort s h rows order old inj J a))

theorem alignedPortLaterGates_codes_shared (clock : Fin 4) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (shared : ySide s.chain J a = .y1) :
    let port := (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a false))).val
    let work := (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a true))).val
    let pre := (alignedPrepAmbient s h rows order old inj (.inr (sharedPortPreRes s.chain J a shared))).val
    (alignedPortLaterGates clock s h rows order old inj J a).map GateCode.encode =
      [match clock.val with | 0 => .cnot port pre | 2 => .cnot port work | _ => .H work] := by
  dsimp only
  unfold alignedPortLaterGates portProg
  have side : (pairData s.chain J).side a = .y1 := shared
  split
  · fin_cases clock <;> simp [Teleport.omegaPrep,Circuit.czLayers,Circuit.serial,idle,Gate.rename,GateCode.encode,
      placedAlignedTelPort_endpoints,placedAlignedTelPort_pre]
  · contradiction

theorem alignedPortLaterGates_codes_ordinary (clock : Fin 4) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) (ordinary : ySide s.chain J a ≠ .y1) :
    let port := (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a false))).val
    let work := (endpointAmbient s h rows old inj (.inr (endpointRes s.chain J a true))).val
    (alignedPortLaterGates clock s h rows order old inj J a).map GateCode.encode =
      if clock.val = 0 then [.cnot port work] else [] := by
  dsimp only
  unfold alignedPortLaterGates portProg
  have side : (pairData s.chain J).side a ≠ .y1 := ordinary
  split
  · contradiction
  all_goals fin_cases clock <;> simp [Teleport.bellPrep,idle,Gate.rename,GateCode.encode,placedAlignedTelPort_endpoints]

/-- Bytes emitted for one occupied clock of an actual source port. -/
theorem portPrepLaterAt_output (clock : Fin 4) (bound k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J)
    (jVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) i = J.val)
    (aVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) i = name a.val.val)
    (enabled : clock.val = 0 ∨ ySide s.chain J a = .y1) :
    indexedOutput k (portPrepLaterAt clock bound k banks oldWidth retiredWidth pair wire)
      (mergeTape cuts (encodedBanks s.chain name)) i =
      Input.ofList (((alignedPortLaterGates clock s h rows order (fun x : s.chain.Register => name x.val)
        (inj.comp Subtype.val_injective) J a).map GateCode.encode).flatMap putGate) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old : s.chain.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let port := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorPortCode pair wire)
  let work := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode pair wire)
  let pre := rawPrepHeadPositionQuery bound k banks oldWidth retiredWidth (exteriorPreCode pair wire)
  let flag := sharedPortPrepQuery pair wire
  let e := endpointAmbient s h rows old oldInj
  let p := (e (.inr (endpointRes s.chain J a false))).val
  let w := (e (.inr (endpointRes s.chain J a true))).val
  have portCode := exteriorPortCode_eval pair wire s.chain old J a t i jVal aVal
  have workCode := exteriorWorkCode_eval pair wire s.chain old J a t i jVal aVal
  have portVal : port.eval t i = p := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth _ s name inj cuts table h rows
    bankExact oldExact retExact i room J a false portCode
  have workVal : work.eval t i = w := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth _ s name inj cuts table h rows
    bankExact oldExact retExact i room J a true workCode
  have guard := sharedPortPrepQuery_eval pair wire s.chain name cuts table J a i jVal aVal
  change indexedOutput k (match clock.val with
    | 0 => cnotPayload k port (chooseQuery flag pre work)
    | 2 => cnotPayload k port work
    | _ => hPayload k work) t i = _
  have choose := chooseQuery_eval t i flag pre work (guard ▸ Bool.toNat_le _)
  by_cases shared : ySide s.chain J a = .y1
  · have preCode := exteriorPreCode_eval pair wire s.chain old J a shared t i jVal aVal
    let q := (alignedPrepAmbient s h rows order old oldInj (.inr (sharedPortPreRes s.chain J a shared))).val
    have preVal : pre.eval t i = q := rawPrepHeadPositionQuery_eval bound k banks oldWidth retiredWidth _
      s name inj cuts table hd hro degree h rows order bankExact oldExact retExact i room
      ⟨J,⟨.pre ⟨a,shared⟩,rfl⟩⟩ (by rfl) preCode
    have selected : (chooseQuery flag pre work).eval t i = pre.eval t i := by
      have on : flag.eval t i = 1 := by
        change (sharedPortPrepQuery pair wire).eval t i = 1
        rw [guard,decide_eq_true shared]
        rfl
      rw [choose,on,ite_eq_left rfl]
    rw [alignedPortLaterGates_codes_shared clock s h rows order old oldInj J a shared]
    fin_cases clock
    · change indexedOutput k (cnotPayload k port (chooseQuery flag pre work)) t i =
        Input.ofList ([GateCode.cnot p q].flatMap putGate)
      rw [cnotPayload_output _ _ _ _ _ room,portVal,selected,preVal]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    · change indexedOutput k (hPayload k work) t i = Input.ofList ([GateCode.H w].flatMap putGate)
      rw [hPayload_output _ _ _ _ room,workVal]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    · change indexedOutput k (cnotPayload k port work) t i = Input.ofList ([GateCode.cnot p w].flatMap putGate)
      rw [cnotPayload_output _ _ _ _ _ room,portVal,workVal]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    · change indexedOutput k (hPayload k work) t i = Input.ofList ([GateCode.H w].flatMap putGate)
      rw [hPayload_output _ _ _ _ room,workVal]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  · have first : clock = 0 := Fin.ext (enabled.resolve_right shared)
    subst clock
    have selected : (chooseQuery flag pre work).eval t i = work.eval t i := by
      have off : flag.eval t i = 0 := by
        change (sharedPortPrepQuery pair wire).eval t i = 0
        rw [guard,decide_eq_false shared]
        rfl
      rw [choose,off,ite_eq_right (by decide)]
    rw [alignedPortLaterGates_codes_ordinary 0 s h rows order old oldInj J a shared]
    change indexedOutput k (cnotPayload k port (chooseQuery flag pre work)) t i =
      Input.ofList ([GateCode.cnot p w].flatMap putGate)
    rw [cnotPayload_output _ _ _ _ _ room,portVal,selected,workVal]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

end

end DepthReduction.Uniform.TerminalMergeReceiver
