module

public import DepthReduction.Uniform.TerminalMergeCompactEntryDecode
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit the source-selected outgoing swaps in three parallel clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
  ExtractionClifford TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalSeedSerialize TerminalNamedCut TerminalSerializedChain ShorProductCoefficientStream
  ShorProductExtensionPacking ShorWideStream
open ShorIntervalTreeClock (gates family_gates portEmbedding)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

local instance compactExitFreshDecEq (s : RoundState) : DecidableEq (mergeEmitter.fresh s).Wire :=
  (mergeEmitter.fresh s).decidable
local instance compactExitWireDecEq (s : RoundState) : DecidableEq (s.old.sum (mergeEmitter.fresh s)).Wire :=
  (s.old.sum (mergeEmitter.fresh s)).decidable

private def swapRowField (i : ℕ) : Query := .reindex ordinalField (smallQuery i)

private def selectSwapGate (back : Bool) : Transducer :=
  let left := swapRowField 2
  let right := swapRowField 3
  let (src,dst) := if back then (right,left) else (left,right)
  (unaryStream (smallQuery 3)).append ((unaryStream src).append (unaryStream dst))

private theorem selectSwapGate_output (back : Bool) (left right : ℕ) :
    let rows := ([[GateCode.cnot left right],[.cnot right left],[.cnot left right]] : List (List GateCode))
    (selectSwapGate back).output (Input.ofList (rows.flatMap (putList putGate))) =
      Input.ofList (putGate (if back then GateCode.cnot right left else .cnot left right)) := by
  let fields := [1,3,left,right,1,3,right,left,1,3,left,right]
  let tape := Input.ofList (fields.flatMap putNat)
  have bytes : Input.ofList (([[GateCode.cnot left right],[.cnot right left],[.cnot left right]] :
      List (List GateCode)).flatMap (putList putGate)) = tape := by
    change Input.ofList _ = Input.ofList _
    simp [putList,putGate,List.append_assoc,fields]
  have leftField : (swapRowField 2).eval tape 0 = left := by
    rw [swapRowField,Query.eval,smallQuery_eval]
    exact ordinalField_eval fields ⟨2,by change 2 < 12; decide⟩
  have rightField : (swapRowField 3).eval tape 0 = right := by
    rw [swapRowField,Query.eval,smallQuery_eval]
    exact ordinalField_eval fields ⟨3,by change 3 < 12; decide⟩
  dsimp only
  rw [bytes]
  cases back <;> simp only [selectSwapGate,Bool.false_eq_true,ite_true,ite_false,
    Transducer.append_output,unaryStream_output,smallQuery_eval,leftField,rightField,Input.append_ofList,
    putGate,List.append_assoc]

@[no_expose] def compactExteriorSwapRowSerializer (back : Bool) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let rank := exteriorSlotOld slot
  let resolve := fun key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  selectedGateRowSerializer exteriorPairCount (exteriorSwapAdmitted pair wire)
    (indexedComp k (selectSwapGate back) (exteriorSwapRows k rank (resolve (exteriorWorkCode pair wire))))

def compactExteriorSwapSiteGates (back : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : BellSlots s.chain) : List GateCode :=
  ((exteriorSiteClocks true s h rows name inj j)[if back then 1 else 0]?).getD []

theorem compactExteriorSwapRowSerializer_output (back : Bool) (banks : Transducer)
    (oldWidth retiredWidth : Query) (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (compactExteriorSwapRowSerializer back banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate ((List.finRange _).flatMap
        (compactExteriorSwapSiteGates back s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let rank := exteriorSlotOld slot
  let n := nPairs c * (activeNames c).length
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let flag := exteriorSwapAdmitted pair wire
  let resolve := fun key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  let sites := exteriorSwapRows k rank (resolve (exteriorWorkCode pair wire))
  let payload := indexedComp k (selectSwapGate back) sites
  let codes := compactExteriorSwapSiteGates back s h rows old oldInj
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have room (j : Fin n) : j.val < (t.length+2)^k := j.isLt.trans (size ▸ exteriorPairCount.eval_lt t 0)
  have one (j : Fin n) : flag.eval t j.val = (decide (codes j ≠ [])).toNat ∧
      (codes j).length ≤ 1 ∧
      (codes j ≠ [] → indexedOutput k payload t j.val = Input.ofList ((codes j).flatMap putGate)) := by
    let J := (E.symm j).1
    let q := (E.symm j).2
    let a := (activeDepthLayout c).symm q
    have split := congrArg Fin.val (E.apply_symm_apply j)
    change q.val + (activeNames c).length * J.val = j.val at split
    have addr : slot.eval t j.val = J.val*(activeNames c).length+q.val := by
      rw [positionQuery_eval _ _ _ (room j)]
      simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
    obtain ⟨pVal,rVal,wVal⟩ := exteriorSlot_eval k slot c name inj cuts j.val (room j) J q addr
    have ordinal : rank.eval t j.val = (activeDepthLayout c a).val := by
      rw [rVal,show a = (activeDepthLayout c).symm q from rfl,Equiv.apply_symm_apply]
    have keep := exteriorSwapAdmitted_eval pair wire c name inj cuts table hd J a j.val pVal wVal
    have row : exteriorSiteClocks true s h rows old oldInj j =
        (outAt c J a).elim [] (exteriorSwapSiteClocks s h rows old oldInj J) := rfl
    cases hit : outAt c J a with
    | none =>
      have empty : codes j = [] := by
        change ((exteriorSiteClocks true s h rows old oldInj j)[if back then 1 else 0]?).getD [] = _
        rw [row,hit]
        rfl
      rw [empty,show flag.eval t j.val = 0 by rw [keep,hit]; rfl]
      simp
    | some b =>
      let e := endpointAmbient s h rows old oldInj
      let left := (e (.inl (.inl b.val))).val
      let right := (e (wl (workPos J b))).val
      have selected : codes j = [if back then .cnot right left else .cnot left right] := by
        change ((exteriorSiteClocks true s h rows old oldInj j)[if back then 1 else 0]?).getD [] = _
        rw [row,hit]
        cases back <;> rfl
      rw [selected,show flag.eval t j.val = 1 by rw [keep,hit]; rfl]
      refine ⟨rfl,by simp,fun _ => ?_⟩
      have eq : b.val = a := outAt_spec hit
      have bytes := resolvedSwapRows_output k banks oldWidth retiredWidth pair wire rank s name inj cuts table h rows
        bankExact oldExact retExact j.val (room j) J b pVal (eq ▸ wVal) (eq ▸ ordinal)
      change indexedOutput k (indexedComp k (selectSwapGate back) sites) t j.val = _
      rw [indexedComp_output _ _ _ _ _ (room j),show indexedOutput k sites t j.val = _ from bytes]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using selectSwapGate_output back left right
  change (selectedGateRowSerializer exteriorPairCount flag payload).output t = _
  rw [selectedGateRowSerializer_output exteriorPairCount flag payload t (fun j => codes (j.cast size))
    (fun j => (one (j.cast size)).1) (fun j => (one (j.cast size)).2.1) (fun j => (one (j.cast size)).2.2)]
  congr 2
  have same (a b : ℕ) (p : a = b) (f : Fin b → List GateCode) :
      ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
    subst b
    rfl
  exact same _ _ size codes

@[no_expose] def compactExteriorSwapClocks (banks : Transducer) (oldWidth retiredWidth : Query) : Transducer :=
  let forward := compactExteriorSwapRowSerializer false banks oldWidth retiredWidth
  let reverse := compactExteriorSwapRowSerializer true banks oldWidth retiredWidth
  (unaryStream (smallQuery 3)).append (forward.append (reverse.append forward))

theorem compactExteriorSwapClocks_output (banks : Transducer)
    (oldWidth retiredWidth : Query) (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (compactExteriorSwapClocks banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) ([false,true,false].map fun back => (List.finRange _).flatMap
        (compactExteriorSwapSiteGates back s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  rw [compactExteriorSwapClocks]
  simp only [Transducer.append_output,unaryStream_output,smallQuery_eval,
    compactExteriorSwapRowSerializer_output _ banks oldWidth retiredWidth s name inj cuts table hd h rows
      bankExact oldExact retExact,Input.append_ofList]
  simp [putList]

/-- A selected output and the unique physical work receiver of its swap. -/
abbrev CompactSwapSite (c : ActiveChain) := {a : c.Register // (outRes c a).isSome}

private theorem pickedSwapRes {c : ActiveChain} (hd : IsHD c) (J : Fin (nPairs c))
    (a : c.Register) (b : ActiveY c J) (pick : outAt c J a = some b) :
    outRes c b.val = some (endpointRes c J b true) := by
  have last := outAt_last hd pick (Nat.lt_succ_self _)
  rw [← outAt_spec pick] at last
  exact outRes_of_owner (outOwner_eq hd b.property last)

def compactSwapSiteAt (c : ActiveChain) (j : BellSlots c) : Option (CompactSwapSite c) :=
  (exteriorSwapKey j).bind fun a => if yes : (outRes c a).isSome then some ⟨a,yes⟩ else none

private theorem compactSwapSiteAt_key (c : ActiveChain) (hd : IsHD c) (j : BellSlots c) :
    (compactSwapSiteAt c j).map Subtype.val = exteriorSwapKey j := by
  let q := finProdFinEquiv.symm j
  let a := (activeDepthLayout c).symm q.2
  cases hit : outAt c q.1 a with
  | none =>
    have off : exteriorSwapKey j = none := congrArg (Option.map Subtype.val) hit
    simp only [compactSwapSiteAt,off,Option.bind_none,Option.map_none]
  | some b =>
    have key : exteriorSwapKey j = some b.val := congrArg (Option.map Subtype.val) hit
    have on : (outRes c b.val).isSome := by rw [pickedSwapRes hd q.1 a b hit]; rfl
    simp only [compactSwapSiteAt,key,Option.bind_some,dite_eq_left on,Option.map_some]

def compactSwapOrder (c : ActiveChain) : List (CompactSwapSite c) :=
  (List.finRange _).filterMap (compactSwapSiteAt c)

theorem compactSwapOrder_nodup (c : ActiveChain) (hd : IsHD c) : (compactSwapOrder c).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [compactSwapOrder,List.map_filterMap]
  change (List.filterMap (fun j => (compactSwapSiteAt c j).map Subtype.val) _).Nodup
  simp only [compactSwapSiteAt_key c hd]
  exact (exteriorSwapKeys_perm c hd).nodup_iff.mpr ((Finset.nodup_toList _).filter _)

section PhysicalSwap

variable (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (old : s.chain.Register → ℕ) (inj : Function.Injective old)

/-- The selected old wire and its work wire form a disjoint pair across
admitted sites. -/
def physicalSwapPlacement : (Σ _ : CompactSwapSite s.chain, Bool) ↪ Fin (PhysicalEntryWidth s) :=
  let e := endpointAmbient s h rows old inj
  { toFun := fun ⟨a,flag⟩ => if flag then e (.inr ((outRes s.chain a.val).get a.property)) else e (.inl (.inl a.val))
    inj' := by
      rintro ⟨a,b⟩ ⟨x,y⟩ same
      cases b <;> cases y
      · have eq := e.injective same
        have ax : a = x := Subtype.ext (Sum.inl.inj (Sum.inl.inj eq))
        subst x
        rfl
      · have eq : (Sum.inl (.inl a.val) : Wl s.chain s.spectators.Wire) = .inr ((outRes s.chain x.val).get x.property) :=
          e.injective same
        contradiction
      · have eq : (Sum.inr ((outRes s.chain a.val).get a.property) : Wl s.chain s.spectators.Wire) = .inl (.inl x.val) :=
          e.injective same
        contradiction
      · have eq := Sum.inr.inj (e.injective same)
        have ar := (Option.some_get a.property).symm
        have xr := (Option.some_get x.property).symm
        have ax : a = x := Subtype.ext (outRes_injective ar (eq.symm ▸ xr))
        subst x
        rfl }

def physicalCompactSwaps : Program (Fin (PhysicalEntryWidth s)) :=
  FamilyPreparation.program (fun _ => Bool) (physicalSwapPlacement s h rows old inj)
    (compactSwapOrder s.chain) (compactSwapOrder_nodup s.chain hd) (fun _ => swapProg false true (by decide))

theorem physicalCompactSwaps_depth : depth (physicalCompactSwaps s hd h rows old inj) ≤ 3 :=
  FamilyPreparation.program_depth _ _ _ _ _ _ (fun _ _ => le_rfl)

include hd in
private theorem activeSwapSite_program (i : BellSlots s.chain) :
    exteriorSiteProgram true s h rows old inj i =
      (compactSwapSiteAt s.chain i).elim [] (fun a =>
        (swapProg false true (by decide)).map (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a))) := by
  let e := endpointAmbient s h rows old inj
  let q := finProdFinEquiv.symm i
  let a := (activeDepthLayout s.chain).symm q.2
  let localProg := fun v => (swapProg false true (by decide)).map
    (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) v))
  let p := (compactSwapSiteAt s.chain i).elim [] localProg
  have original := exteriorSiteProgram_encode true s h rows old inj i
  suffices exact : (encode p).clocks = exteriorSiteClocks true s h rows old inj i by
    let readClocks (clocks : List (List GateCode)) : Option (Program (Fin (PhysicalEntryWidth s))) :=
      (CircuitCode.mk (PhysicalEntryWidth s) clocks).decode
    have both := congrArg readClocks (original.trans exact.symm)
    change (encode (exteriorSiteProgram true s h rows old inj i)).decode = (encode p).decode at both
    simpa only [decode_encode,Option.some.injEq] using both
  change (encode p).clocks = (outAt s.chain q.1 a).elim [] _
  cases hit : outAt s.chain q.1 a with
  | none =>
    have key : exteriorSwapKey i = none := congrArg (Option.map Subtype.val) hit
    have off : compactSwapSiteAt s.chain i = none := by simp only [compactSwapSiteAt,key,Option.bind_none]
    simp only [p,off,Option.elim_none]
    rfl
  | some b =>
    have receiver := pickedSwapRes hd q.1 a b hit
    let v : CompactSwapSite s.chain := ⟨b.val, by rw [receiver]; rfl⟩
    have key : exteriorSwapKey i = some b.val := congrArg (Option.map Subtype.val) hit
    have live : (outRes s.chain b.val).isSome := v.property
    have on : compactSwapSiteAt s.chain i = some v := by
      simp only [compactSwapSiteAt,key,Option.bind_some,dite_eq_left live]
      rfl
    have r : ((outRes s.chain v.val).get v.property) = endpointRes s.chain q.1 b true :=
      Option.get_of_eq_some v.property receiver
    have src : portEmbedding (physicalSwapPlacement s h rows old inj) v false = e (.inl (.inl b.val)) := rfl
    have dst : portEmbedding (physicalSwapPlacement s h rows old inj) v true = e (wl (workPos q.1 b)) :=
      congrArg (fun q => e (.inr q)) r
    simp only [p,on,Option.elim_some,localProg]
    change [[GateCode.cnot _ _],[GateCode.cnot _ _],[GateCode.cnot _ _]] = _
    rw [src,dst]
    rfl

theorem physicalCompactSwaps_run (ψ : Ket (Fin (PhysicalEntryWidth s))) :
    run (physicalCompactSwaps s hd h rows old inj) ψ =
      run ((List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj)) ψ := by
  unfold physicalCompactSwaps
  rw [Relay.family_seq]
  unfold compactSwapOrder
  have plan (l : List (BellSlots s.chain)) (φ : Ket (Fin (PhysicalEntryWidth s))) :
      (l.filterMap (compactSwapSiteAt s.chain)).foldl (fun x a => run
        (Seed.Native.Spatial.placed (Relay.member (fun _ => Bool) (physicalSwapPlacement s h rows old inj) a)
          (swapProg false true (by decide))) x) φ =
        run (l.flatMap (exteriorSiteProgram true s h rows old inj)) φ := by
    induction l generalizing φ with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons,List.flatMap_cons,run_append,activeSwapSite_program s hd h rows old inj i]
      cases hs : compactSwapSiteAt s.chain i with
      | none => exact ih φ
      | some a =>
        rw [List.foldl_cons,ih]
        apply congrArg (run (l.flatMap _))
        unfold Seed.Native.Spatial.placed
        rw [Relay.parallel_seq,List.map_nil,run_nil]
        rfl
  exact plan _ _

private theorem physicalCompactSwaps_clock (k : ℕ) :
    (gates (physicalCompactSwaps s hd h rows old inj) k).map GateCode.encode =
      (List.finRange _).flatMap (fun i => (exteriorSiteClocks true s h rows old inj i)[k]?.getD []) := by
  unfold physicalCompactSwaps compactSwapOrder
  rw [family_gates,List.map_flatMap]
  have every (l : List (BellSlots s.chain)) :
      ((l.filterMap (compactSwapSiteAt s.chain)).flatMap fun a =>
        ((gates (swapProg false true (by decide)) k).map
          (Gate.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a))).map GateCode.encode) =
      l.flatMap (fun i => (exteriorSiteClocks true s h rows old inj i)[k]?.getD []) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons,List.flatMap_cons,← exteriorSiteProgram_encode true s h rows old inj i,
        activeSwapSite_program s hd h rows old inj i]
      cases hs : compactSwapSiteAt s.chain i with
      | none =>
        change _ = (encode ([] : Program (Fin (PhysicalEntryWidth s)))).clocks[k]?.getD [] ++ _
        rw [show (encode ([] : Program (Fin (PhysicalEntryWidth s)))).clocks = [] from rfl,
          List.getElem?_nil,Option.getD_none,List.nil_append]
        exact ih
      | some a =>
        let e := portEmbedding (physicalSwapPlacement s h rows old inj) a
        let p := swapProg false true (by decide)
        have codes : ((gates p k).map (Gate.rename e)).map GateCode.encode =
            (encode (p.map (Layer.rename e))).clocks[k]?.getD [] := by
          rw [← ShorIntervalTreeClock.rename_gates e p k]
          simp only [gates,encode,List.getElem?_map]
          cases p[k]? <;> rfl
        rw [List.flatMap_cons,ih]
        exact congrArg (· ++ _) codes
  exact every _

/-- The output boundary followed by the three parallel SWAP rows. -/
def physicalCompactPre (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) :
    Program (Fin (PhysicalEntryWidth s)) :=
  let p := physicalCompactSwaps s hd h rows old inj
  sortedBoundary (physicalOutputHadamardCut s h rows order old inj) ::
    [p[0]?.getD idle,p[1]?.getD idle,p[2]?.getD idle]

theorem physicalCompactPre_depth (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) :
    depth (physicalCompactPre s hd h rows old inj order) = 4 := rfl

theorem physicalCompactPre_clocks (order : List.Forall₂ List.Perm rows (transportedBanks bs h)) :
    (encode (physicalCompactPre s hd h rows old inj order)).clocks =
      sortedBoundaryRow (physicalOutputHadamardCut s h rows order old inj) ::
        ([false,true,false].map fun back => (List.finRange _).flatMap (compactExteriorSwapSiteGates back s h rows old inj)) := by
  have repeats (j : BellSlots s.chain) : (exteriorSiteClocks true s h rows old inj j)[2]?.getD [] =
      (exteriorSiteClocks true s h rows old inj j)[0]?.getD [] := by
    dsimp only [exteriorSiteClocks,ite_true]
    cases outAt s.chain (finProdFinEquiv.symm j).1 ((activeDepthLayout s.chain).symm (finProdFinEquiv.symm j).2) <;> rfl
  unfold physicalCompactPre compactExteriorSwapSiteGates
  simp only [encode,List.map_cons,List.map_nil,sortedBoundaryRow_encode,Bool.false_eq_true,ite_true,ite_false]
  change _ :: (gates (physicalCompactSwaps s hd h rows old inj) 0).map GateCode.encode ::
    (gates (physicalCompactSwaps s hd h rows old inj) 1).map GateCode.encode ::
    [(gates (physicalCompactSwaps s hd h rows old inj) 2).map GateCode.encode] = _
  rw [physicalCompactSwaps_clock s hd h rows old inj 0,physicalCompactSwaps_clock s hd h rows old inj 1,
    physicalCompactSwaps_clock s hd h rows old inj 2]
  have last : (List.finRange _).flatMap (fun j => (exteriorSiteClocks true s h rows old inj j)[2]?.getD []) =
      (List.finRange _).flatMap (fun j => (exteriorSiteClocks true s h rows old inj j)[0]?.getD []) :=
    List.flatMap_congr (fun j _ => repeats j)
  rw [last]

theorem physicalCompactPre_run (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (ψ : Ket (Fin (PhysicalEntryWidth s))) :
    run (physicalCompactPre s hd h rows old inj order) ψ =
      run (sortedBoundary (physicalOutputHadamardCut s h rows order old inj) ::
        ((List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj))) ψ := by
  let p := physicalCompactSwaps s hd h rows old inj
  have dep : p.length ≤ 3 := physicalCompactSwaps_depth ..
  have pad (φ : Ket (Fin (PhysicalEntryWidth s))) :
      run [p[0]?.getD idle,p[1]?.getD idle,p[2]?.getD idle] φ = run p φ := by
    generalize p = l at dep ⊢
    rcases l with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩
    · simp [run,idle]
    · simp [run,idle]
    · simp [run,idle]
    · rfl
    · simp only [List.length_cons] at dep
      omega
  change run [p[0]?.getD idle,p[1]?.getD idle,p[2]?.getD idle]
      (sweep (sortedBoundary (physicalOutputHadamardCut s h rows order old inj)).gates ψ) = _
  rw [pad]
  exact physicalCompactSwaps_run s hd h rows old inj _

private theorem physicalCompactSwaps_gate_inclusion (k : ℕ) {g : Gate (Fin (PhysicalEntryWidth s))}
    (given : g ∈ gates (physicalCompactSwaps s hd h rows old inj) k) :
    ∃ l ∈ (List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj), g ∈ l.gates := by
  have atGate := given
  rw [physicalCompactSwaps,family_gates] at atGate
  obtain ⟨a,ha,gateMem⟩ := List.mem_flatMap.mp atGate
  obtain ⟨j,hj,selected⟩ := List.mem_filterMap.mp ha
  let placed := (swapProg false true (by decide)).map
    (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a))
  have exactProgram : exteriorSiteProgram true s h rows old inj j = placed := by
    rw [activeSwapSite_program s hd h rows old inj,selected]
    rfl
  have member : g ∈ gates placed k := by
    change g ∈ gates ((swapProg false true (by decide)).map
      (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a))) k
    rw [ShorIntervalTreeClock.rename_gates]
    exact gateMem
  cases hit : placed[k]? with
  | none =>
    exact (List.not_mem_nil (a := g) (by simpa only [gates,hit,Option.getD_none,idle] using member)).elim
  | some l =>
    have ls : l ∈ placed := List.mem_of_getElem? hit
    exact ⟨l,List.mem_flatMap.mpr ⟨j,hj,exactProgram.symm ▸ ls⟩,
      by simpa only [gates,hit,Option.getD_some] using member⟩


private theorem physicalCompactPre_gate_serial (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {l : Layer (Fin (PhysicalEntryWidth s))} (hl : l ∈ physicalCompactPre s hd h rows old inj order)
    {g : Gate (Fin (PhysicalEntryWidth s))} (hg : g ∈ l.gates) :
    ∃ site ∈ sortedBoundary (physicalOutputHadamardCut s h rows order old inj) ::
      (List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj), g ∈ site.gates := by
  rw [physicalCompactPre,List.mem_cons] at hl
  rcases hl with rfl | swapLayer
  · exact ⟨_,List.mem_cons_self ..,hg⟩
  · have atRow : ∃ k, g ∈ gates (physicalCompactSwaps s hd h rows old inj) k := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at swapLayer
      rcases swapLayer with rfl | rfl | rfl
      · exact ⟨0,hg⟩
      · exact ⟨1,hg⟩
      · exact ⟨2,hg⟩
    obtain ⟨k,atRow⟩ := atRow
    obtain ⟨site,inside,member⟩ := physicalCompactSwaps_gate_inclusion s hd h rows old inj k atRow
    exact ⟨site,List.mem_cons_of_mem _ inside,member⟩

/-- The compact pre preserves the exact physical support restriction of the
source's serial output boundary and swaps. -/
theorem physicalCompactPre_touches (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {w : Fin (PhysicalEntryWidth s)}
    (touch : Relay.Touches (physicalCompactPre s hd h rows old inj order) w) :
    Relay.Touches (sortedBoundary (physicalOutputHadamardCut s h rows order old inj) ::
      (List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj)) w := by
  obtain ⟨l,hl,g,hg,hw⟩ := touch
  obtain ⟨site,inList,inLayer⟩ := physicalCompactPre_gate_serial s hd h rows old inj order hl hg
  exact ⟨site,inList,g,inLayer,hw⟩

include hd in
private theorem serialSwapLayer_mem (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (j : BellSlots s.chain) (l : Layer (Fin (PhysicalEntryWidth s)))
    (given : l ∈ exteriorSiteProgram true s h rows old inj j) :
    l ∈ (outSwaps s.chain s.spectators.Wire).map
      (Layer.rename (extractionAmbient s h rows order old inj).toEmbedding) := by
  let e := extractionAmbient s h rows order old inj
  rw [activeSwapSite_program s hd h rows old inj] at given
  cases hit : compactSwapSiteAt s.chain j with
  | none =>
    rw [hit,Option.elim_none] at given
    exact (List.not_mem_nil (a := l) given).elim
  | some a =>
    rw [hit,Option.elim_some] at given
    let r := (outRes s.chain a.val).get a.property
    have chosen : outRes s.chain a.val = some r := (Option.some_get a.property).symm
    have left : portEmbedding (physicalSwapPlacement s h rows old inj) a false = e (.inl (.inl a.val)) := rfl
    have right : portEmbedding (physicalSwapPlacement s h rows old inj) a true = e (.inr r) := by
      obtain ⟨⟨J,b⟩,_,hr⟩ := outRes_spec chosen
      change endpointAmbient s h rows old inj (.inr r) = e (.inr r)
      rw [hr]
      exact (extractionAmbient_endpoint s h rows order old inj J b true).symm
    let src := swapProg (.inl (.inl a.val) : Wl s.chain s.spectators.Wire) (.inr r) (by simp)
    have same : (swapProg false true (by decide)).map
        (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a)) =
        src.map (Layer.rename e.toEmbedding) := by
      simp only [src,swapProg,Circuit.serial,List.map_cons,List.map_nil,Layer.rename,Gate.rename,
        left,right,Equiv.coe_toEmbedding]
    change l ∈ (swapProg false true (by decide)).map
      (Layer.rename (portEmbedding (physicalSwapPlacement s h rows old inj) a)) at given
    rw [same] at given
    obtain ⟨layer,member,rfl⟩ := List.mem_map.mp given
    apply List.mem_map.mpr
    refine ⟨layer,?_ ,rfl⟩
    unfold outSwaps
    exact List.mem_flatMap.mpr ⟨a.val,Finset.mem_toList.mpr (Finset.mem_univ _),by
      rw [chosen,Option.elim_some]; exact member⟩

/-- Every gate of the compact pre occurs in the manuscript pre on the
same extraction chart. -/
theorem physicalCompactPre_gate_mem (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {l : Layer (Fin (PhysicalEntryWidth s))} (hl : l ∈ physicalCompactPre s hd h rows old inj order)
    {g : Gate (Fin (PhysicalEntryWidth s))} (hg : g ∈ l.gates) :
    ∃ site ∈ (preProg s.chain s.spectators.Wire).map
      (Layer.rename (extractionAmbient s h rows order old inj).toEmbedding), g ∈ site.gates := by
  let e := extractionAmbient s h rows order old inj
  obtain ⟨l,hl,hg⟩ := physicalCompactPre_gate_serial s hd h rows old inj order hl hg
  rw [List.mem_cons] at hl
  rw [preProg,List.map_append,List.map_singleton]
  rcases hl with rfl | swapLayer
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    have enabled : physicalOutputHadamardCut s h rows order old inj v = true := (List.mem_filter.mp hv).2
    rw [extractionChart_outputMask s h rows order old inj v] at enabled
    let pred := fun w : Wl s.chain s.spectators.Wire => match w with | .inr r => outHadamard s.chain r | _ => false
    have predEq : pred = extractionOutH s.chain s.spectators.Wire := by
      funext w
      cases w <;> rfl
    have enableAbstract : pred (e.symm v) = true := by rw [predEq]; exact enabled
    have inAbstract : Gate.H v ∈ ((outLayer s.chain s.spectators.Wire).rename e.toEmbedding).gates := by
      change Gate.H v ∈ ((outLayer s.chain s.spectators.Wire).gates.map (Gate.rename e.toEmbedding))
      refine List.mem_map.mpr ⟨Gate.H (e.symm v),?_,?_⟩
      · simp only [outLayer,TerminalChain.boundary]
        refine List.mem_map.mpr ⟨e.symm v,Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,?_⟩),rfl⟩
        generalize e.symm v = site at enableAbstract ⊢
        cases site <;> exact enableAbstract
      · exact congrArg Gate.H (e.apply_symm_apply v)
    exact ⟨_,List.mem_cons_self ..,inAbstract⟩
  · obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp swapLayer
    exact ⟨l,List.mem_cons_of_mem _ (serialSwapLayer_mem s hd h rows old inj order j l mem),hg⟩

/-- Compaction retains the physical support restriction of the named pre
on the extraction chart. -/
theorem physicalCompactPre_touches_abstract (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {w : Fin (PhysicalEntryWidth s)}
    (touch : Relay.Touches (physicalCompactPre s hd h rows old inj order) w) :
    Relay.Touches ((preProg s.chain s.spectators.Wire).map
      (Layer.rename (extractionAmbient s h rows order old inj).toEmbedding)) w := by
  obtain ⟨l,hl,g,hg,hw⟩ := touch
  obtain ⟨site,inList,inLayer⟩ := physicalCompactPre_gate_mem s hd h rows old inj order hl hg
  exact ⟨site,inList,g,inLayer,hw⟩

/-- The compact pre acts exactly as the renamed manuscript pre on every
physical ket of this chart. -/
theorem physicalCompactPre_run_abstract (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (ξ : Ket (Fin (PhysicalEntryWidth s))) :
    run (physicalCompactPre s hd h rows old inj order) ξ =
      run ((preProg s.chain s.spectators.Wire).map
        (Layer.rename (extractionAmbient s h rows order old inj).toEmbedding)) ξ := by
  let e := extractionAmbient s h rows order old inj
  let ψ := relabel e.symm ξ
  have act := exteriorPreOnExtractionChart_action s hd h rows order old inj ψ
  change run (sortedBoundary (physicalOutputHadamardCut s h rows order old inj) ::
      (List.finRange _).flatMap (exteriorSiteProgram true s h rows old inj)) (relabel e ψ) =
    relabel e (run (preProg s.chain s.spectators.Wire) ψ) at act
  rw [← physicalCompactPre_run s hd h rows old inj order,← rename_run e,
    Manuscript.Kernels.relabel_relabel_symm] at act
  exact act

/-- The compact pre contains only native Hadamards and CNOTs. -/
theorem physicalCompactPre_alphabet (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    {l : Layer (Fin (PhysicalEntryWidth s))} (hl : l ∈ physicalCompactPre s hd h rows old inj order)
    {g : Gate (Fin (PhysicalEntryWidth s))} (hg : g ∈ l.gates) :
    (∃ w, g = Gate.H w) ∨ ∃ u v q, g = Gate.cnot u v q := by
  obtain ⟨site,inList,inLayer⟩ := physicalCompactPre_gate_mem s hd h rows old inj order hl hg
  obtain ⟨ls,hs,rfl⟩ := List.mem_map.mp inList
  obtain ⟨gs,hm,rfl⟩ := List.mem_map.mp inLayer
  rw [preProg,List.singleton_append,List.mem_cons] at hs
  rcases hs with rfl | swapLayer
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨_,rfl⟩
  · obtain ⟨a,_,part⟩ := List.mem_flatMap.mp swapLayer
    cases hit : outRes s.chain a with
    | none => simp only [hit,Option.elim_none,List.mem_nil_iff] at part
    | some r =>
      simp only [hit,Option.elim_some,swapProg,Circuit.serial,List.map_cons,List.map_nil,
        List.mem_cons,List.mem_nil_iff,or_false] at part
      rcases part with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hm <;>
        exact Or.inr ⟨_,_,_,rfl⟩

end PhysicalSwap

/-- The four-clock pre on its own, in the production circuit frame. -/
def rawCompactPreSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  let head := outputIntervalRow bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
  prependExteriorRow head (compactExteriorSwapClocks banks oldWidth retiredWidthQuery)

def rawCompactPhysicalPreCode (bound : ℕ) (oldWidth : Query) : Transducer :=
  (unaryStream (Query.addLengths oldWidth (rawExteriorFreshWidth bound))).append
    (rawCompactPreSerializer bound oldWidth)

/-- The exact production pre bytes use the same source occurrence witness
as the selected extraction. -/
theorem rawCompactPhysicalPreCode_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let pre := physicalCompactPre s hd h rows old oldInj order
    (rawCompactPhysicalPreCode bound oldWidth).output t = Input.ofList (encode pre).bits := by
  intro t old oldInj rows order pre
  let banks := rawExteriorBanks bound
  have actual : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval s.chain name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h actual
  have outH := outputIntervalRow_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows actual oldExact fresh ret
  rw [outputIntervalCut_eq s h rows order old oldInj] at outH
  have swaps := compactExteriorSwapClocks_output banks oldWidth retiredWidthQuery s name inj cuts table hd
    h rows actual oldExact ret
  have preBytes := prependExteriorRow_output _ _ _ _ _ outH swaps
  rw [← physicalCompactPre_clocks s hd h rows old oldInj order] at preBytes
  have width : (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 = PhysicalEntryWidth s := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,fresh]
  rw [rawCompactPhysicalPreCode,Transducer.append_output,unaryStream_output,width,
    rawCompactPreSerializer,preBytes,Input.append_ofList]
  rfl

/-- The raw exit with parallel outgoing swaps and the original selected
extraction tail. -/
def rawCompactLeaveSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  let banks := rawExteriorBanks bound
  let head := outputIntervalRow bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
  let tail := rawExtractionClockList banks oldWidth retiredWidthQuery
    (selectedExtractionHeadQuery bound banks oldWidth retiredWidthQuery)
  countedClockAppend (prependExteriorRow head (compactExteriorSwapClocks banks oldWidth retiredWidthQuery)) tail

def rawCompactPhysicalExitCode (bound : ℕ) (oldWidth : Query) : Transducer :=
  (unaryStream (Query.addLengths oldWidth (rawExteriorFreshWidth bound))).append
    (rawCompactLeaveSerializer bound oldWidth)

/-- The physical production bytes preserve the actual selected frame and
its phase-exact action on arbitrary ambient kets. -/
theorem rawCompactPhysicalExitCode_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    let oldInj := inj.comp Subtype.val_injective
    let rows := factorExpandedBanks h
    let order := factorExpandedBanks_perm h
    let e := extractionAmbient s h rows order old oldInj
    let pre := physicalCompactPre s hd h rows old oldInj order
    let es := selectedExtractionAmbient s h rows order old oldInj
    let axes := (List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)
    let exit := pre ++ ((interactions axes).map (Layer.rename es.toEmbedding))
    (rawCompactPhysicalExitCode bound oldWidth).output t = Input.ofList (encode exit).bits ∧
      depth exit = 4 + (numberedExtractionClocks es axes).length ∧
      ∀ ψ : Ket (Wl s.chain s.spectators.Wire),
        run exit (relabel e ψ) = relabel e (run (selectedReceiverGadget s h).leave ψ) := by
  intro t old oldInj rows order e pre es axes exit
  let banks := rawExteriorBanks bound
  have bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks bound from rfl,rawExteriorBanks,Transducer.comp_output,symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval s.chain name inj cuts table
  have fresh := rawExteriorFreshWidth_eval bound s.chain name inj cuts table hd hro degree h bankExact
  have outH := outputIntervalRow_output bound banks oldWidth (rawExteriorFreshWidth bound) retiredWidthQuery
    s name inj cuts table hd hro degree h rows bankExact oldExact fresh ret
  rw [outputIntervalCut_eq s h rows order old oldInj] at outH
  have swaps := compactExteriorSwapClocks_output banks oldWidth retiredWidthQuery s name inj cuts table hd
    h rows bankExact oldExact ret
  have preBytes := prependExteriorRow_output _ _ _ _ _ outH swaps
  rw [← physicalCompactPre_clocks s hd h rows old oldInj order] at preBytes
  have tailBytes := rawSelectedExtractionClockList_output bound banks oldWidth retiredWidthQuery
    s name inj cuts table hd hro degree h rows order bankExact oldExact ret
  change _ = Input.ofList (putList (putList putGate) (numberedExtractionClocks es axes)) at tailBytes
  rw [numberedExtractionClocks_encode] at tailBytes
  have width : (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 = PhysicalEntryWidth s := by
    change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
    rw [oldExact,fresh]
  refine ⟨?_,?_,?_⟩
  · rw [rawCompactPhysicalExitCode,Transducer.append_output,unaryStream_output,width,
      rawCompactLeaveSerializer,countedClockAppend_output _ _ _ _ _ preBytes tailBytes,Input.append_ofList]
    change Input.ofList (putNat _ ++ putList (putList putGate)
      ((encode pre).clocks ++ (encode ((interactions axes).map (Layer.rename es.toEmbedding))).clocks)) = _
    simp only [exit,CircuitCode.bits,encode,List.map_append]
  · rw [numberedExtractionClocks_encode]
    simp only [exit,depth,List.length_append,encode,List.length_map]
    rfl
  · intro ψ
    obtain ⟨p,hread,action⟩ := selectedExtractionClocks_action s hd h e
    change (CircuitCode.mk (PhysicalEntryWidth s) (numberedExtractionClocks es axes)).decode = some p at hread
    rw [numberedExtractionClocks_encode] at hread
    change (encode ((interactions axes).map (Layer.rename es.toEmbedding))).decode = some p at hread
    rw [decode_encode,Option.some.injEq] at hread
    rw [← hread] at action
    change run (pre ++ (interactions axes).map (Layer.rename es.toEmbedding)) (relabel e ψ) = _
    rw [run_append,physicalCompactPre_run s hd h rows old oldInj order,
      exteriorPreOnExtractionChart_action s hd h rows order old oldInj ψ,action]
    apply congrArg (relabel e)
    rw [← run_append]
    rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
