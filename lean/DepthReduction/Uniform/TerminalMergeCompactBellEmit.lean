module

public import DepthReduction.Uniform.TerminalMergeExteriorEnter
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit all Bell gates in two clocks directly from the source sites -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSerializedChain TerminalMergeSchedule TerminalNamedCut TerminalMergeBanks
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private def bellRowField (i : ℕ) : Query := .reindex ordinalField (smallQuery i)

/-- Read one gate of the two-clock site record. The singleton row headers
are omitted because the enclosing scan counts all selected gates together. -/
private def selectBellGate (had : Bool) : Transducer :=
  if had then (unaryStream (smallQuery 0)).append (unaryStream (bellRowField 6))
  else (unaryStream (smallQuery 3)).append
    ((unaryStream (bellRowField 2)).append (unaryStream (bellRowField 3)))

private theorem selectBellGate_output (had : Bool) (data port : ℕ) :
    let rows := ([[GateCode.cnot data port],[.H data]] : List (List GateCode))
    let gate := if had then GateCode.H data else .cnot data port
    (selectBellGate had).output (Input.ofList (rows.flatMap (putList putGate))) = Input.ofList (putGate gate) := by
  let tape := Input.ofList ([1,3,data,port,1,0,data].flatMap putNat)
  have bytes : Input.ofList (([[GateCode.cnot data port],[.H data]] : List (List GateCode)).flatMap (putList putGate)) = tape := by
    change Input.ofList _ = Input.ofList _
    simp [putList,putGate,List.append_assoc]
  have f₂ : (bellRowField 2).eval tape 0 = data := by
    rw [bellRowField,Query.eval,smallQuery_eval]
    exact ordinalField_eval [1,3,data,port,1,0,data] ⟨2,by change 2 < 7; decide⟩
  have f₃ : (bellRowField 3).eval tape 0 = port := by
    rw [bellRowField,Query.eval,smallQuery_eval]
    exact ordinalField_eval [1,3,data,port,1,0,data] ⟨3,by change 3 < 7; decide⟩
  have f₆ : (bellRowField 6).eval tape 0 = data := by
    rw [bellRowField,Query.eval,smallQuery_eval]
    exact ordinalField_eval [1,3,data,port,1,0,data] ⟨6,by change 6 < 7; decide⟩
  dsimp only
  rw [bytes]
  cases had
  · simp only [selectBellGate,Bool.false_eq_true,ite_false,Transducer.append_output,unaryStream_output,
      smallQuery_eval,f₂,f₃,Input.append_ofList,putGate,List.append_assoc]
  · simp only [selectBellGate,ite_true,Transducer.append_output,unaryStream_output,
      smallQuery_eval,f₆,Input.append_ofList,putGate]

/-- Use exactly the admitted Bell sites and the original source address
queries, but emit only the selected half of each site’s record. -/
@[no_expose] def compactExteriorBellRowSerializer (had : Bool) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let rank := exteriorSlotOld slot
  let resolve := fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  selectedGateRowSerializer exteriorPairCount (exteriorPairAdmitted pair wire)
    (indexedComp k (selectBellGate had) (exteriorBellRows k resolve pair wire rank))

/-- The gate row at one source site, in the same numerical chart and
occurrence order as the original site compiler. -/
def compactExteriorBellSiteGates (had : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) : List GateCode :=
  ((exteriorSiteClocks false s h rows name inj j)[if had then 1 else 0]?).getD []

theorem compactExteriorBellRowSerializer_output (had : Bool) (banks : Transducer)
    (oldWidth retiredWidth : Query) (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (compactExteriorBellRowSerializer had banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate ((List.finRange _).flatMap
        (compactExteriorBellSiteGates had s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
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
  let flag := exteriorPairAdmitted pair wire
  let resolve := fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  let sites := exteriorBellRows k resolve pair wire rank
  let payload := indexedComp k (selectBellGate had) sites
  let codes := compactExteriorBellSiteGates had s h rows old oldInj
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
    have keep := exteriorPairAdmitted_eval pair wire c name inj cuts table J a j.val pVal wVal
    by_cases good : inPair c J.val a.val = true
    · let b : ActiveY c J := ⟨a,good⟩
      let e := endpointAmbient s h rows old oldInj
      let data := (e (wl (dataPos J b))).val
      let port := (e (wl (portPos J b))).val
      have row : exteriorSiteClocks false s h rows old oldInj j = [[.cnot data port],[.H data]] := by
        change (if live : inPair c J.val a.val = true then exteriorBellSiteClocks s h rows old oldInj J ⟨a,live⟩ else []) = _
        rw [dite_eq_left good]
        rfl
      have selected : codes j = [if had then .H data else .cnot data port] := by
        change ((exteriorSiteClocks false s h rows old oldInj j)[if had then 1 else 0]?).getD [] = _
        rw [row]
        cases had <;> rfl
      rw [selected,show flag.eval t j.val = true.toNat by rw [keep,good]]
      refine ⟨rfl,by simp,fun _ => ?_⟩
      have bytes := resolvedBellRows_output k banks oldWidth retiredWidth pair wire rank s name inj cuts table h rows
        bankExact oldExact retExact j.val (room j) J b pVal wVal ordinal
      change indexedOutput k (indexedComp k (selectBellGate had) sites) t j.val = _
      rw [indexedComp_output _ _ _ _ _ (room j),show indexedOutput k sites t j.val = _ from bytes]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using selectBellGate_output had data port
    · have off : inPair c J.val a.val = false := Bool.eq_false_iff.mpr good
      have row : exteriorSiteClocks false s h rows old oldInj j = [] := by
        change (if live : inPair c J.val a.val = true then exteriorBellSiteClocks s h rows old oldInj J ⟨a,live⟩ else []) = _
        rw [dite_eq_right good]
      have empty : codes j = [] := by
        change ((exteriorSiteClocks false s h rows old oldInj j)[if had then 1 else 0]?).getD [] = _
        rw [row]
        rfl
      rw [empty,show flag.eval t j.val = false.toNat by rw [keep,off]]
      simp
  change (selectedGateRowSerializer exteriorPairCount flag payload).output t = _
  rw [selectedGateRowSerializer_output exteriorPairCount flag payload t (fun j => codes (j.cast size))
    (fun j => (one (j.cast size)).1) (fun j => (one (j.cast size)).2.1) (fun j => (one (j.cast size)).2.2)]
  congr 2
  have same (a b : ℕ) (p : a = b) (f : Fin b → List GateCode) :
      ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
    subst b
    rfl
  exact same _ _ size codes

/-- Emit a counted two-clock list in CNOT-then-H order. -/
@[no_expose] def compactExteriorBellClocks (banks : Transducer) (oldWidth retiredWidth : Query) : Transducer :=
  (unaryStream (smallQuery 2)).append ((compactExteriorBellRowSerializer false banks oldWidth retiredWidth).append
    (compactExteriorBellRowSerializer true banks oldWidth retiredWidth))

theorem compactExteriorBellClocks_output (banks : Transducer)
    (oldWidth retiredWidth : Query) (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (compactExteriorBellClocks banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) ([false,true].map fun had => (List.finRange _).flatMap
        (compactExteriorBellSiteGates had s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
  rw [compactExteriorBellClocks,Transducer.append_output,Transducer.append_output,unaryStream_output,smallQuery_eval,
    compactExteriorBellRowSerializer_output false banks oldWidth retiredWidth s name inj cuts table h rows
      bankExact oldExact retExact,
    compactExteriorBellRowSerializer_output true banks oldWidth retiredWidth s name inj cuts table h rows
      bankExact oldExact retExact,Input.append_ofList,Input.append_ofList]
  simp [putList]

/-- The raw input Clifford with one routing row and two Bell rows. -/
def rawCompactEnterSerializer (bound : ℕ) (oldWidth : Query) : Transducer :=
  prependExteriorRow (rawInputRoutingRow bound oldWidth)
    (compactExteriorBellClocks (rawExteriorBanks bound) oldWidth retiredWidthQuery)

/-- The ordinary production circuit frame, now carrying the compact entry. -/
def rawCompactPhysicalEnterCode (bound : ℕ) (oldWidth : Query) : Transducer :=
  (unaryStream (Query.addLengths oldWidth (rawExteriorFreshWidth bound))).append
    (rawCompactEnterSerializer bound oldWidth)

/-- The three physical input clocks in the original extraction chart. -/
def compactExteriorInputClocks (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name) : List (List GateCode) :=
  let rows := factorExpandedBanks h
  sortedBoundaryRow (physicalInputRoutingCut s h rows name inj) ::
    ([false,true].map fun had => (List.finRange _).flatMap (compactExteriorBellSiteGates had s h rows name inj))

private theorem rawCompactEnterSerializer_data (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val)))))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    (Query.addLengths oldWidth (rawExteriorFreshWidth bound)).eval t 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain) ∧
    (rawCompactEnterSerializer bound oldWidth).output t = Input.ofList (putList (putList putGate)
      (compactExteriorInputClocks s h (fun x => name x.val) (inj.comp Subtype.val_injective))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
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
  have bell := compactExteriorBellClocks_output banks oldWidth retiredWidthQuery
    s name inj cuts table h rows exactBanks oldExact retired
  refine ⟨?_,prependExteriorRow_output _ _ t _ _ routing bell⟩
  change oldWidth.eval t 0 + (rawExteriorFreshWidth bound).eval t 0 = _
  rw [oldExact,fresh]

/-- Exact counted entry bytes on the same symbolic occurrence witness
used to number the extraction. -/
theorem rawCompactEnterSerializer_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val)))))) :
    (rawCompactEnterSerializer bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate)
        (compactExteriorInputClocks s h (fun x => name x.val) (inj.comp Subtype.val_injective))) :=
  (rawCompactEnterSerializer_data bound oldWidth s name inj cuts table hd hro degree oldExact h symbolic).2

/-- Exact production entry bytes including the source-computed physical width. -/
theorem rawCompactPhysicalEnterCode_output (bound : ℕ) (oldWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (degree : DegreeLE s.chain bound)
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (symbolic : (rawMergedBanks bound).output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun x : s.chain.Register => name x.val)))))) :
    (rawCompactPhysicalEnterCode bound oldWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putNat ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)) ++
        putList (putList putGate)
          (compactExteriorInputClocks s h (fun x => name x.val) (inj.comp Subtype.val_injective))) := by
  obtain ⟨width,bytes⟩ := rawCompactEnterSerializer_data bound oldWidth s name inj cuts table hd hro degree
    oldExact h symbolic
  rw [rawCompactPhysicalEnterCode,Transducer.append_output,unaryStream_output,width,bytes,Input.append_ofList]

end

end DepthReduction.Uniform.TerminalMergeReceiver
