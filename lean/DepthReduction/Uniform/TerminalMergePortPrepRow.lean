module

public import DepthReduction.Uniform.TerminalMergePortPrepFirst
public import DepthReduction.Uniform.TerminalMergeCopyFamilyEmit

/-! # The parallel first preparation clock for all teleportation ports -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def portPrepCount (pair wire : Query) : Query :=
  .arithAt .mul (exteriorPairAdmitted pair wire)
    (.arithAt .add (smallQuery 1) (sharedPortPrepQuery pair wire))

private def emptyPrepPayload : Transducer := ⟨smallQuery 0,smallQuery 0⟩

private theorem emptyPrepPayload_output (k : ℕ) (t : Input) (i : ℕ) :
    indexedOutput k emptyPrepPayload t i = Input.ofList [] := by
  have empty : (indexedOutput k emptyPrepPayload t i).length = 0 := smallQuery_eval _ _ _
  apply Input.eq_of_read (show (indexedOutput k emptyPrepPayload t i).length = (Input.ofList []).length from empty)
  intro j
  rw [Input.read,dite_eq_right (by rw [empty]; omega)]
  rfl

private def portPrepFirstPayload (k : ℕ) (banks : Transducer)
    (oldWidth retiredWidth pair wire : Query) : Transducer :=
  indexedVariableChoice k (exteriorPairAdmitted pair wire)
    (indexedComp k stripCopyRowCount (portPrepFirstAt k banks oldWidth retiredWidth pair wire))
    emptyPrepPayload

/-- All Bell and shared-port Hadamards in one row. The scanner contributes
zero, one, or two gates per candidate and writes a single gate count. -/
@[no_expose] def portPrepFirstRowSerializer (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let count := allocationSum exteriorPairCount (portPrepCount pair wire)
  let group := indexedRecordList exteriorPairCount (portPrepFirstPayload k banks oldWidth retiredWidth pair wire)
  (unaryStream count).append (stripCopyRowCount.comp group)

/-- Actual port preparation sites, placed through the same endpoint layout
used by the rest of the physical merge. Inactive candidates add no gates. -/
def portPrepFirstSiteGates (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    List (Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :=
  let (J,q) := finProdFinEquiv.symm j
  let a := (activeDepthLayout s.chain).symm q
  if live : inPair s.chain J.val a.val = true then
    let b : ActiveY s.chain J := ⟨a,live⟩
    (((pairData s.chain J).portProg b).headD idle).gates.map
      (Gate.rename (placedTelPort s h rows old inj J b))
  else []

set_option maxHeartbeats 850000 in
theorem portPrepFirstRowSerializer_output (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (portPrepFirstRowSerializer banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (((List.finRange _).flatMap
        (portPrepFirstSiteGates s h rows (fun x => name x.val) (inj.comp Subtype.val_injective))).map GateCode.encode)) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let n := nPairs c * (activeNames c).length
  let old : c.Register → ℕ := fun x => name x.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let E : Fin (nPairs c) × Fin (activeNames c).length ≃ Fin n := finProdFinEquiv
  let site := portPrepFirstSiteGates s h rows old oldInj
  let codes := fun j => (site j).map GateCode.encode
  let payload := portPrepFirstPayload k banks oldWidth retiredWidth pair wire
  let total := allocationSum exteriorPairCount (portPrepCount pair wire)
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have room (j : Fin n) : j.val < (t.length+2)^k := by
    have cap : exteriorPairCount.eval t 0 < (t.length+2)^k := exteriorPairCount.eval_lt t 0
    rw [size] at cap
    exact j.isLt.trans cap
  have one (j : Fin n) :
      indexedOutput k payload t j.val = Input.ofList ((codes j).flatMap putGate) ∧
        (portPrepCount pair wire).eval t j.val = (codes j).length := by
    let J := (E.symm j).1
    let rank := (E.symm j).2
    let a := (activeDepthLayout c).symm rank
    have split := congrArg Fin.val (E.apply_symm_apply j)
    change rank.val + (activeNames c).length * J.val = j.val at split
    have addr : slot.eval t j.val = J.val*(activeNames c).length+rank.val := by
      rw [positionQuery_eval _ _ _ (room j)]
      simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
    obtain ⟨pVal,_,wVal⟩ := exteriorSlot_eval k slot c name inj cuts j.val (room j) J rank addr
    have keep := exteriorPairAdmitted_eval pair wire c name inj cuts table J a j.val pVal wVal
    change (exteriorPairAdmitted pair wire).eval t j.val = _ at keep
    by_cases good : inPair c J.val a.val = true
    · let b : ActiveY c J := ⟨a,good⟩
      have atSite : site j = (((pairData s.chain J).portProg b).headD idle).gates.map
          (Gate.rename (placedTelPort s h rows old oldInj J b)) := by
        unfold site portPrepFirstSiteGates
        exact dite_eq_left good
      have gateCodes := placedPortProg_first_codes s h rows old oldInj J b
      have bytes := portPrepFirstAt_output k banks oldWidth retiredWidth pair wire s name inj cuts table
        h rows bankExact oldExact retExact j.val (room j) J b pVal wVal
      have shared := sharedPortPrepQuery_eval pair wire s.chain name cuts table J b j.val pVal wVal
      have numeric : (exteriorPairAdmitted pair wire).eval t j.val = true.toNat := by rw [keep,good]
      refine ⟨?_,?_⟩
      · change indexedOutput k (indexedVariableChoice k (exteriorPairAdmitted pair wire)
          (indexedComp k stripCopyRowCount (portPrepFirstAt k banks oldWidth retiredWidth pair wire))
          emptyPrepPayload) t j.val = _
        rw [indexedVariableChoice_output _ _ _ _ _ _ (room j) true numeric,ite_eq_left rfl,
          indexedComp_output _ _ _ _ _ (room j)]
        change stripCopyRowCount.output (indexedOutput k (portPrepFirstAt k banks oldWidth retiredWidth pair wire) t j.val) = _
        rw [show indexedOutput k (portPrepFirstAt k banks oldWidth retiredWidth pair wire) t j.val =
          Input.ofList (putList putGate (codes j)) from by
            dsimp only [codes]
            rw [atSite,gateCodes]
            exact bytes,
          putList,stripCopyRowCount_output]
      · change (exteriorPairAdmitted pair wire).eval t j.val *
          ((smallQuery 1).eval t j.val + (sharedPortPrepQuery pair wire).eval t j.val) = _
        rw [numeric,Bool.toNat_true,Nat.one_mul,smallQuery_eval,show (sharedPortPrepQuery pair wire).eval t j.val = _ from shared]
        dsimp only [codes]
        rw [atSite,gateCodes]
        by_cases sh : ySide s.chain J b = .y1 <;> simp [sh]
    · have off : inPair c J.val a.val = false := Bool.eq_false_iff.mpr good
      have numeric : (exteriorPairAdmitted pair wire).eval t j.val = false.toNat := by rw [keep,off]
      have atSite : site j = [] := by
        unfold site portPrepFirstSiteGates
        exact dite_eq_right good
      refine ⟨?_,?_⟩
      · change indexedOutput k (indexedVariableChoice k (exteriorPairAdmitted pair wire)
          (indexedComp k stripCopyRowCount (portPrepFirstAt k banks oldWidth retiredWidth pair wire))
          emptyPrepPayload) t j.val = _
        rw [indexedVariableChoice_output _ _ _ _ _ _ (room j) false numeric,ite_eq_right (by decide),
          emptyPrepPayload_output]
        simp only [codes,atSite,List.map_nil,List.flatMap_nil]
      · change (exteriorPairAdmitted pair wire).eval t j.val * _ = _
        simp only [numeric,Bool.toNat_false,Nat.zero_mul,codes,atSite,List.map_nil,List.length_nil]
  let gates := ((List.finRange n).flatMap site).map GateCode.encode
  have multiply : (List.finRange n).flatMap codes = gates := by
    dsimp only [codes,gates]
    rw [List.map_flatMap]
  have frame : (indexedRecordList exteriorPairCount payload).output t =
      Input.ofList (putNat n ++ gates.flatMap putGate) := by
    rw [indexedRecordList_output,size,← multiply]
    apply congrArg (fun body => Input.ofList (putNat n ++ body))
    rw [List.flatMap_assoc,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    exact List.flatMap_congr (fun j _ => by rw [(one j).1,Input.toList_ofList])
  have header : total.eval t 0 = gates.length := by
    rw [allocationSum_eval,size,← Fin.sum_univ_eq_sum_range,← multiply,List.length_flatMap,← List.sum_ofFn,
      List.ofFn_eq_map]
    exact congrArg List.sum (List.map_congr_left (fun j _ => (one j).2))
  change ((unaryStream total).append (stripCopyRowCount.comp (indexedRecordList exteriorPairCount payload))).output t =
    Input.ofList (putList putGate gates)
  rw [Transducer.append_output,unaryStream_output,header,Transducer.comp_output,frame,
    stripCopyRowCount_output,Input.append_ofList]
  rfl

theorem portPrepFirstRowSerializer_workspace (banks : Transducer) (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (portPrepFirstRowSerializer banks oldWidth retiredWidth).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(portPrepFirstRowSerializer banks oldWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
