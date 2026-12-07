module

public import DepthReduction.Uniform.TerminalMergePortPrepLater
public import DepthReduction.Uniform.TerminalMergeCopyFamilyEmit

/-! # Emit all later teleportation-port clocks across the source pair sites -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private def noGate : Transducer := ⟨smallQuery 0,smallQuery 0⟩

private theorem noGate_output (k : ℕ) (t : Input) (i : ℕ) :
    indexedOutput k noGate t i = Input.ofList [] := by
  have empty : (indexedOutput k noGate t i).length = 0 := smallQuery_eval _ _ _
  apply Input.eq_of_read (show (indexedOutput k noGate t i).length = (Input.ofList []).length from empty)
  intro j
  rw [Input.read,dite_eq_right (by rw [empty]; omega)]
  rfl

/-- One gate or no gate per candidate. Scan once for the count, then emit the
same selected records as the body of a single physical clock. -/
@[no_expose] def selectedGateRowSerializer (count flag : Query) (payload : Transducer) : Transducer :=
  let slots := indexedRecordList count (indexedVariableChoice count.outputDegree flag payload noGate)
  (unaryStream (allocationSum count flag)).append (stripCopyRowCount.comp slots)

theorem selectedGateRowSerializer_output (count flag : Query) (payload : Transducer) (t : Input)
    (codes : Fin (count.eval t 0) → List GateCode)
    (flagExact : ∀ i, flag.eval t i.val = (decide (codes i ≠ [])).toNat)
    (atMostOne : ∀ i, (codes i).length ≤ 1)
    (gateExact : ∀ i, codes i ≠ [] →
      indexedOutput count.outputDegree payload t i.val = Input.ofList ((codes i).flatMap putGate)) :
    (selectedGateRowSerializer count flag payload).output t =
      Input.ofList (putList putGate ((List.finRange (count.eval t 0)).flatMap codes)) := by
  let n := count.eval t 0
  let k := count.outputDegree
  let slots := indexedVariableChoice k flag payload noGate
  have one (i : Fin n) : (indexedOutput k slots t i.val).toList = (codes i).flatMap putGate := by
    have room := i.isLt.trans (count.eval_lt t 0)
    by_cases nonempty : codes i ≠ []
    · have choose : flag.eval t i.val = true.toNat := by rw [flagExact i,decide_eq_true nonempty]
      dsimp only [slots]
      rw [indexedVariableChoice_output _ _ _ _ _ _ room true choose,ite_eq_left rfl,
        gateExact i nonempty,Input.toList_ofList]
    · have choose : flag.eval t i.val = false.toNat := by rw [flagExact i,decide_eq_false nonempty]
      dsimp only [slots]
      rw [indexedVariableChoice_output _ _ _ _ _ _ room false choose,ite_eq_right (by decide),
        noGate_output,Input.toList_ofList,not_ne_iff.mp nonempty,List.flatMap_nil]
  have frame : (indexedRecordList count slots).output t =
      Input.ofList (putNat n ++ ((List.finRange n).flatMap codes).flatMap putGate) := by
    rw [indexedRecordList_output]
    apply congrArg (fun body => Input.ofList (putNat n ++ body))
    rw [List.flatMap_assoc,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    exact List.flatMap_congr (fun i _ => one i)
  have size : (allocationSum count flag).eval t 0 = ((List.finRange n).flatMap codes).length := by
    rw [allocationSum_eval,← Fin.sum_univ_eq_sum_range,List.length_flatMap,← List.sum_ofFn,List.ofFn_eq_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [flagExact i]
    rcases e : codes i with _ | ⟨g,tail⟩
    · simp
    · have len := atMostOne i
      rw [e,List.length_cons] at len
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty]
  change ((unaryStream (allocationSum count flag)).append (stripCopyRowCount.comp
    (indexedRecordList count slots))).output t = _
  rw [Transducer.append_output,unaryStream_output,size,Transducer.comp_output,frame,
    stripCopyRowCount_output,Input.append_ofList]
  rfl

private def portLaterSelected (clock : Fin 4) (pair wire : Query) : Query :=
  if clock.val = 0 then exteriorPairAdmitted pair wire
  else andQuery (exteriorPairAdmitted pair wire) (sharedPortPrepQuery pair wire)

/-- All live Bell sites contribute to clock 1. Only live shared sites
contribute to clocks 2, 3 and 4. -/
@[no_expose] def portPrepLaterRowSerializer (clock : Fin 4) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  selectedGateRowSerializer exteriorPairCount (portLaterSelected clock pair wire)
    (portPrepLaterAt clock bound k banks oldWidth retiredWidth pair wire)

def portPrepLaterSiteGates (clock : Fin 4) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (i : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    List (Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :=
  let (J,q) := finProdFinEquiv.symm i
  let a := (activeDepthLayout s.chain).symm q
  if live : inPair s.chain J.val a.val = true then
    alignedPortLaterGates clock s h rows order old inj J ⟨a,live⟩
  else []

theorem portPrepLaterRowSerializer_output (clock : Fin 4) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    (hd : IsHD s.chain) (hro : NoReadOnly s.chain) (degree : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (portPrepLaterRowSerializer clock bound banks oldWidth retiredWidth).output
      (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (((List.finRange _).flatMap
        (portPrepLaterSiteGates clock s h rows order (fun x => name x.val) (inj.comp Subtype.val_injective))).map
          GateCode.encode)) := by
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
  let site := portPrepLaterSiteGates clock s h rows order old oldInj
  let codes := fun j => (site j).map GateCode.encode
  let payload := portPrepLaterAt clock bound k banks oldWidth retiredWidth pair wire
  let flag := portLaterSelected clock pair wire
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have room (j : Fin n) : j.val < (t.length+2)^k := by
    have cap : exteriorPairCount.eval t 0 < (t.length+2)^k := exteriorPairCount.eval_lt t 0
    rw [size] at cap
    exact j.isLt.trans cap
  have one (j : Fin n) :
      flag.eval t j.val = (decide (codes j ≠ [])).toNat ∧
        (codes j).length ≤ 1 ∧
          (codes j ≠ [] → indexedOutput k payload t j.val = Input.ofList ((codes j).flatMap putGate)) := by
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
      have atSite : site j = alignedPortLaterGates clock s h rows order old oldInj J b := by
        unfold site portPrepLaterSiteGates
        exact dite_eq_left good
      have on : (exteriorPairAdmitted pair wire).eval t j.val = true.toNat := by rw [keep,good]
      have shared := sharedPortPrepQuery_eval pair wire s.chain name cuts table J b j.val pVal wVal
      have occupied (enable : clock.val = 0 ∨ ySide c J b = .y1) :
          indexedOutput k payload t j.val = Input.ofList ((codes j).flatMap putGate) := by
        unfold codes
        rw [atSite]
        exact portPrepLaterAt_output clock bound k banks oldWidth retiredWidth pair wire s name inj cuts table
          hd hro degree h rows order bankExact oldExact retExact j.val (room j) J b pVal wVal enable
      have count (enable : clock.val = 0 ∨ ySide c J b = .y1) : flag.eval t j.val = 1 := by
        unfold flag portLaterSelected
        split
        · exact on
        · rename_i later
          have sh := enable.resolve_left later
          have shBit : (sharedPortPrepQuery pair wire).eval t j.val = true.toNat := by
            rw [show (sharedPortPrepQuery pair wire).eval t j.val = _ from shared,decide_eq_true sh]
          exact andQuery_eval on shBit
      by_cases sh : ySide c J b = .y1
      · have code := alignedPortLaterGates_codes_shared clock s h rows order old oldInj J b sh
        refine ⟨?_,?_,fun _ => occupied (.inr sh)⟩
        · rw [count (.inr sh)]
          simp [codes,atSite,code]
        · simp [codes,atSite,code]
      · have code := alignedPortLaterGates_codes_ordinary clock s h rows order old oldInj J b sh
        by_cases first : clock.val = 0
        · refine ⟨?_,?_,fun _ => occupied (.inl first)⟩
          · rw [count (.inl first)]
            simp [codes,atSite,code,first]
          · simp [codes,atSite,code,first]
        · have shBit : (sharedPortPrepQuery pair wire).eval t j.val = false.toNat := by
            rw [show (sharedPortPrepQuery pair wire).eval t j.val = _ from shared,decide_eq_false sh]
          have noFlag : flag.eval t j.val = 0 := by
            unfold flag portLaterSelected
            rw [ite_eq_right first]
            exact andQuery_eval on shBit
          simp [codes,atSite,code,first,noFlag]
    · have off : inPair c J.val a.val = false := Bool.eq_false_iff.mpr good
      have atSite : site j = [] := by
        unfold site portPrepLaterSiteGates
        exact dite_eq_right good
      have numeric : (exteriorPairAdmitted pair wire).eval t j.val = false.toNat := by rw [keep,off]
      have noFlag : flag.eval t j.val = false.toNat := by
        unfold flag portLaterSelected
        split
        · exact numeric
        · change (exteriorPairAdmitted pair wire).eval t j.val * (sharedPortPrepQuery pair wire).eval t j.val = _
          rw [numeric,Bool.toNat_false,Nat.zero_mul]
      simp [codes,atSite,noFlag]
  have assembled : (portPrepLaterRowSerializer clock bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate ((List.finRange n).flatMap codes)) := by
    unfold portPrepLaterRowSerializer
    rw [selectedGateRowSerializer_output exteriorPairCount flag payload t (fun j => codes (j.cast size))
      (fun j => (one (j.cast size)).1) (fun j => (one (j.cast size)).2.1) (fun j => (one (j.cast size)).2.2)]
    congr 2
    have eq (a b : ℕ) (p : a = b) (f : Fin b → List GateCode) :
        ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
      subst b
      rfl
    exact eq _ _ size codes
  rw [assembled,List.map_flatMap]

theorem portPrepLaterRowSerializer_workspace (clock : Fin 4) (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) :
    ∃ C, ∀ n, (portPrepLaterRowSerializer clock bound banks oldWidth retiredWidth).workspaceBits n ≤
      C*Nat.clog 2 (n+2) :=
  ⟨_,(portPrepLaterRowSerializer clock bound banks oldWidth retiredWidth).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
