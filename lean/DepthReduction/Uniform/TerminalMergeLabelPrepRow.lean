module

public import DepthReduction.Uniform.TerminalMergeLabelPrepAt
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow

/-! # Emit all native Y₀ label Hadamards on one clock -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

@[no_expose] def labelPrepRowSerializer (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  selectedGateRowSerializer exteriorPairCount (andQuery (exteriorPairAdmitted pair wire) (firstLabelRouteQuery pair wire))
    (labelPrepAt bound k banks oldWidth retiredWidth pair wire)

def labelPrepSiteGates (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (i : Fin (nPairs s.chain * (activeNames s.chain).length)) :
    List (Gate (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :=
  let (J,q) := finProdFinEquiv.symm i
  let a := (activeDepthLayout s.chain).symm q
  if live : inPair s.chain J.val a.val = true then
    let b : ActiveY s.chain J := ⟨a,live⟩
    if y0 : ySide s.chain J b = .y0 then
      [.H (alignedPrepAmbient s h rows order old inj (.inr (labelHeadRes s.chain J b y0)))]
    else []
  else []

theorem labelPrepRowSerializer_output (bound : ℕ) (banks : Transducer)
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
    (labelPrepRowSerializer bound banks oldWidth retiredWidth).output
      (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList putGate (((List.finRange _).flatMap
        (labelPrepSiteGates s h rows order (fun x => name x.val) (inj.comp Subtype.val_injective))).map GateCode.encode)) := by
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
  let site := labelPrepSiteGates s h rows order old oldInj
  let codes := fun j => (site j).map GateCode.encode
  let payload := labelPrepAt bound k banks oldWidth retiredWidth pair wire
  let flag := andQuery (exteriorPairAdmitted pair wire) (firstLabelRouteQuery pair wire)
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
      have atSite : site j = if y0 : ySide c J b = .y0 then
          [.H (alignedPrepAmbient s h rows order old oldInj (.inr (labelHeadRes c J b y0)))] else [] := by
        unfold site labelPrepSiteGates
        exact dite_eq_left good
      have on : (exteriorPairAdmitted pair wire).eval t j.val = true.toNat := by rw [keep,good]
      have label := firstLabelRouteQuery_eval c name cuts table J b pair wire j.val t rfl pVal wVal
      have selected : flag.eval t j.val = (decide (ySide c J b = .y0)).toNat :=
        andQuery_eval on label
      by_cases sh : ySide c J b = .y0
      · rw [decide_eq_true sh] at selected
        have bytes := labelPrepAt_output bound k banks oldWidth retiredWidth pair wire s name inj cuts table
          hd hro degree h rows order bankExact oldExact retExact j.val (room j) J b sh pVal wVal
        simp only [codes,atSite,dite_eq_left sh,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
          Nat.zero_add,le_refl,List.cons_ne_nil,ne_eq,not_false_eq_true,true_implies,selected,
          GateCode.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        exact ⟨rfl,trivial,bytes⟩
      · rw [decide_eq_false sh] at selected
        simp [codes,atSite,sh,selected]
    · have off : inPair c J.val a.val = false := Bool.eq_false_iff.mpr good
      have atSite : site j = [] := by
        unfold site labelPrepSiteGates
        exact dite_eq_right good
      have numeric : (exteriorPairAdmitted pair wire).eval t j.val = false.toNat := by rw [keep,off]
      have noFlag : flag.eval t j.val = false.toNat := by
        change (exteriorPairAdmitted pair wire).eval t j.val * (firstLabelRouteQuery pair wire).eval t j.val = _
        rw [numeric,Bool.toNat_false,Nat.zero_mul]
      simp [codes,atSite,noFlag]
  have assembled : (labelPrepRowSerializer bound banks oldWidth retiredWidth).output t =
      Input.ofList (putList putGate ((List.finRange n).flatMap codes)) := by
    unfold labelPrepRowSerializer
    rw [selectedGateRowSerializer_output exteriorPairCount flag payload t (fun j => codes (j.cast size))
      (fun j => (one (j.cast size)).1) (fun j => (one (j.cast size)).2.1) (fun j => (one (j.cast size)).2.2)]
    congr 2
    have eq (a b : ℕ) (p : a = b) (f : Fin b → List GateCode) :
        ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
      subst b
      rfl
    exact eq _ _ size codes
  rw [assembled,List.map_flatMap]

end

end DepthReduction.Uniform.TerminalMergeReceiver
