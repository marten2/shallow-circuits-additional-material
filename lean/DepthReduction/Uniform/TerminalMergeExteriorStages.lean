module

public import DepthReduction.Uniform.TerminalMergeExteriorSites
public import DepthReduction.Uniform.TerminalMergeExteriorClockList

/-! # Emit all Bell and output-swap rows in source pair order -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSourceNamedFrame TerminalMergeSchedule
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- False selects all Bell connections, true selects all outgoing swaps. -/
@[no_expose] def exteriorStageSerializer (outgoing : Bool) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  let k := exteriorPairCount.outputDegree
  let slot := positionQuery k
  let pair := exteriorSlotPair slot
  let wire := exteriorSlotWire k slot
  let rank := exteriorSlotOld slot
  let resolve := fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  if outgoing then
    selectedExteriorClockList exteriorPairCount (exteriorSwapAdmitted pair wire) 3
      (exteriorSwapRows k rank (resolve k (exteriorWorkCode pair wire)))
  else
    selectedExteriorClockList exteriorPairCount (exteriorPairAdmitted pair wire) 2
      (exteriorBellRows k resolve pair wire rank)

/-- Two Bell clocks, in compute-then-H order, for each actual active site. -/
def exteriorBellSiteClocks (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) : List (List GateCode) :=
  let e := endpointAmbient s h rows name inj
  let left := (e (wl (dataPos J a))).val
  let right := (e (wl (portPos J a))).val
  [[.cnot left right],[.H left]]

/-- The selected outgoing pair emits a physical three-CNOT swap. -/
def exteriorSwapSiteClocks (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J) : List (List GateCode) :=
  let e := endpointAmbient s h rows name inj
  let left := (e (.inl (.inl a.val))).val
  let right := (e (wl (workPos J a))).val
  [[.cnot left right],[.cnot right left],[.cnot left right]]

def exteriorSiteClocks (outgoing : Bool) (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (j : Fin (nPairs s.chain * (activeNames s.chain).length)) : List (List GateCode) :=
  let q := finProdFinEquiv.symm j
  let a := (activeDepthLayout s.chain).symm q.2
  if outgoing then
    (outAt s.chain q.1 a).elim [] (exteriorSwapSiteClocks s h rows name inj q.1)
  else if live : inPair s.chain q.1.val a.val = true then
    exteriorBellSiteClocks s h rows name inj q.1 ⟨a,live⟩
  else []

set_option maxHeartbeats 850000 in
theorem exteriorStageSerializer_output (outgoing : Bool) (banks : Transducer) (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    (exteriorStageSerializer outgoing banks oldWidth retiredWidth).output (mergeTape cuts (encodedBanks s.chain name)) =
      Input.ofList (putList (putList putGate) ((List.finRange _).flatMap
        (exteriorSiteClocks outgoing s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)))) := by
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
  have size : exteriorPairCount.eval t 0 = n := exteriorPairCount_eval c name inj cuts 0
  have room (j : Fin n) : j.val < (t.length+2)^k := j.isLt.trans (size ▸ exteriorPairCount.eval_lt t 0)
  have readSlot (j : Fin n) :
      pair.eval t j.val = (E.symm j).1.val ∧ rank.eval t j.val = (E.symm j).2.val ∧
        wire.eval t j.val = name ((activeDepthLayout c).symm (E.symm j).2).val := by
    have split := congrArg Fin.val (E.apply_symm_apply j)
    change (E.symm j).2.val + (activeNames c).length * (E.symm j).1.val = j.val at split
    have addr : slot.eval t j.val = (E.symm j).1.val*(activeNames c).length+(E.symm j).2.val := by
      rw [positionQuery_eval _ _ _ (room j)]
      simpa only [Nat.add_comm,Nat.mul_comm] using split.symm
    exact exteriorSlot_eval k slot c name inj cuts j.val (room j) (E.symm j).1 (E.symm j).2 addr
  let flag := if outgoing then exteriorSwapAdmitted pair wire else exteriorPairAdmitted pair wire
  let clocks := if outgoing then 3 else 2
  let resolve := fun k key => exteriorEndpointPositionQuery k banks oldWidth retiredWidth key
  let records := if outgoing then exteriorSwapRows k rank (resolve k (exteriorWorkCode pair wire)) else
    exteriorBellRows k resolve pair wire rank
  have shape : exteriorStageSerializer outgoing banks oldWidth retiredWidth =
      selectedExteriorClockList exteriorPairCount flag clocks records := by cases outgoing <;> rfl
  let payload := exteriorSiteClocks outgoing s h rows old oldInj
  have emit := selectedExteriorClockList_output exteriorPairCount flag clocks records t
    (fun j => payload (Fin.cast size j))
  rw [shape]
  have atSlot (j : Fin n) :
      flag.eval t j.val = (decide ((payload j).length ≠ 0)).toNat ∧
      ((payload j).length = 0 ∨ (payload j).length = clocks) ∧
      ((payload j).length ≠ 0 →
        indexedOutput k records t j.val = Input.ofList ((payload j).flatMap (putList putGate))) := by
    let J := (E.symm j).1
    let q := (E.symm j).2
    let a := (activeDepthLayout c).symm q
    obtain ⟨pVal,rVal,wVal⟩ := readSlot j
    have ordinal : rank.eval t j.val = (activeDepthLayout c a).val := by
      rw [rVal,show a = (activeDepthLayout c).symm q from rfl,Equiv.apply_symm_apply]
    cases outgoing
    case false =>
      have keep := exteriorPairAdmitted_eval pair wire c name inj cuts table J a j.val pVal wVal
      change (exteriorPairAdmitted pair wire).eval t j.val = _ ∧ _ ∧ _
      rw [keep]
      change _ ∧ _ ∧ _
      by_cases good : inPair c J.val a.val = true
      · let b : ActiveY c J := ⟨a,good⟩
        have rowsAt : payload j = exteriorBellSiteClocks s h rows old oldInj J b := by
          unfold payload exteriorSiteClocks
          exact dite_eq_left good
        rw [rowsAt,good]
        refine ⟨rfl,Or.inr rfl,fun _ => ?_⟩
        exact resolvedBellRows_output k banks oldWidth retiredWidth pair wire rank s name inj cuts table h rows
          bankExact oldExact retExact j.val (room j) J b pVal wVal ordinal
      · have rowsAt : payload j = [] := by
          unfold payload exteriorSiteClocks
          exact dite_eq_right good
        simp [rowsAt,Bool.eq_false_iff.mpr good]
    case true =>
      have keep := exteriorSwapAdmitted_eval pair wire c name inj cuts table hd J a j.val pVal wVal
      change (exteriorSwapAdmitted pair wire).eval t j.val = _ ∧ _ ∧ _
      rw [keep]
      cases owner : outAt c J a with
      | none =>
        have rowsAt : payload j = [] := by
          change (outAt c J a).elim [] _ = _
          rw [owner]
          rfl
        simp [rowsAt]
      | some b =>
        have rowsAt : payload j = exteriorSwapSiteClocks s h rows old oldInj J b := by
          change (outAt c J a).elim [] _ = _
          rw [owner]
          rfl
        rw [rowsAt]
        refine ⟨rfl,Or.inr rfl,fun _ => ?_⟩
        have eq : b.val = a := outAt_spec owner
        exact resolvedSwapRows_output k banks oldWidth retiredWidth pair wire rank s name inj cuts table h rows
          bankExact oldExact retExact j.val (room j) J b pVal (eq ▸ wVal) (eq ▸ ordinal)
  have exact := emit (fun j => (atSlot (Fin.cast size j)).1)
    (fun j => (atSlot (Fin.cast size j)).2.1) (fun j => (atSlot (Fin.cast size j)).2.2)
  rw [exact]
  congr 2
  have eq (a b : ℕ) (p : a = b) (f : Fin b → List (List GateCode)) :
      ((List.finRange a).flatMap fun j => f (Fin.cast p j)) = (List.finRange b).flatMap f := by
    subst b
    rfl
  exact eq _ _ size payload

end

end DepthReduction.Uniform.TerminalMergeReceiver
