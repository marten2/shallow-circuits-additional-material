module

public import DepthReduction.Uniform.TerminalMergeExteriorResolve
public import DepthReduction.Uniform.TerminalMergeExteriorGates

/-! # Exact raw-source Bell and output-swap bytes on resolved coordinates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  TerminalNameFlatten TerminalSeedSerialize TerminalSourceNamedFrame TerminalMergeSchedule PairingQueries
  ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem exteriorDataPos_cases {c : ActiveChain} (J : Fin (nPairs c)) (a : ActiveY c J) :
    dataPos J a = .inl a.val ∨
      ∃ (K : Fin (nPairs c)) (b : ActiveY c K), dataPos J a = workPos K b := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    unfold dataPos
    simp only [dataPosN]
    split
    · exact Or.inr ⟨⟨j,by omega⟩,_,rfl⟩
    · exact Or.inl rfl

set_option maxHeartbeats 650000 in
theorem resolvedBellRows_output (k : ℕ) (banks : Transducer) (oldWidth retiredWidth pair wire rank : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J)
    (pVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) r = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) r = name a.val.val)
    (rVal : rank.eval (mergeTape cuts (encodedBanks s.chain name)) r = (activeDepthLayout s.chain a.val).val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
    let left := (e (wl (dataPos J a))).val
    let right := (e (wl (portPos J a))).val
    indexedOutput k (exteriorBellRows k (fun k target => exteriorEndpointPositionQuery k banks oldWidth retiredWidth target)
      pair wire rank) t r = Input.ofList ([[.cnot left right],[.H left]].flatMap (putList putGate)) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
  let resolve := fun k target => exteriorEndpointPositionQuery k banks oldWidth retiredWidth target
  let desc := dataPositionQuery pair wire
  let test := eqQuery (firstAt desc) (smallQuery 0)
  have readData : desc.eval t r = factorPositionCode (fun x : c.Register => name x.val) (dataPos J a) :=
    exteriorDataCode_eval pair wire c name inj cuts table J a r pVal wVal
  apply exteriorBellRows_output _ _ _ _ _ _ _ room
  · rw [exteriorBellDataRank_eval]
    change (if test.eval t r = 1 then rank.eval t r else (resolve k desc).eval t r) =
      (e (wl (dataPos J a))).val
    rcases exteriorDataPos_cases J a with old | ⟨K,b,new⟩
    · have zero : test.eval t r = 1 := by
        change (eqQuery (firstAt desc) (smallQuery 0)).eval t r = 1
        rw [eqQuery_eval,firstAt_eval,readData,old]
        simp only [factorPositionCode,Nat.unpair_pair,smallQuery_eval,decide_true,Bool.toNat_true]
      rw [zero,ite_eq_left rfl,rVal,old]
      rfl
    · have nonzero : test.eval t r = 0 := by
        change (eqQuery (firstAt desc) (smallQuery 0)).eval t r = 0
        rw [eqQuery_eval,firstAt_eval,readData,new]
        simp only [workPos,headPos,factorPositionCode,Nat.unpair_pair,smallQuery_eval,
          Nat.one_ne_zero,decide_false,Bool.toNat_false]
      rw [nonzero,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      have exact := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth desc s name inj cuts table h rows
        bankExact oldExact retExact r room K b true (by rw [show desc.eval t r = _ from readData,new]; rfl)
      rw [show (resolve k desc).eval t r = _ from exact,new]
      rfl
  · exact exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth (exteriorPortCode pair wire)
      s name inj cuts table h rows bankExact oldExact retExact r room J a false
      (exteriorPortCode_eval pair wire c (fun x => name x.val) J a t r pVal wVal)

set_option maxHeartbeats 650000 in
theorem resolvedSwapRows_output (k : ℕ) (banks : Transducer) (oldWidth retiredWidth pair wire rank : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain)))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun a : s.chain.Register => name a.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (r : ℕ) (room : r < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (J : Fin (nPairs s.chain)) (a : ActiveY s.chain J)
    (pVal : pair.eval (mergeTape cuts (encodedBanks s.chain name)) r = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks s.chain name)) r = name a.val.val)
    (rVal : rank.eval (mergeTape cuts (encodedBanks s.chain name)) r = (activeDepthLayout s.chain a.val).val) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
    let left := (e (.inl (.inl a.val))).val
    let right := (e (wl (workPos J a))).val
    indexedOutput k (exteriorSwapRows k rank
      (exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode pair wire))) t r =
      Input.ofList ([[.cnot left right],[.cnot right left],[.cnot left right]].flatMap (putList putGate)) := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let e := endpointAmbient s h rows (fun x => name x.val) (inj.comp Subtype.val_injective)
  let right := exteriorEndpointPositionQuery k banks oldWidth retiredWidth (exteriorWorkCode pair wire)
  have exact := exteriorEndpointPositionQuery_eval k banks oldWidth retiredWidth (exteriorWorkCode pair wire)
    s name inj cuts table h rows bankExact oldExact retExact r room J a true
    (exteriorWorkCode_eval pair wire s.chain (fun x => name x.val) J a t r pVal wVal)
  change indexedOutput k (exteriorSwapRows k rank right) t r = _
  rw [exteriorSwapRows_output _ _ _ _ _ room,rVal,show right.eval t r = _ from exact]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
