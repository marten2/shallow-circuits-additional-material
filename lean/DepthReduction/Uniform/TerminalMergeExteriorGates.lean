module

public import DepthReduction.Uniform.TerminalMergeExteriorMask
public import DepthReduction.Uniform.TerminalMergeSecondFlatten

/-! # Phase-exact Bell and output-swap bytes for a single source site -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Pair TerminalInput TerminalMergeRecords TerminalMergeSchedule
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten PairingQueries
  ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def singletonCnotRow (k : ℕ) (control target : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 3))
      (indexedJoin k (indexedUnaryValue k control) (indexedUnaryValue k target)))

private theorem singletonCnotRow_output (k : ℕ) (control target : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (singletonCnotRow k control target) t r =
      Input.ofList (putList putGate [.cnot (control.eval t r) (target.eval t r)]) := by
  simp only [singletonCnotRow,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putList,putGate,List.length_cons,List.length_nil,
    Nat.zero_add,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private def singletonHRow (k : ℕ) (wire : Query) : Transducer :=
  indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k wire))

private theorem singletonHRow_output (k : ℕ) (wire : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (singletonHRow k wire) t r = Input.ofList (putList putGate [.H (wire.eval t r)]) := by
  simp only [singletonHRow,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putList,putGate,List.length_cons,List.length_nil,
    Nat.zero_add,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- The selected data coordinate is its incoming rank or the resolved
previous work wire. The port always uses the endpoint resolver. -/
@[no_expose] def exteriorBellDataRank (k : ℕ) (resolve : ℕ → Query → Query)
    (pair wire rank : Query) : Query :=
  let desc := dataPositionQuery pair wire
  chooseQuery (eqQuery (firstAt desc) (smallQuery 0)) rank (resolve k desc)

theorem exteriorBellDataRank_eval (k : ℕ) (resolve : ℕ → Query → Query)
    (pair wire rank : Query) (t : Input) (r : ℕ) :
    let desc := dataPositionQuery pair wire
    let test := eqQuery (firstAt desc) (smallQuery 0)
    (exteriorBellDataRank k resolve pair wire rank).eval t r =
      if test.eval t r = 1 then rank.eval t r else (resolve k desc).eval t r := by
  dsimp only
  unfold exteriorBellDataRank
  apply chooseQuery_eval
  rw [eqQuery_eval]
  exact Bool.toNat_le _

/-- Emit the two actual Bell gate rows in the prescribed order. -/
@[no_expose] def exteriorBellRows (k : ℕ) (resolve : ℕ → Query → Query) (pair wire rank : Query) : Transducer :=
  let data := exteriorBellDataRank k resolve pair wire rank
  let port := resolve k (exteriorPortCode pair wire)
  indexedJoin k (singletonCnotRow k data port) (singletonHRow k data)

theorem exteriorBellRows_output (k : ℕ) (resolve : ℕ → Query → Query) (pair wire rank : Query)
    (t : Input) (r : ℕ) (room : r < (t.length+2)^k) (data port : ℕ)
    (dataRank : (exteriorBellDataRank k resolve pair wire rank).eval t r = data)
    (portRank : (resolve k (exteriorPortCode pair wire)).eval t r = port) :
    indexedOutput k (exteriorBellRows k resolve pair wire rank) t r =
      Input.ofList ([[.cnot data port],[.H data]].flatMap (putList putGate)) := by
  rw [exteriorBellRows,indexedJoin_output _ _ _ _ _ room,singletonCnotRow_output _ _ _ _ _ room,
    singletonHRow_output _ _ _ _ room,dataRank,portRank,Input.append_ofList]
  simp

/-- A source pair owns the outgoing wire if it contains it and it does
not hand its work output to the next Bell measurement. -/
@[no_expose] def exteriorSwapAdmitted (pair wire : Query) : Query :=
  andQuery (exteriorPairAdmitted pair wire) (notQuery (exteriorWorkRouting false (exteriorWorkCode pair wire)))

theorem exteriorSwapAdmitted_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (hd : IsHD c) (J : Fin (nPairs c)) (a : c.Register) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val) :
    (exteriorSwapAdmitted pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      (outAt c J a).isSome.toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  have inside := exteriorPairAdmitted_eval pair wire c name inj cuts table J a i pVal wVal
  by_cases live : inPair c J.val a.val = true
  · let x : ActiveY c J := ⟨a,live⟩
    have w := exteriorWorkCode_eval pair wire c (fun a : c.Register => name a.val) J x t i pVal wVal
    have h := exteriorWorkRouting_eval false (exteriorWorkCode pair wire) c name inj cuts table hd
      (exteriorWorkResource J x) i w
    rw [exteriorSwapAdmitted,andQuery_eval inside (notQuery_eval h)]
    unfold outAt
    have route : cInHadamard c (workPos J x) =
        decide (ySide c J x = .y2 ∧ uses c (2*J.val+2) a.val = true) := by
      simp only [cInHadamard,workPos,headPos,x]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (inPair c J.val a.val && !cInHadamard c (workPos J x)).toNat = _
    rw [route,dite_eq_left live]
    change (inPair c J.val a.val && !(decide (ySide c J x = .y2 ∧ uses c (2*J.val+2) a.val = true))).toNat =
      (if ySide c J x = .y2 ∧ uses c (2*J.val+2) a.val = true then none else some x).isSome.toNat
    by_cases h : ySide c J x = .y2 ∧ uses c (2*J.val+2) a.val = true <;> simp [h,live]
  · change (exteriorPairAdmitted pair wire).eval t i * _ = _
    rw [inside,Bool.eq_false_iff.mpr live]
    simp [outAt,live]

/-- Three CNOT rows for the outgoing data swap. No gate is interpreted
as a wire relabeling or dropped from the physical byte stream. -/
@[no_expose] def exteriorSwapRows (k : ℕ) (left right : Query) : Transducer :=
  indexedJoin k (singletonCnotRow k left right)
    (indexedJoin k (singletonCnotRow k right left) (singletonCnotRow k left right))

theorem exteriorSwapRows_output (k : ℕ) (left right : Query) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^k) :
    indexedOutput k (exteriorSwapRows k left right) t r =
      Input.ofList ([[.cnot (left.eval t r) (right.eval t r)],
        [.cnot (right.eval t r) (left.eval t r)],
        [.cnot (left.eval t r) (right.eval t r)]].flatMap (putList putGate)) := by
  simp only [exteriorSwapRows,indexedJoin_output _ _ _ _ _ room,singletonCnotRow_output _ _ _ _ _ room,
    Input.append_ofList,List.flatMap_cons,List.flatMap_nil,List.append_nil]

end

end DepthReduction.Uniform.TerminalMergeReceiver
