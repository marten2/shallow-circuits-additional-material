module

public import DepthReduction.Uniform.TerminalMergeRelayed

/-! # Emit a requested merge record as one unary field

The request prefix contains the pair number and the original numeric
wire name. The remainder is the unmodified merge bank and cut tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeRecords

open CircuitCode SerializedScan TerminalSerializedChain TerminalNameFlatten Manuscript SerializedSeedNames

def pairRecordInput (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) : Input :=
  Input.ofList (putNat j++putNat name++putList putBank (cuts::banks))

def recordTail : Transducer := suffixSerializer skipCircuitHeader

theorem recordTail_output (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ) :
    recordTail.output (pairRecordInput cuts banks j name) = mergeTape cuts banks := by
  let pre := putNat j++putNat name
  let payload := putList putBank (cuts::banks)
  change (suffixSerializer skipCircuitHeader).output (Input.ofList (pre++payload)) = Input.ofList payload
  apply suffixSerializer_output
  dsimp only
  intro pos _
  let input := Input.ofList (pre++payload)
  let cap := (input.length+2)^3
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3:ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input pos s
  have tape : input = Input.ofList ([]++putNat j++(putNat name++payload)) := by
    simp only [input,pre,List.nil_append,List.append_assoc]
  have h := (unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide) []
    (putNat name++payload) j tape (by omega) rfl).1
  change ((unary 0 1).run hp input pos u 0).val = _
  simpa only [pre,List.length_append] using (unary_correct input pos (by omega : 1 < cap)
    u 0 1 (by decide) (putNat j) payload name rfl (by omega) (by simpa using h)).1

def requestCode : Code 4 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.set 0
    (.arith .add (.arith .mul (.reg 1) (.arith .add (.arith .sub .length (.reg 0)) (.const 1))) (.reg 2))))

def requestQuery : Query := .counter ⟨3,3,requestCode⟩

theorem requestQuery_eval (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ)
    (idx : j ≤ (mergeTape cuts banks).length) (wire : name < (mergeTape cuts banks).length+1) :
    requestQuery.eval (pairRecordInput cuts banks j name) 0 = mergePosition (mergeTape cuts banks) j name := by
  let input := pairRecordInput cuts banks j name
  let core := mergeTape cuts banks
  let cap := (input.length+2)^4
  have grow : input.length+2 ≤ cap := by
    simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (4:ℕ))
  let hp : 0 < cap := by omega
  have large : 1 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp input 0 s
  let v := (unary 0 2).run hp input 0 u
  let tail := putList putBank (cuts::banks)
  have tape : input = Input.ofList ([]++putNat j++(putNat name++tail)) := by
    simp only [input,pairRecordInput,tail,List.nil_append,List.append_assoc]
  obtain ⟨uCur,uPair,_⟩ := unary_correct input 0 large s 0 1 (by decide) [] (putNat name++tail)
    j tape (by omega) rfl
  obtain ⟨cursor,found,frame⟩ := unary_correct input 0 large u 0 2 (by decide)
    (putNat j) tail name rfl (by omega) (by simpa using uCur)
  have printLength : input.length = (putNat j).length+(putNat name).length+core.length := by
    simp only [input,pairRecordInput,core,mergeTape,nestedNameTape,Input.ofList,List.length_append]
  have coreFits : core.length+1 < cap := by omega
  have head : (v 0).val = (putNat j).length+(putNat name).length := cursor
  have vName : (v 2).val = name := found
  have vPair : (v 1).val = j := (congrArg Fin.val (frame 1 (by decide) (by decide))).trans uPair
  have restLen : input.length-(v 0).val = core.length := by omega
  have idx' : j ≤ core.length := idx
  have packed : mergePosition core j name < cap :=
    (mergePosition_bound core j name (by omega) wire).trans_le (Nat.pow_le_pow_left (by omega) 4)
  have mulRoom : j*(core.length+1) < cap := by
    change j*(core.length+1)+name < cap at packed
    omega
  let value : Expr 4 :=
    .arith .add (.arith .mul (.reg 1) (.arith .add (.arith .sub .length (.reg 0)) (.const 1))) (.reg 2)
  change (Function.update v 0 (value.eval hp input 0 v) 0).val = mergePosition core j name
  rw [Function.update_self]
  have finalRoom : j*(core.length+1)+name < cap := packed
  have rawRoom : core.length < cap := by omega
  simp only [value,Expr.eval,Arith.eval,Nat.mod_eq_of_lt (show input.length < cap by omega),
    vPair,vName,restLen,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt rawRoom,
    Nat.mod_eq_of_lt coreFits,Nat.mod_eq_of_lt mulRoom,Nat.mod_eq_of_lt finalRoom,mergePosition]

def requestedPairRecord : Query :=
  .reindex (.pullback pairRecordQuery recordTail.lengthQuery recordTail.bitQuery) requestQuery

def pairRecordSerializer : Transducer := unaryStream requestedPairRecord

theorem pairRecordSerializer_output (cuts : List (List ℕ)) (banks : NamedBanks) (j name : ℕ)
    (idx : j ≤ (mergeTape cuts banks).length) (wire : name < (mergeTape cuts banks).length+1) :
    pairRecordSerializer.output (pairRecordInput cuts banks j name) =
      Input.ofList (putNat (encodePairRecord (rawInPair cuts banks j name) (rawTwoSided cuts banks j name)
        (rawOwnedBy cuts banks j name) (rawRouteCode banks j name))) := by
  rw [pairRecordSerializer,unaryStream_output]
  change Input.ofList (putNat (pairRecordQuery.eval (recordTail.output (pairRecordInput cuts banks j name))
    (requestQuery.eval (pairRecordInput cuts banks j name) 0))) = _
  rw [recordTail_output,requestQuery_eval cuts banks j name idx wire,pairRecordQuery_eval cuts banks j name idx wire]

theorem pairRecordSerializer_relayed {n : ℕ} (S : Source n)
    (j : Fin (nPairs (relayChain S))) (a : (relayChain S).Register) :
    let c := relayChain S
    pairRecordSerializer.output (pairRecordInput (encodedCuts c wireName) (encodedBanks c wireName)
      j.val (wireName a.val)) =
      Input.ofList (putNat (encodePairRecord (Merge.inPair c j.val a.val) (isTwoSided c j.val a.val)
        (ownedBy c j.val a.val) (routeTag (route c j.val a.val)))) := by
  let c := relayChain S
  let cuts := encodedCuts c wireName
  let banks := encodedBanks c wireName
  have fitIndex : j.val ≤ (mergeTape cuts banks).length := encodedPairIndex_fits c wireName cuts j
  have fitName : wireName a.val < (mergeTape cuts banks).length+1 := encodedName_fits c wireName cuts a
  change pairRecordSerializer.output (pairRecordInput cuts banks j.val (wireName a.val)) = _
  rw [pairRecordSerializer_output cuts banks j.val (wireName a.val) fitIndex fitName,
    ← pairRecordQuery_eval cuts banks j.val (wireName a.val) fitIndex fitName]
  rw [show pairRecordQuery.eval (mergeTape cuts banks)
    (mergePosition (mergeTape cuts banks) j.val (wireName a.val)) = _ from pairRecord_relayed S j a]

theorem pairRecordSerializer_workspace :
    ∃ C : ℕ, ∀ size, pairRecordSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,pairRecordSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeRecords
