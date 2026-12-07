module

public import DepthReduction.Uniform.PairingQueries
public import DepthReduction.Uniform.TerminalMergeRecursiveRanked
public import DepthReduction.Uniform.TerminalMergeSecondFactorRead
public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutEmit

/-! # Generate recursive merge cut membership from the position name -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open TerminalSeedSerialize PairingQueries TerminalMergeRecords
open CircuitCode TerminalSourceNamedFrame TerminalNameFlatten TerminalNameRank TerminalNamedCut
  TerminalSerializedChain ShorProductCoefficientStream ShorProductExtensionPacking
  TerminalOrdinaryElimination TerminalMergeSchedule
open Circuit Manuscript Paper.Composition TerminalRetainedChain TerminalInput TerminalCompose

/-- Interpret the nested arithmetic tags without retaining any name
table. The boundary and the name are recomputed at the same address. -/
def numericMergeCutQuery (boundary name : Query) : Query :=
  let tag := firstAt name
  let key := secondAt name
  let pair := firstAt key
  let wire := secondAt key
  let pairCut := andQuery
    (eqQuery boundary (.arithAt .add pair (smallQuery 1)))
    (notQuery (lessQuery (firstAt wire) (smallQuery 3)))
  let copyCut := eqQuery boundary (.arithAt .add (firstAt pair) (smallQuery 1))
  let retiredCut := eqQuery boundary (.arithAt .add pair (smallQuery 2))
  orQuery (andQuery (eqQuery tag (smallQuery 1)) pairCut)
    (orQuery (andQuery (eqQuery tag (smallQuery 2)) copyCut)
      (andQuery (eqQuery tag (smallQuery 3)) retiredCut))

theorem numericMergeCutQuery_eval (boundary name : Query) (t : Input) (i : ℕ) :
    (numericMergeCutQuery boundary name).eval t i =
      (numericMergeCut (boundary.eval t i) (name.eval t i)).toNat := by
  let tag := firstAt name
  let key := secondAt name
  let pair := firstAt key
  let wire := secondAt key
  let b := boundary.eval t i
  let a := name.eval t i
  have tagVal : tag.eval t i = (Nat.unpair a).1 := firstAt_eval _ _ _
  have keyVal : key.eval t i = (Nat.unpair a).2 := secondAt_eval _ _ _
  have pairVal : pair.eval t i = (Nat.unpair (Nat.unpair a).2).1 := by
    change (firstAt key).eval t i = _
    rw [firstAt_eval,keyVal]
  have wireVal : wire.eval t i = (Nat.unpair (Nat.unpair a).2).2 := by
    change (secondAt key).eval t i = _
    rw [secondAt_eval,keyVal]
  have wireTag : (firstAt wire).eval t i = (Nat.unpair (Nat.unpair (Nat.unpair a).2).2).1 := by
    rw [firstAt_eval,wireVal]
  have parent : (firstAt pair).eval t i = (Nat.unpair (Nat.unpair (Nat.unpair a).2).1).1 := by
    rw [firstAt_eval,pairVal]
  have tagIs (j : ℕ) : (eqQuery tag (smallQuery j)).eval t i =
      (decide ((Nat.unpair a).1 = j)).toNat := by rw [eqQuery_eval,tagVal,smallQuery_eval]
  have eqAdd (x : Query) (j : ℕ) : (eqQuery boundary (.arithAt .add x (smallQuery j))).eval t i =
      (decide (b = x.eval t i+j)).toNat := by
    rw [eqQuery_eval]
    change (decide (b = x.eval t i+(smallQuery j).eval t i)).toNat = _
    rw [smallQuery_eval]
  have wireRead := notQuery_eval (show (lessQuery (firstAt wire) (smallQuery 3)).eval t i =
    (decide ((Nat.unpair (Nat.unpair (Nat.unpair a).2).2).1 < 3)).toNat from by
      rw [lessQuery_eval,wireTag,smallQuery_eval])
  have h₁ := andQuery_eval (tagIs 1) (andQuery_eval (eqAdd pair 1) wireRead)
  have h₂ := andQuery_eval (tagIs 2) (eqAdd (firstAt pair) 1)
  have h₃ := andQuery_eval (tagIs 3) (eqAdd pair 2)
  rw [numericMergeCutQuery,orQuery_eval h₁ (orQuery_eval h₂ h₃),pairVal,parent]
  change (_ : ℕ) = (numericMergeCut b a).toNat
  rcases eq : Nat.unpair a with ⟨tagId,keyId⟩
  rcases inner : Nat.unpair keyId with ⟨pairId,wireId⟩
  rcases tagId with _ | _ | _ | _ | z
  all_goals simp [numericMergeCut,eq,inner]
  by_cases small : (Nat.unpair wireId).1 < 3
  · simp [small, Nat.not_le.mpr small]
  · simp [small, Nat.le_of_not_gt small]

theorem numericMergeCutQuery_workspace (boundary name : Query) :
    ∃ C, ∀ n, (numericMergeCutQuery boundary name).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(numericMergeCutQuery boundary name).workspaceBits_le⟩


private def nameCount (banks : Transducer) : Query :=
  queryThrough logicalWidthQuery (flattenNameTape.comp banks)

private def nameAt (k : ℕ) (banks : Transducer) : Query :=
  let d := (nameCount banks).outputDegree
  .reindex (queryThrough ordinalField (flattenNameTape.comp banks))
    (.arithAt .add (packedOffset k d) (smallQuery 1))

private def rowBoundary (k first : ℕ) (banks : Transducer) : Query :=
  .arithAt .add (packedRequest k (nameCount banks).outputDegree) (smallQuery first)

private def cutRowAt (k first : ℕ) (banks : Transducer) : Transducer :=
  emittedRowsNames k (nameCount banks) (numericMergeCutQuery (rowBoundary k first banks) (nameAt k banks))
    (nameAt k banks)

private theorem nameCount_eval (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) (i : ℕ) :
    (nameCount banks).eval t i = (flatNames values).length := by
  change logicalWidthQuery.eval ((flattenNameTape.comp banks).output t) i = _
  rw [Transducer.comp_output,exactBanks,flattenNameTape_run]
  have ignore : logicalWidthQuery.eval (nameTape (flatNames values)) i =
      logicalWidthQuery.eval (nameTape (flatNames values)) 0 := rfl
  rw [ignore]
  exact readFirstUnary _ _

private theorem cutRowAt_output (k first : ℕ) (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) (b : ℕ)
    (fit : b < (t.length+2)^k) :
    indexedOutput k (cutRowAt k first banks) t b =
      Input.ofList (putTerm ((flatNames values).filter (numericMergeCut (b+first)))) := by
  let names := flatNames values
  let cnt := nameCount banks
  let d := cnt.outputDegree
  let field := nameAt k banks
  let test := numericMergeCutQuery (rowBoundary k first banks) field
  let v := indexedOutput k ⟨cnt,test⟩ t b
  have count : cnt.eval t b = names.length := nameCount_eval banks t values exactBanks b
  have len : v.length = names.length := by
    change cnt.eval t (b%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt fit,count]
  have index (j : ℕ) (hj : j < names.length) :
      (packedRequest k d).eval t (addressOf t d b j) = b ∧
      (packedOffset k d).eval t (addressOf t d b j) = j :=
    packedSplit_eval k d t b j fit (hj.trans (count ▸ cnt.eval_lt t b))
  have value (j : ℕ) (hj : j < names.length) : field.eval t (addressOf t d b j) = names[j] := by
    change ordinalField.eval ((flattenNameTape.comp banks).output t)
      ((packedOffset k d).eval t (addressOf t d b j)+(smallQuery 1).eval t (addressOf t d b j)) = _
    rw [Transducer.comp_output,exactBanks,flattenNameTape_run,(index j hj).2,smallQuery_eval]
    let xs := names.length::names
    let q : Fin xs.length := ⟨j+1,by simp [xs]; omega⟩
    change ordinalField.eval (Input.ofList (xs.flatMap putNat)) q.val = _
    rw [ordinalField_eval]
    rfl
  have flag (j : ℕ) (hj : j < names.length) :
      test.eval t (addressOf t d b j) = (numericMergeCut (b+first) names[j]).toNat := by
    rw [numericMergeCutQuery_eval,value j hj]
    change (numericMergeCut ((packedRequest k d).eval t (addressOf t d b j)+
      (smallQuery first).eval t (addressOf t d b j)) names[j]).toNat = _
    rw [(index j hj).1,smallQuery_eval]
  have maskBound (j : ℕ) (hj : j < cnt.eval t b) :
      test.eval t (addressOf t d b j) ≤ 1 := by
    rw [count] at hj
    rw [flag j hj]
    exact Bool.toNat_le _
  change indexedOutput k (emittedRowsNames k cnt test field) t b = _
  rw [emittedRowsNames_output k cnt test field t b fit maskBound]
  change Input.ofList (putTerm ((selected v v.length).map (fun j => field.eval t (addressOf t d b j)))) = _
  have read (j : ℕ) (hj : j < names.length) : v.read j = numericMergeCut (b+first) names[j] := by
    have inV : j < v.length := len.symm ▸ hj
    rw [Input.read,dite_eq_left inV]
    change (test.eval t (Query.requestAddress k d t.length b j)).testBit 0 = _
    rw [show Query.requestAddress k d t.length b j = addressOf t d b j by
      simp [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fit],flag j hj]
    cases numericMergeCut (b+first) names[j] <;> rfl
  let fieldValue := fun j => field.eval t (addressOf t d b j)
  have ordered : (List.range names.length).map fieldValue = names := by
    apply List.ext_getElem (by simp)
    intro j hi hj
    simpa only [List.getElem_map,List.getElem_range,fieldValue] using value j hj
  have filterRead : selected v v.length =
      (List.range names.length).filter (numericMergeCut (b+first) ∘ fieldValue) := by
    unfold selected
    rw [len]
    apply List.filter_congr
    intro j hj
    have loc : j < names.length := List.mem_range.mp hj
    rw [read j loc]
    change _ = numericMergeCut (b+first) (field.eval t (addressOf t d b j))
    rw [value j loc]
  rw [filterRead,← List.filter_map,ordered]

private def mergeRows (initial : Bool) (banks : NamedBanks) : List (List ℕ) :=
  (List.range (banks.length+initial.toNat)).map (fun b =>
    (flatNames banks).filter (numericMergeCut (b + if initial then 0 else 1)))

private def emitMergeRows (initial : Bool) (banks : Transducer) : Transducer :=
  let count := sourceCutCount initial banks
  indexedRecordList count (cutRowAt count.outputDegree (if initial then 0 else 1) banks)

private theorem emitMergeRows_output (initial : Bool) (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) :
    (emitMergeRows initial banks).output t = Input.ofList (putBank (mergeRows initial values)) := by
  let cnt := sourceCutCount initial banks
  let N := values.length+initial.toNat
  let first := if initial then 0 else 1
  have count : cnt.eval t 0 = N := sourceCutCount_eval initial banks t values exactBanks
  rw [emitMergeRows,indexedRecordList_output]
  change Input.ofList (putNat (cnt.eval t 0) ++ (List.range (cnt.eval t 0)).flatMap
    (fun b => (indexedOutput cnt.outputDegree (cutRowAt cnt.outputDegree first banks) t b).toList)) = _
  rw [count]
  have step (b : ℕ) (hb : b ∈ List.range N) :
      (indexedOutput cnt.outputDegree (cutRowAt cnt.outputDegree first banks) t b).toList =
        putTerm ((flatNames values).filter (numericMergeCut (b+first))) := by
    rw [cutRowAt_output _ _ banks t values exactBanks b
      ((List.mem_range.mp hb).trans (count ▸ cnt.eval_lt t 0)),Input.toList_ofList]
  rw [List.flatMap_congr step]
  simp [putBank,putList,mergeRows,N,first,List.flatMap_map]

private theorem numericMergeCut_zero (a : ℕ) : numericMergeCut 0 a = false := by
  unfold numericMergeCut
  rcases Nat.unpair a with ⟨tag,key⟩
  rcases tag with _ | _ | _ | _ | tag <;> simp

private theorem mergeRows_eq (initial : Bool) (banks : NamedBanks) :
    mergeRows initial banks =
      if initial then []::numericMergeCuts banks else numericMergeCuts banks := by
  cases initial
  · simp [mergeRows,numericMergeCuts]
  · have none : numericMergeCut 0 = fun _ => false := funext numericMergeCut_zero
    simp only [mergeRows,Bool.toNat_true,ite_true,Nat.add_zero,List.range_succ_eq_map,
      List.map_cons,List.map_map,Function.comp_def,none,List.filter_false]
    rfl

/-- Emit every outgoing cut in occurrence order. The recursive form
also emits the empty incoming boundary. -/
@[no_expose] def emitNumericMergeCuts (initial : Bool) (banks : Transducer) : Transducer :=
  emitMergeRows initial banks

theorem emitNumericMergeCuts_output (initial : Bool) (banks : Transducer) (t : Input)
    (values : NamedBanks) (exactBanks : banks.output t = nestedNameTape values) :
    (emitNumericMergeCuts initial banks).output t =
      Input.ofList (putBank (if initial then []::numericMergeCuts values else numericMergeCuts values)) := by
  rw [emitNumericMergeCuts,emitMergeRows_output _ _ _ _ exactBanks,mergeRows_eq]

/-- Construct the body once its banks have been generated. The
terminal form omits the empty initial cut. The recursive source
form retains it for the next pass's pair-routing queries. -/
def numericMergeBody (initial : Bool) (banks : Transducer) : Transducer :=
  ((unaryStream (.arithAt .add (emittedBankCount banks) (smallQuery 1))).append
    (emitNumericMergeCuts initial banks)).append (bankPayload.comp banks)

theorem numericMergeBody_output (initial : Bool) (banks : Transducer) (t : Input)
    (values : NamedBanks) (exactBanks : banks.output t = nestedNameTape values) :
    (numericMergeBody initial banks).output t =
      nestedNameTape ((if initial then []::numericMergeCuts values else numericMergeCuts values)::values) := by
  simp only [numericMergeBody,Transducer.append_output,unaryStream_output,Query.eval,Arith.eval,
    emittedBankCount_eval banks t values exactBanks,smallQuery_eval,
    emitNumericMergeCuts_output _ _ _ _ exactBanks,Transducer.comp_output,exactBanks,bankPayload_output,
    Input.append_ofList]
  simp [nestedNameTape,putList,List.append_assoc]

theorem numericMergeBody_workspace (initial : Bool) (banks : Transducer) :
    ∃ C, ∀ n, (numericMergeBody initial banks).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(numericMergeBody initial banks).workspaceBits_le⟩

/-- The generated body feeds another round of the physical merge
queries. In particular its leading cut is certified for the actual
transported chain. -/
theorem recursiveMergeBody_output {c : ActiveChain} {emitted : List (Bank.Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks c)) (old : c.Register → ℕ)
    (t : Input) (banks : Transducer)
    (exactBanks : banks.output t = nestedNameTape ((transportedBanks emitted h).map (encodePosPoly old))) :
    let d := transportedChain emitted h
    (numericMergeBody true banks).output t =
      mergeTape (encodedCuts d (positionCode old)) (encodedBanks d (positionCode old)) := by
  have body := numericMergeBody_output true banks t _ exactBanks
  rw [ite_eq_left rfl,← transportedBanks_encoded h old,transported_recursiveCuts h old] at body
  exact body

def nextMergeSerializer (oldWidth freshWidth : Query) (banks : Transducer) : Transducer :=
  indexedNamedSerializer.comp (nextMergeFrame oldWidth freshWidth banks (numericMergeBody false banks))

theorem nextMergeSerializer_read (s : RoundState) {emitted : List (Bank.Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm emitted (Merge.symBanks s.chain))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (input : Input) (oldWidth freshWidth : Query) (banks : Transducer)
    (exactOld : oldWidth.eval input 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (exactFresh : freshWidth.eval input 0 = Fintype.card (Merge.Res s.chain))
    (exactBanks : banks.output input =
      nestedNameTape ((transportedBanks emitted h).map (encodePosPoly name))) :
    let v := (Merge.mergeEmitter.advance s).spectators
    let m := (spectatorSlots Merge.mergeEmitter s (mergeAmbientNumbering s)).length
    let ss := transportedTerminalSteps h v (mergeSpectatorNumbering s)
    CircuitCode.read ((nextMergeSerializer oldWidth freshWidth banks).output input).toList =
      some ⟨(activeNames (transportedChain emitted h)).length + m + privateWidth ss,
        terminalChainProgram ss⟩ := by
  exact nextMergeFrame_read s h name inj input oldWidth freshWidth banks (numericMergeBody false banks)
    exactOld exactFresh exactBanks (numericMergeBody_output false banks input _ exactBanks)

end DepthReduction.Uniform.TerminalMergeReceiver
