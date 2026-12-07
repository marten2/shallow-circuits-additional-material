module

public import DepthReduction.Uniform.TerminalMergeBanksRead
public import DepthReduction.Uniform.TerminalIndexedTick

/-! # Read actual first-stage sender fields

An indexed request selects bank 2J of the old chain after the leading
cut table. Its monomial and literal requests are streamed as unary
headers with the selected virtual payload. Each lookup preserves the
incoming request and recomputes its selected data from the raw tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeRecords CircuitCode SerializedScan
  CounterEmission TerminalSerializedChain TerminalNamedCut TerminalNameFlatten
  ShorProductCoefficientStream ShorProductExtensionPacking ShorProductCandidateTape ShorWideStream
  TerminalSeedSerialize

private def stripRequest : Transducer := suffixSerializer (unary 0 1)

private theorem stripRequest_output (i : ℕ) (payload : List Bool) :
    stripRequest.output (Input.ofList (putNat i ++ payload)) = Input.ofList payload := by
  refine suffixSerializer_output (unary 0 1) (putNat i) payload ?_
  dsimp only
  intro p _
  let t := Input.ofList (putNat i++payload)
  let cap := (t.length+2)^3
  have wide : t.length+2 ≤ cap := by
    simpa using Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (3 : ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  have bits : t = Input.ofList ([] ++ putNat i ++ payload) := rfl
  simpa only [List.length_nil,Nat.zero_add] using
    (unary_correct t p (by omega : 1 < cap) s 0 1 (by decide) [] payload i bits
      (by omega : t.length < cap) rfl).1

private theorem requestHead_eval (i : ℕ) (payload : List Bool) (p : ℕ) :
    logicalWidthQuery.eval (Input.ofList (putNat i ++ payload)) p = i := by
  let t := Input.ofList (putNat i++payload)
  let cap := (t.length+2)^2
  have wide : t.length+2 ≤ cap := by
    simpa using Nat.pow_le_pow_right (show 0 < t.length+2 by omega) (by decide : 1 ≤ (2 : ℕ))
  let hp : 0 < cap := by omega
  let s : Fin 2 → Fin cap := fun _ => ⟨0,hp⟩
  have bits : t = Input.ofList ([] ++ putNat i ++ payload) := rfl
  change ((unary 0 1).run hp t p s 1).val = _
  exact (unary_correct t p (by omega : 1 < cap) s 0 1 (by decide) [] payload i bits
    (by omega : t.length < cap) rfl).2.1

@[no_expose] def onSuffix (q : Query) : Query := .pullback q stripRequest.lengthQuery stripRequest.bitQuery

private theorem onSuffix_eval (q : Query) (i : ℕ) (payload : List Bool) (p : ℕ) :
    (onSuffix q).eval (Input.ofList (putNat i ++ payload)) p = q.eval (Input.ofList payload) p := by
  change q.eval (stripRequest.output (Input.ofList (putNat i ++ payload))) p = _
  rw [stripRequest_output]

@[no_expose] def readerPosition : Query := .counter ⟨0,1,.set 0 .position⟩
@[no_expose] def readerBit : Query := .counter ⟨0,1,.set 0 (.bit .position)⟩

def framedRecord (walk : Code 12) : Transducer :=
  let start : Query := .reindex (onSuffix (recordStart 1 walk)) logicalWidthQuery
  ⟨.reindex (onSuffix (recordSize 1 walk)) logicalWidthQuery,
    .reindex (onSuffix readerBit) (.arithAt .add start readerPosition)⟩

theorem framedRecord_output {α : Type} (put : α → List Bool) (walk : Code 12)
    (scans : Scans put walk) (xs : List α) (i : ℕ) (inRange : i < xs.length) :
    (framedRecord walk).output (Input.ofList (putNat i ++ putList put xs)) =
      Input.ofList (put xs[i]) := by
  let t := Input.ofList (putNat i ++ putList put xs)
  let core := Input.ofList (putList put xs)
  let out := Input.ofList (put xs[i])
  let a := (framedRecord walk).output t
  let pre := putNat xs.length ++ (xs.take i).flatMap put
  have lenFits : i < (core.length+2)^1 := by
    have h : xs.length ≤ core.length := by simp [core,Input.ofList,putList,putNat]
    simp only [Nat.pow_one]
    omega
  obtain ⟨size,start⟩ := recordMetadata_eval put walk scans xs 1 i core rfl lenFits
  have len : a.length = out.length := by
    change (onSuffix (recordSize 1 walk)).eval t (logicalWidthQuery.eval t 0) = out.length
    rw [requestHead_eval,onSuffix_eval,size,List.getElem?_eq_getElem inRange,Option.map_some,Option.getD_some]
    rfl
  apply Input.eq_of_read len
  intro j
  by_cases within : j < out.length
  · have inside : j < a.length := len ▸ within
    have item : j < (put xs[i]).length := within
    have coreEq : core = Input.ofList (pre ++ put xs[i] ++ (xs.drop (i+1)).flatMap put) := by
      have xsEq : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
        have e := (List.take_append_drop i xs).symm
        rwa [List.drop_eq_getElem_cons inRange] at e
      have body : xs.flatMap put = (xs.take i).flatMap put ++ (put xs[i] ++ (xs.drop (i+1)).flatMap put) := by
        conv_lhs => rw [xsEq]
        rw [List.flatMap_append,List.flatMap_cons]
      simp only [core,putList,body,pre,List.append_assoc]
    have coreFit : pre.length+j < core.length := by
      rw [coreEq]
      simp only [Input.ofList,List.length_append]
      omega
    have wide (v : Input) : v.length+2 ≤ (v.length+2)^2 := by
      simpa using Nat.pow_le_pow_right (show 0 < v.length+2 by omega) (by decide : 1 ≤ (2:ℕ))
    have tFits : core.length ≤ t.length := by simp [t,core,Input.ofList]
    have pos : readerPosition.eval t j = j := by
      change j % (t.length+2)^2 = j
      exact Nat.mod_eq_of_lt (by have := wide t; omega)
    rw [Input.read,dite_eq_left inside]
    change ((onSuffix readerBit).eval t
      ((onSuffix (recordStart 1 walk)).eval t (logicalWidthQuery.eval t j) +
        readerPosition.eval t j)).testBit 0 = _
    have beginExact : (onSuffix (recordStart 1 walk)).eval t i = pre.length :=
      (onSuffix_eval _ _ _ _).trans (start inRange)
    rw [requestHead_eval,beginExact,pos,onSuffix_eval]
    change ((core.read ((pre.length+j)%(core.length+2)^2)).toNat%(core.length+2)^2).testBit 0 = _
    have read : core.read (pre.length+j) = out.read j := by
      rw [coreEq,read_append_left _ _ _ (by simp only [List.length_append]; omega),
        read_append_span _ _ _ (by omega) (by omega : pre.length+j < pre.length+(put xs[i]).length),
        Nat.add_sub_cancel_left]
    have cap : 1 < (core.length+2)^2 := by have := wide core; omega
    rw [Nat.mod_eq_of_lt (by have := wide core; omega : pre.length+j < (core.length+2)^2),read]
    cases out.read j <;> simp [Nat.mod_eq_of_lt cap]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right within]

def bankAddress (pair : Query) : Query :=
  .arithAt .add (.arithAt .mul (smallQuery 2) pair) (smallQuery 1)

def mergeBankTape (k : ℕ) (pair : Query) : Transducer :=
  let addr := bankAddress pair
  reindexTape k (indexedBank addr.outputDegree) addr

def mergeTermTape (k : ℕ) (pair mono : Query) : Transducer :=
  indexedComp k (framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin k (indexedUnaryValue k mono) (mergeBankTape k pair))

def mergeLiteralTape (k : ℕ) (pair mono literal : Query) : Transducer :=
  indexedComp k (framedRecord walkLiteral)
    (indexedJoin k (indexedUnaryValue k literal) (mergeTermTape k pair mono))

def mergeLiteralQuery (k : ℕ) (pair mono literal : Query) : Query :=
  let tape := mergeLiteralTape k pair mono literal
  .pullbackAt k logicalWidthQuery tape.lengthQuery tape.bitQuery

theorem mergeBankTape_output (k : ℕ) (pair : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k)
    (jVal : pair.eval t r = j) :
    indexedOutput k (mergeBankTape k pair) t r =
      Input.ofList (((banks[2*j]?).map putBank).getD []) := by
  let addr := bankAddress pair
  have addrVal : addr.eval t r = 2*j+1 := by simp [addr,bankAddress,Query.eval,Arith.eval,jVal]
  have fits : 2*j+1 < (t.length+2)^addr.outputDegree := addrVal ▸ addr.eval_lt t r
  rw [mergeBankTape,reindexTape_output _ _ _ _ _ _ _ limit fits addrVal]
  subst t
  rw [show mergeTape cuts banks = nestedNameTape (cuts::banks) from rfl, indexedBank_output _ _ _ fits]
  simp only [List.getElem?_cons_succ]

theorem mergeTermTape_output (k : ℕ) (pair mono : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j m : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k)
    (jVal : pair.eval t r = j) (mVal : mono.eval t r = m)
    (hBank : 2*j < banks.length) (hTerm : m < banks[2*j].length) :
    indexedOutput k (mergeTermTape k pair mono) t r =
      Input.ofList (putTerm banks[2*j][m]) := by
  rw [mergeTermTape,indexedComp_output _ _ _ _ _ limit,indexedJoin_output _ _ _ _ _ limit,
    indexedUnaryValue_output _ _ _ _ limit,mVal,mergeBankTape_output k pair cuts banks r j t raw limit jVal,
    List.getElem?_eq_getElem hBank,Option.map_some,Option.getD_some,Input.append_ofList]
  exact framedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans _ m hTerm

theorem mergeLiteralQuery_eval (k : ℕ) (pair mono literal : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j m p : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k)
    (jVal : pair.eval t r = j) (mVal : mono.eval t r = m) (pVal : literal.eval t r = p)
    (hBank : 2*j < banks.length) (hTerm : m < banks[2*j].length)
    (hLit : p < banks[2*j][m].length) :
    (mergeLiteralQuery k pair mono literal).eval t r = banks[2*j][m][p] := by
  change logicalWidthQuery.eval (indexedOutput k (mergeLiteralTape k pair mono literal) t r) 0 = _
  rw [mergeLiteralTape,indexedComp_output _ _ _ _ _ limit,indexedJoin_output _ _ _ _ _ limit,
    indexedUnaryValue_output _ _ _ _ limit,pVal,
    mergeTermTape_output k pair mono cuts banks r j m t raw limit jVal mVal hBank hTerm,
    Input.append_ofList, putTerm, framedRecord_output putNat walkLiteral walkLiteral_scans _ p hLit]
  simpa only [List.append_nil] using requestHead_eval banks[2*j][m][p] [] 0

end DepthReduction.Uniform.TerminalMergeBanks
