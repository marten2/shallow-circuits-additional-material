module

public import DepthReduction.Uniform.TerminalMergeBanksSourceCandidate
public import DepthReduction.Uniform.TerminalNamedCutPipeline

/-! # Read a second-stage sender's original monomial and occurrence

The second-stage sender is at old bank `2J+1`. Its ordinal and the
literal position are preserved by pair extraction, including repeated
literal occurrences. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeBanks

open Manuscript Merge Pair PairData TerminalMergeRecords CircuitCode
  TerminalSerializedChain TerminalNamedCut TerminalNameFlatten
  ShorProductExtensionPacking ShorProductCandidateTape ShorWideStream TerminalSeedSerialize

theorem secondSourceBank_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) :
    ((encodedBanks c name)[2*J+1]?.getD []) =
      (pairData c J).D2.map (List.map fun a => name a.val.val) := by
  have h := congrArg (List.map (List.map name)) (pairData_D2 hd hro J)
  simp only [List.map_map,Function.comp_def,List.map_map] at h
  rw [h]
  unfold encodedBanks bankAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases c.banks[2*J+1]? <;> rfl

theorem secondSourceTerm_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) (i : (pairData c J).T2) :
    ((encodedBanks c name)[2*J+1]?.getD [])[i.val.val]? =
      some (((pairData c J).D2.get i.val).map fun a => name a.val.val) := by
  rw [secondSourceBank_eq c hd hro name J,List.getElem?_map,List.getElem?_eq_getElem i.val.isLt]
  rfl

theorem secondSourceLiteral_eq (c : ActiveChain) (hd : IsHD c) (hro : NoReadOnly c)
    (name : c.Name → ℕ) (J : ℕ) (i : (pairData c J).T2) (p : Fin ((pairData c J).k2 i)) :
    (((encodedBanks c name)[2*J+1]?.getD [])[i.val.val]?.getD [])[p.val]? =
      some (name ((pairData c J).wire2 i p).val.val) := by
  rw [secondSourceTerm_eq c hd hro name J i,Option.getD_some,List.getElem?_map,
    List.getElem?_eq_getElem p.isLt]
  rfl

def secondBankAddress (pair : Query) : Query :=
  .arithAt .add (.arithAt .mul (smallQuery 2) pair) (smallQuery 2)

def secondMergeBankTape (k : ℕ) (pair : Query) : Transducer :=
  let addr := secondBankAddress pair
  reindexTape k (indexedBank addr.outputDegree) addr

def secondMergeTermTape (k : ℕ) (pair mono : Query) : Transducer :=
  indexedComp k (framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin k (indexedUnaryValue k mono) (secondMergeBankTape k pair))

def secondMergeLiteralTape (k : ℕ) (pair mono literal : Query) : Transducer :=
  indexedComp k (framedRecord walkLiteral)
    (indexedJoin k (indexedUnaryValue k literal) (secondMergeTermTape k pair mono))

def secondMergeLiteralQuery (k : ℕ) (pair mono literal : Query) : Query :=
  let tape := secondMergeLiteralTape k pair mono literal
  .pullbackAt k logicalWidthQuery tape.lengthQuery tape.bitQuery

theorem secondMergeBankTape_output (k : ℕ) (pair : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k) (jVal : pair.eval t r = j) :
    indexedOutput k (secondMergeBankTape k pair) t r =
      Input.ofList (((banks[2*j+1]?).map putBank).getD []) := by
  let addr := secondBankAddress pair
  have addrVal : addr.eval t r = 2*j+2 := by simp [addr,secondBankAddress,Query.eval,Arith.eval,jVal]
  have fits : 2*j+2 < (t.length+2)^addr.outputDegree := addrVal ▸ addr.eval_lt t r
  rw [secondMergeBankTape,reindexTape_output _ _ _ _ _ _ _ limit fits addrVal]
  subst t
  rw [show mergeTape cuts banks = nestedNameTape (cuts::banks) from rfl, indexedBank_output _ _ _ fits]
  rfl

theorem secondMergeTermTape_output (k : ℕ) (pair mono : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j m : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k)
    (jVal : pair.eval t r = j) (mVal : mono.eval t r = m)
    (hBank : 2*j+1 < banks.length) (hTerm : m < banks[2*j+1].length) :
    indexedOutput k (secondMergeTermTape k pair mono) t r =
      Input.ofList (putTerm banks[2*j+1][m]) := by
  rw [secondMergeTermTape,indexedComp_output _ _ _ _ _ limit,indexedJoin_output _ _ _ _ _ limit,
    indexedUnaryValue_output _ _ _ _ limit,mVal,secondMergeBankTape_output k pair cuts banks r j t raw limit jVal,
    List.getElem?_eq_getElem hBank,Option.map_some,Option.getD_some,Input.append_ofList]
  exact framedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans _ m hTerm

theorem secondMergeLiteralQuery_eval (k : ℕ) (pair mono literal : Query) (cuts : List (List ℕ))
    (banks : NamedBanks) (r j m p : ℕ) (t : Input)
    (raw : t = mergeTape cuts banks) (limit : r < (t.length+2)^k)
    (jVal : pair.eval t r = j) (mVal : mono.eval t r = m) (pVal : literal.eval t r = p)
    (hBank : 2*j+1 < banks.length) (hTerm : m < banks[2*j+1].length)
    (hLit : p < banks[2*j+1][m].length) :
    (secondMergeLiteralQuery k pair mono literal).eval t r = banks[2*j+1][m][p] := by
  change logicalWidthQuery.eval (indexedOutput k (secondMergeLiteralTape k pair mono literal) t r) 0 = _
  rw [secondMergeLiteralTape,indexedComp_output _ _ _ _ _ limit,indexedJoin_output _ _ _ _ _ limit,
    indexedUnaryValue_output _ _ _ _ limit,pVal,
    secondMergeTermTape_output k pair mono cuts banks r j m t raw limit jVal mVal hBank hTerm,
    Input.append_ofList, putTerm, framedRecord_output putNat walkLiteral walkLiteral_scans _ p hLit]
  simpa only [List.append_nil] using readFirstUnary banks[2*j+1][m][p] []

theorem secondMergeLiteralQuery_source (degree : ℕ) (pair mono literal : Query) (c : ActiveChain)
    (name : c.Name → ℕ) (cuts : List (List ℕ)) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (m : (pairData c J).T2) (p : Fin ((pairData c J).k2 m))
    (t : Input) (idx : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val)
    (mVal : mono.eval t idx = m.val.val) (pVal : literal.eval t idx = p.val) :
    (secondMergeLiteralQuery degree pair mono literal).eval t idx = name ((pairData c J).wire2 m p).val.val := by
  let banks := encodedBanks c name
  have term := secondSourceTerm_eq c hd hro name J.val m
  have hi : 2*J.val+1 < banks.length := by
    by_contra h
    have out : banks[2*J.val+1]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    simp [banks] at out
    simp [out] at term
  rw [show (encodedBanks c name)[2*J.val+1]?.getD [] = banks[2*J.val+1] by
    exact congrArg (·.getD []) (List.getElem?_eq_getElem hi)] at term
  have hm : m.val.val < banks[2*J.val+1].length := (List.getElem?_eq_some_iff.mp term).1
  rw [List.getElem?_eq_getElem hm,Option.some.injEq] at term
  have hp : p.val < banks[2*J.val+1][m.val.val].length := by
    rw [term,List.length_map]
    exact p.isLt
  rw [secondMergeLiteralQuery_eval degree pair mono literal cuts banks idx J.val m.val.val p.val
    t raw fits jVal mVal pVal hi hm hp]
  have result := secondSourceLiteral_eq c hd hro name J.val m p
  rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem?_eq_getElem hm,Option.getD_some,
    List.getElem?_eq_getElem hp,Option.some.injEq] at result
  exact result

end DepthReduction.Uniform.TerminalMergeBanks
