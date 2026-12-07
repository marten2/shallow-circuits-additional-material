module

public import DepthReduction.Uniform.TerminalMergeFactorRecursion
public import DepthReduction.Uniform.TerminalOrdinaryEliminationFrame

/-! # Read-only elimination queries on a recursive raw operand

The operand supplies only its serialized cuts and banks. Every changed name
uses the actual bank and monomial ordinals in that operand. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeChildElimination

open CircuitCode Manuscript TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize
  TerminalOrdinaryElimination TerminalMergeBanks TerminalNamedCut TerminalSerializedChain
  TerminalMergeReceiver TerminalMergeSchedule TerminalSourceNamedFrame TerminalNameRank ShorCRTBankRank ShorProductExtensionPacking ShorProductCoefficientStream ShorProductCandidateTape ShorWideStream PairingQueries Bank

/-- The raw tape begins with the cut table, so bank `b` is record `b+1`. -/
def bankTape (k : ℕ) (bank : Query) : Transducer :=
  let addr := Query.arithAt .add bank (smallQuery 1)
  reindexTape k (indexedBank addr.outputDegree) addr

theorem bankTape_output (k : ℕ) (bank : Query) (cuts : List (List ℕ)) (banks : NamedBanks)
    (r b : ℕ) (h : r < ((mergeTape cuts banks).length+2)^k)
    (addr : bank.eval (mergeTape cuts banks) r = b) :
    indexedOutput k (bankTape k bank) (mergeTape cuts banks) r =
      Input.ofList (((banks[b]?).map putBank).getD []) := by
  let t := mergeTape cuts banks
  let pos := Query.arithAt .add bank (smallQuery 1)
  have exactAddr : pos.eval t r = b+1 := by
    change bank.eval t r + (smallQuery 1).eval t r = _
    rw [addr,smallQuery_eval]
  have fit : b+1 < (t.length+2)^pos.outputDegree := exactAddr ▸ pos.eval_lt t r
  rw [bankTape,reindexTape_output _ _ _ _ _ _ _ h fit exactAddr]
  rw [show mergeTape cuts banks = nestedNameTape (cuts::banks) from rfl,indexedBank_output _ _ _ fit]
  simp only [List.getElem?_cons_succ]

def termTape (k : ℕ) (bank mono : Query) : Transducer :=
  indexedComp k (framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin k (indexedUnaryValue k mono) (bankTape k bank))

theorem termTape_output (k : ℕ) (bank mono : Query) (cuts : List (List ℕ)) (banks : NamedBanks)
    (r : ℕ) (b : Fin banks.length) (m : Fin banks[b.val].length)
    (h : r < ((mergeTape cuts banks).length+2)^k)
    (addr : bank.eval (mergeTape cuts banks) r = b.val) (row : mono.eval (mergeTape cuts banks) r = m.val) :
    indexedOutput k (termTape k bank mono) (mergeTape cuts banks) r = Input.ofList (putTerm banks[b.val][m.val]) := by
  rw [termTape,indexedComp_output _ _ _ _ _ h,indexedJoin_output _ _ _ _ _ h,
    indexedUnaryValue_output _ _ _ _ h,row,bankTape_output k bank cuts banks r b.val h addr,
    List.getElem?_eq_getElem b.isLt,Option.map_some,Option.getD_some,Input.append_ofList]
  exact framedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans _ m.val m.isLt

def bankSize (k : ℕ) (bank : Query) : Query :=
  let raw := bankTape k bank
  .pullbackAt k logicalWidthQuery raw.lengthQuery raw.bitQuery

theorem bankSize_eval (k : ℕ) (bank : Query) (cuts : List (List ℕ)) (banks : NamedBanks)
    (r : ℕ) (b : Fin banks.length)
    (h : r < ((mergeTape cuts banks).length+2)^k) (addr : bank.eval (mergeTape cuts banks) r = b.val) :
    (bankSize k bank).eval (mergeTape cuts banks) r = banks[b.val].length := by
  change logicalWidthQuery.eval (indexedOutput k (bankTape k bank) (mergeTape cuts banks) r) 0 = _
  rw [bankTape_output k bank cuts banks r b.val h addr,List.getElem?_eq_getElem b.isLt,
    Option.map_some,Option.getD_some,putBank,putList,unaryHeader_eval]

def termSize (k : ℕ) (bank mono : Query) : Query :=
  let raw := termTape k bank mono
  .pullbackAt k logicalWidthQuery raw.lengthQuery raw.bitQuery

theorem termSize_eval (k : ℕ) (bank mono : Query) (cuts : List (List ℕ)) (banks : NamedBanks)
    (r : ℕ) (b : Fin banks.length) (m : Fin banks[b.val].length)
    (h : r < ((mergeTape cuts banks).length+2)^k)
    (addr : bank.eval (mergeTape cuts banks) r = b.val) (row : mono.eval (mergeTape cuts banks) r = m.val) :
    (termSize k bank mono).eval (mergeTape cuts banks) r = banks[b.val][m.val].length := by
  change logicalWidthQuery.eval (indexedOutput k (termTape k bank mono) (mergeTape cuts banks) r) 0 = _
  rw [termTape_output k bank mono cuts banks r b m h addr row,putTerm,putList,unaryHeader_eval]

def literalTape (k : ℕ) (bank mono literal : Query) : Transducer :=
  indexedComp k (framedRecord walkLiteral)
    (indexedJoin k (indexedUnaryValue k literal) (termTape k bank mono))

def literalAt (k : ℕ) (bank mono literal : Query) : Query :=
  let raw := literalTape k bank mono literal
  .pullbackAt k logicalWidthQuery raw.lengthQuery raw.bitQuery

theorem literalAt_eval (k : ℕ) (bank mono literal : Query) (cuts : List (List ℕ)) (banks : NamedBanks)
    (r : ℕ) (b : Fin banks.length) (m : Fin banks[b.val].length) (a : Fin banks[b.val][m.val].length)
    (h : r < ((mergeTape cuts banks).length+2)^k)
    (addr : bank.eval (mergeTape cuts banks) r = b.val) (row : mono.eval (mergeTape cuts banks) r = m.val)
    (col : literal.eval (mergeTape cuts banks) r = a.val) :
    (literalAt k bank mono literal).eval (mergeTape cuts banks) r = banks[b.val][m.val][a.val] := by
  change logicalWidthQuery.eval (indexedOutput k (literalTape k bank mono literal) (mergeTape cuts banks) r) 0 = _
  rw [literalTape,indexedComp_output _ _ _ _ _ h,indexedJoin_output _ _ _ _ _ h,
    indexedUnaryValue_output _ _ _ _ h,col,termTape_output k bank mono cuts banks r b m h addr row,
    Input.append_ofList,putTerm,framedRecord_output putNat walkLiteral walkLiteral_scans _ a.val a.isLt]
  simpa only [List.append_nil] using unaryHeader_eval banks[b.val][m.val][a.val] []

theorem probeAnyCut_readOnly (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (a : c.Register) :
    probeAnyCut.eval (mergeTape cuts (encodedBanks c name)) (name a.val) = 0 ↔ Elim.ReadOnly c a.val := by
  rw [probeAnyCut_eval cuts _ _ (encodedName_fits c name cuts a)]
  constructor
  · intro h i
    by_contra off
    have on : rawCut cuts i (name a.val) = true := (table i a).trans (Bool.eq_true_of_not_eq_false off)
    have existsCut := (anyCut_iff cuts (name a.val)).2 ⟨i,on⟩
    simp [existsCut] at h
  · intro h
    cases on : cuts.any (usesTerm (name a.val)) with
    | false => rfl
    | true =>
      obtain ⟨b,hb⟩ := (anyCut_iff cuts (name a.val)).1 on
      rw [table b a,h b] at hb
      contradiction

/-- Read-only literals are tagged with their actual serialized site. -/
def replaceLiteral (wire bank mono : Query) : Query :=
  chooseQuery (eqQuery (.reindex probeAnyCut wire) (smallQuery 0))
    (pairQuery (smallQuery 1) (pairQuery wire (pairQuery bank mono)))
    (pairQuery (smallQuery 0) wire)

theorem replaceLiteral_eval (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (site : OccurrenceGraph.Site c.banks)
    (a : {a // a ∈ OccurrenceGraph.term c.banks site}) (wire bank mono : Query) (r : ℕ)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) r = name a.val)
    (bVal : bank.eval (mergeTape cuts (encodedBanks c name)) r = site.1.val)
    (mVal : mono.eval (mergeTape cuts (encodedBanks c name)) r = site.2.val) :
    (replaceLiteral wire bank mono).eval (mergeTape cuts (encodedBanks c name)) r =
      eliminatedName name (Elim.lit c site a) := by
  classical
  let t := mergeTape cuts (encodedBanks c name)
  change wire.eval t r = name a.val at wVal
  change bank.eval t r = site.1.val at bVal
  change mono.eval t r = site.2.val at mVal
  let test := eqQuery (.reindex probeAnyCut wire) (smallQuery 0)
  have key : test.eval t r = (decide (Elim.ReadOnly c a.val)).toNat := by
    rw [show test = eqQuery (.reindex probeAnyCut wire) (smallQuery 0) from rfl,eqQuery_eval,smallQuery_eval]
    change (decide (probeAnyCut.eval t (wire.eval t r) = 0)).toNat = _
    rw [wVal]
    have same := probeAnyCut_readOnly c name cuts table ⟨a.val,Elim.wire_of_term a.property⟩
    exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using same))
  change (chooseQuery test _ _).eval t r = _
  rw [chooseQuery_eval _ _ _ _ _ (key ▸ Bool.toNat_le _),key]
  by_cases h : Elim.ReadOnly c a.val
  · simp [h,Elim.lit,eliminatedName,pairQuery_eval,smallQuery_eval,wVal,bVal,mVal,monoName,siteMono]
  · simp [h,Elim.lit,eliminatedName,pairQuery_eval,smallQuery_eval,wVal]

/-- Old register names query the original cut. Copy names decode the
bank recorded in their literal-site tag. -/
def newCutAt (boundary value : Query) : Query :=
  let tag := firstAt value
  let rest := secondAt value
  let owner := firstAt (secondAt rest)
  chooseQuery (eqQuery tag (smallQuery 0))
    (.reindex probeCut (clockWireAddress boundary rest))
    (eqQuery boundary (.arithAt .add owner (smallQuery 1)))

private theorem cutPosition_lt (cuts : List (List ℕ)) (banks : NamedBanks) (i a : ℕ)
    (idx : i ≤ banks.length) (nameBound : a < (mergeTape cuts banks).length+1) :
    mergePosition (mergeTape cuts banks) i a < ((mergeTape cuts banks).length+2)^4 := by
  let t := mergeTape cuts banks
  have enough : banks.length+1 ≤ t.length := by
    simp [t,mergeTape,nestedNameTape,Input.ofList,putList,putNat]
  change i*(t.length+1)+a < (t.length+2)^4
  have low : i*(t.length+1)+a < (i+1)*(t.length+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_lt_add_left nameBound _
  exact low.trans_le (calc
    (i+1)*(t.length+1) ≤ (t.length+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide))

theorem newCutAt_eval (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (boundary value : Query) (r i : ℕ) (a : Elim.EName c)
    (idx : i ≤ c.banks.length)
    (iVal : boundary.eval (mergeTape cuts (encodedBanks c name)) r = i)
    (aVal : value.eval (mergeTape cuts (encodedBanks c name)) r = eliminatedName name a) :
    (newCutAt boundary value).eval (mergeTape cuts (encodedBanks c name)) r = (Elim.elimCut c i a).toNat := by
  let t := mergeTape cuts (encodedBanks c name)
  let tag := firstAt value
  let rest := secondAt value
  let own := firstAt (secondAt rest)
  change boundary.eval t r = i at iVal
  change value.eval t r = eliminatedName name a at aVal
  have tagVal : tag.eval t r = (Nat.unpair (eliminatedName name a)).1 := by rw [firstAt_eval,aVal]
  have restVal : rest.eval t r = (Nat.unpair (eliminatedName name a)).2 := by rw [secondAt_eval,aVal]
  have owner : own.eval t r = (Nat.unpair (Nat.unpair (Nat.unpair (eliminatedName name a)).2).2).1 := by
    rw [firstAt_eval,secondAt_eval,restVal]
  change (chooseQuery (eqQuery tag (smallQuery 0)) (.reindex probeCut (clockWireAddress boundary rest))
    (eqQuery boundary (.arithAt .add own (smallQuery 1)))).eval t r = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [eqQuery_eval]; exact Bool.toNat_le _),eqQuery_eval,smallQuery_eval]
  cases a with
  | inl w =>
    have old : (probeCut.reindex (clockWireAddress boundary rest)).eval t r = (c.cut i w.val).toNat := by
      change probeCut.eval t ((clockWireAddress boundary rest).eval t r) = _
      rw [clockWireAddress_eval,iVal,restVal]
      simp only [eliminatedName,Nat.unpair_pair]
      have nameBound := encodedName_fits c name cuts w
      have hop := cutPosition_lt cuts (encodedBanks c name) i (name w.val)
        (by simpa only [encodedBanks,List.length_map] using idx) nameBound
      change probeCut.eval t (mergePosition t i (name w.val)) = _
      rw [probeCut_eval cuts _ _ _ nameBound hop,table i w]
    simpa only [tagVal,eliminatedName,Nat.unpair_pair,decide_true,Bool.toNat_true,ite_true,Elim.elimCut,Sum.elim_inl] using old
  | inr w =>
    simp only [tagVal,eliminatedName,Nat.unpair_pair,one_ne_zero,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false,
      eqQuery_eval,Query.eval,Arith.eval,smallQuery_eval,iVal,owner,monoName,siteMono,Elim.elimCut,Sum.elim_inr]
    congr 1

/-- The same finite field grid is used for any chain of degree at most
12. A zero-arity monomial still occupies its header. -/
def fields (k : ℕ) : Query :=
  .arithAt .add (smallQuery 1) (.arithAt .mul (bankSize k (positionQuery k)) (smallQuery 13))

def field (k : ℕ) (keep : Bool) : Query :=
  let d := (fields k).outputDegree
  let bank := packedRequest k d
  let offset := packedOffset k d
  let tail := Query.arithAt .sub offset (smallQuery 1)
  let mono := Query.arithAt .div tail (smallQuery 13)
  let subfield := Query.arithAt .mod tail (smallQuery 13)
  let literal := Query.arithAt .sub subfield (smallQuery 1)
  let arity := termSize (k+d) bank mono
  let header := if keep then smallQuery 1 else bankSize (k+d) bank
  let row := if keep then lessQuery subfield (.arithAt .add arity (smallQuery 1)) else
    chooseQuery (eqQuery subfield (smallQuery 0)) arity
      (replaceLiteral (literalAt (k+d) bank mono literal) bank mono)
  chooseQuery (eqQuery offset (smallQuery 0)) header row

noncomputable def rewrittenBanks (c : ActiveChain) (name : c.Name → ℕ) : NamedBanks :=
  encodedBanks (Elim.elimChain c) (eliminatedName name)

@[simp] theorem rewrittenBanks_length (c : ActiveChain) (name : c.Name → ℕ) :
    (rewrittenBanks c name).length = c.banks.length := by
  simp [rewrittenBanks,encodedBanks,Elim.elim_length]

private theorem rewrittenBank_length (c : ActiveChain) (name : c.Name → ℕ) (b : Fin c.banks.length) :
    ((rewrittenBanks c name)[b.val]'(by simp)).length = (c.banks.get b).length := by
  simp only [rewrittenBanks,encodedBanks,List.getElem_map,Elim.elimChain,Elim.elimBanks,
    List.getElem_ofFn,List.length_map,List.length_ofFn,List.get_eq_getElem]

private theorem rewrittenTerm_eq (c : ActiveChain) (name : c.Name → ℕ) (v : OccurrenceGraph.Site c.banks) :
    ((rewrittenBanks c name)[v.1.val]'(by simp))[v.2.val]'(by rw [rewrittenBank_length]; exact v.2.isLt) =
      (Elim.newTerm c v).map (eliminatedName name) := by
  simp only [rewrittenBanks,encodedBanks,List.getElem_map,Elim.elimChain,Elim.elimBanks,List.getElem_ofFn,Fin.eta]

private theorem oldTerm_eq (c : ActiveChain) (name : c.Name → ℕ) (v : OccurrenceGraph.Site c.banks) :
    ((encodedBanks c name)[v.1.val]'(by simpa only [encodedBanks,List.length_map] using v.1.isLt))[v.2.val]'(by
      simpa only [encodedBanks,List.getElem_map,List.length_map,List.get_eq_getElem] using v.2.isLt) =
      (OccurrenceGraph.term c.banks v).map name := by
  simp only [encodedBanks,OccurrenceGraph.term,List.getElem_map,List.get_eq_getElem]

set_option maxHeartbeats 600000 in
private theorem field_eval (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (k : ℕ) (b : Fin c.banks.length) (s : ℕ)
    (room : b.val < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (fits : s < 1+(c.banks.get b).length*13) :
    let t := mergeTape cuts (encodedBanks c name)
    let z := addressOf t (fields k).outputDegree b.val s
    let out := (rewrittenBanks c name)[b.val]'(by simp)
    (field k true).eval t z = (TerminalOrdinaryElimination.bankFieldSpec out s).isSome.toNat ∧
      ∀ v, TerminalOrdinaryElimination.bankFieldSpec out s = some v → (field k false).eval t z = v := by
  let t := mergeTape cuts (encodedBanks c name)
  let banks := encodedBanks c name
  let d := (fields k).outputDegree
  let z := addressOf t d b.val s
  let oldB : Fin banks.length := ⟨b.val,by simpa only [banks,encodedBanks,List.length_map] using b.isLt⟩
  let out := (rewrittenBanks c name)[b.val]'(by simp)
  have bankLen : out.length = (c.banks.get b).length := rewrittenBank_length c name b
  have baseLen : banks[oldB.val].length = out.length := by
    rw [bankLen]
    simp only [banks,encodedBanks,List.getElem_map,List.length_map,List.get_eq_getElem,oldB]
  change (field k true).eval t z = (TerminalOrdinaryElimination.bankFieldSpec out s).isSome.toNat ∧
    ∀ x, TerminalOrdinaryElimination.bankFieldSpec out s = some x → (field k false).eval t z = x
  have count : (fields k).eval t b.val = 1+out.length*13 := by
    have h := bankSize_eval k (positionQuery k) cuts banks b.val oldB room (positionQuery_eval _ _ _ room)
    change (smallQuery 1).eval t b.val + (bankSize k (positionQuery k)).eval t b.val *
      (smallQuery 13).eval t b.val = _
    rw [smallQuery_eval,smallQuery_eval,h,baseLen]
  have slotFits : s < (t.length+2)^d := by
    rw [← bankLen,← count] at fits
    exact fits.trans ((fields k).eval_lt t b.val)
  have full : z < (t.length+2)^(k+d) := by
    have q := @Query.requestAddress_lt k d t.length b.val s slotFits
    change (b.val%(t.length+2)^k)*(t.length+2)^d+s < _ at q
    rw [Nat.mod_eq_of_lt room] at q
    exact q
  let bankQ := packedRequest k d
  let off := packedOffset k d
  let tail := Query.arithAt .sub off (smallQuery 1)
  let mono := Query.arithAt .div tail (smallQuery 13)
  let localField := Query.arithAt .mod tail (smallQuery 13)
  let literal := Query.arithAt .sub localField (smallQuery 1)
  let arity := termSize (k+d) bankQ mono
  obtain ⟨bVal,sVal⟩ := packedSplit_eval k d t b.val s room slotFits
  change bankQ.eval t z = b.val at bVal
  change off.eval t z = s at sVal
  have mVal : mono.eval t z = (s-1)/13 := by simp only [mono,tail,Query.eval,Arith.eval,smallQuery_eval,sVal]
  have localVal : localField.eval t z = (s-1)%13 := by
    simp only [localField,tail,Query.eval,Arith.eval,smallQuery_eval,sVal]
  have litVal : literal.eval t z = (s-1)%13-1 := by
    change localField.eval t z - (smallQuery 1).eval t z = _
    rw [localVal,smallQuery_eval]
  have headerTest : (eqQuery off (smallQuery 0)).eval t z = (decide (s = 0)).toNat := by
    rw [eqQuery_eval,sVal,smallQuery_eval]
  have choose (keep : Bool) :
      (field k keep).eval t z =
        if s = 0 then (if keep then smallQuery 1 else bankSize (k+d) bankQ).eval t z else
          (if keep then lessQuery localField (.arithAt .add arity (smallQuery 1)) else
            chooseQuery (eqQuery localField (smallQuery 0)) arity
              (replaceLiteral (literalAt (k+d) bankQ mono literal) bankQ mono)).eval t z := by
    unfold field
    rw [chooseQuery_eval _ _ _ _ _ (by rw [headerTest]; exact Bool.toNat_le _),headerTest]
    cases keep <;> by_cases h : s = 0 <;> simp only [h,ite_true,ite_false,decide_true,decide_false,
      Bool.false_eq_true,Bool.toNat_false,Bool.toNat_true,Nat.zero_ne_one] <;> rfl
  by_cases h : s = 0
  · rw [choose true,choose false,ite_eq_left h,ite_eq_left h]
    have length : (bankSize (k+d) bankQ).eval t z = out.length :=
      (bankSize_eval (k+d) bankQ cuts banks z oldB full bVal).trans baseLen
    simp [TerminalOrdinaryElimination.bankFieldSpec,h,length]
  · have mFits : (s-1)/13 < out.length := by rw [bankLen]; omega
    have sourceFit : (s-1)/13 < (banks[oldB.val]'oldB.isLt).length := by
      rw [baseLen]
      exact mFits
    have mFitsRaw : (s-1)/13 < (c.banks.get b).length := by
      rw [← bankLen]
      exact mFits
    let v : OccurrenceGraph.Site c.banks := ⟨b,⟨(s-1)/13,mFitsRaw⟩⟩
    let term := out[(s-1)/13]
    let old := OccurrenceGraph.term c.banks v
    have relation : term = (Elim.newTerm c v).map (eliminatedName name) := rewrittenTerm_eq c name v
    have base : (banks[oldB.val]'oldB.isLt)[(s-1)/13]'sourceFit = old.map name := oldTerm_eq c name v
    have termLen : term.length = old.length := by
      rw [relation]
      simp only [Elim.newTerm,List.length_map,List.length_attach,old]
    have arityVal : arity.eval t z = term.length := by
      change (termSize (k+d) bankQ mono).eval t z = _
      rw [termSize_eval (k+d) bankQ mono cuts banks z oldB ⟨(s-1)/13,sourceFit⟩ full bVal mVal]
      change ((banks[oldB.val]'oldB.isLt)[(s-1)/13]'sourceFit).length = _
      rw [base,List.length_map,termLen]
    have spec : TerminalOrdinaryElimination.bankFieldSpec out s = (term.length :: term)[(s-1)%13]? := by
      simp only [TerminalOrdinaryElimination.bankFieldSpec,h,ite_false,List.getElem?_eq_getElem mFits,Option.bind_some,term]
    rw [spec,choose true,choose false,ite_eq_right h,ite_eq_right h]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    have rowKeep : (lessQuery localField (.arithAt .add arity (smallQuery 1))).eval t z =
        (decide ((s-1)%13 < term.length+1)).toNat := by
      rw [lessQuery_eval,localVal,show (Query.arithAt .add arity (smallQuery 1)).eval t z = term.length+1 by
        simp only [Query.eval,Arith.eval,arityVal,smallQuery_eval]]
    refine ⟨?_,?_⟩
    · rw [rowKeep]
      by_cases hit : (s-1)%13 < term.length+1
      · rw [List.getElem?_eq_getElem (by simpa only [List.length_cons] using hit)]
        simp [hit]
      · rw [List.getElem?_eq_none (by simpa only [List.length_cons] using Nat.le_of_not_gt hit)]
        simp [hit]
    · intro x hx
      have which : (eqQuery localField (smallQuery 0)).eval t z =
          (decide ((s-1)%13 = 0)).toNat := by rw [eqQuery_eval,localVal,smallQuery_eval]
      rw [chooseQuery_eval _ _ _ _ _ (by rw [which]; exact Bool.toNat_le _),which]
      by_cases zero : (s-1)%13 = 0
      · simpa [zero,arityVal] using hx
      · have iFit : (s-1)%13-1 < term.length := by
          have bound := (List.getElem?_eq_some_iff.mp hx).1
          simp only [List.length_cons] at bound
          omega
        let a : Fin old.length := ⟨(s-1)%13-1,termLen ▸ iFit⟩
        let lit : {a // a ∈ old} := ⟨old.get a,List.get_mem ..⟩
        have xVal : term[a.val]'iFit = x := by
          have offset : (s-1)%13 = a.val+1 := by dsimp [a]; omega
          rw [offset,List.getElem?_cons_succ,List.getElem?_eq_getElem iFit,Option.some.injEq] at hx
          exact hx
        have oldFit : (s-1)%13-1 < ((banks[oldB.val]'oldB.isLt)[(s-1)/13]'sourceFit).length := by
          rw [base,List.length_map,← termLen]
          exact iFit
        have oldVal := literalAt_eval (k+d) bankQ mono literal cuts banks z oldB ⟨(s-1)/13,sourceFit⟩
          ⟨(s-1)%13-1,oldFit⟩ full bVal mVal litVal
        have wVal : (literalAt (k+d) bankQ mono literal).eval t z = name lit.val := by
          rw [oldVal]
          exact (List.getElem_of_eq base oldFit).trans (by simp only [List.getElem_map]; rfl)
        have renamed := replaceLiteral_eval c name cuts table v lit (literalAt (k+d) bankQ mono literal) bankQ mono z
          wVal bVal mVal
        simp only [zero,decide_false,Bool.toNat_false,Nat.zero_ne_one,ite_false]
        rw [renamed,← xVal,List.getElem_of_eq relation iFit]
        simp only [Elim.newTerm,List.getElem_map,List.getElem_attach,lit,List.get_eq_getElem]
        rfl

private theorem optionalBytes {α : Type} (f : α → Option ℕ) (xs : List α) :
    xs.flatMap (fun i => ((f i).map putNat).getD []) = (xs.filterMap f).flatMap putNat := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

private theorem bankFieldBytes (bank : List (List ℕ)) (bound : ∀ term ∈ bank, term.length ≤ 12) :
    (List.range (1+bank.length*13)).flatMap (fun i => ((TerminalOrdinaryElimination.bankFieldSpec bank i).map putNat).getD []) =
      putBank bank := by
  rw [optionalBytes, Nat.add_comm 1, List.range_succ_eq_map]
  simp only [List.filterMap_cons,TerminalOrdinaryElimination.bankFieldSpec,ite_true,List.filterMap_map,Function.comp_def,
    Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.flatMap_cons,putBank,putList]
  congr 1
  rw [filterMap_grouped bank.length 13 (by decide) (fun k i =>
    bank[k]?.bind fun xs => (xs.length :: xs)[i]?)]
  have group (is : List ℕ) :
      ∀ (admissible : ∀ i ∈ is, i < bank.length),
      (is.flatMap (fun j => (List.range 13).filterMap (fun i =>
        bank[j]?.bind fun xs => (xs.length :: xs)[i]?))).flatMap putNat =
      (is.flatMap (fun j => ((bank[j]?).map putTerm).getD [])) := by
    induction is with
    | nil => simp
    | cons j is ih =>
      intro admitted
      have hj : j < bank.length := admitted j (by simp)
      have bd : (bank[j].length :: bank[j]).length ≤ 13 := by
        simpa only [List.length_cons] using Nat.succ_le_succ (bound bank[j] (List.getElem_mem hj))
      simp only [List.flatMap_cons,List.flatMap_append,List.getElem?_eq_getElem hj,Option.bind_some,
        filterMap_range_getElem _ _ bd,Option.map_some,Option.getD_some,ih (fun j h => admitted _ (by simp [h])),
        putTerm,putList]
  rw [group _ (fun i mi => List.mem_range.mp mi)]
  have raw : (List.range bank.length).flatMap (fun j => ((bank[j]?).map putTerm).getD [])
      = ((List.range bank.length).filterMap (fun j => bank[j]?)).flatMap putTerm := by
    induction List.range bank.length with
    | nil => simp
    | cons j is ih => cases h : bank[j]? <;> simp [h,ih]
  rw [raw,filterMap_range_getElem _ _ le_rfl]

private theorem rewritten_degree (c : ActiveChain) (name : c.Name → ℕ) (deg : DegreeLE c 12) :
    ∀ b ∈ rewrittenBanks c name, ∀ xs ∈ b, (xs : List ℕ).length ≤ 12 := by
  intro b hb xs hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  change (List.map (eliminatedName name) (show List (Elim.EName c) from w)).length ≤ 12
  rw [List.length_map]
  exact Elim.elim_degree deg p hp w hw

def stride (k : ℕ) : Query :=
  packAddress (field k false).outputDegree (smallQuery 1) (smallQuery 0)

def emitBank (k : ℕ) : Transducer := maskedUnaryBank k (fields k) (stride k) (field k true) (field k false)

theorem emitBank_output (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (deg : DegreeLE c 12) (k : ℕ) (b : Fin c.banks.length)
    (room : b.val < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    indexedOutput k (emitBank k) (mergeTape cuts (encodedBanks c name)) b.val =
      Input.ofList (putBank ((rewrittenBanks c name)[b.val]'(by simp))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let out := (rewrittenBanks c name)[b.val]'(by simp)
  let banks := encodedBanks c name
  let oldB : Fin banks.length := ⟨b.val,by simpa only [banks,encodedBanks,List.length_map] using b.isLt⟩
  have bankLen : out.length = (c.banks.get b).length := rewrittenBank_length c name b
  have baseLen : banks[oldB.val].length = out.length := by
    rw [bankLen]
    simp only [banks,encodedBanks,List.getElem_map,List.length_map,List.get_eq_getElem,oldB]
  have count : (fields k).eval t b.val = 1+out.length*13 := by
    have h := bankSize_eval k (positionQuery k) cuts banks b.val oldB room (positionQuery_eval _ _ _ room)
    change (smallQuery 1).eval t b.val + (bankSize k (positionQuery k)).eval t b.val *
      (smallQuery 13).eval t b.val = _
    rw [smallQuery_eval,smallQuery_eval,h,baseLen]
  have roomStride : (stride k).eval t b.val = (t.length+2)^(field k false).outputDegree := by
    simp [stride,packAddress_eval,addressOf]
  have degreeOut := rewritten_degree c name deg out (List.getElem_mem _)
  change indexedOutput k (emitBank k) t b.val = Input.ofList (putBank out)
  rw [emitBank,maskedUnaryBank_output _ _ _ _ _ _ _ room
    (by rw [roomStride]; exact Nat.pow_pos (by omega))
    (fun i _ _ => by rw [roomStride]; exact (field k false).eval_lt _ _),count,← bankFieldBytes out degreeOut]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro s hs
  have sFits : s < 1+(c.banks.get b).length*13 := bankLen ▸ List.mem_range.mp hs
  obtain ⟨keep,value⟩ := field_eval c name cuts table k b s room sFits
  rw [keep]
  cases found : TerminalOrdinaryElimination.bankFieldSpec out s with
  | none => simp
  | some x => simp [value x found]

/-- The outer unary header counts one cut table before the bank rows. -/
def count : Query := .arithAt .sub logicalWidthQuery (smallQuery 1)

theorem count_eval (cuts : List (List ℕ)) (banks : NamedBanks) :
    count.eval (mergeTape cuts banks) 0 = banks.length := by
  let t := mergeTape cuts banks
  have header : logicalWidthQuery.eval t 0 = banks.length+1 := by
    simpa only [t,mergeTape,nestedNameTape,putList,List.length_cons] using
      unaryHeader_eval (banks.length+1) ((cuts::banks).flatMap putBank)
  change logicalWidthQuery.eval t 0 - (smallQuery 1).eval t 0 = _
  rw [header,smallQuery_eval,Nat.add_sub_cancel]

def emitBanks : Transducer := indexedRecordList count (emitBank count.outputDegree)

theorem emitBanks_output (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (deg : DegreeLE c 12) :
    emitBanks.output (mergeTape cuts (encodedBanks c name)) = nestedNameTape (rewrittenBanks c name) := by
  let t := mergeTape cuts (encodedBanks c name)
  let out := rewrittenBanks c name
  have total : count.eval t 0 = out.length := by
    rw [count_eval,rewrittenBanks_length,encodedBanks,List.length_map]
  change (indexedRecordList count (emitBank count.outputDegree)).output t = nestedNameTape out
  rw [indexedRecordList_output,total,nestedNameTape,putList]
  apply congrArg (fun xs => Input.ofList (putNat out.length++xs))
  have rows : (List.range out.length).map
      (fun j => (indexedOutput count.outputDegree (emitBank count.outputDegree) t j).toList) = out.map putBank := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    have inside : j < out.length := by simpa only [List.length_map] using h₂
    have old : j < c.banks.length := (rewrittenBanks_length c name) ▸ inside
    have fit : j < (t.length+2)^count.outputDegree := inside.trans (total ▸ count.eval_lt t 0)
    simp only [List.getElem_map,List.getElem_range]
    rw [emitBank_output c name cuts table deg count.outputDegree ⟨j,old⟩ fit,Input.toList_ofList]
  exact congrArg List.flatten rows

private def flatCount : Query := queryThrough logicalWidthQuery (flattenNameTape.comp emitBanks)

private def flatName (k : ℕ) : Query :=
  .reindex (queryThrough ordinalField (flattenNameTape.comp emitBanks))
    (.arithAt .add (packedOffset k flatCount.outputDegree) (smallQuery 1))

private def rowCutTest (k : ℕ) : Query := newCutAt (packedRequest k flatCount.outputDegree) (flatName k)

private def cutRow (k : ℕ) : Transducer := emittedRowsNames k flatCount (rowCutTest k) (flatName k)

private theorem cutsCount (cuts : List (List ℕ)) (banks : NamedBanks) :
    logicalWidthQuery.eval (mergeTape cuts banks) 0 = banks.length+1 := by
  simpa only [mergeTape,nestedNameTape,putList,List.length_cons] using
    unaryHeader_eval (banks.length+1) ((cuts::banks).flatMap putBank)

set_option maxHeartbeats 600000 in
private theorem cutRow_output (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (deg : DegreeLE c 12) (k b : ℕ) (inRange : b ≤ c.banks.length)
    (fit : b < ((mergeTape cuts (encodedBanks c name)).length+2)^k) :
    let t := mergeTape cuts (encodedBanks c name)
    let n := eliminatedName name
    let names : List (Elim.EName c) := (Elim.elimChain c).banks.flatMap List.flatten
    indexedOutput k (cutRow k) t b = Input.ofList (putTerm ((names.filter (Elim.elimCut c b)).map n)) := by
  let t := mergeTape cuts (encodedBanks c name)
  let n := eliminatedName name
  let names : List (Elim.EName c) := (Elim.elimChain c).banks.flatMap List.flatten
  let cnt := flatCount
  let d := cnt.outputDegree
  let field := flatName k
  let test := rowCutTest k
  let v := indexedOutput k ⟨cnt,test⟩ t b
  have encoded : flatNames (rewrittenBanks c name) = names.map n :=
    flatNames_encodedBanks (Elim.elimChain c) n
  have tape : (flattenNameTape.comp emitBanks).output t = nameTape (names.map n) := by
    rw [Transducer.comp_output,emitBanks_output c name cuts table deg,flattenNameTape_run,encoded]
  have exactCount : cnt.eval t b = names.length := by
    change logicalWidthQuery.eval ((flattenNameTape.comp emitBanks).output t) b = _
    rw [tape]
    change logicalWidthQuery.eval (Input.ofList (putNat (names.map n).length ++ (names.map n).flatMap putNat)) 0 = _
    rw [readFirstUnary,List.length_map]
  have len : v.length = names.length := by
    change cnt.eval t (b%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt fit,exactCount]
  have index (j : ℕ) (hj : j < names.length) :
      (packedRequest k d).eval t (addressOf t d b j) = b ∧
      (packedOffset k d).eval t (addressOf t d b j) = j :=
    packedSplit_eval k d t b j fit (hj.trans (exactCount ▸ cnt.eval_lt t b))
  have val (j : ℕ) (hj : j < names.length) : field.eval t (addressOf t d b j) = n names[j] := by
    change ordinalField.eval ((flattenNameTape.comp emitBanks).output t)
      ((packedOffset k d).eval t (addressOf t d b j)+(smallQuery 1).eval t (addressOf t d b j)) = _
    rw [tape,(index j hj).2,smallQuery_eval]
    let xs := (names.map n).length :: names.map n
    let q : Fin xs.length := ⟨j+1,by simp [xs]; omega⟩
    change ordinalField.eval (Input.ofList (xs.flatMap putNat)) q.val = _
    rw [ordinalField_eval]
    simp [q,xs]
  have flag (j : ℕ) (hj : j < names.length) :
      test.eval t (addressOf t d b j) = (Elim.elimCut c b names[j]).toNat := by
    exact newCutAt_eval c name cuts table _ _ _ b names[j] inRange (index j hj).1 (val j hj)
  have maskBound (j : ℕ) (hj : j < cnt.eval t b) : test.eval t (addressOf t d b j) ≤ 1 := by
    rw [exactCount] at hj
    rw [flag j hj]
    exact Bool.toNat_le _
  change indexedOutput k (emittedRowsNames k cnt test field) t b = _
  rw [emittedRowsNames_output k cnt test field t b fit maskBound]
  change Input.ofList (putTerm ((selected v v.length).map (fun j => field.eval t (addressOf t d b j)))) = _
  have read (j : ℕ) (hj : j < names.length) : v.read j = Elim.elimCut c b names[j] := by
    have inV : j < v.length := len.symm ▸ hj
    rw [Input.read,dite_eq_left inV]
    change (test.eval t (Query.requestAddress k d t.length b j)).testBit 0 = _
    rw [show Query.requestAddress k d t.length b j = addressOf t d b j by
      have fitT : b < (t.length+2)^k := fit
      simp only [Query.requestAddress,addressOf,Nat.mod_eq_of_lt fitT],flag j hj]
    cases Elim.elimCut c b names[j] <;> rfl
  let all := List.finRange names.length
  have all_ord : all.map Fin.val = List.range names.length := by
    apply List.ext_getElem <;> simp [all]
  have data : all.map (fun j => names[j.val]) = names := by
    apply List.ext_getElem <;> simp [all,List.finRange]
  unfold selected
  rw [len,← all_ord,List.filter_map,List.map_map]
  have readByFin : (fun (j : Fin names.length) => v.read j.val) =
      (fun j => Elim.elimCut c b names[j.val]) := funext (fun j => read j.val j.isLt)
  have vals : (fun (j : Fin names.length) => field.eval t (addressOf t d b j.val)) =
      (fun j => n names[j.val]) := funext (fun j => val j.val j.isLt)
  simp only [Function.comp_def,readByFin,vals]
  let getName (j : Fin names.length) := names[j.val]
  let belongs := Elim.elimCut c b
  have getAll : all.map getName = names := data
  have same : ((all.filter (fun j => belongs (getName j))).map (fun j => n (getName j))) =
      (names.filter belongs).map n := by
    calc
      _ = ((all.filter (belongs ∘ getName)).map getName).map n := by
        simp only [List.map_map,Function.comp_def]
      _ = _ := by rw [← List.filter_map,getAll]
  exact congrArg (fun xs => Input.ofList (putTerm xs)) same

/-- The output cut count is the original bank count plus one. -/
@[no_expose] def emitCuts : Transducer := indexedRecordList logicalWidthQuery (cutRow logicalWidthQuery.outputDegree)

theorem emitCuts_output (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (deg : DegreeLE c 12) :
    emitCuts.output (mergeTape cuts (encodedBanks c name)) =
      Input.ofList (putBank (encodedCuts (Elim.elimChain c) (eliminatedName name))) := by
  let t := mergeTape cuts (encodedBanks c name)
  let k := logicalWidthQuery.outputDegree
  have count : logicalWidthQuery.eval t 0 = c.banks.length+1 := by
    rw [cutsCount,encodedBanks,List.length_map]
  rw [emitCuts,indexedRecordList_output,count]
  change Input.ofList (putNat (c.banks.length+1) ++ (List.range (c.banks.length+1)).flatMap
    (fun b => (indexedOutput k (cutRow k) t b).toList)) = _
  have rows (b : ℕ) (hb : b ∈ List.range (c.banks.length+1)) :
      (indexedOutput k (cutRow k) t b).toList =
        putTerm ((((Elim.elimChain c).banks.flatMap List.flatten).filter (Elim.elimCut c b)).map (eliminatedName name)) := by
    have inside := List.mem_range.mp hb
    rw [cutRow_output c name cuts table deg k b (by omega) (inside.trans (count ▸ logicalWidthQuery.eval_lt t 0)),
      Input.toList_ofList]
    rfl
  rw [List.flatMap_congr rows]
  simp [putBank,putList,encodedCuts,Elim.elimChain,Elim.elimBanks,List.flatMap_map]

/-- Rebuild the raw operand in the actual order of its rewritten banks.
The header is unchanged, and the new cut table precedes the bank payload. -/
def emitOperand : Transducer := ((unaryStream logicalWidthQuery).append emitCuts).append (bankPayload.comp emitBanks)

theorem emitOperand_output (c : ActiveChain) (name : c.Name → ℕ) (cuts : List (List ℕ))
    (table : CutTable c name cuts) (deg : DegreeLE c 12) :
    emitOperand.output (mergeTape cuts (encodedBanks c name)) =
      mergeTape (encodedCuts (Elim.elimChain c) (eliminatedName name)) (rewrittenBanks c name) := by
  rw [emitOperand,Transducer.append_output,Transducer.append_output,unaryStream_output,cutsCount,
    emitCuts_output c name cuts table deg,Transducer.comp_output,emitBanks_output c name cuts table deg,
    bankPayload_output,Input.append_ofList,Input.append_ofList]
  simp only [mergeTape,nestedNameTape,putList,List.length_cons,List.flatMap_cons,rewrittenBanks_length,
    encodedBanks,List.length_map,List.append_assoc]

/-- A raw successor together with valid cuts and the next merge's
`NoReadOnly` premise, with inherited degree. -/
theorem emitOperand_next (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (deg : DegreeLE c 12) :
    let child := Elim.elimChain c
    let nextName := eliminatedName name
    let nextCuts := encodedCuts child nextName
    emitOperand.output (mergeTape cuts (encodedBanks c name)) = mergeTape nextCuts (encodedBanks child nextName) ∧
      CutTable child nextName nextCuts ∧ IsHD child ∧ NoReadOnly child ∧ DegreeLE child 12 :=
  ⟨emitOperand_output c name cuts table deg,
    encodedCuts_valid _ _ (eliminatedName_injective name inj) (Elim.elim_isHD hd),
    Elim.elim_isHD hd, Elim.elim_noReadOnly, Elim.elim_degree deg⟩

open Merge in
/-- The factor-coded merge child feeds the same emitter without a new
advice tape. Its result has the prerequisites for the next pair pass. -/
theorem factorChild_noReadOnly_output {c : ActiveChain} {bs : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (rows : List (Poly (Pos c)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : c.Register → ℕ) (inj : Function.Injective old) (t : Input) (banks : Transducer)
    (exactBanks : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old))) :
    let d := factorChildChain rows
    let child := Elim.elimChain d
    let nextName := eliminatedName (factorPositionCode old)
    let nextCuts := encodedCuts child nextName
    (emitOperand.comp (numericMergeBody true banks)).output t = mergeTape nextCuts (encodedBanks child nextName) ∧
      CutTable child nextName nextCuts ∧ IsHD child ∧ NoReadOnly child ∧ DegreeLE child 10 := by
  obtain ⟨raw,table,hd,deg,_⟩ := factorRecursiveMergeBody_output h rows order old inj t banks exactBanks
  have degBound : DegreeLE (factorChildChain rows) 12 := fun b hb m hm =>
    (deg b hb m hm).trans (by decide : 10 ≤ 12)
  rw [Transducer.comp_output,raw]
  obtain ⟨output,nextTable,nextHD,nextNoRead,_⟩ :=
    emitOperand_next _ _ (factorPositionCode_injective old inj) _ table hd degBound
  exact ⟨output,nextTable,nextHD,nextNoRead,Elim.elim_degree deg⟩

theorem emitOperand_workspace : ∃ C : ℕ, ∀ n, emitOperand.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitOperand.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeChildElimination
