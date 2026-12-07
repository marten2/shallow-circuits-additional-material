module

public import DepthReduction.Uniform.TerminalIndexedVirtual
public import DepthReduction.Uniform.TerminalNamedCutEndpoint

/-! # Terminal serialization from arbitrary named bank and cut sequences -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open Circuit CircuitCode TerminalNameFlatten TerminalNameRank TerminalNamedBankEmit
  TerminalSerializedChain TerminalSeedSerialize ShorWideStream
  ShorProductCandidateTape ShorProductCoefficientStream ShorProductExtensionPacking
  TerminalCompose TerminalChain

private theorem recordCount_le_length {α : Type} (put : α → List Bool) (xs : List α) :
    xs.length+1 ≤ (Input.ofList (putList put xs)).length := by simp [Input.ofList,putList,putNat]

private def nextRecord : Query :=
  .arithAt .add (packedOffset 0 1) (smallQuery 1)

private theorem nextRecord_eval (t : Input) (i : ℕ) (h : i < t.length+2) :
    nextRecord.eval t i = i+1 := by
  obtain ⟨_,off⟩ := packedSplit_eval 0 1 t 0 i (by simp) (by simpa using h)
  change (packedOffset 0 1).eval t i + (smallQuery 1).eval t i = _
  rw [show (packedOffset 0 1).eval t i = i by simpa [addressOf] using off,smallQuery_eval]

private def innerBank : Transducer := reindexTape 1 (indexedRecord 2 walkBank) nextRecord
private def indexedNamedBank (k : ℕ) : Transducer := indexedPrecompose k innerBank rankedSource
private def indexedNamedCut (k : ℕ) : Transducer :=
  indexedPrecompose k (indexedRecord 1 walkTerm) ((selectRankedBank 0).comp rankedSource)

private theorem indexedNamedBank_output (k spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput spectators cuts banks).length+2)^k) :
    indexedOutput k (indexedNamedBank k) (namedChainInput spectators cuts banks) i =
      Input.ofList (((rankedBanks (compactRanks banks) banks)[i]?.map putBank).getD []) := by
  let ranked := numberedCuts cuts banks :: rankedBanks (compactRanks banks) banks
  let t := nestedNameTape ranked
  have len : banks.length+2 ≤ t.length := by
    simpa [t,nestedNameTape,ranked,rankedBanks,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      recordCount_le_length putBank ranked
  have room : i < t.length+2 := by omega
  have nextFit : i+1 < (t.length+2)^2 := by nlinarith
  unfold indexedNamedBank
  rw [indexedPrecompose_output k 1 _ _ _ _ fit (by
    rw [rankedSource_output spectators cuts banks known]; simpa using room),
    rankedSource_output spectators cuts banks known]
  change indexedOutput 1 innerBank t i = _
  rw [innerBank,reindexTape_output _ _ _ _ _ _ _ (by simpa using room) nextFit
    (nextRecord_eval _ _ room)]
  change indexedOutput 2 (indexedRecord 2 walkBank) (Input.ofList (putList putBank ranked)) (i+1) = _
  rw [indexedRecord_output putBank walkBank walkBank_scans 2 ranked (i+1) nextFit]
  rfl

private theorem indexedNamedCut_output (k spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput spectators cuts banks).length+2)^k) :
    indexedOutput k (indexedNamedCut k) (namedChainInput spectators cuts banks) i =
      Input.ofList (((numberedCuts cuts banks)[i]?.map putTerm).getD []) := by
  let chosen := numberedCuts cuts banks
  let t := Input.ofList (putBank chosen)
  have selected : ((selectRankedBank 0).comp rankedSource).output
      (namedChainInput spectators cuts banks) = t := by
    rw [Transducer.comp_output,rankedSource_output spectators cuts banks known,
      selectRankedBank_output _ _ (by decide)]
    rfl
  have len : banks.length+1 ≤ t.length := by
    simpa [t,putBank,chosen,numberedCuts,same] using recordCount_le_length putTerm chosen
  have room : i < (t.length+2)^1 := by simp; omega
  unfold indexedNamedCut
  rw [indexedPrecompose_output k 1 _ _ _ _ fit (by rw [selected]; exact room),selected]
  exact indexedRecord_output putTerm walkTerm walkTerm_scans 1 chosen i room

private def frameIndexed (k : ℕ) (m : Transducer) : Transducer :=
  indexedJoin k (indexedUnaryValue k m.lengthQuery) m

private theorem frameIndexed_output (k : ℕ) (m : Transducer) (t : Input) (i : ℕ)
    (fit : i < (t.length+2)^k) (bytes : List Bool)
    (h : indexedOutput k m t i = Input.ofList bytes) :
    indexedOutput k (frameIndexed k m) t i = Input.ofList (putFrame bytes) := by
  have len := congrArg Input.length h
  change m.lengthQuery.eval t (i%(t.length+2)^k) = bytes.length at len
  rw [Nat.mod_eq_of_lt fit] at len
  rw [frameIndexed,indexedJoin_output _ _ _ _ _ fit,indexedUnaryValue_output _ _ _ _ fit,
    len,h,Input.append_ofList]
  rfl

private def indexedPair (k : ℕ) : Transducer :=
  let w := indexedUnaryValue k (.reindex widthFromNames (smallQuery 0))
  let b := indexedJoin k w (indexedNamedBank k)
  let c := indexedComp k namedCutRowSerializer (indexedJoin k w (indexedNamedCut k))
  indexedJoin k (frameIndexed k b) (frameIndexed k c)

private theorem indexedPair_output (k spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput spectators cuts banks).length+2)^k)
    (pair : List (List ℕ) × List ℕ)
    (atBank : (rankedBanks (compactRanks banks) banks)[i]? = some pair.1)
    (atCut : (numberedCuts cuts banks)[i]? = some pair.2) :
    indexedOutput k (indexedPair k) (namedChainInput spectators cuts banks) i =
      Input.ofList ((pairFields (namedWidth spectators banks) pair).flatMap putFrame) := by
  let t := namedChainInput spectators cuts banks
  let n := namedWidth spectators banks
  let w := indexedUnaryValue k (.reindex widthFromNames (smallQuery 0))
  let b := indexedJoin k w (indexedNamedBank k)
  let c := indexedComp k namedCutRowSerializer (indexedJoin k w (indexedNamedCut k))
  have width : indexedOutput k w t i = Input.ofList (putNat n) := by
    rw [show w = indexedUnaryValue k (.reindex widthFromNames (smallQuery 0)) from rfl,
      indexedUnaryValue_output _ _ _ _ fit,Query.eval, smallQuery_eval,
      widthFromNames_eval spectators cuts banks known]
  have bank : indexedOutput k b t i = Input.ofList (putNat n++putBank pair.1) := by
    rw [show b = indexedJoin k w (indexedNamedBank k) from rfl,
      indexedJoin_output _ _ _ _ _ fit,width,
      indexedNamedBank_output k spectators cuts banks known i inRange fit,atBank,Option.map_some,
      Option.getD_some,Input.append_ofList]
  have cut : indexedOutput k c t i = Input.ofList (putList putGate (hadamardRow (cutMask n pair.2))) := by
    rw [show c = indexedComp k namedCutRowSerializer (indexedJoin k w (indexedNamedCut k)) from rfl,
      indexedComp_output _ _ _ _ _ fit,indexedJoin_output _ _ _ _ _ fit,width,
      indexedNamedCut_output k spectators cuts banks known same i inRange fit,atCut,Option.map_some,
      Option.getD_some,Input.append_ofList]
    exact namedCutRowSerializer_output n pair.2
  change indexedOutput k (indexedJoin k (frameIndexed k b) (frameIndexed k c)) t i = _
  rw [indexedJoin_output _ _ _ _ _ fit,frameIndexed_output _ _ _ _ fit _ bank,
    frameIndexed_output _ _ _ _ fit _ cut,Input.append_ofList]
  simp only [pairFields,n,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem flatMap_indices {α β : Type} (xs : List α) (bytes : ℕ → List β)
    (fields : α → List β) (h : ∀ i (hi : i < xs.length), bytes i = fields (xs[i]'hi)) :
    (List.range xs.length).flatMap bytes = xs.flatMap fields := by
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa only [List.getElem_map, List.getElem_range] using h i (by simpa using hi)

private theorem pairFields_length (n : ℕ) (rows : List (List (List ℕ) × List ℕ)) :
    (rows.flatMap (pairFields n)).length = 2*rows.length := by
  induction rows with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.flatMap_cons,List.length_append,pairFields,List.length_cons,List.length_nil,ih]
    omega

private def pairedStream : Transducer :=
  (suffixSerializer (SerializedScan.unary 0 1)).comp
    (indexedRecordList bankCount (indexedPair bankCount.outputDegree))

private theorem pairedStream_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length) :
    pairedStream.output (namedChainInput spectators cuts banks) =
      Input.ofList (((namedPairs cuts banks).flatMap (pairFields (namedWidth spectators banks))).flatMap putFrame) := by
  let t := namedChainInput spectators cuts banks
  let k := bankCount.outputDegree
  let rows := namedPairs cuts banks
  let n := namedWidth spectators banks
  let bytes := fun i => (indexedOutput k (indexedPair k) t i).toList
  let record := fun pair => (pairFields n pair).flatMap putFrame
  have size : rows.length = banks.length := by simp [rows,namedPairs,rankedBanks,numberedCuts,same]
  have cnt : bankCount.eval t 0 = banks.length := bankCount_eval spectators cuts banks
  have recordMatches (i : ℕ) (hi : i < rows.length) : bytes i = record (rows[i]'hi) := by
    let pair := rows[i]'hi
    have inside : i < banks.length := size ▸ hi
    have cap : banks.length < (t.length+2)^k := cnt ▸ (bankCount.eval_lt t 0)
    have fit : i < (t.length+2)^k := inside.trans cap
    have selected : rows[i]? = some pair := List.getElem?_eq_getElem hi
    change ((rankedBanks (compactRanks banks) banks).zip (numberedCuts cuts banks))[i]? =
      some pair at selected
    obtain ⟨atBank,atCut⟩ := List.getElem?_zip_eq_some.mp selected
    change (indexedOutput k (indexedPair k) t i).toList = record pair
    have out := indexedPair_output k spectators cuts banks known same i inside fit pair atBank atCut
    exact (congrArg Input.toList out).trans (Input.toList_ofList _)
  have payload : (List.range rows.length).flatMap bytes = rows.flatMap record :=
    flatMap_indices rows bytes record recordMatches
  rw [pairedStream,Transducer.comp_output,indexedRecordList_output,
    bankCount_eval spectators cuts banks,stripUnary_output]
  change Input.ofList ((List.range banks.length).flatMap bytes) =
    Input.ofList ((rows.flatMap (pairFields n)).flatMap putFrame)
  rw [← size, payload, List.flatMap_assoc]

@[no_expose] def indexedNamedFrame : Transducer :=
  ((unaryStream widthFromNames).append (unaryStream (.addLengths bankCount bankCount))).append pairedStream

theorem indexedNamedFrame_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length) :
    indexedNamedFrame.output (namedChainInput spectators cuts banks) =
      frameTape (namedWidth spectators banks)
        ((namedPairs cuts banks).flatMap (pairFields (namedWidth spectators banks))) := by
  have size : (namedPairs cuts banks).length = banks.length := by simp [namedPairs,rankedBanks,numberedCuts,same]
  rw [indexedNamedFrame,Transducer.append_output,Transducer.append_output,
    unaryStream_output,unaryStream_output,widthFromNames_eval spectators cuts banks known,
    pairedStream_output spectators cuts banks known same,Input.append_ofList,Input.append_ofList]
  simp only [Query.eval,bankCount_eval,frameTape,putList,pairFields_length,size,Nat.two_mul,List.append_assoc]

/-- Compile arbitrary named terminal chains into their native byte
encoding on the compact ranked layout. -/
def indexedNamedSerializer : Transducer := indexedChainSerializer.comp indexedNamedFrame

theorem indexedNamedSerializer_output (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (degree : ∀ bank ∈ banks, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    indexedNamedSerializer.output (namedChainInput spectators cuts banks) =
      Input.ofList (terminalChainCode (namedSteps spectators cuts banks)).bits := by
  rw [indexedNamedSerializer,Transducer.comp_output,indexedNamedFrame_output spectators cuts banks known same,
    ← namedSteps_fields spectators cuts banks]
  exact indexedChainSerializer_output _ (namedSteps_degree spectators cuts banks degree)

theorem indexedNamedSerializer_read (spectators : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (known : cuts.flatten ⊆ flatNames banks) (same : cuts.length = banks.length)
    (degree : ∀ bank ∈ banks, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    CircuitCode.read (indexedNamedSerializer.output (namedChainInput spectators cuts banks)).toList =
      some ⟨namedWidth spectators banks+privateWidth (namedSteps spectators cuts banks),
        terminalChainProgram (namedSteps spectators cuts banks)⟩ := by
  rw [indexedNamedSerializer_output spectators cuts banks known same degree,Input.toList_ofList,
    ← terminalChainCode_encode,CircuitCode.read_encode_bits]

end DepthReduction.Uniform.TerminalNamedCut
