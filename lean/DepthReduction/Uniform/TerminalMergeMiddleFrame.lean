module

public import DepthReduction.Uniform.TerminalIndexedNamed
public import DepthReduction.Uniform.TerminalNamedCutEndpoint

/-! # Compile an already physically numbered terminal chain on its full ambient width -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.MiddleFrame

open Circuit CircuitCode TerminalNamedCut TerminalNameFlatten TerminalNameRank TerminalNamedBankEmit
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
private def indexedPhysicalBank (k : ℕ) : Transducer := indexedPrecompose k innerBank nestedSource
private def indexedPhysicalCut (k : ℕ) : Transducer :=
  indexedPrecompose k (indexedRecord 1 TerminalNamedCut.walkTerm) ((selectRankedBank 0).comp nestedSource)

private theorem indexedPhysicalBank_output (k width : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput width cuts banks).length+2)^k) :
    indexedOutput k (indexedPhysicalBank k) (namedChainInput width cuts banks) i =
      Input.ofList ((banks[i]?.map putBank).getD []) := by
  let records := cuts :: banks
  let t := nestedNameTape records
  have len : banks.length+2 ≤ t.length := by
    simpa [t,nestedNameTape,records,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      recordCount_le_length putBank records
  have room : i < t.length+2 := by omega
  have nextFit : i+1 < (t.length+2)^2 := by nlinarith
  unfold indexedPhysicalBank
  rw [indexedPrecompose_output k 1 _ _ _ _ fit (by
    rw [nestedSource_output width cuts banks]; simpa using room),
    nestedSource_output width cuts banks]
  change indexedOutput 1 innerBank t i = _
  rw [innerBank,reindexTape_output _ _ _ _ _ _ _ (by simpa using room) nextFit
    (nextRecord_eval _ _ room)]
  change indexedOutput 2 (indexedRecord 2 walkBank) (Input.ofList (putList putBank records)) (i+1) = _
  rw [indexedRecord_output putBank walkBank walkBank_scans 2 records (i+1) nextFit]
  rfl

private theorem indexedPhysicalCut_output (k width : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length)
    (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput width cuts banks).length+2)^k) :
    indexedOutput k (indexedPhysicalCut k) (namedChainInput width cuts banks) i =
      Input.ofList (((cuts)[i]?.map putTerm).getD []) := by
  let chosen := cuts
  let t := Input.ofList (putBank chosen)
  have selected : ((selectRankedBank 0).comp nestedSource).output
      (namedChainInput width cuts banks) = t := by
    rw [Transducer.comp_output,nestedSource_output width cuts banks,
      selectRankedBank_output _ _ (by decide)]
    rfl
  have len : banks.length+1 ≤ t.length := by
    simpa [t,putBank,chosen,same] using recordCount_le_length putTerm chosen
  have room : i < (t.length+2)^1 := by simp; omega
  unfold indexedPhysicalCut
  rw [indexedPrecompose_output k 1 _ _ _ _ fit (by rw [selected]; exact room),selected]
  exact indexedRecord_output putTerm TerminalNamedCut.walkTerm walkTerm_scans 1 chosen i room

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
  let w := indexedUnaryValue k (.reindex logicalWidthQuery (smallQuery 0))
  let b := indexedJoin k w (indexedPhysicalBank k)
  let c := indexedComp k namedCutRowSerializer (indexedJoin k w (indexedPhysicalCut k))
  indexedJoin k (frameIndexed k b) (frameIndexed k c)

private theorem indexedPair_output (k width : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length)
    (i : ℕ) (inRange : i < banks.length)
    (fit : i < ((namedChainInput width cuts banks).length+2)^k)
    (pair : List (List ℕ) × List ℕ)
    (atBank : (banks)[i]? = some pair.1)
    (atCut : (cuts)[i]? = some pair.2) :
    indexedOutput k (indexedPair k) (namedChainInput width cuts banks) i =
      Input.ofList ((pairFields (width) pair).flatMap putFrame) := by
  let t := namedChainInput width cuts banks
  let n := width
  let w := indexedUnaryValue k (.reindex logicalWidthQuery (smallQuery 0))
  let b := indexedJoin k w (indexedPhysicalBank k)
  let c := indexedComp k namedCutRowSerializer (indexedJoin k w (indexedPhysicalCut k))
  have widthBytes : indexedOutput k w t i = Input.ofList (putNat n) := by
    rw [show w = indexedUnaryValue k (.reindex logicalWidthQuery (smallQuery 0)) from rfl,
      indexedUnaryValue_output _ _ _ _ fit,Query.eval, smallQuery_eval,
      show logicalWidthQuery.eval (namedChainInput width cuts banks) 0 = width from readFirstUnary width _]
  have bank : indexedOutput k b t i = Input.ofList (putNat n++putBank pair.1) := by
    rw [show b = indexedJoin k w (indexedPhysicalBank k) from rfl,
      indexedJoin_output _ _ _ _ _ fit,widthBytes,
      indexedPhysicalBank_output k width cuts banks i inRange fit,atBank,Option.map_some,
      Option.getD_some,Input.append_ofList]
  have cut : indexedOutput k c t i = Input.ofList (putList putGate (hadamardRow (cutMask n pair.2))) := by
    rw [show c = indexedComp k namedCutRowSerializer (indexedJoin k w (indexedPhysicalCut k)) from rfl,
      indexedComp_output _ _ _ _ _ fit,indexedJoin_output _ _ _ _ _ fit,widthBytes,
      indexedPhysicalCut_output k width cuts banks same i inRange fit,atCut,Option.map_some,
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

private theorem pairedStream_output (width : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length) :
    pairedStream.output (namedChainInput width cuts banks) =
      Input.ofList (((banks.zip cuts).flatMap (pairFields (width))).flatMap putFrame) := by
  let t := namedChainInput width cuts banks
  let k := bankCount.outputDegree
  let rows := banks.zip cuts
  let n := width
  let bytes := fun i => (indexedOutput k (indexedPair k) t i).toList
  let record := fun pair => (pairFields n pair).flatMap putFrame
  have size : rows.length = banks.length := by simp [rows,same]
  have cnt : bankCount.eval t 0 = banks.length := bankCount_eval width cuts banks
  have recordMatches (i : ℕ) (hi : i < rows.length) : bytes i = record (rows[i]'hi) := by
    let pair := rows[i]'hi
    have inside : i < banks.length := size ▸ hi
    have cap : banks.length < (t.length+2)^k := cnt ▸ (bankCount.eval_lt t 0)
    have fit : i < (t.length+2)^k := inside.trans cap
    have selected : rows[i]? = some pair := List.getElem?_eq_getElem hi
    change ((banks).zip (cuts))[i]? =
      some pair at selected
    obtain ⟨atBank,atCut⟩ := List.getElem?_zip_eq_some.mp selected
    change (indexedOutput k (indexedPair k) t i).toList = record pair
    have out := indexedPair_output k width cuts banks same i inside fit pair atBank atCut
    exact (congrArg Input.toList out).trans (Input.toList_ofList _)
  have payload : (List.range rows.length).flatMap bytes = rows.flatMap record :=
    flatMap_indices rows bytes record recordMatches
  rw [pairedStream,Transducer.comp_output,indexedRecordList_output,
    bankCount_eval width cuts banks,stripUnary_output]
  change Input.ofList ((List.range banks.length).flatMap bytes) =
    Input.ofList ((rows.flatMap (pairFields n)).flatMap putFrame)
  rw [← size, payload, List.flatMap_assoc]

@[no_expose] def physicalFrame : Transducer :=
  ((unaryStream logicalWidthQuery).append (unaryStream (.addLengths bankCount bankCount))).append pairedStream

theorem physicalFrame_output (width : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length) :
    physicalFrame.output (namedChainInput width cuts banks) =
      frameTape (width)
        ((banks.zip cuts).flatMap (pairFields (width))) := by
  have size : (banks.zip cuts).length = banks.length := by simp [same]
  rw [physicalFrame,Transducer.append_output,Transducer.append_output,
    unaryStream_output,unaryStream_output,show logicalWidthQuery.eval (namedChainInput width cuts banks) 0 = width from readFirstUnary width _,
    pairedStream_output width cuts banks same,Input.append_ofList,Input.append_ofList]
  simp only [Query.eval,bankCount_eval,frameTape,putList,pairFields_length,size,Nat.two_mul,List.append_assoc]


/-- Terminal native serializer on previously resolved physical addresses. -/
def physicalSerializer : Transducer := indexedChainSerializer.comp physicalFrame

theorem physicalSerializer_output (n : ℕ) (cuts : List (List ℕ)) (banks : NamedBanks)
    (same : cuts.length = banks.length) (fits : ∀ b ∈ banks, ∀ t ∈ b, ∀ x ∈ t, x < n)
    (degree : ∀ b ∈ banks, ∀ t ∈ b, (t : List ℕ).length ≤ 12) :
    let ss := (banks.zip cuts).map (reifyStep n)
    physicalSerializer.output (namedChainInput n cuts banks) = Input.ofList (terminalChainCode ss).bits := by
  let ss := (banks.zip cuts).map (reifyStep n)
  have fields : chainFields ss = (banks.zip cuts).flatMap (pairFields n) := by
    unfold chainFields ss
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro p hp
    exact (pairFields_reify n p (fits p.1 (List.of_mem_zip hp).1)).symm
  have bounded : ∀ st ∈ ss, ∀ t ∈ st.bank, (t : List (Fin n)).length ≤ 12 := by
    intro st hs t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    change t ∈ p.1.map (List.filterMap (GateCode.decodeWire n)) at ht
    obtain ⟨term,hterm,rfl⟩ := List.mem_map.mp ht
    exact (List.length_filterMap_le ..).trans (degree p.1 (List.of_mem_zip hp).1 term hterm)
  rw [physicalSerializer,Transducer.comp_output,physicalFrame_output n cuts banks same,← fields]
  exact indexedChainSerializer_output ss bounded

end DepthReduction.Uniform.TerminalMergeReceiver.MiddleFrame
