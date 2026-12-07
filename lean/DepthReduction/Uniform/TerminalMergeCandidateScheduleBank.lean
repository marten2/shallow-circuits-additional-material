module

public import DepthReduction.Uniform.TerminalMergeCandidateScheduleGuard
public import DepthReduction.Uniform.TerminalIndexedChain
public import DepthReduction.Uniform.TerminalSeedSerializeChain
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Compact the guarded first-stage base candidates into a bank

The rectangle has one fixed-size slot group per actual source
monomial. The header counts present terms, while the body concatenates
their unary representations. Missing slots contribute no bytes.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  CircuitCode SerializedScan ShorProductCoefficientStream ShorCRTBankRank

noncomputable def slotSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound slot : ℕ) :
    Option (List (Merge.Sym c)) :=
  let x := slot / 2^bound
  let y := x / (bound+1)
  baseSlotSpec c J r bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound)

theorem slotIndex_decode (bound slot : ℕ) :
    let x := slot / 2^bound
    let y := x / (bound+1)
    slotIndex bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound) = slot := by
  dsimp only
  unfold slotIndex
  have recur (i j : ℕ) : i/j*j+i%j = i := by
    simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div i j
  rw [recur,recur,recur]

private theorem atSlot_matches (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (t : Input) (idx s : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fits : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val) (sVal : slot.eval t idx = s) :
    (guardedBaseQuery bound degree r pair slot).Matches t idx (symbolicName (fun a => name a.val))
      (slotSpec c J r bound s) := by
  unfold slotSpec
  apply guardedBaseQuery_matches bound degree pair slot r c name injective cuts hd hro table J t idx
    _ _ _ _ raw fits jVal
  · rw [sVal,slotIndex_decode]
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem emitTerm (degree : ℕ) {α : Type} (q : TermQuery) (t : Input) (i : ℕ)
    (fits : i < (t.length+2)^degree) (name : α → ℕ) (data : Option (List α))
    (matchTerm : q.Matches t i name data) :
    indexedOutput degree (termSerializer degree (termStride q) q) t i =
      Input.ofList ((data.map fun xs => putTerm (xs.map name)).getD []) := by
  apply termSerializer_output degree (termStride q) q t i fits name data matchTerm
    (termStride_large q t i)
  intro w hw
  cases data with
  | none => simp at hw
  | some xs =>
    change w ∈ xs at hw
    obtain ⟨_,h,_,fields⟩ := matchTerm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hw
    let k : Fin 4 := ⟨j, ((List.getElem?_eq_some_iff.mp hj).1).trans_le h⟩
    rw [← fields k w hj]
    exact termStride_bound q t i k

def heldPair (q : Query) : Query := .reindex q (smallQuery 0)

def slotCount (bound : ℕ) (pair : Query) : Query :=
  .arithAt .mul (.arithAt .mul (.arithAt .mul (bankSizeQuery 0 (heldPair pair))
    (slotModulus bound)) (smallQuery (bound+1))) (slotModulus bound)

def baseBankCandidate (bound : ℕ) (r : Ret) (pair : Query) : TermQuery :=
  let degree := (slotCount bound pair).outputDegree
  guardedBaseQuery bound degree r (heldPair pair) (positionQuery degree)


@[no_expose] def candidateBankBody (count : Query) (candidate : TermQuery) : Transducer :=
  (suffixSerializer (unary 0 1)).comp <|
    indexedRecordList count (termSerializer count.outputDegree (termStride candidate) candidate)

@[no_expose] def candidateBankLive (count : Query) (candidate : TermQuery) : Query :=
  .pullback countOuter count (lessQuery (smallQuery 0) candidate.arity)

/-- Serialize each candidate in ordinal order, counting and omitting
inactive slots. The caller supplies the slot meaning, not its bytes. -/
def candidateBankSerializer (count : Query) (candidate : TermQuery) : Transducer :=
  (unaryStream (candidateBankLive count candidate)).append (candidateBankBody count candidate)

theorem candidateBankSerializer_output {α : Type} (count : Query) (candidate : TermQuery)
    (t : Input) (slots : ℕ) (spec : ℕ → Option (List α)) (nameSym : α → ℕ)
    (countVal : count.eval t 0 = slots)
    (allMatch : ∀ i < slots, candidate.Matches t i nameSym (spec i)) :
    (candidateBankSerializer count candidate).output t =
      Input.ofList (putBank (((List.range slots).filterMap spec).map (List.map nameSym))) := by
  have candidateBytes (i : ℕ) (hi : i < slots) :
      (indexedOutput count.outputDegree
        (termSerializer count.outputDegree (termStride candidate) candidate) t i).toList =
        (((spec i).map fun xs => putTerm (xs.map nameSym)).getD []) := by
    have fit : i < (t.length+2)^count.outputDegree := hi.trans (countVal ▸ count.eval_lt t 0)
    rw [emitTerm _ _ _ _ fit _ _ (allMatch i hi),Input.toList_ofList]
  have body : (candidateBankBody count candidate).output t =
      Input.ofList (((List.range slots).filterMap spec).flatMap (fun xs => putTerm (xs.map nameSym))) := by
    rw [candidateBankBody,Transducer.comp_output,indexedRecordList_output]
    change (suffixSerializer (unary 0 1)).output
      (Input.ofList (putNat (count.eval t 0) ++ (List.range (count.eval t 0)).flatMap _)) = _
    rw [countVal,stripUnary_output]
    apply congrArg Input.ofList
    rw [List.flatMap_congr (fun i mi => candidateBytes i (List.mem_range.mp mi))]
    induction List.range slots with
    | nil => rfl
    | cons i is ih =>
      cases h : spec i <;> simp [h,ih]
  have header : (candidateBankLive count candidate).eval t 0 = ((List.range slots).filterMap spec).length := by
    let mask : Transducer := ⟨count,lessQuery (smallQuery 0) candidate.arity⟩
    let b := mask.output t
    have len : b.length = slots := countVal
    change countOuter.eval b 0 = _
    have counted : (selected b b.length).length = hits b b.length := by
      unfold selected hits
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
        List.toFinset_filter,List.toFinset_range]
    rw [countOuter_eval,← counted]
    have comp : selected b b.length = (List.range slots).filter (fun i => (spec i).isSome) := by
      unfold selected
      rw [len]
      apply List.filter_congr
      intro i hi
      have lt := List.mem_range.mp hi
      have mem := allMatch i lt
      have inside : i < b.length := lt.trans_le (by simp [len])
      rw [Input.read,dite_eq_left inside]
      change ((lessQuery (smallQuery 0) candidate.arity).eval t i).testBit 0 = _
      rw [lessQuery_eval,smallQuery_eval]
      cases existsTerm : spec i with
      | none =>
        simp only [existsTerm,TermQuery.Matches] at mem
        simp [mem]
      | some xs =>
        simp only [existsTerm,TermQuery.Matches] at mem
        simp [mem.1,mem.2.2.1]
    rw [comp]
    have h := congrArg List.length
      (List.map_filterMap_some_eq_filter_map_isSome (f := spec) (l := List.range slots))
    simpa only [List.length_map,List.filter_map,Function.comp_def] using h.symm
  rw [candidateBankSerializer,Transducer.append_output,unaryStream_output,header,body,
    Input.append_ofList]
  simp only [putBank,putList,List.length_map,List.flatMap_map]

def baseBankSerializer (bound : ℕ) (r : Ret) (pair : Query) : Transducer :=
  candidateBankSerializer (slotCount bound pair) (baseBankCandidate bound r pair)

noncomputable def baseBankSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ) :
    List (List (Merge.Sym c)) :=
  (List.range ((pairData c J).D1.length*2^bound*(bound+1)*2^bound)).filterMap (slotSpec c J r bound)

theorem baseBankSerializer_output (bound : ℕ) (r : Ret) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (injective : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts) (J : Fin (nPairs c))
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name)) (jVal : pair.eval t 0 = J.val) :
    (baseBankSerializer bound r pair).output t =
      Input.ofList (putBank ((baseBankSpec c J r bound).map (List.map (symbolicName (fun a => name a.val))))) := by
  let count := slotCount bound pair
  let candidate := baseBankCandidate bound r pair
  let nameSym : Merge.Sym c → ℕ := symbolicName (fun a => name a.val)
  let spec := slotSpec c J r bound
  let slots := (pairData c J).D1.length*2^bound*(bound+1)*2^bound
  have pairVal (i : ℕ) : (heldPair pair).eval t i = J.val := by simp [heldPair,Query.eval,jVal]
  have countVal : count.eval t 0 = slots := by
    have h := bankSizeQuery_eval 0 (heldPair pair) c name cuts hd hro J t 0 raw (by simp) (pairVal 0)
    change (slotCount bound pair).eval t 0 = slots
    simp only [slotCount,Query.eval,Arith.eval,h,slotModulus_eval,smallQuery_eval,slots]
  have allMatch (i : ℕ) (hi : i < slots) : candidate.Matches t i nameSym (spec i) := by
    have fit : i < (t.length+2)^count.outputDegree := hi.trans (countVal ▸ count.eval_lt t 0)
    exact atSlot_matches bound count.outputDegree (heldPair pair) (positionQuery count.outputDegree)
      r c name injective cuts hd hro table J t i i raw fit (pairVal i) (positionQuery_eval _ _ _ fit)
  exact candidateBankSerializer_output count candidate t slots spec nameSym countVal allMatch

end DepthReduction.Uniform.TerminalMergeSchedule
