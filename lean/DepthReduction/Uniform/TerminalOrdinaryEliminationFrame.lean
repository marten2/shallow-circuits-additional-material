module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationBank
public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutEmit

/-! # Assemble the emitted elimination frame

At each boundary join the old and private lists with one shared unary
count. Emit the complete cut bank ahead of the ordered rewritten
polynomial banks in the merge input format.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode SerializedScan Manuscript TerminalNameFlatten TerminalNamedCut
  TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalSeedSerialize TerminalSerializedChain
  TerminalMergeRecords SerializedSeedNames ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

def termPayload : Transducer := suffixSerializer (unary 0 1)

theorem termPayload_output (names : List ℕ) :
    termPayload.output (Input.ofList (putTerm names)) = Input.ofList (names.flatMap putNat) := by
  let t := Input.ofList (putTerm names)
  refine suffixSerializer_output (unary 0 1) (putNat names.length) (names.flatMap putNat) ?_
  dsimp only
  intro pos _
  let cap := (t.length+2)^3
  have wide : t.length+2 ≤ cap :=
    by simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ (3:ℕ))
  let positive : 0 < cap := by omega
  let regs : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  have tape : t = Input.ofList ([]++putNat names.length++names.flatMap putNat) := rfl
  change (((unary (0 : Fin 4) 1).run positive t pos regs) 0).val = _
  simpa only [List.length_nil,Nat.zero_add] using
    (unary_correct t pos (by omega) regs 0 1 (by decide) [] (names.flatMap putNat)
      names.length tape (by omega) rfl).1

def indexedTermCount (k : ℕ) (m : Transducer) : Query :=
  .pullbackAt k logicalWidthQuery m.lengthQuery m.bitQuery

def indexedTermAppend (k : ℕ) (left right : Transducer) : Transducer :=
  indexedJoin k
    (indexedUnaryValue k (.arithAt .add (indexedTermCount k left) (indexedTermCount k right)))
    (indexedJoin k (indexedComp k termPayload left) (indexedComp k termPayload right))

theorem indexedTermAppend_output (k : ℕ) (left right : Transducer) (t : Input) (b : ℕ)
    (fit : b < (t.length+2)^k) (xs ys : List ℕ)
    (hl : indexedOutput k left t b = Input.ofList (putTerm xs))
    (hr : indexedOutput k right t b = Input.ofList (putTerm ys)) :
    indexedOutput k (indexedTermAppend k left right) t b = Input.ofList (putTerm (xs ++ ys)) := by
  have head (m : Transducer) (zs : List ℕ)
      (hm : indexedOutput k m t b = Input.ofList (putTerm zs)) :
      (indexedTermCount k m).eval t b = zs.length := by
    change logicalWidthQuery.eval (indexedOutput k m t b) 0 = _
    rw [hm]
    exact unaryHeader_eval zs.length (zs.flatMap putNat)
  have len : (Query.arithAt .add (indexedTermCount k left) (indexedTermCount k right)).eval t b =
      xs.length+ys.length := by
    change (indexedTermCount k left).eval t b + (indexedTermCount k right).eval t b = _
    rw [head left xs hl,head right ys hr]
  rw [indexedTermAppend,indexedJoin_output _ _ _ _ _ fit,indexedUnaryValue_output _ _ _ _ fit,
    len,indexedJoin_output _ _ _ _ _ fit,indexedComp_output _ _ _ _ _ fit,
    indexedComp_output _ _ _ _ _ fit,hl,hr,termPayload_output,termPayload_output,
    Input.append_ofList,Input.append_ofList]
  simp only [putTerm,putList,List.length_append,List.flatMap_append]

def ordinaryEliminatedCutCount : Query := .addLengths ordinaryEliminatedBankCount (smallQuery 1)

def ordinaryEliminatedCutTable : Transducer :=
  let k := ordinaryEliminatedCutCount.outputDegree
  indexedRecordList ordinaryEliminatedCutCount
    (indexedTermAppend k (ordinaryRenamedOldCutTape k) (ordinaryPrivateCutTape k))

def emittedEliminatedCuts {n : ℕ} (p : Program (Fin n)) : List (List ℕ) :=
  let k := ordinaryEliminatedCutCount.outputDegree
  let t := Input.ofList (encode p).bits
  let original := sourceCuts true n (numericSeedBanks (tapeRelayBanks p))
  (List.range ((tapeRelayBanks p).length+1)).map fun b =>
    (((original[b]?).getD []).map (Nat.pair 0)) ++ emittedPrivateNames k t b

theorem ordinaryEliminatedCutCount_eval {n : ℕ} (p : Program (Fin n)) :
    ordinaryEliminatedCutCount.eval (Input.ofList (encode p).bits) 0 =
      (tapeRelayBanks p).length+1 := by
  have depth : sourceDepthQuery.eval (Input.ofList (encode p).bits) 0 = p.length := by
    simpa only [encode,List.length_map] using (sourceHeader_eval (encode p) 0).2
  simp only [ordinaryEliminatedCutCount,ordinaryEliminatedBankCount,Query.eval,Arith.eval,
    smallQuery_eval,depth,tapeRelayBanks_length]

theorem ordinaryEliminatedCutTable_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryEliminatedCutTable.output (Input.ofList (encode p).bits) =
      Input.ofList (putBank (emittedEliminatedCuts p)) := by
  let t := Input.ofList (encode p).bits
  let len := (tapeRelayBanks p).length+1
  let k := ordinaryEliminatedCutCount.outputDegree
  let original := sourceCuts true n (numericSeedBanks (tapeRelayBanks p))
  let row := indexedTermAppend k (ordinaryRenamedOldCutTape k) (ordinaryPrivateCutTape k)
  have count : ordinaryEliminatedCutCount.eval t 0 = len := ordinaryEliminatedCutCount_eval p
  change (indexedRecordList ordinaryEliminatedCutCount row).output t = _
  rw [indexedRecordList_output,count]
  simp only [putBank,putList,emittedEliminatedCuts,List.length_map,List.length_range,List.flatMap_map]
  apply congrArg (fun bits => Input.ofList (putNat len ++ bits))
  apply List.flatMap_congr
  intro b hb
  have bFit : b < len := List.mem_range.mp hb
  have origFit : b < original.length := by
    simpa only [original,sourceCuts_length,numericSeedBanks,List.length_map,Bool.toNat_true] using bFit
  have room : b < (t.length+2)^k := bFit.trans (count ▸ ordinaryEliminatedCutCount.eval_lt t 0)
  have hl := ordinaryRenamedOldCutTape_output p ordinary k ⟨b,bFit⟩ room
  have hr := ordinaryPrivateCutTape_output p ordinary k ⟨b,bFit⟩ room
  dsimp only [row]
  rw [indexedTermAppend_output _ _ _ _ _ room _ _ hl hr,Input.toList_ofList,
    List.getElem?_eq_getElem origFit,Option.getD_some]

def ordinaryEliminatedRaw : Transducer :=
  (((unaryStream ordinaryEliminatedCutCount).append ordinaryEliminatedCutTable).append
    (bankPayload.comp ordinaryEliminatedBanks))

theorem ordinaryEliminatedRaw_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryEliminatedRaw.output (Input.ofList (encode p).bits) =
      mergeTape (emittedEliminatedCuts p) (orderedEliminatedBanks p) := by
  simp only [ordinaryEliminatedRaw,Transducer.append_output,unaryStream_output,
    ordinaryEliminatedCutCount_eval,ordinaryEliminatedCutTable_output p ordinary,Transducer.comp_output,
    ordinaryEliminatedBanks_output p ordinary,bankPayload_output,Input.append_ofList,mergeTape]
  simp only [nestedNameTape,putList,List.length_cons,List.flatMap_cons,List.append_assoc,
    orderedEliminatedBanks_length,tapeRelayBanks_length]

end DepthReduction.Uniform.TerminalOrdinaryElimination
