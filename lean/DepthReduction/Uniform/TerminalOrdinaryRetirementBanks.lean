module

public import DepthReduction.Uniform.TerminalMergeBankFirst

/-! # Emit the four first-stage retirement arms at every source pair

The output is a counted list of banks, one per source pair. Each
bank contains the base and switched terms for both first-stage
retirement tags, with their occurrence order intact.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge TerminalNameFlatten TerminalSourceNamedFrame
  TerminalSerializedChain TerminalSourceOrdinaryFrame TerminalMergeRecords TerminalMergeReceiver
  TerminalOrdinaryElimination TerminalSeedSerialize TerminalNamedCut SerializedSeedNames
  ShorProductExtensionPacking ShorWideStream

theorem indexedBankAppend_output (k : ℕ) (left right : Transducer) (t : Input) (j : ℕ)
    (fit : j < (t.length+2)^k) (xs ys : List (List ℕ))
    (hl : indexedOutput k left t j = Input.ofList (putBank xs))
    (hr : indexedOutput k right t j = Input.ofList (putBank ys)) :
    indexedOutput k (indexedTermAppend k left right) t j = Input.ofList (putBank (xs++ys)) := by
  have len (m : Transducer) (bank : List (List ℕ))
      (hm : indexedOutput k m t j = Input.ofList (putBank bank)) :
      (indexedTermCount k m).eval t j = bank.length := by
    change logicalWidthQuery.eval (indexedOutput k m t j) 0 = _
    rw [hm]
    exact unaryHeader_eval bank.length (bank.flatMap putTerm)
  have payload (bank : List (List ℕ)) :
      termPayload.output (Input.ofList (putBank bank)) = Input.ofList (bank.flatMap putTerm) := by
    exact stripUnary_output bank.length (bank.flatMap putTerm)
  have count : (Query.arithAt .add (indexedTermCount k left) (indexedTermCount k right)).eval t j =
      xs.length+ys.length := by
    change (indexedTermCount k left).eval t j + (indexedTermCount k right).eval t j = _
    rw [len left xs hl,len right ys hr]
  rw [indexedTermAppend,indexedJoin_output _ _ _ _ _ fit,indexedUnaryValue_output _ _ _ _ fit,count,
    indexedJoin_output _ _ _ _ _ fit,indexedComp_output _ _ _ _ _ fit,indexedComp_output _ _ _ _ _ fit,
    hl,hr,payload,payload,Input.append_ofList,Input.append_ofList]
  simp only [putBank,putList,List.length_append,List.flatMap_append]

def ordinaryFirstRetirementBank (bound k : ℕ) : Transducer :=
  let arm := ordinaryIndexedFirstRetirementArm bound k
  let pair r := indexedTermAppend k (arm r false) (arm r true)
  indexedTermAppend k (pair .w0Z) (pair .w1X)

noncomputable def firstRetirementSpec (c : ActiveChain) (J : Fin (nPairs c)) (bound : ℕ) :
    Poly (Sym c) :=
  (indexedFirstSpec c J .w0Z bound false ++ indexedFirstSpec c J .w0Z bound true) ++
    (indexedFirstSpec c J .w1X bound false ++ indexedFirstSpec c J .w1X bound true)

theorem ordinaryFirstRetirementBank_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (bound k : ℕ) (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    let c := Elim.elimChain (orderedRelayChain p)
    let name : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    indexedOutput k (ordinaryFirstRetirementBank bound k) (Input.ofList (encode p).bits) J.val =
      Input.ofList (putBank ((firstRetirementSpec c J bound).map (List.map name))) := by
  let t := Input.ofList (encode p).bits
  let c := Elim.elimChain (orderedRelayChain p)
  let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
  let arm := ordinaryIndexedFirstRetirementArm bound k
  let pair r := indexedTermAppend k (arm r false) (arm r true)
  let spec := indexedFirstSpec c J
  have one (r : Ret) (switch : Bool) : indexedOutput k (arm r switch) t J.val =
      Input.ofList (putBank ((spec r bound switch).map (List.map num))) :=
    ordinaryIndexedFirstRetirementArm_output p ordinary bound k r switch J room virtualRoom
  have both (r : Ret) : indexedOutput k (pair r) t J.val =
      Input.ofList (putBank (((spec r bound false) ++ (spec r bound true)).map (List.map num))) := by
    simp only [List.map_append]
    exact indexedBankAppend_output _ _ _ _ _ room _ _ (one r false) (one r true)
  change indexedOutput k (indexedTermAppend k (pair .w0Z) (pair .w1X)) t J.val = _
  rw [indexedBankAppend_output _ _ _ _ _ room _ _ (both .w0Z) (both .w1X)]
  simp only [firstRetirementSpec,List.map_append,spec,c,num]

def ordinaryPairCount : Query := .arithAt .div ordinaryEliminatedCutCount (smallQuery 2)

theorem ordinaryPairCount_eval {n : ℕ} (p : Program (Fin n)) :
    ordinaryPairCount.eval (Input.ofList (encode p).bits) 0 =
      nPairs (Elim.elimChain (orderedRelayChain p)) := by
  simp only [ordinaryPairCount,Query.eval,Arith.eval,ordinaryEliminatedCutCount_eval,smallQuery_eval,
    nPairs,Elim.elim_length,orderedRelayChain]

def ordinaryFirstRetirementBanks (bound : ℕ) : Transducer :=
  indexedRecordList ordinaryPairCount (ordinaryFirstRetirementBank bound ordinaryPairCount.outputDegree)

theorem ordinaryFirstRetirementBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (bound : ℕ) :
    let c := Elim.elimChain (orderedRelayChain p)
    let name : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
    (ordinaryFirstRetirementBanks bound).output (Input.ofList (encode p).bits) =
      nestedNameTape ((List.finRange (nPairs c)).map (fun J =>
        (firstRetirementSpec c J bound).map (List.map name))) := by
  let t := Input.ofList (encode p).bits
  let c := Elim.elimChain (orderedRelayChain p)
  let num : Sym c → ℕ := symbolicName (fun a => eliminatedName wireName a.val)
  let k := ordinaryPairCount.outputDegree
  let raw := ordinaryEliminatedRaw.output t
  let rows := (List.finRange (nPairs c)).map (fun J => (firstRetirementSpec c J bound).map (List.map num))
  have count : ordinaryPairCount.eval t 0 = nPairs c := ordinaryPairCount_eval p
  have exactRaw : raw = mergeTape (emittedEliminatedCuts p) (orderedEliminatedBanks p) :=
    ordinaryEliminatedRaw_output p ordinary
  have size : c.banks.length+1 ≤ raw.length := by
    have h : (orderedEliminatedBanks p).length = c.banks.length := by
      simp only [orderedEliminatedBanks,List.length_map,c,Elim.elimChain]
    rw [exactRaw]
    simp only [mergeTape,nestedNameTape,putList,Input.ofList,List.length_append,List.length_cons,
      putNat,List.length_replicate,h]
    omega
  have kp : 1 ≤ k := by
    simp only [k,ordinaryPairCount,Query.outputDegree]
    omega
  have virtualScale : raw.length+2 ≤ (raw.length+2)^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < raw.length+2) kp
  change (ordinaryFirstRetirementBanks bound).output t = nestedNameTape rows
  rw [ordinaryFirstRetirementBanks,indexedRecordList_output,count]
  simp only [rows,nestedNameTape,putList,List.length_map,List.length_finRange,List.flatMap_map]
  apply congrArg (fun xs => Input.ofList (putNat (nPairs c) ++ xs))
  suffices (List.range (nPairs c)).map (fun j =>
        (indexedOutput k (ordinaryFirstRetirementBank bound k) t j).toList) =
      (List.finRange (nPairs c)).map (fun j => putBank ((firstRetirementSpec c j bound).map (List.map num))) by
    exact congrArg List.flatten this
  apply List.ext_getElem (by simp)
  intro i hi _
  have live : i < nPairs c := by simpa only [List.length_map,List.length_range] using hi
  have origFit : i < (t.length+2)^k := live.trans (count ▸ ordinaryPairCount.eval_lt t 0)
  have virtFit : i < (raw.length+2)^k := by have := live; unfold nPairs at this; omega
  simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
  rw [ordinaryFirstRetirementBank_output p ordinary bound k ⟨i,live⟩ origFit virtFit,Input.toList_ofList]
  rfl

theorem ordinaryFirstRetirementBanks_workspace (bound : ℕ) :
    ∃ C, ∀ sz, (ordinaryFirstRetirementBanks bound).workspaceBits sz ≤ C*Nat.clog 2 (sz+2) :=
  ⟨_,(ordinaryFirstRetirementBanks bound).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeSchedule
