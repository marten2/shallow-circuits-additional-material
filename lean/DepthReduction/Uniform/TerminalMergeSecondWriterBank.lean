module

public import DepthReduction.Uniform.TerminalMergeSecondWriterSlot

/-! # Emit every source-addressed second-stage retirement contribution -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver TerminalMergeBanks
  TerminalSeedSerialize TerminalSerializedChain TerminalNameFlatten ShorProductExtensionPacking
  ShorProductCoefficientStream ShorWideStream

noncomputable section

def secondRetirementCount (bound k : ℕ) : Query :=
  .arithAt .mul (.arithAt .mul (.arithAt .mul
    (secondBankSizeQuery k (positionQuery k)) (slotModulus bound))
    (smallQuery (bound+1))) (slotModulus bound)

@[no_expose] def indexedSecondRetirementTag (bound k : ℕ) (tag : Ret) : Transducer :=
  let n := secondRetirementCount bound k
  let d := n.outputDegree
  indexedComp k flattenCountedBanks (indexedVariableBank k n
    (secondSlotTape bound (k+d) tag (packedRequest k d) (packedOffset k d)))

def secondAtSlot (c : ActiveChain) (J : Fin (nPairs c)) (tag : Ret) (bound slot : ℕ) : Poly (Sym c) :=
  let x := slot/2^bound
  let y := x/(bound+1)
  secondSlotReference c J tag bound (y/2^bound) (y%2^bound) (x%(bound+1)) (slot%2^bound)

def secondRawRetirement (c : ActiveChain) (J : Fin (nPairs c)) (tag : Ret) (bound : ℕ) : Poly (Sym c) :=
  (List.range ((pairData c J).D2.length*2^bound*(bound+1)*2^bound)).flatMap
    (secondAtSlot c J tag bound)

private theorem finRangeSlots (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.val_cast]

theorem indexedSecondRetirementTag_output (bound k : ℕ) (tag : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k)
    (leftArity : ∀ a : (pairData c J).T1, (pairData c J).k1 a ≤ bound) :
    ∃ rows : Poly (Sym c), rows.Perm (secondRawRetirement c J tag bound) ∧
      indexedOutput k (indexedSecondRetirementTag bound k tag) t J.val =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let count := secondRetirementCount bound k
  let d := count.outputDegree
  let n := (pairData c J).D2.length*2^bound*(bound+1)*2^bound
  let produce := secondSlotTape bound (k+d) tag (packedRequest k d) (packedOffset k d)
  let names := factorSymbolicName (fun a : c.Register => name a.val)
  have size : count.eval t J.val = n := by
    have bank := secondBankSizeQuery_eval k (positionQuery k) c name cuts hd hro J t J.val raw fit
      (positionQuery_eval _ _ _ fit)
    simp only [count,secondRetirementCount,Query.eval,Arith.eval,bank,slotModulus_eval,smallQuery_eval,n]
  have selected (i : Fin n) : ∃ rows : Poly (Sym c),
      rows.Perm (secondAtSlot c J tag bound i.val) ∧
        indexedOutput (k+d) produce t (addressOf t d J.val i.val) =
          Input.ofList (putBank (rows.map (List.map names))) := by
    have room : i.val < (t.length+2)^d := i.isLt.trans (size ▸ count.eval_lt t J.val)
    have addr : addressOf t d J.val i.val < (t.length+2)^(k+d) := by
      simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt fit] using
        Query.requestAddress_lt (degree := k) (request := J.val) room
    obtain ⟨jVal,sVal⟩ := packedSplit_eval k d t J.val i.val fit room
    unfold secondAtSlot
    apply secondSlotTape_output bound (k+d) tag (packedRequest k d) (packedOffset k d) c name inj cuts
      table hd hro J t _ _ _ _ _ raw addr leftArity jVal
    · rw [sVal,slotIndex_decode]
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact Nat.mod_lt _ (by omega)
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  let record (i : Fin n) := Classical.choose (selected i)
  let rows := (List.finRange n).map record
  have writer : rows.flatten.Perm (secondRawRetirement c J tag bound) := by
    change ((List.finRange n).flatMap record).Perm ((List.range n).flatMap (secondAtSlot c J tag bound))
    rw [← finRangeSlots n,List.flatMap_map]
    exact (List.Perm.refl (List.finRange n)).flatMap (fun i _ => (Classical.choose_spec (selected i)).1)
  have tape : indexedOutput k (indexedVariableBank k count produce) t J.val =
      nestedNameTape (rows.map (List.map (List.map names))) := by
    rw [indexedVariableBank_output _ _ _ _ _ fit,size]
    change Input.ofList (CircuitCode.putNat n ++ (List.range n).flatMap _) =
      Input.ofList (CircuitCode.putList putBank (rows.map (List.map (List.map names))))
    simp only [CircuitCode.putList,List.length_map,List.length_finRange,rows,List.map_map,Function.comp_def]
    apply congrArg (fun bits => Input.ofList (CircuitCode.putNat n ++ bits))
    rw [← finRangeSlots n]
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    rw [(Classical.choose_spec (selected i)).2,Input.toList_ofList]
  refine ⟨rows.flatten,writer,?_⟩
  rw [indexedSecondRetirementTag,indexedComp_output _ _ _ _ _ fit,tape,flattenCountedBanks_output]
  simp only [List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,id_eq,names]

end

end DepthReduction.Uniform.TerminalMergeSchedule
