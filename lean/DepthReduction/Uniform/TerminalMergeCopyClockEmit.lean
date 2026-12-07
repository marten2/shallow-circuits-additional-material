module

public import DepthReduction.Uniform.TerminalMergeCopyOwnerEmit
public import DepthReduction.Uniform.TerminalMergeCopyFamilyEmit
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Emit all three parallel copy clocks from their selected family payloads -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge CircuitCode Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalNamedCut TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries TerminalMergeSchedule TerminalSerializedChain
  TerminalOrdinaryElimination ShorWideStream ShorCRTBankRank TerminalMergeBanks TerminalOrigins ShorWideCorrectionTape

noncomputable section

set_option backward.isDefEq.respectTransparency false

def copyOwnerSource (source : Transducer) : Transducer := encoderOwnerTape.comp (factorEventTape source)

theorem copyOwnerSource_output {c : ActiveChain} (old : c.Register → ℕ)
    (source : Transducer) (t : Input) (bs : List (Poly (Merge.Sym c)))
    (exactSource : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old))))) :
    (copyOwnerSource source).output t = nameTape (encoderOwnerValues (factorEvents old bs)) := by
  rw [copyOwnerSource,Transducer.comp_output,factorEventTape_symbolic old source t bs exactSource,
    encoderOwnerTape_output]

def ownerGateCount (source : Transducer) : Query := queryThrough logicalWidthQuery (copyOwnerSource source)

def ownerGate (source : Transducer) (rank : Query) : Query :=
  .arithAt .sub (.reindex (queryThrough ordinalField (copyOwnerSource source))
    (.arithAt .add rank (smallQuery 1))) (smallQuery 1)

theorem ownerGate_eval (source : Transducer) (rank : Query) (t : Input)
    (owners : List ℕ) (i : ℕ) (j : Fin owners.length)
    (exact : (copyOwnerSource source).output t = nameTape owners) (ordinal : rank.eval t i = j.val) :
    (ownerGate source rank).eval t i = owners[j.val] - 1 := by
  change ordinalField.eval ((copyOwnerSource source).output t)
    (rank.eval t i + (smallQuery 1).eval t i) - (smallQuery 1).eval t i = _
  rw [exact,ordinal,smallQuery_eval]
  let field : Fin (owners.length :: owners).length := ⟨j.val+1,by simp [Nat.add_lt_add_right j.isLt 1]⟩
  change ordinalField.eval (Input.ofList ((owners.length :: owners).flatMap putNat)) field.val - 1 = _
  rw [ordinalField_eval]
  rfl

private def copyRowLength (source : Transducer) (rank : Query) : Query :=
  .arithAt .add (emittedCopyCountQuery source (ownerGate source rank)) (smallQuery 1)

private def copyFinalCount (source : Transducer) : Query :=
  let count := ownerGateCount source
  indexedAllocationSum 0 count (copyRowLength source (packedOffset 0 count.outputDegree))

/-- The gate count for the final Hadamards sums the occupied slots.
The first two clocks have one gate per selected family. -/
@[no_expose] def emittedCopyClock (clock : Fin 3) (source banks : Transducer) (oldWidth : Query) : Transducer :=
  let count := ownerGateCount source
  let k := count.outputDegree
  let group := indexedRecordList count (emittedCopyFamilyPayload k clock source banks oldWidth
    (ownerGate source (positionQuery k)))
  if clock.val = 2 then (emitUnary (copyFinalCount source)).append (stripCopyRowCount.comp group)
  else group

def emittedCopyClockRow (clock : Fin 3) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) {n : ℕ} (families : Fin n → Copied s.chain) : List GateCode :=
  (List.finRange n).flatMap (fun j => encoderFamilyRow clock s h rows (families j))

set_option maxHeartbeats 480000 in
theorem emittedCopyClock_output (clock : Fin 3) (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (source banks : Transducer) (oldWidth : Query) (t : Input)
    (sourceExact : source.output t = nestedNameTape (bs.map (List.map (List.map (factorSymbolicName old)))))
    (bankExact : banks.output t = nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)))
    (oldWidthExact : oldWidth.eval t 0 = (activeNames s.chain).length + Fintype.card s.spectators.Wire) :
    let owners := encoderOwnerValues (factorEvents old bs)
    ∃ families : Fin owners.length → Copied s.chain,
      (∀ j, owners[j.val] = factorPairName old (families j).val + 1) ∧
      (emittedCopyClock clock source banks oldWidth).output t =
        Input.ofList (putList putGate (emittedCopyClockRow clock s h rows families)) := by
  let owners := encoderOwnerValues (factorEvents old bs)
  let n := owners.length
  have covers (j : Fin n) : ∃ w : Copied s.chain, owners[j.val] = factorPairName old w.val+1 :=
    (encoderOwnerValues_copied h old inj _).mp (List.getElem_mem j.isLt)
  let family (i : Fin n) := Classical.choose (covers i)
  have code (i : Fin n) : owners[i.val] = factorPairName old (family i).val+1 :=
    Classical.choose_spec (covers i)
  let gates := emittedCopyClockRow clock s h rows family
  let count := ownerGateCount source
  let k := count.outputDegree
  let group := indexedRecordList count (emittedCopyFamilyPayload k clock source banks oldWidth
    (ownerGate source (positionQuery k)))
  have ownersExact := copyOwnerSource_output old source t bs sourceExact
  have size : count.eval t 0 = n := by
    change logicalWidthQuery.eval ((copyOwnerSource source).output t) 0 = _
    rw [ownersExact]
    exact readFirstUnary _ _
  have fit (j : Fin n) : j.val < (t.length+2)^k := j.isLt.trans (size ▸ count.eval_lt t 0)
  have one (j : Fin n) : (indexedOutput k (emittedCopyFamilyPayload k clock source banks oldWidth
        (ownerGate source (positionQuery k))) t j.val).toList =
      (encoderFamilyRow clock s h rows (family j)).flatMap putGate := by
    have key : (ownerGate source (positionQuery k)).eval t j.val = factorPairName old (family j).val := by
      rw [ownerGate_eval source _ t owners j.val j ownersExact (positionQuery_eval _ _ _ (fit j)),code j,
        Nat.add_sub_cancel]
    rw [emittedCopyFamilyPayload_output k clock s h rows order old inj source banks oldWidth _ t j.val (fit j)
      sourceExact bankExact oldWidthExact (family j) key,Input.toList_ofList]
  have frame : group.output t = Input.ofList (putNat n ++ gates.flatMap putGate) := by
    rw [indexedRecordList_output,size]
    apply congrArg (fun payload => Input.ofList (putNat n ++ payload))
    unfold gates emittedCopyClockRow
    rw [List.flatMap_assoc,← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
    exact List.flatMap_congr (fun j _ => one j)
  have total : (copyFinalCount source).eval t 0 = ∑ j : Fin n, (nCopies s.chain (family j).val+1) := by
    rw [copyFinalCount,indexedAllocationSum_eval _ _ _ _ _ (by simp),size,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    let a := addressOf t k 0 j.val
    have pos := (packedSplit_eval 0 k t 0 j.val (by simp) (fit j)).2
    have key : (ownerGate source (packedOffset 0 k)).eval t a = factorPairName old (family j).val := by
      rw [ownerGate_eval source _ t owners a j ownersExact pos,code j,Nat.add_sub_cancel]
    change (emittedCopyCountQuery source (ownerGate source (packedOffset 0 k))).eval t a +
      (smallQuery 1).eval t a = _
    rw [emittedCopyCountQuery_eval h old inj source t sourceExact (family j) _ a key,smallQuery_eval]
  have card : gates.length = ∑ j : Fin n, (encoderFamilyRow clock s h rows (family j)).length := by
    unfold gates emittedCopyClockRow
    rw [List.length_flatMap,← List.sum_ofFn, List.ofFn_eq_map]
  refine ⟨family,code,?_⟩
  change (emittedCopyClock clock source banks oldWidth).output t = Input.ofList (putList putGate gates)
  by_cases final : clock.val = 2
  · have eqLen : gates.length = (copyFinalCount source).eval t 0 := by
      rw [card,total]
      apply Finset.sum_congr rfl
      intro j _
      rw [encoderFamilyRow_length,ite_eq_left final]
    simp only [emittedCopyClock,final,ite_true]
    rw [Transducer.append_output,emitUnary_output,Transducer.comp_output,
      show (indexedRecordList _ _).output t = _ from frame,stripCopyRowCount_output,Input.append_ofList,
      putList,eqLen]
  · have eqLen : gates.length = n := by simp [card,encoderFamilyRow_length,final,n]
    simp only [emittedCopyClock,final,ite_false]
    rw [show (indexedRecordList _ _).output t = _ from frame,putList,eqLen]

end

end DepthReduction.Uniform.TerminalMergeReceiver
