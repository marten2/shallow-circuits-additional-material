module

public import DepthReduction.Uniform.TerminalMergePrepWriteHeads
public import DepthReduction.Uniform.TerminalMergePrepWriteScratch

/-! # The whole write polynomial in physical preparation coordinates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut TerminalOrdinaryElimination
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream ShorProductCandidateTape SerializedCircuitRoute

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def prepWriteTermCount (bound : ℕ) : Query :=
  queryThrough logicalWidthQuery (prepWriteWholeBankEmitter bound)

private def prepWriteTermAt (bound : ℕ) : Transducer :=
  let k := (prepWriteTermCount bound).outputDegree
  indexedVirtualTerm k (reindexTape k (prepWriteWholeBankEmitter bound) (smallQuery 0)) (positionQuery k)

private def prepWriteLiteralAt (bound : ℕ) (i : Fin 4) : Query :=
  let k := (prepWriteTermCount bound).outputDegree
  let term := prepWriteTermAt bound
  .pullbackAt k (.reindex ordinalField (smallQuery (i.val+1))) term.lengthQuery term.bitQuery

private def prepWritePhysicalTerm (bound : ℕ) (banks : Transducer) (oldWidth retiredWidth : Query) : TermQuery :=
  let k := (prepWriteTermCount bound).outputDegree
  ⟨smallQuery 3,fun i => rawPrepWriteHeadPosition k bound banks oldWidth retiredWidth (prepWriteLiteralAt bound i)⟩

/-- Translate each of the three factor descriptors of every emitted term
on the same aligned preparation chart as U_tel and the copy heads. -/
@[no_expose] def prepWritePhysicalBankEmitter (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query) : Transducer :=
  indexedCandidateBank 0 (prepWriteTermCount bound) (prepWritePhysicalTerm bound banks oldWidth retiredWidth)

private theorem prepWriteLiteralAt_eval (bound : ℕ) (i : Fin 4) (t : Input) (r : ℕ)
    (room : r < (t.length+2)^(prepWriteTermCount bound).outputDegree)
    (names : List ℕ) (term : indexedOutput (prepWriteTermCount bound).outputDegree
      (prepWriteTermAt bound) t r = Input.ofList (putTerm names))
    (fit : i.val < names.length) :
    (prepWriteLiteralAt bound i).eval t r = names[i.val] := by
  change ordinalField.eval (indexedOutput _ (prepWriteTermAt bound) t r)
    ((smallQuery (i.val+1)).eval (indexedOutput _ (prepWriteTermAt bound) t r) 0) = _
  rw [term,smallQuery_eval]
  let field : Fin (names.length :: names).length := ⟨i.val+1,by simp [Nat.add_lt_add_right fit 1]⟩
  change ordinalField.eval (Input.ofList ((names.length :: names).flatMap putNat)) field.val = _
  rw [ordinalField_eval]
  rfl

theorem actualPrepWriteBank_literal (c : ActiveChain) (term : List (Pos c))
    (present : term ∈ actualPrepWriteBank c) (x : Pos c) (mem : x ∈ term) :
    ∃ (J : Fin (nPairs c)) (w : (pairData c J).KinW ⊕ (pairData c J).RecT),
      x = prepWriteTargetPosition c J w := by
  obtain ⟨J,_,h⟩ := List.mem_flatMap.mp present
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨J,w,rfl⟩

set_option maxHeartbeats 850000 in
theorem prepWritePhysicalBankEmitter_output (bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain)) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun x : s.chain.Register => name x.val
    let physical := fun x : Pos s.chain =>
      alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective) (wl x)
    ∃ cubic : Poly (Pos s.chain), cubic.Perm (actualPrepWriteBank s.chain) ∧
      (prepWritePhysicalBankEmitter bound banks oldWidth retiredWidth).output t =
        Input.ofList (putBank (cubic.map (List.map (Fin.val ∘ physical)))) := by
  let c := s.chain
  let t := mergeTape cuts (encodedBanks c name)
  let old : c.Register → ℕ := fun x => name x.val
  let physical := fun x : Pos c => alignedPrepAmbient s h rows order old (inj.comp Subtype.val_injective) (wl x)
  obtain ⟨cubic,perm,raw⟩ := prepWriteWholeBankEmitter_output bound c name inj cuts table hd hro bounded
  have actPerm := perm.trans (prepWriteWholeBank_perm_actual c)
  let rawNames := cubic.map (List.map (factorPositionCode old))
  let count := prepWriteTermCount bound
  let k := count.outputDegree
  let cand := prepWritePhysicalTerm bound banks oldWidth retiredWidth
  have size : count.eval t 0 = cubic.length := by
    change logicalWidthQuery.eval ((prepWriteWholeBankEmitter bound).output t) 0 = _
    rw [show (prepWriteWholeBankEmitter bound).output t = Input.ofList (putBank rawNames) from raw]
    change logicalWidthQuery.eval (Input.ofList (putNat rawNames.length ++ rawNames.flatMap putTerm)) 0 = _
    rw [unaryHeader_eval]
    exact List.length_map _
  have each (j : ℕ) (valid : j < cubic.length) :
      cand.Matches t (addressOf t k 0 j) (Fin.val ∘ physical) cubic[j]? := by
    let atPos := addressOf t k 0 j
    have cap : count.eval t 0 < (t.length+2)^k := count.eval_lt t 0
    rw [size] at cap
    have fit : j < (t.length+2)^k := valid.trans cap
    have room : atPos < (t.length+2)^k := by
      simpa only [addressOf,atPos,Nat.zero_mul,Nat.zero_add] using fit
    have jVal : (positionQuery k).eval t atPos = j := by
      rw [positionQuery_eval _ _ _ room]
      simp only [atPos,addressOf,Nat.zero_mul,Nat.zero_add]
    have src : indexedOutput k
        (reindexTape k (prepWriteWholeBankEmitter bound) (smallQuery 0)) t atPos =
        Input.ofList (putBank rawNames) := by
      rw [reindexTape_output k 0 _ _ _ _ _ room (by simp) (smallQuery_eval _ _ _),
        indexedOutput_zero]
      exact raw
    have validNames : j < rawNames.length := by simpa only [rawNames,List.length_map] using valid
    have inputTerm := indexedVirtualTerm_output k
      (reindexTape k (prepWriteWholeBankEmitter bound) (smallQuery 0)) (positionQuery k)
      t atPos j rawNames room src jVal validNames
    have term : indexedOutput k (prepWriteTermAt bound) t atPos =
        Input.ofList (putTerm (cubic[j].map (factorPositionCode old))) := by
      simpa only [prepWriteTermAt,rawNames,List.getElem_map] using inputTerm
    have present : cubic[j] ∈ actualPrepWriteBank c := actPerm.mem_iff.mp (List.getElem_mem valid)
    have arity := actualPrepWriteBank_cubic c cubic[j] present
    rw [List.getElem?_eq_getElem valid]
    refine ⟨by omega,by omega,?_,?_⟩
    · change (smallQuery 3).eval t atPos = _
      rw [smallQuery_eval,arity]
    · intro i x found
      have inside := List.getElem?_eq_some_iff.mp found
      obtain ⟨slot,real⟩ := inside
      have rawFit : i.val < (cubic[j].map (factorPositionCode old)).length := by simpa only [List.length_map] using slot
      have known := prepWriteLiteralAt_eval bound i t atPos room _ term rawFit
      have key : (prepWriteLiteralAt bound i).eval t atPos = factorPositionCode old x := by
        simpa only [List.getElem_map,real] using known
      have member : x ∈ cubic[j] := List.mem_of_getElem? found
      obtain ⟨J,w,rfl⟩ := actualPrepWriteBank_literal c cubic[j] present x member
      exact rawPrepWriteHeadPosition_eval k bound banks oldWidth retiredWidth (prepWriteLiteralAt bound i)
        s name inj cuts table hd hro bounded h rows order bankExact oldExact retExact atPos room J w key
  have encoded := indexedCandidateBank_output 0 count cand t 0 cubic.length (by simp)
    (fun j => cubic[j]?) (Fin.val ∘ physical) size each
  have selects : (List.range cubic.length).filterMap (fun j => cubic[j]?) = cubic :=
    List.filterMap_range_getElem?
  refine ⟨cubic,actPerm,?_⟩
  rw [indexedOutput_zero,selects] at encoded
  exact encoded

end

end DepthReduction.Uniform.TerminalMergeReceiver
