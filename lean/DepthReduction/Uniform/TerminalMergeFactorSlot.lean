module

public import DepthReduction.Uniform.TerminalMergeFactorScatter
public import DepthReduction.Uniform.TerminalMergeSecondProduct

/-! # Emit the physical alternatives of a symbolic literal -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode Manuscript Merge TerminalMergeBanks TerminalMergeSchedule TerminalSeedSerialize
  TerminalNameFlatten TerminalMergeRecords TerminalSerializedChain PairingQueries ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

private def eventPayload : Query := eventProbe 3
private def eventReceiver : Query := lessQuery (smallQuery 0) (eventProbe 2)
private def eventAll : Query := andQuery (eqQuery (eventProbe 2) (smallQuery 0))
  (eqQuery (firstAt eventPayload) (smallQuery 2))
private def eventFamilyOwner : Query := .arithAt .add (secondAt eventPayload) (smallQuery 1)

/-- The non-copy output has the physical terminal tag, or retains the
old-wire or pair-head tag. -/
private def eventOrdinaryName : Query := chooseQuery
  (eqQuery (firstAt eventPayload) (smallQuery 4))
  (pairQuery (smallQuery 3) (secondAt eventPayload)) eventPayload

private def eventAlternativeCount : Query := chooseQuery eventAll
  (.reindex (copyFamilyCount 1) eventFamilyOwner) (smallQuery 1)

private def eventAlternativeName : Query :=
  let d := eventAlternativeCount.outputDegree
  let event := packedRequest 1 d
  let localSlot := packedOffset 1 d
  chooseQuery (.reindex eventReceiver event) (.reindex receiverCopyAtOccurrence event)
    (chooseQuery (.reindex eventAll event)
      (.reindex (copyFamilyName 1) (packAddress 1 (.reindex eventFamilyOwner event) localSlot))
      (.reindex eventOrdinaryName event))

@[no_expose] def factorSlotBank : Transducer :=
  let k := 1+eventAlternativeCount.outputDegree
  indexedVariableBank 1 eventAlternativeCount
    (indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k eventAlternativeName))

private theorem eventChecks (es : List Event) (i : Fin es.length) :
    let t := eventTape es
    eventReceiver.eval t i.val = (decide (0 < es[i.val].1)).toNat ∧
    eventAll.eval t i.val = (decide (es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2)).toNat ∧
    eventFamilyOwner.eval t i.val = es[i.val].2.unpair.2+1 ∧
    eventOrdinaryName.eval t i.val =
      (if es[i.val].2.unpair.1 = 4 then Nat.pair 3 es[i.val].2.unpair.2 else es[i.val].2) := by
  dsimp only
  have read := eventProbe_eval es i
  have flag : (eqQuery (firstAt eventPayload) (smallQuery 4)).eval (eventTape es) i.val =
      (decide (es[i.val].2.unpair.1 = 4)).toNat := by
    rw [eqQuery_eval,firstAt_eval,smallQuery_eval]
    exact congrArg (fun n => (decide (n.unpair.1 = 4)).toNat) read.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [eventReceiver,lessQuery_eval,smallQuery_eval,read.1]
  · unfold eventAll andQuery
    simp only [Query.eval,Arith.eval,eqQuery_eval,smallQuery_eval,firstAt_eval,eventPayload,read.1,read.2]
    by_cases h : es[i.val].1 = 0 <;> simp [h]
  · change (secondAt (eventProbe 3)).eval (eventTape es) i.val +
      (smallQuery 1).eval (eventTape es) i.val = _
    rw [secondAt_eval,smallQuery_eval,read.2]
  · rw [eventOrdinaryName,chooseQuery_eval _ _ _ _ _ (flag ▸ Bool.toNat_le _),flag]
    simp only [pairQuery_eval,smallQuery_eval,secondAt_eval,eventPayload,read.2]
    by_cases h : es[i.val].2.unpair.1 = 4 <;> simp [h]

private theorem familyCount_eval (es : List Event) (i : Fin es.length) :
    eventAlternativeCount.eval (eventTape es) i.val =
      if es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2 then
        (copyFamilyCount 1).eval (eventTape es) (es[i.val].2.unpair.2+1) else 1 := by
  obtain ⟨_,all,key,_⟩ := eventChecks es i
  rw [eventAlternativeCount,chooseQuery_eval _ _ _ _ _ (all ▸ Bool.toNat_le _),all]
  change _ = if es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2 then _ else _
  by_cases h : es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2 <;>
    simp [h,Query.eval,key]

private theorem familyName_eval (es : List Event) (i : Fin es.length) (j : ℕ)
    (fit : j < ((eventTape es).length+2)^eventAlternativeCount.outputDegree)
    : eventAlternativeName.eval (eventTape es) (addressOf (eventTape es) eventAlternativeCount.outputDegree i.val j) =
      if 0 < es[i.val].1 then receiverCopyAtOccurrence.eval (eventTape es) i.val
      else if es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2 then
        (copyFamilyName 1).eval (eventTape es) (addressOf (eventTape es) 1 (es[i.val].2.unpair.2+1) j)
      else if es[i.val].2.unpair.1 = 4 then Nat.pair 3 es[i.val].2.unpair.2 else es[i.val].2 := by
  let t := eventTape es
  let d := eventAlternativeCount.outputDegree
  have room : i.val < (t.length+2)^1 := by have := i.isLt.trans_le (eventTape_size es); simpa using this.trans (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  obtain ⟨rq,sq⟩ := packedSplit_eval 1 d t i.val j room fit
  obtain ⟨receiver,all,key,ordinary⟩ := eventChecks es i
  unfold eventAlternativeName
  dsimp only
  have recv' : (Query.reindex eventReceiver (packedRequest 1 d)).eval t (addressOf t d i.val j) =
      (decide (0 < es[i.val].1)).toNat := by change eventReceiver.eval t _ = _; rw [rq]; exact receiver
  have all' : (Query.reindex eventAll (packedRequest 1 d)).eval t (addressOf t d i.val j) =
      (decide (es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2)).toNat := by change eventAll.eval t _ = _; rw [rq]; exact all
  have addr : (packAddress 1 (.reindex eventFamilyOwner (packedRequest 1 d)) (packedOffset 1 d)).eval t
      (addressOf t d i.val j) = addressOf t 1 (es[i.val].2.unpair.2+1) j := by
    rw [packAddress_eval,sq]
    change eventFamilyOwner.eval t ((packedRequest 1 d).eval t (addressOf t d i.val j)) *
      (t.length+2)^1+j = _
    rw [rq,key]
    rfl
  rw [chooseQuery_eval _ _ _ _ _ (recv' ▸ Bool.toNat_le _),recv']
  by_cases r : 0 < es[i.val].1
  · rw [ite_eq_left (by simp [r]),ite_eq_left r]
    change receiverCopyAtOccurrence.eval t ((packedRequest 1 d).eval t (addressOf t d i.val j)) = _
    rw [rq]
  · rw [ite_eq_right (by simp [r]),ite_eq_right r,
      chooseQuery_eval _ _ _ _ _ (all' ▸ Bool.toNat_le _),all']
    by_cases f : es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2
    · rw [ite_eq_left (by simp [f]),ite_eq_left f]
      change (copyFamilyName 1).eval t ((packAddress 1 (.reindex eventFamilyOwner (packedRequest 1 d))
        (packedOffset 1 d)).eval t (addressOf t d i.val j)) = _
      rw [addr]
    · rw [ite_eq_right (by simp [f]),ite_eq_right f]
      change eventOrdinaryName.eval t ((packedRequest 1 d).eval t (addressOf t d i.val j)) = _
      rw [rq,ordinary]

private theorem factorSlotBank_decoded (es : List Event) (i : Fin es.length) (ys : List ℕ)
    (len : eventAlternativeCount.eval (eventTape es) i.val = ys.length)
    (names : ∀ j (inside : j < ys.length),
      (if 0 < es[i.val].1 then receiverCopyAtOccurrence.eval (eventTape es) i.val
        else if es[i.val].1 = 0 ∧ es[i.val].2.unpair.1 = 2 then
          (copyFamilyName 1).eval (eventTape es) (addressOf (eventTape es) 1 (es[i.val].2.unpair.2+1) j)
        else if es[i.val].2.unpair.1 = 4 then Nat.pair 3 es[i.val].2.unpair.2 else es[i.val].2) = ys[j]) :
    indexedOutput 1 factorSlotBank (eventTape es) i.val =
      Input.ofList (putBank (ys.map List.singleton)) := by
  let t := eventTape es
  let d := eventAlternativeCount.outputDegree
  let k := 1+d
  have room : i.val < (t.length+2)^1 := by
    change i.val < ((eventTape es).length+2)^1
    have bound := i.isLt.trans_le (eventTape_size es)
    simp only [pow_one]
    omega
  rw [factorSlotBank,indexedVariableBank_output _ _ _ _ _ room,len]
  simp only [putBank,putList,List.length_map,List.flatMap_map]
  apply congrArg (fun bytes => Input.ofList (putNat ys.length ++ bytes))
  have rows (j : ℕ) (hj : j ∈ List.range ys.length) :
      (indexedOutput k (indexedJoin k (indexedUnaryValue k (smallQuery 1))
        (indexedUnaryValue k eventAlternativeName)) t (addressOf t d i.val j)).toList =
        putTerm [ys[j]'(List.mem_range.mp hj)] := by
    have inside := List.mem_range.mp hj
    have fit : j < (t.length+2)^d := inside.trans (len ▸ eventAlternativeCount.eval_lt t i.val)
    have req : addressOf t d i.val j < (t.length+2)^k := by
      simpa only [k,addressOf,Query.requestAddress,Nat.mod_eq_of_lt room] using
        Query.requestAddress_lt (degree := 1) (request := i.val) fit
    rw [indexedJoin_output _ _ _ _ _ req,indexedUnaryValue_output _ _ _ _ req,
      indexedUnaryValue_output _ _ _ _ req,smallQuery_eval,familyName_eval es i j fit,names j inside,
      Input.append_ofList,Input.toList_ofList]
    simp [putTerm,putList]
  have data : (List.range ys.length).map (fun j => ys[j]?.getD 0) = ys := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    simp [List.getElem?_eq_getElem hj]
  conv_rhs => rw [← data]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  change (indexedOutput k (indexedJoin k (indexedUnaryValue k (smallQuery 1))
    (indexedUnaryValue k eventAlternativeName)) t (addressOf t d i.val j)).toList =
      putTerm [ys[j]?.getD 0]
  rw [List.getElem?_eq_getElem (List.mem_range.mp hj),Option.getD_some]
  exact rows j hj

/-- Direct reads use their head, destination reads use the transported
copy, and parity reads enumerate all slots in increasing numeric order. -/
def factorSlotPositions {c : ActiveChain} {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) : Sym c → List (Pos c)
  | .old a => [.inl a]
  | .wire w => [headPos w]
  | .all w => copyWires w
  | .recv w d => [receiverRelabel h (copyPos w d)]
  | .ret x => [retPos x]

theorem factorSlotBank_symbolic {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c))
    (i : Fin (factorEvents old banks).length) (s : Sym c)
    (event : (factorEvents old banks)[i.val] = factorEvent (factorSymbolicName old s)) :
    indexedOutput 1 factorSlotBank (eventTape (factorEvents old banks)) i.val =
      Input.ofList (putBank ((factorSlotPositions h s).map (fun p => [factorPositionCode old p]))) := by
  let es := factorEvents old banks
  let t := eventTape es
  change indexedOutput 1 factorSlotBank t i.val = _
  suffices exact : indexedOutput 1 factorSlotBank t i.val =
      Input.ofList (putBank (((factorSlotPositions h s).map (factorPositionCode old)).map List.singleton)) by
    simpa only [List.map_map,Function.comp_def,List.singleton] using exact
  apply factorSlotBank_decoded es i
  · rw [familyCount_eval,event]
    cases s with
    | old a => simp [factorSlotPositions,factorEvent,factorSymbolicName]
    | wire w => simp [factorSlotPositions,factorEvent,factorSymbolicName]
    | recv w d => simp [factorSlotPositions,factorEvent,factorSymbolicName]
    | ret x => simp [factorSlotPositions,factorEvent,factorSymbolicName]
    | all w =>
      simp only [factorSlotPositions,factorEvent,factorSymbolicName,Nat.unpair_pair,show (2 : ℕ) ≠ 3 by decide,
        ite_false,true_and,ite_true,List.length_map]
      apply factorCopyFamilyCount old inj h w 1
      have space := (eventField_bound es es[i.val] (List.getElem_mem i.isLt)).2
      rw [event] at space
      simp only [factorEvent,factorSymbolicName,Nat.unpair_pair,show (2 : ℕ) ≠ 3 by decide,ite_false] at space
      change factorPairName old w + 1 < ((eventTape es).length+2)^1
      have size := Nat.right_le_pair 2 (factorPairName old w)
      simp only [pow_one]
      omega
  · intro j inside
    rw [event]
    cases s with
    | old a =>
      have zero : j = 0 := by simpa [factorSlotPositions] using inside
      subst j
      simp [factorSlotPositions,factorEvent,factorSymbolicName,factorPositionCode]
    | wire w =>
      have zero : j = 0 := by simpa [factorSlotPositions] using inside
      subst j
      simp [factorSlotPositions,factorEvent,factorSymbolicName,factorPositionCode,headPos]
    | ret x =>
      have zero : j = 0 := by simpa [factorSlotPositions] using inside
      subst j
      simp [factorSlotPositions,factorEvent,factorSymbolicName,factorPositionCode,retPos]
    | recv w d =>
      have zero : j = 0 := by simpa [factorSlotPositions] using inside
      subst j
      simp only [factorSlotPositions,factorEvent,factorSymbolicName,Nat.unpair_pair,ite_true,Nat.zero_lt_succ,
        List.map_cons,List.map_nil,List.getElem_cons_zero]
      apply factorReceiverAtOccurrence old inj h w d i
      simpa only [factorEvent,factorSymbolicName,Nat.unpair_pair,ite_true] using event
    | all w =>
      have room : j < (copyWires w).length := by simpa only [factorSlotPositions,List.length_map] using inside
      have space := (eventField_bound es es[i.val] (List.getElem_mem i.isLt)).2
      rw [event] at space
      simp only [factorEvent,factorSymbolicName,Nat.unpair_pair,show (2 : ℕ) ≠ 3 by decide,ite_false] at space
      have owner : factorPairName old w + 1 < (t.length+2)^1 := by
        change factorPairName old w + 1 < ((eventTape es).length+2)^1
        have size := Nat.right_le_pair 2 (factorPairName old w)
        simp only [pow_one]
        omega
      have receiversFit : (receivers c w).length ≤ t.length := by
        have order := congrArg List.length (factorDestinations_dedup old inj banks w)
        rw [List.length_map,(orderedReceivers_perm h w).length_eq] at order
        rw [← order]
        exact (List.dedup_sublist _).length_le.trans
          ((List.length_filterMap_le ..).trans (eventTape_size es))
      have slot : j < (t.length+2)^1 := by
        simp only [copyWires,List.length_cons,List.length_map,List.length_finRange] at room
        simp only [pow_one]
        omega
      simp only [factorSlotPositions,factorEvent,factorSymbolicName,Nat.unpair_pair,show (2 : ℕ) ≠ 3 by decide,
        ite_false,Nat.lt_irrefl,ite_true,true_and,List.getElem_map]
      exact factorCopyFamilyName old banks w 1 ⟨j,room⟩ owner slot

theorem factorSlotBank_source {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) {banks : List (Poly (Sym c))}
    (h : List.Forall₂ List.Perm banks (symBanks c)) (source : Transducer) (t : Input)
    (exactBanks : source.output t = nestedNameTape (banks.map (List.map (List.map (factorSymbolicName old)))))
    (i : Fin (factorEvents old banks).length) (s : Sym c)
    (event : (factorEvents old banks)[i.val] = factorEvent (factorSymbolicName old s)) :
    indexedOutput 1 factorSlotBank ((factorEventTape source).output t) i.val =
      Input.ofList (putBank ((factorSlotPositions h s).map (fun p => [factorPositionCode old p]))) := by
  rw [factorEventTape_symbolic old source t banks exactBanks]
  exact factorSlotBank_symbolic old inj h i s event

end

end DepthReduction.Uniform.TerminalMergeReceiver
