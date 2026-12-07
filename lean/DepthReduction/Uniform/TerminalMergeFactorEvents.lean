module

public import DepthReduction.Uniform.TerminalMergeFactorPositions
public import DepthReduction.Uniform.TerminalMergeFreshSources

/-! # Emit receiver events from the exact symbolic occurrence stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode Manuscript Merge TerminalMergeBanks TerminalNameFlatten TerminalSeedSerialize
  PairingQueries TerminalSerializedChain ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

noncomputable section

/-- Owner zero is reserved. Retain the original numeral on unused rows
so that every queried owner fits the unary event tape, even with no receivers. -/
def factorEvent (name : ℕ) : Event :=
  let (tag,key) := Nat.unpair name
  if tag = 3 then ((Nat.unpair key).1+1,(Nat.unpair key).2) else (0,name)

def factorEvents {c : ActiveChain} (old : c.Register → ℕ) (banks : List (Poly (Sym c))) : List Event :=
  banks.flatten.flatten.map (factorEvent ∘ factorSymbolicName old)

theorem factorDestinations {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : List (Poly (Sym c))) (w : PairRes c) :
    destinations (factorEvents old banks) (factorPairName old w + 1) =
      (banks.flatten.flatten.filterMap (recvOf c w)).map (receiverName old) := by
  unfold factorEvents destinations
  rw [List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  intro s _
  cases s <;> simp [factorEvent,factorSymbolicName,recvOf,(factorPairName_injective old inj).eq_iff]

theorem factorDestinations_dedup {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (banks : List (Poly (Sym c))) (w : PairRes c) :
    (destinations (factorEvents old banks) (factorPairName old w + 1)).dedup =
      (orderedReceivers banks w).map (receiverName old) := by
  rw [factorDestinations old inj, List.dedup_map_of_injective (receiverName_injective old inj)]
  rfl

private def eventQueryFields (q : Query) : Query × Query :=
  let recv := eqQuery (firstAt q) (smallQuery 3)
  let key := secondAt q
  (chooseQuery recv (.arithAt .add (firstAt key) (smallQuery 1)) (smallQuery 0),
    chooseQuery recv (secondAt key) q)

private theorem eventQueryFields_eval (q : Query) (t : Input) (i : ℕ) :
    ((eventQueryFields q).1.eval t i,(eventQueryFields q).2.eval t i) = factorEvent (q.eval t i) := by
  dsimp only [eventQueryFields]
  have flag := eqQuery_eval (firstAt q) (smallQuery 3) t i
  have small : (eqQuery (firstAt q) (smallQuery 3)).eval t i ≤ 1 := by
    rw [flag]
    exact Bool.toNat_le _
  rw [chooseQuery_eval _ _ _ _ _ small,chooseQuery_eval _ _ _ _ _ small]
  simp only [flag,firstAt_eval,secondAt_eval,smallQuery_eval,factorEvent]
  by_cases recv : (Nat.unpair (q.eval t i)).1 = 3 <;> simp [recv,Query.eval,Arith.eval,firstAt_eval,secondAt_eval]

private def factorEventRows (banks : Transducer) : Transducer :=
  let count := mergeNameCount banks
  let (owner,target) := eventQueryFields (mergeNameAt 0 banks)
  indexedJoin count.outputDegree (indexedUnaryValue count.outputDegree owner)
    (indexedUnaryValue count.outputDegree target)

@[no_expose] def factorEventTape (banks : Transducer) : Transducer :=
  indexedRecordList (mergeNameCount banks) (factorEventRows banks)

theorem factorEventTape_output (banks : Transducer) (t : Input) (rows : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape rows) :
    (factorEventTape banks).output t = eventTape ((flatNames rows).map factorEvent) := by
  let count := mergeNameCount banks
  let k := count.outputDegree
  let names := flatNames rows
  let q := mergeNameAt 0 banks
  let record := factorEventRows banks
  have size := mergeNameCount_eval banks t rows exactBanks 0
  have one (j : ℕ) (inside : j < names.length) :
      (indexedOutput k record t j).toList = putEvent (factorEvent names[j]) := by
    have room : j < (t.length+2)^k := inside.trans (size ▸ count.eval_lt t 0)
    have read := mergeNameAt_eval 0 banks t rows exactBanks 0 j (by simp) inside
    have qVal : q.eval t j = names[j] := by
      simpa only [addressOf,Nat.zero_mul,Nat.zero_add,Query.requestAddress,Nat.zero_mod,q] using read
    change (indexedOutput k (indexedJoin k (indexedUnaryValue k (eventQueryFields q).1)
      (indexedUnaryValue k (eventQueryFields q).2)) t j).toList = _
    rw [indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
      indexedUnaryValue_output _ _ _ _ room,Input.append_ofList,Input.toList_ofList]
    change putEvent ((eventQueryFields q).1.eval t j,(eventQueryFields q).2.eval t j) = _
    rw [eventQueryFields_eval,qVal]
  rw [factorEventTape,indexedRecordList_output,size]
  simp only [eventTape,putList,List.length_map,List.flatMap_map]
  apply congrArg (fun tape => Input.ofList (putNat names.length ++ tape))
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j left right
  simp only [List.getElem_map,List.getElem_range]
  exact one j (by simpa only [List.length_map] using right)

theorem factorEventTape_symbolic {c : ActiveChain} (old : c.Register → ℕ)
    (banks : Transducer) (t : Input) (rows : List (Poly (Sym c)))
    (exactBanks : banks.output t = nestedNameTape (rows.map (List.map (List.map (factorSymbolicName old))))) :
    (factorEventTape banks).output t = eventTape (factorEvents old rows) := by
  rw [factorEventTape_output _ _ _ exactBanks]
  simp only [flatNames,factorEvents,List.flatten_eq_flatMap,List.flatMap_map,List.map_flatMap,List.flatMap_assoc,id_eq,List.map_map,Function.comp_def]

end

end DepthReduction.Uniform.TerminalMergeReceiver
