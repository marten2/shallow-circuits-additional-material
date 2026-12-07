module

public import DepthReduction.Uniform.TerminalMergeReceiverTape
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Destination scans for one owner

The output lists every occurrence of a requested owner's receiver in
source order. The existing last-occurrence scanner then computes the
distinct receiver count and receiver rank. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode TerminalSeedSerialize TerminalNameRank
open ShorCRTBankRank ShorProductCoefficientStream ShorProductExtensionPacking

def destinations (events : List Event) (owner : ℕ) : List ℕ :=
  events.filterMap (fun e => if e.1 = owner then some e.2 else none)

@[no_expose] def ownerMask (degree : ℕ) : Query :=
  let owner := packedRequest degree eventCount.outputDegree
  let slot := packedOffset degree eventCount.outputDegree
  eqQuery (.reindex (eventProbe 2) slot) owner

@[no_expose] def ownerOccurrenceCount (degree : ℕ) : Query :=
  .pullbackAt degree countOuter eventCount (ownerMask degree)

theorem ownerOccurrenceCount_eval (degree : ℕ) (events : List Event) (a : ℕ)
    (bound : a < ((eventTape events).length+2)^degree) :
    (ownerOccurrenceCount degree).eval (eventTape events) a = (destinations events a).length := by
  let t := eventTape events
  let d := eventCount.outputDegree
  let m := indexedOutput degree ⟨eventCount, ownerMask degree⟩ t a
  have hcount : m.length = events.length := by
    change eventCount.eval t (a%(t.length+2)^degree) = _
    rw [Nat.mod_eq_of_lt bound]
    exact eventCount_eval events a
  change countOuter.eval m 0 = _
  rw [countOuter_eval, hits, hcount]
  have keep (i : ℕ) (hi : i < events.length) : m.read i = decide (events[i].1 = a) := by
    have inside : i < m.length := by rw [hcount]; exact hi
    rw [Input.read, dite_eq_left inside]
    let pos := addressOf t d a i
    have cap : events.length < (t.length+2)^d := calc
      _ = eventCount.eval t a := (eventCount_eval events a).symm
      _ < _ := eventCount.eval_lt t a
    have split := packedSplit_eval degree d t a i bound (hi.trans cap)
    have address : Query.requestAddress degree d t.length a i = pos := by
      unfold Query.requestAddress
      rw [Nat.mod_eq_of_lt (show a < (t.length+2)^degree from bound)]
      rfl
    change ((ownerMask degree).eval t (Query.requestAddress degree d t.length a i)).testBit 0 = _
    rw [address]
    change ((eqQuery (.reindex (eventProbe 2) (packedOffset degree d)) (packedRequest degree d)).eval
      t pos).testBit 0 = _
    rw [eqQuery_eval]
    change (decide ((eventProbe 2).eval t ((packedOffset degree d).eval t pos) =
      (packedRequest degree d).eval t pos)).toNat.testBit 0 = _
    rw [split.1, split.2, (eventProbe_eval events ⟨i,hi⟩).1]
    cases (decide (events[i].1 = a)) <;> rfl
  have cards : (Finset.filter (fun i => m.read i = true) (Finset.range events.length)).card =
      ((List.range events.length).filter m.read).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter m.read)]
    congr 1
    ext i
    simp
  rw [cards]
  have gate : ((List.range events.length).filter m.read).length =
      (events.filter fun e => decide (e.1 = a)).length := by
    let chart : Fin events.length → ℕ := Fin.val
    have slots : (List.finRange events.length).map chart = List.range events.length := by
      apply List.ext_getElem
      · simp
      · intro i h h'
        simp [chart, List.finRange]
    have data : (List.finRange events.length).map (fun i => events[i.val]) = events := by
      rw [List.finRange, List.map_ofFn]
      exact List.ofFn_get _
    rw [← slots]
    conv_rhs => rw [← data]
    rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro i _
    exact keep i.val i.isLt
  rw [gate]
  unfold destinations
  have eq (es : List Event) :
      (es.filter fun e => decide (e.1 = a)).length =
        (es.filterMap fun e => if e.1 = a then some e.2 else none).length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases h : e.1 = a <;> simp [h, ih]
  exact eq events

@[no_expose] def receiverFieldCount : Query :=
  .arithAt .add (smallQuery 1) eventCount

def eventStrideQuery : Query := .counter ⟨0,1,.set 0 (.arith .add .length (.const 1))⟩

theorem eventStrideQuery_eval (t : Input) (pos : ℕ) : eventStrideQuery.eval t pos = t.length+1 := by
  have a : t.length+1 < (t.length+2)^2 := by nlinarith
  have b : 1 < (t.length+2)^2 := by omega
  have c : t.length < (t.length+2)^2 := by omega
  change ((t.length % (t.length+2)^2 + 1 % (t.length+2)^2) % (t.length+2)^2) = _
  rw [Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt a]

@[no_expose] def receiverFieldQuery (degree : ℕ) (keep : Bool) : Query :=
  let d := receiverFieldCount.outputDegree
  let owner := packedRequest degree d
  let slot := packedOffset degree d
  let recordIndex := Query.arithAt .sub slot (smallQuery 1)
  let hdr := if keep then smallQuery 1 else .reindex (ownerOccurrenceCount degree) owner
  let payload := if keep then eqQuery (.reindex (eventProbe 2) recordIndex) owner
    else .reindex (eventProbe 3) recordIndex
  chooseQuery (eqQuery slot (smallQuery 0)) hdr payload

@[no_expose] def ownerDestinationSerializer (degree : ℕ) : Transducer :=
  maskedUnaryBank degree receiverFieldCount eventStrideQuery (receiverFieldQuery degree true)
    (receiverFieldQuery degree false)

private theorem receiverFieldCount_eval (events : List Event) (a : ℕ) :
    receiverFieldCount.eval (eventTape events) a = events.length+1 := by
  simp [receiverFieldCount, Query.eval, Arith.eval, eventCount_eval, Nat.add_comm]

private theorem receiverFieldQuery_eval (degree : ℕ) (events : List Event) (a i : ℕ)
    (bound : a < ((eventTape events).length+2)^degree) (fits : i < events.length+1) (keep : Bool) :
    let t := eventTape events
    (receiverFieldQuery degree keep).eval t (addressOf t receiverFieldCount.outputDegree a i) =
      if h : i = 0 then (if keep then 1 else (destinations events a).length)
      else if keep then (decide ((events[i-1]'(by omega)).1 = a)).toNat
      else (events[i-1]'(by omega)).2 := by
  let t := eventTape events
  let d := receiverFieldCount.outputDegree
  let p := addressOf t d a i
  let owner := packedRequest degree d
  let slot := packedOffset degree d
  let recordIndex := Query.arithAt .sub slot (smallQuery 1)
  have hcap : events.length+1 < (t.length+2)^d := calc
    _ = receiverFieldCount.eval t a := (receiverFieldCount_eval events a).symm
    _ < _ := receiverFieldCount.eval_lt t a
  have split := packedSplit_eval degree d t a i bound (fits.trans hcap)
  have hslot : slot.eval t p = i := split.2
  have howner : owner.eval t p = a := split.1
  have hrec : recordIndex.eval t p = i-1 := by
    change slot.eval t p - (smallQuery 1).eval t p = _
    rw [hslot, smallQuery_eval]
  have test : (eqQuery slot (smallQuery 0)).eval t p = (decide (i = 0)).toNat := by
    rw [eqQuery_eval, hslot, smallQuery_eval]
  have flag : (eqQuery slot (smallQuery 0)).eval t p ≤ 1 := test ▸ Bool.toNat_le _
  unfold receiverFieldQuery
  change (chooseQuery (eqQuery slot (smallQuery 0))
    (if keep then smallQuery 1 else .reindex (ownerOccurrenceCount degree) owner)
    (if keep then eqQuery (.reindex (eventProbe 2) recordIndex) owner else .reindex (eventProbe 3) recordIndex)).eval t p = _
  rw [chooseQuery_eval _ _ _ _ _ flag, test]
  by_cases first : i = 0
  · cases keep
    · have oo := ownerOccurrenceCount_eval degree events a bound
      simpa [first, Query.eval, howner, oo]
    · simp [first]
  · have slotFit : i-1 < events.length := by omega
    have value := eventProbe_eval events ⟨i-1,slotFit⟩
    have ownerVal : (eventProbe 2).eval t (i-1) = events[i-1].1 := value.1
    have destVal : (eventProbe 3).eval t (i-1) = events[i-1].2 := value.2
    cases keep
    · simp [first, Query.eval, hrec, destVal]
    · simp [first, eqQuery_eval, Query.eval, howner, hrec, ownerVal]

theorem ownerDestinationSerializer_output (degree : ℕ) (events : List Event) (a : ℕ)
    (bound : a < ((eventTape events).length+2)^degree) :
    indexedOutput degree (ownerDestinationSerializer degree) (eventTape events) a =
      nameTape (destinations events a) := by
  let t := eventTape events
  have count : receiverFieldCount.eval t a = events.length+1 := receiverFieldCount_eval events a
  have stride : eventStrideQuery.eval t a = t.length+1 := eventStrideQuery_eval t a
  have small (i : ℕ) (hi : i < receiverFieldCount.eval t a) (_ :
      0 < (receiverFieldQuery degree true).eval t (addressOf t receiverFieldCount.outputDegree a i)) :
      (receiverFieldQuery degree false).eval t (addressOf t receiverFieldCount.outputDegree a i) <
        eventStrideQuery.eval t a := by
    have hi' : i < events.length+1 := count ▸ hi
    rw [receiverFieldQuery_eval degree events a i bound hi' false, stride]
    split
    · have bounds : (destinations events a).length ≤ events.length := by
        simpa [destinations] using
          (List.length_filterMap_le (f := fun e : Event => if e.1 = a then some e.2 else none)
            (l := events))
      exact Nat.lt_succ_of_le (bounds.trans (eventTape_size events))
    · have h : i-1 < events.length := by omega
      exact Nat.lt_succ_of_le (eventField_bound events events[i-1] (List.getElem_mem h)).2
  rw [ownerDestinationSerializer, maskedUnaryBank_output _ _ _ _ _ _ _ bound
    (by rw [stride]; omega) small, count]
  apply congrArg Input.ofList
  rw [List.range_succ_eq_map]
  have k0 := receiverFieldQuery_eval degree events a 0 bound (by omega) true
  have v0 := receiverFieldQuery_eval degree events a 0 bound (by omega) false
  simp only [List.flatMap_cons, List.flatMap_map]
  simp at k0 v0
  rw [k0, v0, ite_eq_left (by decide : 0 < 1)]
  change _ = putList putNat (destinations events a)
  unfold putList
  congr 1
  have same : (List.range events.length).flatMap
      (fun i => if 0 < (receiverFieldQuery degree true).eval t
            (addressOf t receiverFieldCount.outputDegree a (i+1))
          then putNat ((receiverFieldQuery degree false).eval t (addressOf t receiverFieldCount.outputDegree a (i+1)))
          else []) =
      (List.range events.length).flatMap (fun i => if h : i < events.length then
          if events[i].1 = a then putNat events[i].2 else [] else []) := by
    apply List.flatMap_congr
    intro i hi
    have inside := List.mem_range.mp hi
    have fit : i+1 < events.length+1 := by omega
    have kt := receiverFieldQuery_eval degree events a (i+1) bound fit true
    have vt := receiverFieldQuery_eval degree events a (i+1) bound fit false
    simp at kt vt
    rw [kt, vt]
    by_cases haq : events[i].1 = a <;> simp [inside, haq]
  rw [same]
  have convert (items : List ℕ) (bounded : ∀ i ∈ items, i < events.length) :
      items.flatMap (fun i => if h : i < events.length then
          if events[i].1 = a then putNat events[i].2 else [] else []) =
        (items.filterMap (fun i => if h : i < events.length then some events[i] else none)).flatMap
          (fun e => if e.1 = a then putNat e.2 else []) := by
    induction items with
    | nil => rfl
    | cons i is ih =>
      have b := bounded i (by simp)
      simp [b, ih (fun j hj => bounded j (by simp [hj]))]
  rw [convert _ (fun _ => List.mem_range.mp)]
  have h := filterMap_range_getElem events events.length le_rfl
  have get : ∀ i, (if h : i < events.length then some events[i] else none) = events[i]? := by
    intro i
    by_cases hh : i < events.length
    · simp [hh]
    · simp [hh]
  simp only [get, h]
  have emit (es : List Event) :
      es.flatMap (fun e => if e.1 = a then putNat e.2 else []) =
        (destinations es a).flatMap putNat := by
    unfold destinations
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases eq : e.1 = a <;> simp [eq, ih]
  exact emit events

end DepthReduction.Uniform.TerminalMergeReceiver
