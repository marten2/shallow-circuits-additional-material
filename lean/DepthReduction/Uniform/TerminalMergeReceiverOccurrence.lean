module

public import DepthReduction.Uniform.TerminalMergeReceiverPosition

/-! # A raw symbolic occurrence to its physical copy

The request is the original occurrence number. A prefix scan counts
earlier records of the same owner, and the full owner scan computes
the corresponding distinct receiver rank. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript Manuscript.Merge TerminalSeedSerialize
  ShorCRTBankRank ShorProductCoefficientStream ShorProductExtensionPacking

def occurrencePrefixLength : Query := .counter ⟨0,1,.set 0 .position⟩

@[no_expose] def sameOwnerBeforeMask : Query :=
  let raw := packedRequest 1 occurrencePrefixLength.outputDegree
  let earlier := packedOffset 1 occurrencePrefixLength.outputDegree
  eqQuery (.reindex (eventProbe 2) earlier) (.reindex (eventProbe 2) raw)

@[no_expose] def earlierOwnerCount : Query :=
  .pullbackAt 1 countOuter occurrencePrefixLength sameOwnerBeforeMask

theorem earlierOwnerCount_eval (events : List Event) (i : Fin events.length) :
    earlierOwnerCount.eval (eventTape events) i.val =
      (destinations (events.take i.val) events[i.val].1).length := by
  let t := eventTape events
  let d := occurrencePrefixLength.outputDegree
  let m := indexedOutput 1 ⟨occurrencePrefixLength, sameOwnerBeforeMask⟩ t i.val
  have hi : i.val < t.length := i.isLt.trans_le (eventTape_size events)
  have hb : i.val < (t.length+2)^1 := by simpa using hi.trans (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  have len : m.length = i.val := by
    change occurrencePrefixLength.eval t (i.val%(t.length+2)^1) = _
    rw [Nat.mod_eq_of_lt hb]
    change i.val%(t.length+2)^2 = i.val
    exact Nat.mod_eq_of_lt (hb.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  change countOuter.eval m 0 = _
  rw [countOuter_eval, hits, len]
  have filterEq : ((Finset.range i.val).filter fun j => m.read j) =
      ((List.range i.val).filter m.read).toFinset := by ext; simp
  rw [filterEq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have mask (j : ℕ) (hj : j < i.val) : m.read j = decide (events[j].1 = events[i.val].1) := by
    rw [Input.read, dite_eq_left (by rw [len]; exact hj)]
    let pos := addressOf t d i.val j
    have cap : j < (t.length+2)^d := by
      have hd : 1 ≤ d := by decide
      exact (hj.trans hb).trans_le (Nat.pow_le_pow_right (by omega) hd)
    have split := packedSplit_eval 1 d t i.val j hb cap
    change (sameOwnerBeforeMask.eval t (Query.requestAddress 1 d t.length i.val j)).testBit 0 = _
    rw [show Query.requestAddress 1 d t.length i.val j = pos by
      unfold Query.requestAddress
      rw [Nat.mod_eq_of_lt hb]
      rfl]
    change ((eqQuery (.reindex (eventProbe 2) (packedOffset 1 d))
      (.reindex (eventProbe 2) (packedRequest 1 d))).eval t pos).testBit 0 = _
    rw [eqQuery_eval]
    change (decide ((eventProbe 2).eval t ((packedOffset 1 d).eval t pos) =
      (eventProbe 2).eval t ((packedRequest 1 d).eval t pos))).toNat.testBit 0 = _
    rw [split.1, split.2, (eventProbe_eval events i).1,
      (eventProbe_eval events ⟨j,hj.trans i.isLt⟩).1]
    cases (decide (events[j].1 = events[i.val].1)) <;> rfl
  let pre := events.take i.val
  have preLen : pre.length = i.val := by simp [pre]
  have slots : (List.finRange i.val).map Fin.val = List.range i.val := by
    apply List.ext_getElem
    · simp
    · intro p hp hp'
      simp [List.finRange]
  have data : (List.finRange i.val).map (fun p => events[p.val]'(p.isLt.trans i.isLt)) = pre := by
    apply List.ext_getElem
    · simp [preLen]
    · intro p hp hp'
      simp [pre, List.finRange]
  have keep : ((List.range i.val).filter m.read).length =
      (pre.filter fun e => decide (e.1 = events[i.val].1)).length := by
    rw [← slots, ← data, List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro p _
    exact mask p.val p.isLt
  rw [keep]
  have same (es : List Event) (a : ℕ) :
      (es.filter (fun e => decide (e.1 = a))).length = (destinations es a).length := by
    unfold destinations
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases h : e.1 = a <;> simp [h, ih]
  exact same _ _

theorem destination_at_occurrence (events : List Event) (i : Fin events.length) :
    (destinations events events[i.val].1)[(destinations (events.take i.val) events[i.val].1).length]? =
      some events[i.val].2 := by
  let pre := events.take i.val
  let post := events.drop (i.val+1)
  let e := events[i.val]
  have shape : events = pre ++ e :: post := by
    have h := List.take_append_drop i.val events
    rw [List.drop_eq_getElem_cons i.isLt] at h
    exact h.symm
  change (destinations events e.1)[(destinations pre e.1).length]? = some e.2
  have full : destinations events e.1 = destinations pre e.1 ++ e.2 :: destinations post e.1 := by
    unfold destinations
    have eq := congrArg (List.filterMap (fun a : Event => if a.1 = e.1 then some a.2 else none)) shape
    simpa only [List.filterMap_append, List.filterMap_cons, ite_true] using eq
  rw [full, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]

@[no_expose] def receiverCopyAtOccurrence : Query :=
  .reindex (receiverCopyQuery 1) (packAddress 1 (eventProbe 2) earlierOwnerCount)

/-- The position request is indexed by the owner and the number of
earlier occurrences of that owner in the original event order. -/
theorem receiverCopyAtOccurrence_indexed (es : List Event) (i : Fin es.length) :
    receiverCopyAtOccurrence.eval (eventTape es) i.val =
      (receiverCopyQuery 1).eval (eventTape es) (addressOf (eventTape es) 1 es[i.val].1
        (destinations (es.take i.val) es[i.val].1).length) := by
  change (receiverCopyQuery 1).eval (eventTape es)
    ((packAddress 1 (eventProbe 2) earlierOwnerCount).eval (eventTape es) i.val) = _
  rw [packAddress_eval, (eventProbe_eval es i).1, earlierOwnerCount_eval es i]

/-- A receiver occurrence in the actual symbolic banks determines the
actual `Merge.copyPos` name. The input is the complete ordered event
stream and the request is its unfiltered occurrence index. -/
theorem receiverCopyAtOccurrence_position {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (w : Merge.PairRes c) (d : Merge.Receiver c)
    (i : Fin (symbolicEvents old (Merge.symBanks c)).length)
    (event : (symbolicEvents old (Merge.symBanks c))[i.val] = (ownerKey old w, receiverName old d)) :
    positionName old (Merge.copyPos w d) =
      some (receiverCopyAtOccurrence.eval (eventTape (symbolicEvents old (Merge.symBanks c))) i.val) := by
  let es := symbolicEvents old (Merge.symBanks c)
  let t := eventTape es
  have hit := destination_at_occurrence es i
  rw [event] at hit
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hit
  have bound : ownerKey old w < (t.length+2)^1 := by
    have b := (eventField_bound es es[i.val] (List.getElem_mem i.isLt)).1
    rw [event] at b
    change ownerKey old w ≤ t.length at b
    simp only [pow_one]
    omega
  rw [receiverCopyAtOccurrence_indexed es i, event]
  exact receiverCopyQuery_position old inj w d 1 bound ⟨_, hi⟩ hv


theorem receiverCopyAtOccurrence_workspace :
    ∃ C : ℕ, ∀ size, receiverCopyAtOccurrence.workspaceBits size ≤ C * Nat.clog 2 (size+2) :=
  ⟨_, receiverCopyAtOccurrence.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMergeReceiver
