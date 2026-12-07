module

public import DepthReduction.Uniform.TerminalMergeCopyPhysicalSlot

/-! # Enumerate exactly the copied families from source events

Each numeric owner is tested once in a bounded interval. A positive
owner is kept precisely when at least two distinct receivers occur.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge CircuitCode TerminalInput TerminalMergeRecords TerminalNameFlatten
  TerminalNamedCut TerminalNameRank TerminalSeedSerialize ShorProductCoefficientStream
  ShorProductExtensionPacking PairingQueries TerminalMergeSchedule TerminalSerializedChain
  TerminalOrdinaryElimination ShorWideStream ShorCRTBankRank TerminalMergeBanks

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def copyOwnerSearchCount : Query := .arithAt .add (.counter ⟨0,1,.set 0 .length⟩) (smallQuery 1)

private theorem copyOwnerSearchCount_eval (t : Input) (i : ℕ) :
    copyOwnerSearchCount.eval t i = t.length+1 := by
  change t.length % (t.length+2)^2 + (smallQuery 1).eval t i = _
  rw [Nat.mod_eq_of_lt (by nlinarith),smallQuery_eval]

private def copyOwnerMask : Query :=
  let loc := packedOffset 0 copyOwnerSearchCount.outputDegree
  andQuery (lessQuery (smallQuery 0) loc)
    (lessQuery (smallQuery 1) (.reindex (receiverCountQuery 1) loc))

def encoderOwnerValues (events : List Event) : List ℕ :=
  (List.range ((eventTape events).length+1)).filter (fun a =>
    decide (0 < a ∧ 1 < (destinations events a).dedup.length))

@[no_expose] def encoderOwnerTape : Transducer :=
  emittedRowsNames 0 copyOwnerSearchCount copyOwnerMask (packedOffset 0 copyOwnerSearchCount.outputDegree)

set_option maxHeartbeats 450000 in
theorem encoderOwnerTape_output (events : List Event) :
    encoderOwnerTape.output (eventTape events) = nameTape (encoderOwnerValues events) := by
  let t := eventTape events
  let count := copyOwnerSearchCount
  let d := count.outputDegree
  let value := packedOffset 0 d
  let n := t.length+1
  let keep := fun a => decide (0 < a ∧ 1 < (destinations events a).dedup.length)
  have size := copyOwnerSearchCount_eval t 0
  have off (a : ℕ) (inside : a < n) :
      value.eval t (addressOf t d 0 a) = a := by
    have room := inside.trans (size ▸ count.eval_lt t 0)
    exact (packedSplit_eval 0 d t 0 a (by simp) room).2
  have tested (a : ℕ) (inside : a < n) :
      copyOwnerMask.eval t (addressOf t d 0 a) = (keep a).toNat := by
    let pos := addressOf t d 0 a
    have positive : (lessQuery (smallQuery 0) value).eval t pos = (decide (0 < a)).toNat := by
      rw [lessQuery_eval,smallQuery_eval,off a inside]
    have counted : (lessQuery (smallQuery 1) (.reindex (receiverCountQuery 1) value)).eval t pos =
        (decide (1 < (destinations events a).dedup.length)).toNat := by
      rw [lessQuery_eval,smallQuery_eval]
      change (decide (1 < (receiverCountQuery 1).eval t (value.eval t pos))).toNat = _
      have aBound : a < ((eventTape events).length+2)^1 := by
        rw [pow_one]
        change a < t.length+2
        exact inside.trans (by change t.length+1 < t.length+2; omega)
      rw [off a inside,receiverCountQuery_eval 1 events a aBound]
    change (andQuery (lessQuery (smallQuery 0) value)
      (lessQuery (smallQuery 1) (.reindex (receiverCountQuery 1) value))).eval t pos = _
    rw [andQuery_eval positive counted]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp [keep]
  have bounded (a : ℕ) (ha : a < count.eval t 0) :
      copyOwnerMask.eval t (addressOf t d 0 a) ≤ 1 := by
    rw [size] at ha
    rw [tested a ha]
    exact Bool.toNat_le _
  let mask := indexedOutput 0 ⟨count,copyOwnerMask⟩ t 0
  have maskLength : mask.length = n := by
    change count.eval t 0 = _
    exact size
  have read (a : ℕ) (ha : a < n) : mask.read a = keep a := by
    rw [Input.read,dite_eq_left (maskLength.symm ▸ ha)]
    change (copyOwnerMask.eval t (Query.requestAddress 0 d t.length 0 a)).testBit 0 = _
    rw [show Query.requestAddress 0 d t.length 0 a = addressOf t d 0 a by
      simp [Query.requestAddress,addressOf],tested a ha]
    have bit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
    exact bit _
  have choose : selected mask mask.length = (List.range n).filter keep := by
    unfold selected
    rw [maskLength]
    apply List.filter_congr
    intro a ha
    exact read a (List.mem_range.mp ha)
  have out := emittedRowsNames_output 0 count copyOwnerMask value t 0 (by simp) bounded
  change indexedOutput 0 encoderOwnerTape t 0 =
    Input.ofList (putTerm ((selected mask mask.length).map fun a => value.eval t (addressOf t d 0 a))) at out
  rw [show indexedOutput 0 encoderOwnerTape t 0 = encoderOwnerTape.output t by
    simp only [indexedOutput, Transducer.output, Query.requestAddress, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]] at out
  rw [out,choose]
  apply congrArg (Input.ofList ∘ putTerm)
  conv_rhs => rw [show (encoderOwnerValues events) = ((List.range n).filter keep).map id by
    simp [encoderOwnerValues,n,t,keep]]
  apply List.map_congr_left
  intro a ha
  exact off a (List.mem_range.mp (List.mem_of_mem_filter ha))

theorem encoderOwnerValues_copied {c : ActiveChain} {bs : List (Poly (Merge.Sym c))}
    (h : List.Forall₂ List.Perm bs (symBanks c)) (old : c.Register → ℕ) (inj : Function.Injective old)
    (a : ℕ) :
    a ∈ encoderOwnerValues (factorEvents old bs) ↔ ∃ w : Copied c, a = factorPairName old w.val + 1 := by
  let es := factorEvents old bs
  have entry (q : ℕ) (found : 0 < (destinations es q).dedup.length) : ∃ e ∈ es, e.1 = q := by
    let d := (destinations es q).dedup[0]
    have hit : d ∈ destinations es q := List.mem_dedup.mp (List.getElem_mem found)
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hit
    refine ⟨e,he,?_⟩
    by_contra miss
    simp [miss] at eq
  have count (w : PairRes c) :
      (destinations es (factorPairName old w+1)).dedup.length = (receivers c w).length := by
    rw [factorDestinations_dedup old inj bs,List.length_map,(orderedReceivers_perm h w).length_eq]
  simp only [encoderOwnerValues,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,positive,two⟩
    obtain ⟨e,he,eq⟩ := entry a ((show 0 < 1 by decide).trans two)
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
    cases s with
    | recv w d =>
      simp [factorEvent,factorSymbolicName] at eq
      have many : 1 < (receivers c w).length := by
        rw [← count,eq]
        exact two
      exact ⟨⟨w,by change 0 < (receivers c w).length-1; omega⟩,eq.symm⟩
    | _ => simp [factorEvent,factorSymbolicName] at eq; omega
  · rintro ⟨w,rfl⟩
    have many : 1 < (destinations es (factorPairName old w.val+1)).dedup.length := by
      rw [count]
      have positive := w.property
      change 0 < (receivers c w.val).length-1 at positive
      omega
    obtain ⟨e,he,eq⟩ := entry (factorPairName old w.val+1) (by omega)
    have bound := (eventField_bound es e he).1
    rw [eq] at bound
    exact ⟨Nat.lt_succ_of_le bound,Nat.succ_pos _,many⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
