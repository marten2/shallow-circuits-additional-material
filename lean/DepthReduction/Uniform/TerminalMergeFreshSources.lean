module

public import DepthReduction.Uniform.TerminalMergeRecursiveCutsEmit

/-! # Read the merge allocation's active-name fields

A bounded scan filters the literal stream by its arithmetic position
tags. It keeps its actual output order, including repeated literals.
Distinct-tag counts then give the size of the corresponding active
position sets.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Manuscript TerminalSeedSerialize TerminalMergeRecords TerminalNameFlatten
  TerminalNameRank TerminalNamedCut TerminalSerializedChain TerminalMergeSchedule
  TerminalOrdinaryElimination ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries CircuitCode ShorCRTBankRank

def mergeNameCount (banks : Transducer) : Query :=
  queryThrough logicalWidthQuery (flattenNameTape.comp banks)

theorem mergeNameCount_eval (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) (i : ℕ) :
    (mergeNameCount banks).eval t i = (flatNames values).length := by
  change logicalWidthQuery.eval ((flattenNameTape.comp banks).output t) i = _
  rw [Transducer.comp_output, exactBanks, flattenNameTape_run]
  have ignore : logicalWidthQuery.eval (nameTape (flatNames values)) i =
      logicalWidthQuery.eval (nameTape (flatNames values)) 0 := rfl
  rw [ignore]
  exact readFirstUnary _ _

def mergeNameAt (k : ℕ) (banks : Transducer) : Query :=
  .reindex (queryThrough ordinalField (flattenNameTape.comp banks))
    (.arithAt .add (packedOffset k (mergeNameCount banks).outputDegree) (smallQuery 1))

theorem mergeNameAt_eval (k : ℕ) (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) (r j : ℕ)
    (request : r < (t.length+2)^k) (inside : j < (flatNames values).length) :
    (mergeNameAt k banks).eval t (addressOf t (mergeNameCount banks).outputDegree r j) =
      (flatNames values)[j] := by
  let cnt := mergeNameCount banks
  let d := cnt.outputDegree
  have size : j < (t.length+2)^d := by
    have bound := cnt.eval_lt t r
    rw [mergeNameCount_eval banks t values exactBanks] at bound
    exact inside.trans bound
  change ordinalField.eval ((flattenNameTape.comp banks).output t)
    ((packedOffset k d).eval t (addressOf t d r j) + (smallQuery 1).eval t (addressOf t d r j)) = _
  rw [Transducer.comp_output, exactBanks, flattenNameTape_run,
    (packedSplit_eval k d t r j request size).2, smallQuery_eval]
  let names := flatNames values
  let fields := names.length :: names
  let loc : Fin fields.length := ⟨j+1, by simpa [fields, names] using Nat.add_lt_add_right inside 1⟩
  change ordinalField.eval (Input.ofList (fields.flatMap putNat)) loc.val = _
  rw [ordinalField_eval]
  rfl

/-- One addressed, filtered list of merge names. -/
def mergeFilteredNames (k : ℕ) (banks : Transducer) (mask : Query) : Transducer :=
  emittedRowsNames k (mergeNameCount banks) mask (mergeNameAt k banks)

theorem mergeFilteredNames_output (k : ℕ) (banks : Transducer) (t : Input)
    (values : NamedBanks) (exactBanks : banks.output t = nestedNameTape values)
    (r : ℕ) (request : r < (t.length+2)^k) (mask : Query) (keep : ℕ → Bool)
    (maskExact : ∀ j (hj : j < (flatNames values).length),
      mask.eval t (addressOf t (mergeNameCount banks).outputDegree r j) =
        (keep (flatNames values)[j]).toNat) :
    indexedOutput k (mergeFilteredNames k banks mask) t r =
      nameTape ((flatNames values).filter keep) := by
  let names := flatNames values
  let cnt := mergeNameCount banks
  let d := cnt.outputDegree
  let v := indexedOutput k ⟨cnt,mask⟩ t r
  have count : cnt.eval t r = names.length := mergeNameCount_eval banks t values exactBanks r
  have len : v.length = names.length := by
    change cnt.eval t (r%(t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt request, count]
  have bounded (j : ℕ) (hj : j < cnt.eval t r) :
      mask.eval t (addressOf t d r j) ≤ 1 := by
    rw [count] at hj
    rw [maskExact j hj]
    exact Bool.toNat_le _
  rw [mergeFilteredNames, emittedRowsNames_output k cnt mask (mergeNameAt k banks) t r request bounded]
  change Input.ofList (putTerm ((selected v v.length).map fun j =>
    (mergeNameAt k banks).eval t (addressOf t d r j))) = _
  have read (j : ℕ) (hj : j < names.length) : v.read j = keep names[j] := by
    have inV : j < v.length := len.symm ▸ hj
    rw [Input.read, dite_eq_left inV]
    change (mask.eval t (Query.requestAddress k d t.length r j)).testBit 0 = _
    rw [show Query.requestAddress k d t.length r j = addressOf t d r j by
      simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt request], maskExact j hj]
    cases keep names[j] <;> rfl
  let field := fun j => (mergeNameAt k banks).eval t (addressOf t d r j)
  have ordered : (List.range names.length).map field = names := by
    apply List.ext_getElem (by simp)
    intro j hi hj
    simpa only [List.getElem_map, List.getElem_range, field] using
      mergeNameAt_eval k banks t values exactBanks r j request hj
  have filtered : selected v v.length = (List.range names.length).filter (keep ∘ field) := by
    unfold selected
    rw [len]
    apply List.filter_congr
    intro j hj
    have loc : j < names.length := List.mem_range.mp hj
    rw [read j loc]
    change keep names[j] = keep ((mergeNameAt k banks).eval t (addressOf t d r j))
    rw [mergeNameAt_eval k banks t values exactBanks r j request loc]
  rw [filtered, ← List.filter_map, ordered]
  rfl

def mergeTagMask (fresh : Bool) (tag : ℕ) (k : ℕ) (banks : Transducer) : Query :=
  if fresh then lessQuery (smallQuery 0) (firstAt (mergeNameAt k banks))
  else eqQuery (firstAt (mergeNameAt k banks)) (smallQuery tag)

def hasMergeTag (fresh : Bool) (tag a : ℕ) : Bool :=
  if fresh then decide (0 < (Nat.unpair a).1) else decide ((Nat.unpair a).1 = tag)

theorem mergeTagMask_eval (fresh : Bool) (tag k : ℕ) (banks : Transducer) (t : Input)
    (i : ℕ) : (mergeTagMask fresh tag k banks).eval t i =
      (hasMergeTag fresh tag ((mergeNameAt k banks).eval t i)).toNat := by
  cases fresh
  · simp [mergeTagMask, eqQuery_eval, firstAt_eval, smallQuery_eval, hasMergeTag]
  · simp [mergeTagMask, lessQuery_eval, firstAt_eval, smallQuery_eval, hasMergeTag]

def mergeTagNames (fresh : Bool) (tag : ℕ) (banks : Transducer) : Transducer :=
  mergeFilteredNames 0 banks (mergeTagMask fresh tag 0 banks)

theorem mergeTagNames_output (fresh : Bool) (tag : ℕ) (banks : Transducer)
    (t : Input) (values : NamedBanks) (exactBanks : banks.output t = nestedNameTape values) :
    (mergeTagNames fresh tag banks).output t =
      nameTape ((flatNames values).filter (hasMergeTag fresh tag)) := by
  have h := mergeFilteredNames_output 0 banks t values exactBanks 0 (by simp)
    (mergeTagMask fresh tag 0 banks) (hasMergeTag fresh tag) (fun j hj => by
      rw [mergeTagMask_eval, mergeNameAt_eval 0 banks t values exactBanks 0 j (by simp) hj])
  simpa only [indexedOutput, Transducer.output, Query.requestAddress, Nat.zero_mod, Nat.zero_mul,
    Nat.zero_add, mergeTagNames] using h

def mergeTagCount (fresh : Bool) (tag : ℕ) (banks : Transducer) : Query :=
  queryThrough nameCountQuery (mergeTagNames fresh tag banks)

theorem mergeTagCount_eval (fresh : Bool) (tag : ℕ) (banks : Transducer)
    (t : Input) (values : NamedBanks) (exactBanks : banks.output t = nestedNameTape values) :
    (mergeTagCount fresh tag banks).eval t 0 =
      ((flatNames values).filter (hasMergeTag fresh tag)).dedup.length := by
  change nameCountQuery.eval ((mergeTagNames fresh tag banks).output t) 0 = _
  rw [mergeTagNames_output fresh tag banks t values exactBanks, nameCountQuery_eval]

/-- The old slot is live exactly when its arithmetic old-position name
occurs in the emitted banks. -/
def oldMergeSlotMask (k : ℕ) (banks : Transducer) : Query :=
  lessQuery (smallQuery 0) (emittedRowsCount k (mergeNameCount banks)
    (eqQuery (mergeNameAt k banks)
      (pairQuery (smallQuery 0) (packedRequest k (mergeNameCount banks).outputDegree))))

theorem oldMergeSlotMask_eval (k : ℕ) (banks : Transducer) (t : Input) (values : NamedBanks)
    (exactBanks : banks.output t = nestedNameTape values) (r : ℕ)
    (request : r < (t.length+2)^k) :
    (oldMergeSlotMask k banks).eval t r = (decide (Nat.pair 0 r ∈ flatNames values)).toNat := by
  let cnt := mergeNameCount banks
  let names := flatNames values
  let test := eqQuery (mergeNameAt k banks)
        (pairQuery (smallQuery 0) (packedRequest k cnt.outputDegree))
  let v := indexedOutput k ⟨cnt, test⟩ t r
  have len : v.length = names.length := by
    change cnt.eval t (r % (t.length+2)^k) = _
    rw [Nat.mod_eq_of_lt request, mergeNameCount_eval banks t values exactBanks r]
  have read (j : ℕ) (hj : j < names.length) : v.read j = decide (names[j] = Nat.pair 0 r) := by
    have fit : j < (t.length+2)^cnt.outputDegree := by
      have bound := cnt.eval_lt t r
      rw [mergeNameCount_eval banks t values exactBanks r] at bound
      exact hj.trans bound
    have inside : j < v.length := len.symm ▸ hj
    rw [Input.read, dite_eq_left inside]
    change (test.eval t (Query.requestAddress k cnt.outputDegree t.length r j)).testBit 0 = _
    rw [show Query.requestAddress k cnt.outputDegree t.length r j =
      addressOf t cnt.outputDegree r j by
        simp [Query.requestAddress, addressOf, Nat.mod_eq_of_lt request]]
    unfold test
    rw [eqQuery_eval, mergeNameAt_eval k banks t values exactBanks r j request hj,
      pairQuery_eval, smallQuery_eval, (packedSplit_eval k cnt.outputDegree t r j request fit).1]
    change ((decide (names[j] = Nat.pair 0 r)).toNat).testBit 0 = decide (names[j] = Nat.pair 0 r)
    cases decide (names[j] = Nat.pair 0 r) <;> rfl
  rw [oldMergeSlotMask, lessQuery_eval, smallQuery_eval]
  change (decide (0 < countOuter.eval v 0)).toNat = _
  rw [countOuter_eval, hits]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.card_pos, Finset.nonempty_def, Finset.mem_filter, Finset.mem_range, len]
  constructor
  · rintro ⟨j, hj, hv⟩
    rw [read j hj, decide_eq_true_eq] at hv
    exact hv ▸ List.getElem_mem hj
  · intro has
    obtain ⟨j, hj, hv⟩ := List.mem_iff_getElem.mp has
    exact ⟨j, hj, (read j hj).trans (decide_eq_true hv)⟩

end DepthReduction.Uniform.TerminalMergeReceiver
