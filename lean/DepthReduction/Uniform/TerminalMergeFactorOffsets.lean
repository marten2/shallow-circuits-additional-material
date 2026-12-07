module

public import DepthReduction.Uniform.TerminalMergeFactorSlot
public import DepthReduction.Uniform.TerminalMergeAllocationSum

/-! # Compute literal occurrence offsets from the nested bank stream -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank CircuitCode TerminalMergeBanks TerminalMergeSchedule TerminalSeedSerialize TerminalNameFlatten
  TerminalOrdinaryElimination TerminalNamedCut TerminalNameRank TerminalSerializedChain ShorProductCandidateTape ShorProductCoefficientStream
  ShorProductExtensionPacking ShorWideStream

def numberedBank (k : ℕ) (bank : Query) : Transducer :=
  reindexTape k (indexedBank bank.outputDegree) bank

theorem numberedBank_output (k : ℕ) (bank : Query) (rows : NamedBanks) (r b : ℕ)
    (room : r < ((nestedNameTape rows).length+2)^k) (which : bank.eval (nestedNameTape rows) r = b)
    (present : b < rows.length) :
    indexedOutput k (numberedBank k bank) (nestedNameTape rows) r = Input.ofList (putBank rows[b]) := by
  have fit : b < ((nestedNameTape rows).length+2)^bank.outputDegree := which ▸ bank.eval_lt _ _
  rw [numberedBank,reindexTape_output _ _ _ _ _ _ _ room fit which,
    indexedBank_output _ _ _ fit,List.getElem?_eq_getElem present,Option.map_some,Option.getD_some]

private def physicalBankNames (k : ℕ) (bank : Query) : Transducer :=
  indexedComp k flattenNameTape (indexedJoin k (indexedUnaryValue k (smallQuery 1)) (numberedBank k bank))

private def bankLiteralCount (k : ℕ) (bank : Query) : Query :=
  indexedTermCount k (physicalBankNames k bank)

private theorem bankLiteralCount_eval (k : ℕ) (bank : Query) (rows : NamedBanks) (r b : ℕ)
    (room : r < ((nestedNameTape rows).length+2)^k) (which : bank.eval (nestedNameTape rows) r = b)
    (present : b < rows.length) :
    (bankLiteralCount k bank).eval (nestedNameTape rows) r = rows[b].flatten.length := by
  change logicalWidthQuery.eval (indexedOutput k (physicalBankNames k bank) (nestedNameTape rows) r) 0 = _
  rw [physicalBankNames,indexedComp_output _ _ _ _ _ room,indexedJoin_output _ _ _ _ _ room,
    indexedUnaryValue_output _ _ _ _ room,smallQuery_eval,numberedBank_output k bank rows r b room which present,
    Input.append_ofList]
  have input : Input.ofList (putNat 1 ++ putBank rows[b]) = nestedNameTape [rows[b]] := by
    simp [nestedNameTape,putList]
  rw [input,flattenNameTape_run]
  simpa only [flatNames,List.flatMap_cons,List.flatMap_nil,List.append_nil,nameTape,putList] using
    readFirstUnary rows[b].flatten.length (rows[b].flatten.flatMap putNat)

@[no_expose] def termLiteralCount (k : ℕ) (bank term : Query) : Query :=
  indexedTermCount k (indexedVirtualTerm k (numberedBank k bank) term)

theorem termLiteralCount_eval (k : ℕ) (bank term : Query) (rows : NamedBanks) (r b j : ℕ)
    (room : r < ((nestedNameTape rows).length+2)^k) (which : bank.eval (nestedNameTape rows) r = b)
    (present : b < rows.length) (chosen : term.eval (nestedNameTape rows) r = j)
    (live : j < rows[b].length) :
    (termLiteralCount k bank term).eval (nestedNameTape rows) r = rows[b][j].length := by
  change logicalWidthQuery.eval (indexedOutput k (indexedVirtualTerm k (numberedBank k bank) term)
    (nestedNameTape rows) r) 0 = _
  rw [indexedVirtualTerm_output _ _ _ _ _ _ _ room (numberedBank_output k bank rows r b room which present)
    chosen live]
  exact unaryHeader_eval rows[b][j].length (rows[b][j].flatMap putNat)

/-- The global occurrence offset of an actual term is the sum of the
literal counts of every earlier bank and every earlier term in its bank. -/
@[no_expose] def termOccurrenceOffset (k : ℕ) (bank term : Query) : Query :=
  let d := term.outputDegree
  .arithAt .add
    (indexedAllocationSum k bank (bankLiteralCount (k+bank.outputDegree) (packedOffset k bank.outputDegree)))
    (indexedAllocationSum k term (termLiteralCount (k+d) (.reindex bank (packedRequest k d)) (packedOffset k d)))

theorem termOccurrenceOffset_eval (k : ℕ) (bank term : Query) (rows : NamedBanks) (r b j : ℕ)
    (room : r < ((nestedNameTape rows).length+2)^k) (which : bank.eval (nestedNameTape rows) r = b)
    (present : b < rows.length) (chosen : term.eval (nestedNameTape rows) r = j)
    (live : j < rows[b].length) :
    (termOccurrenceOffset k bank term).eval (nestedNameTape rows) r =
      ((rows.take b).flatMap List.flatten).length + (rows[b].take j).flatten.length := by
  let t := nestedNameTape rows
  let db := bank.outputDegree
  let dj := term.outputDegree
  have bScale : b < (t.length+2)^db := which ▸ bank.eval_lt t r
  have jScale : j < (t.length+2)^dj := chosen ▸ term.eval_lt t r
  have earlierBank (x : ℕ) (hx : x < b) :
      (bankLiteralCount (k+db) (packedOffset k db)).eval t (addressOf t db r x) =
        (rows[x]'(hx.trans present)).flatten.length := by
    have fit : addressOf t db r x < (t.length+2)^(k+db) := by
      have fitR : r < (t.length+2)^k := room
      simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt fitR] using
        Query.requestAddress_lt (degree := k) (request := r) (hx.trans bScale)
    exact bankLiteralCount_eval _ _ rows _ x fit (packedSplit_eval k db t r x room (hx.trans bScale)).2
      (hx.trans present)
  have earlierTerm (x : ℕ) (hx : x < j) :
      (termLiteralCount (k+dj) (.reindex bank (packedRequest k dj)) (packedOffset k dj)).eval t
        (addressOf t dj r x) = (rows[b][x]'(hx.trans live)).length := by
    have fit : addressOf t dj r x < (t.length+2)^(k+dj) := by
      have fitR : r < (t.length+2)^k := room
      simpa only [addressOf,Query.requestAddress,Nat.mod_eq_of_lt fitR] using
        Query.requestAddress_lt (degree := k) (request := r) (hx.trans jScale)
    obtain ⟨parent,slot⟩ := packedSplit_eval k dj t r x room (hx.trans jScale)
    apply termLiteralCount_eval _ _ _ rows _ b x fit _ present slot (hx.trans live)
    change bank.eval t ((packedRequest k dj).eval t (addressOf t dj r x)) = b
    rw [parent,which]
  have sumPrefix {A : Type} (ls : List A) (f : A → ℕ) (n : ℕ) (bounded : n ≤ ls.length) :
      ((ls.take n).map f).sum = ∑ i : Fin n, f (ls[i.val]'(i.isLt.trans_le bounded)) := by
    have index : (List.ofFn fun i : Fin n => f (ls[i.val]'(i.isLt.trans_le bounded))) = (ls.take n).map f := by
      apply List.ext_getElem (by simp [Nat.min_eq_left bounded])
      intro i _ _
      simp
    rw [← index,List.sum_ofFn]
  simp only [termOccurrenceOffset,Query.eval,Arith.eval]
  rw [indexedAllocationSum_eval _ _ _ _ _ room,indexedAllocationSum_eval _ _ _ _ _ room,which,chosen,
    List.length_flatMap,List.length_flatten,sumPrefix _ _ _ present.le,sumPrefix _ _ _ live.le,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · exact earlierBank i.val i.isLt
  · exact earlierTerm i.val i.isLt

end DepthReduction.Uniform.TerminalMergeReceiver
