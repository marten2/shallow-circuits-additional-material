module

public import DepthReduction.Uniform.TerminalMergeReceiverOrder
public import DepthReduction.Uniform.TerminalMergeReceiverOccurrence

/-! # Enumerating the head and its destination copies

The family starts with the head even when no destination reads the
record. Each later slot is the corresponding numbered destination
copy. -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Manuscript Manuscript.Merge TerminalSeedSerialize
  ShorProductCoefficientStream

@[no_expose] def copyFamilyCount (degree : ℕ) : Query :=
  .arithAt .add (smallQuery 1) (.arithAt .sub (receiverCountQuery degree) (smallQuery 1))

@[no_expose] def copyFamilyName (degree : ℕ) : Query :=
  let owner := .arithAt .sub (packedRequest degree 1) (smallQuery 1)
  let i := packedOffset degree 1
  chooseQuery (eqQuery i (smallQuery 0)) (pairQuery (smallQuery 1) owner)
    (pairQuery (smallQuery 2) (pairQuery owner (.arithAt .sub i (smallQuery 1))))

theorem copyFamilyCount_eval (degree : ℕ) (events : List Event) (owner : ℕ)
    (bound : owner < ((eventTape events).length+2)^degree) :
    (copyFamilyCount degree).eval (eventTape events) owner =
      1 + ((destinations events owner).dedup.length - 1) := by
  simp [copyFamilyCount, Query.eval, Arith.eval, receiverCountQuery_eval degree events owner bound]

theorem copyFamilyName_eval (degree : ℕ) (t : Input) (owner i : ℕ)
    (ownerBound : owner < (t.length+2)^degree) (indexBound : i < (t.length+2)^1) :
    (copyFamilyName degree).eval t (addressOf t 1 owner i) =
      if i = 0 then Nat.pair 1 (owner-1) else Nat.pair 2 (Nat.pair (owner-1) (i-1)) := by
  let p := addressOf t 1 owner i
  let key := packedRequest degree 1
  let slot := packedOffset degree 1
  let w := Query.arithAt .sub key (smallQuery 1)
  have ⟨readKey, readSlot⟩ := packedSplit_eval degree 1 t owner i ownerBound indexBound
  have kw : w.eval t p = owner-1 := by
    change key.eval t p - (smallQuery 1).eval t p = _
    rw [smallQuery_eval, readKey]
  have flag : (eqQuery slot (smallQuery 0)).eval t p = (decide (i = 0)).toNat := by
    rw [eqQuery_eval, readSlot, smallQuery_eval]
  change (chooseQuery (eqQuery slot (smallQuery 0)) (pairQuery (smallQuery 1) w)
    (pairQuery (smallQuery 2) (pairQuery w (.arithAt .sub slot (smallQuery 1))))).eval t p = _
  rw [chooseQuery_eval _ _ _ _ _ (by rw [flag]; exact Bool.toNat_le _), flag]
  have si : slot.eval t p = i := readSlot
  by_cases h : i = 0 <;> simp [h, pairQuery_eval, kw, Query.eval, Arith.eval, si]

/-- The number of single-literal records emitted for Sym.all, computed
from the same occurrence stream as its individual destination reads. -/
theorem copyFamilyCount_merge {c : ActiveChain} (old : c.Register → ℕ)
    (inj : Function.Injective old) (w : Merge.PairRes c) (degree : ℕ)
    (bound : ownerKey old w < ((eventTape (symbolicEvents old (Merge.symBanks c))).length+2)^degree) :
    (copyFamilyCount degree).eval (eventTape (symbolicEvents old (Merge.symBanks c))) (ownerKey old w) =
      (Merge.copyWires w).length := by
  rw [copyFamilyCount_eval _ _ _ bound, destinations_mergeReceivers old inj, List.length_map]
  simp [Merge.copyWires, Nat.add_comm]

theorem copyFamilyName_merge {c : ActiveChain} (old : c.Register → ℕ) (w : Merge.PairRes c)
    (degree : ℕ) (i : Fin (Merge.copyWires w).length)
    (bound : ownerKey old w < ((eventTape (symbolicEvents old (Merge.symBanks c))).length+2)^degree)
    (fits : i.val < ((eventTape (symbolicEvents old (Merge.symBanks c))).length+2)^1) :
    positionName old (Merge.copyWires w)[i.val] =
      some ((copyFamilyName degree).eval (eventTape (symbolicEvents old (Merge.symBanks c)))
        (addressOf (eventTape (symbolicEvents old (Merge.symBanks c))) 1 (ownerKey old w) i.val)) := by
  rw [copyFamilyName_eval _ _ _ _ bound fits, ownerKey, Nat.add_sub_cancel]
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => rfl
  | succ i =>
    have inside : i < ((receivers c w).length-1) := by simpa [Merge.copyWires] using hi
    simp [Merge.copyWires, Merge.copyAt, positionName, List.finRange, List.getElem_ofFn]

end DepthReduction.Uniform.TerminalMergeReceiver
