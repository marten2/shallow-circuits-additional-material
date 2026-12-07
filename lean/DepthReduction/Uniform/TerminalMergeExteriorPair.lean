module

public import DepthReduction.Uniform.TerminalMergeExteriorFresh

public import DepthReduction.Uniform.TerminalMergeRetiredWidth
/-! # Source-derived pair and incoming-rank records for exterior gates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalSeedSerialize
  TerminalNameFlatten TerminalMergeBanks PairingQueries ShorProductCoefficientStream ShorProductExtensionPacking

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The scan runs over every pair and incoming active rank. The pair
membership bit excludes candidates outside that pair's actual domain. -/
@[no_expose] def exteriorPairCount : Query :=
  .arithAt .mul (.reindex mergePairCount (smallQuery 0)) (.reindex exteriorOldCount (smallQuery 0))

theorem exteriorPairCount_eval (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (r : ℕ) :
    exteriorPairCount.eval (mergeTape cuts (encodedBanks c name)) r =
      nPairs c * (activeNames c).length := by
  simp only [exteriorPairCount,Query.eval,Arith.eval,smallQuery_eval]
  rw [exteriorOldCount_eval c name inj cuts,mergePairCount_eval]
  simp only [encodedBanks,List.length_map,nPairs]

@[no_expose] def exteriorSlotPair (slot : Query) : Query :=
  .arithAt .div slot (.reindex exteriorOldCount (smallQuery 0))

@[no_expose] def exteriorSlotOld (slot : Query) : Query :=
  .arithAt .mod slot (.reindex exteriorOldCount (smallQuery 0))

@[no_expose] def exteriorSlotWire (k : ℕ) (slot : Query) : Query :=
  compactRankNameQuery k exteriorOldNames (exteriorSlotOld slot)

/-- Decode one pair/old-rank record. This proves the source name lookup
from the raw tape, including the actual incoming allocation order. -/
theorem exteriorSlot_eval (k : ℕ) (slot : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (r : ℕ)
    (room : r < ((mergeTape cuts (encodedBanks c name)).length+2)^k)
    (J : Fin (nPairs c)) (a : Fin (activeNames c).length)
    (loc : slot.eval (mergeTape cuts (encodedBanks c name)) r = J.val*(activeNames c).length+a.val) :
    let t := mergeTape cuts (encodedBanks c name)
    (exteriorSlotPair slot).eval t r = J.val ∧
      (exteriorSlotOld slot).eval t r = a.val ∧
      (exteriorSlotWire k slot).eval t r = name ((activeDepthLayout c).symm a).val := by
  let t := mergeTape cuts (encodedBanks c name)
  have width : (.reindex exteriorOldCount (smallQuery 0) : Query).eval t r = (activeNames c).length := by
    change exteriorOldCount.eval t ((smallQuery 0).eval t r) = _
    rw [smallQuery_eval,exteriorOldCount_eval c name inj cuts]
  have size : 0 < (activeNames c).length := Nat.zero_lt_of_lt a.isLt
  have jVal : (exteriorSlotPair slot).eval t r = J.val := by
    change slot.eval t r / (.reindex exteriorOldCount (smallQuery 0) : Query).eval t r = J.val
    rw [loc,width,Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_div_left _ _ size,Nat.div_eq_of_lt a.isLt,
      Nat.zero_add]
  have aVal : (exteriorSlotOld slot).eval t r = a.val := by
    change slot.eval t r % (.reindex exteriorOldCount (smallQuery 0) : Query).eval t r = a.val
    rw [loc,width,Nat.mul_comm J.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  exact ⟨jVal,aVal,compactRankOldName_eval k (exteriorSlotOld slot) c name inj cuts r room a aVal⟩

@[no_expose] def exteriorPairAdmitted (pair wire : Query) : Query :=
  .reindex inPairQuery (clockWireAddress pair wire)

theorem exteriorPairAdmitted_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : c.Register) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val) :
    (exteriorPairAdmitted pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      (inPair c J.val a.val).toNat := by
  rw [exteriorPairAdmitted,Query.eval,clockWireAddress_eval,pVal,wVal]
  exact inPairQuery_encoded c name inj cuts table J a

private theorem factorDataHead (c : ActiveChain) (old : c.Register → ℕ)
    (J : Fin (nPairs c)) (a : ActiveY c J) :
    factorSymbolicName old (dataPosN c J J.isLt a) = factorPositionCode old (dataPos J a) := by
  rcases J with ⟨j,hj⟩
  cases j with
  | zero => rfl
  | succ j =>
    unfold dataPos
    simp only [dataPosN]
    split <;> rfl

/-- The Bell data descriptor uses the previous pair's `W₂` only on a
true two-sided route. The source query needs no table of predecessor wires. -/
theorem exteriorDataCode_eval (pair wire : Query) (c : ActiveChain) (name : c.Name → ℕ)
    (inj : Function.Injective name) (cuts : List (List ℕ)) (table : CutTable c name cuts)
    (J : Fin (nPairs c)) (a : ActiveY c J) (i : ℕ)
    (pVal : pair.eval (mergeTape cuts (encodedBanks c name)) i = J.val)
    (wVal : wire.eval (mergeTape cuts (encodedBanks c name)) i = name a.val.val) :
    (dataPositionQuery pair wire).eval (mergeTape cuts (encodedBanks c name)) i =
      factorPositionCode (fun x : c.Register => name x.val) (dataPos J a) := by
  rw [dataPositionQuery_eval c name inj cuts table J a pair wire _ i rfl pVal wVal]
  exact factorDataHead c _ J a

end

end DepthReduction.Uniform.TerminalMergeReceiver
