module

public import DepthReduction.Uniform.TerminalMergeBankIndexed
public import DepthReduction.Uniform.TerminalOrdinaryRetirement

/-! # Select the first-stage retirement bank by pair number

Both base and switched arms read the actual D₁ monomial rows and
retirement predicates. Their request is the indexed pair ordinal;
the original source records remain on the read-only tape.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalNameFlatten TerminalMergeRecords
  TerminalMergeReceiver TerminalMergeBanks TerminalSeedSerialize TerminalOrdinaryElimination
  TerminalNamedCut SerializedSeedNames ShorProductCoefficientStream ShorProductExtensionPacking ShorWideStream

def indexedFirstBaseCount (bound k : ℕ) : Query :=
  .arithAt .mul (.arithAt .mul (.arithAt .mul
    (bankSizeQuery k (positionQuery k)) (slotModulus bound)) (smallQuery (bound+1)))
    (slotModulus bound)

def indexedFirstSwitchCount (bound k : ℕ) : Query :=
  .arithAt .mul (.arithAt .mul (indexedFirstBaseCount bound k) (smallQuery (bound+1))) (smallQuery 2)

def indexedFirstCount (bound k : ℕ) (switched : Bool) : Query :=
  if switched then indexedFirstSwitchCount bound k else indexedFirstBaseCount bound k

def indexedFirstSlots (bound k : ℕ) (r : Ret) (switched : Bool) : TermQuery :=
  let d := (indexedFirstCount bound k switched).outputDegree
  let j := packedRequest k d
  let slot := packedOffset k d
  if switched then guardedSwitchQuery bound (k+d) r j slot
  else guardedBaseQuery bound (k+d) r j slot

def indexedFirstRetirementArm (bound k : ℕ) (r : Ret) (switched : Bool) : Transducer :=
  indexedCandidateBank k (indexedFirstCount bound k switched) (indexedFirstSlots bound k r switched)

noncomputable def indexedFirstSpec (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (switched : Bool) : Poly (Sym c) :=
  if switched then switchBankSpec c J r bound else baseBankSpec c J r bound

private theorem firstBase_atSlot (bound degree : ℕ) (pair slot : Query) (r : Ret)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts) (J : Fin (nPairs c))
    (t : Input) (idx s : ℕ) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : idx < (t.length+2)^degree) (jVal : pair.eval t idx = J.val) (sVal : slot.eval t idx = s) :
    (guardedBaseQuery bound degree r pair slot).Matches t idx (symbolicName (fun a => name a.val))
      (slotSpec c J r bound s) := by
  unfold slotSpec
  apply guardedBaseQuery_matches bound degree pair slot r c name inj cuts hd hro table J t idx
    _ _ _ _ raw fit jVal
  · rw [sVal,slotIndex_decode]
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem indexedFirstRetirementArm_output (bound k : ℕ) (r : Ret) (switched : Bool)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name) (cuts : List (List ℕ))
    (hd : IsHD c) (hro : NoReadOnly c) (table : CutTable c name cuts) (J : Fin (nPairs c))
    (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k) :
    indexedOutput k (indexedFirstRetirementArm bound k r switched) t J.val =
      Input.ofList (putBank ((indexedFirstSpec c J r bound switched).map
        (List.map (symbolicName (fun a => name a.val))))) := by
  let count := indexedFirstCount bound k switched
  let d := count.outputDegree
  let base := (pairData c J).D1.length * 2^bound * (bound+1) * 2^bound
  let slots := if switched then base*(bound+1)*2 else base
  let spec := if switched then indexedSwitchSpec c J r bound else slotSpec c J r bound
  have sourceCount := bankSizeQuery_eval k (positionQuery k) c name cuts hd hro J t J.val raw fit
    (positionQuery_eval _ _ _ fit)
  have baseCount : (indexedFirstBaseCount bound k).eval t J.val = base := by
    simp only [indexedFirstBaseCount,Query.eval,Arith.eval,sourceCount,slotModulus_eval,smallQuery_eval,base]
  have countVal : count.eval t J.val = slots := by
    cases switched <;> simp only [count,indexedFirstCount,indexedFirstSwitchCount,Query.eval,Arith.eval,
      smallQuery_eval,slots,baseCount,Bool.false_eq_true,ite_false,ite_true]
  have validSpec : indexedFirstSpec c J r bound switched = (List.range slots).filterMap spec := by
    cases switched <;> rfl
  rw [validSpec]
  apply indexedCandidateBank_output _ _ _ _ _ slots fit _ _ countVal
  intro s hs
  let idx := addressOf t d J.val s
  have small : s < (t.length+2)^d := hs.trans (countVal ▸ count.eval_lt t J.val)
  have ival : idx < (t.length+2)^(k+d) := by
    simpa only [idx,addressOf,Query.requestAddress,Nat.mod_eq_of_lt fit] using
      Query.requestAddress_lt (degree := k) (request := J.val) small
  obtain ⟨jVal,sVal⟩ := packedSplit_eval k d t J.val s fit small
  cases switched
  · exact firstBase_atSlot bound (k+d) (packedRequest k d) (packedOffset k d) r c name inj cuts hd hro
      table J t idx s raw ival jVal sVal
  · exact indexedSwitchQuery_matches bound (k+d) (packedRequest k d) (packedOffset k d) r c name inj cuts
      hd hro table J t idx s raw ival jVal sVal

/-- Query an entire arm directly on the ordinary source. Compare its
runtime pair address on the input and on the emitted elimination tape. -/
def ordinaryIndexedFirstRetirementArm (bound k : ℕ) (r : Ret) (switched : Bool) : Transducer :=
  indexedPrecompose k (indexedFirstRetirementArm bound k r switched) ordinaryEliminatedRaw

theorem ordinaryIndexedFirstRetirementArm_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (bound k : ℕ) (r : Ret) (switched : Bool)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (room : J.val < ((encode p).bits.length+2)^k)
    (virtualRoom : J.val < ((ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)).length+2)^k) :
    indexedOutput k (ordinaryIndexedFirstRetirementArm bound k r switched)
      (Input.ofList (encode p).bits) J.val =
      Input.ofList (putBank ((indexedFirstSpec _ J r bound switched).map
        (List.map (symbolicName (fun a => eliminatedName wireName a.val))))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  rw [ordinaryIndexedFirstRetirementArm,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact indexedFirstRetirementArm_output bound k r switched c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (orderedEliminated_isHD p ordinary) (orderedEliminated_noReadOnly p)
    (emittedEliminatedCuts_valid p ordinary) J t frame virtualRoom

end DepthReduction.Uniform.TerminalMergeSchedule
