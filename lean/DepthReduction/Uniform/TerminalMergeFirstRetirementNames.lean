module

public import DepthReduction.Uniform.TerminalMergeSecondNameAgreement
public import DepthReduction.Uniform.TerminalOrdinaryRetirementWriter

/-! # The first-stage retirement writer in the shared factor name chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination SerializedSeedNames
  ShorProductExtensionPacking

noncomputable section

private theorem recvOr_not_inner (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (w : PairWire (pairData c J)) (h : w.isInner = false) (data : w.isData = false) :
    innerNamedWire (recvOr c J d w) = false := by
  have split : (pairData c J).dataSplit w = .inr ⟨w,data⟩ := by
    apply ((pairData c J).dataSplit).symm.injective
    simp only [Equiv.symm_apply_apply]
    rfl
  unfold recvOr
  split
  · exact h
  · rw [pairPos,split]
    exact h

private theorem coord_recv_not_inner (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (m : (pairData c J).T1) (S : CatalystSplitting.Subsets ((pairData c J).k1 m))
    (u : ZMod (2^((pairData c J).k1 m))) :
    innerNamedWire (recvOr c J d ((pairData c J).k1coord m S u)) = false :=
  recvOr_not_inner _ _ _ _ rfl rfl

private theorem label_recv_not_inner (c : ActiveChain) (J : Fin (nPairs c)) (d : Receiver c)
    (m : (pairData c J).T1) (p : Fin ((pairData c J).k1 m)) :
    innerNamedWire (recvOr c J d ((pairData c J).labelLit1 m p)) = false := by
  unfold labelLit1
  split <;> exact recvOr_not_inner _ _ _ _ rfl rfl

private theorem baseDescriptor_no_inner (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : BaseDescriptor (pairData c J)) (row : List (Sym c))
    (out : emitBaseDescriptor c J r a = some row) : ∀ w ∈ row, innerNamedWire w = false := by
  unfold emitBaseDescriptor firstBaseTerm at out
  split at out
  · split at out
    · obtain rfl := Option.some.inj out
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro w (rfl | rfl | rfl)
      · exact coord_recv_not_inner _ _ _ _ _ _
      · exact coord_recv_not_inner _ _ _ _ _ _
      · rfl
    · contradiction
  · contradiction

private theorem switchDescriptor_no_inner (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret)
    (a : SwitchDescriptor (pairData c J)) (row : List (Sym c))
    (out : emitSwitchDescriptor c J r a = some row) : ∀ w ∈ row, innerNamedWire w = false := by
  unfold emitSwitchDescriptor firstSwitchTerm at out
  dsimp only at out
  split at out
  · split at out
    · obtain rfl := Option.some.inj out
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro w (rfl | rfl | rfl | rfl)
      · exact label_recv_not_inner _ _ _ _ _
      · exact coord_recv_not_inner _ _ _ _ _ _
      · exact coord_recv_not_inner _ _ _ _ _ _
      · rfl
    · contradiction
  · contradiction

private theorem firstSpec_no_inner (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (switched : Bool) (row : List (Sym c)) (found : row ∈ indexedFirstSpec c J r bound switched) :
    ∀ w ∈ row, innerNamedWire w = false := by
  cases switched
  · change row ∈ baseBankSpec c J r bound at found
    obtain ⟨a,_,out⟩ := List.mem_filterMap.mp ((baseBankSpec_perm_chart c J r bound).mem_iff.mp found)
    exact baseDescriptor_no_inner c J r a row out
  · change row ∈ switchBankSpec c J r bound at found
    obtain ⟨a,_,out⟩ := List.mem_filterMap.mp ((switchBankSpec_perm_chart c J r bound).mem_iff.mp found)
    exact switchDescriptor_no_inner c J r a row out

theorem firstSpec_factor_names (c : ActiveChain) (J : Fin (nPairs c)) (r : Ret) (bound : ℕ)
    (switched : Bool) (old : c.Register → ℕ) :
    (indexedFirstSpec c J r bound switched).map (List.map (factorSymbolicName old)) =
      (indexedFirstSpec c J r bound switched).map (List.map (symbolicName old)) := by
  apply List.map_congr_left
  intro row found
  exact factorSymbolicName_map_of_not_inner old row (firstSpec_no_inner c J r bound switched row found)

def indexedFirstRetirementBank (bound k : ℕ) : Transducer :=
  let arm := indexedFirstRetirementArm bound k
  let pair r := indexedTermAppend k (arm r false) (arm r true)
  indexedTermAppend k (pair .w0Z) (pair .w1X)

theorem indexedFirstRetirementBank_output (bound k : ℕ)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (raw : t = mergeTape cuts (encodedBanks c name))
    (fit : J.val < (t.length+2)^k) :
    indexedOutput k (indexedFirstRetirementBank bound k) t J.val =
      Input.ofList (putBank ((firstRetirementSpec c J bound).map
        (List.map (factorSymbolicName (fun a : c.Register => name a.val))))) := by
  let num : Sym c → ℕ := factorSymbolicName (fun a => name a.val)
  let arm := indexedFirstRetirementArm bound k
  let pair r := indexedTermAppend k (arm r false) (arm r true)
  let spec := indexedFirstSpec c J
  have one (r : Ret) (switch : Bool) : indexedOutput k (arm r switch) t J.val =
      Input.ofList (putBank ((spec r bound switch).map (List.map num))) := by
    rw [show (spec r bound switch).map (List.map num) =
      (spec r bound switch).map (List.map (symbolicName (fun a => name a.val))) from
        firstSpec_factor_names c J r bound switch _]
    exact indexedFirstRetirementArm_output bound k r switch c name inj cuts hd hro table J t raw fit
  have both (r : Ret) : indexedOutput k (pair r) t J.val =
      Input.ofList (putBank (((spec r bound false) ++ (spec r bound true)).map (List.map num))) := by
    simp only [List.map_append]
    exact indexedBankAppend_output _ _ _ _ _ fit _ _ (one r false) (one r true)
  change indexedOutput k (indexedTermAppend k (pair .w0Z) (pair .w1X)) t J.val = _
  rw [indexedBankAppend_output _ _ _ _ _ fit _ _ (both .w0Z) (both .w1X)]
  simp only [firstRetirementSpec,List.map_append,spec,num]

end

end DepthReduction.Uniform.TerminalMergeSchedule
