module

public import DepthReduction.Uniform.TerminalMergeRetirementFull
public import DepthReduction.Uniform.TerminalMergeBankAssemble

/-! # Place the complete retirement writer in the merged source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalMergeRecords TerminalMergeReceiver
  TerminalMergeBanks TerminalNameFlatten TerminalOrdinaryElimination SerializedSeedNames
  ShorProductExtensionPacking TerminalNamedCut TerminalSeedSerialize

noncomputable section

def ordinaryMergedBanksWithCombined (combined : Transducer) : Transducer :=
  mergedBankTape ordinaryPairCount combined
    (ordinaryIndexedFullRetirementBank (mergedCount ordinaryPairCount).outputDegree)

theorem ordinaryMergedPair_fits {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p)))) :
    let t := Input.ofList (encode p).bits
    let k := (mergedCount ordinaryPairCount).outputDegree
    J.val < (t.length+2)^k ∧ J.val < ((ordinaryEliminatedRaw.output t).length+2)^k := by
  dsimp only
  let t := Input.ofList (encode p).bits
  let c := Elim.elimChain (orderedRelayChain p)
  let count := mergedCount ordinaryPairCount
  let k := count.outputDegree
  let raw := ordinaryEliminatedRaw.output t
  have pairs : count.eval t 0 = nPairs c+1 := by
    change ordinaryPairCount.eval t ((smallQuery 0).eval t 0)+(smallQuery 1).eval t 0 = _
    rw [smallQuery_eval,smallQuery_eval,ordinaryPairCount_eval]
  have exactRaw : raw = mergeTape (emittedEliminatedCuts p) (orderedEliminatedBanks p) :=
    ordinaryEliminatedRaw_output p ordinary
  have size : c.banks.length+1 ≤ raw.length := by
    have banks : (orderedEliminatedBanks p).length = c.banks.length := by
      simp only [orderedEliminatedBanks,List.length_map,c,Elim.elimChain]
    rw [exactRaw]
    simp only [mergeTape,nestedNameTape,putList,Input.ofList,List.length_append,List.length_cons,
      putNat,List.length_replicate,banks]
    omega
  have positive : 1 ≤ k := by
    simp only [k,count,mergedCount,Query.outputDegree]
    omega
  have scale : raw.length+2 ≤ (raw.length+2)^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < raw.length+2) positive
  have first : J.val < (t.length+2)^k := by
    have live : J.val < nPairs c+1 := J.isLt.trans (Nat.lt_succ_self _)
    exact live.trans (pairs ▸ count.eval_lt t 0)
  have second : J.val < (raw.length+2)^k := by
    have live : J.val < nPairs c := J.isLt
    unfold nPairs at live
    omega
  exact ⟨first,second⟩

set_option maxHeartbeats 350000 in
/-- The combined-arm contract is instantiated separately. The retirement arm
and its placement are generated directly from the encoded ordinary program. -/
theorem ordinaryMergedBanksWithCombined_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (combined : Transducer)
    (combCorrect : let c := Elim.elimChain (orderedRelayChain p)
      ∀ J : Fin (nPairs c), ∃ rows : Poly (Sym c), rows.Perm (dCombSym c J) ∧
        indexedOutput (mergedCount ordinaryPairCount).outputDegree combined
          (Input.ofList (encode p).bits) J.val = Input.ofList
            (putBank (rows.map (List.map (factorSymbolicName (fun a : c.Register => eliminatedName wireName a.val)))))) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∃ banks : List (Poly (Sym c)), List.Forall₂ List.Perm banks (symBanks c) ∧
      (ordinaryMergedBanksWithCombined combined).output (Input.ofList (encode p).bits) =
        nestedNameTape (banks.map (List.map (List.map
          (factorSymbolicName (fun a : c.Register => eliminatedName wireName a.val))))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let t := Input.ofList (encode p).bits
  let k := (mergedCount ordinaryPairCount).outputDegree
  let num : Sym c → ℕ := factorSymbolicName (fun a : c.Register => eliminatedName wireName a.val)
  have retCorrect (J : Fin (nPairs c)) : ∃ rows : Poly (Sym c), rows.Perm (retWriter c J) ∧
      indexedOutput k (ordinaryIndexedFullRetirementBank k) t J.val =
        Input.ofList (putBank (rows.map (List.map num))) :=
    ordinaryIndexedFullRetirementBank_writer p ordinary k J
      (ordinaryMergedPair_fits p ordinary J).1 (ordinaryMergedPair_fits p ordinary J).2
  let comb (J : Fin (nPairs c)) := Classical.choose (combCorrect J)
  let ret (J : Fin (nPairs c)) := Classical.choose (retCorrect J)
  unfold ordinaryMergedBanksWithCombined
  exact mergedBankTape_names ordinaryPairCount combined (ordinaryIndexedFullRetirementBank k) t c
    (ordinaryPairCount_eval p) comb ret num
    (fun J => (Classical.choose_spec (combCorrect J)).2)
    (fun J => (Classical.choose_spec (retCorrect J)).2)
    (fun J => (Classical.choose_spec (combCorrect J)).1)
    (fun J => (Classical.choose_spec (retCorrect J)).1)

theorem ordinaryMergedBanksWithCombined_workspace (combined : Transducer) :
    ∃ C, ∀ size, (ordinaryMergedBanksWithCombined combined).workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,(ordinaryMergedBanksWithCombined combined).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeSchedule
