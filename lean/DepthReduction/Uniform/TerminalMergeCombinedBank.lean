module

public import DepthReduction.Uniform.TerminalMergeCombinedEdgePair
public import DepthReduction.Uniform.TerminalMergeKappaOneScan
public import DepthReduction.Uniform.TerminalMergeLabelWrite
public import DepthReduction.Uniform.TerminalMergeRetirementAssemble

/-! # Every symbolic bank of one merge from the ordinary source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Bank Circuit CircuitCode Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver
  TerminalMergeRecords TerminalSeedSerialize TerminalNameFlatten TerminalSerializedChain
  TerminalOrdinaryElimination TerminalNamedCut TerminalSourceOrdinaryFrame SerializedSeedNames TerminalSourceNamedFrame
  ShorProductExtensionPacking ShorWideStream

noncomputable section

def combinedPairEmitter (k bound : ℕ) (pair : Query) : Transducer :=
  let inner := indexedTermAppend k (nativePairScanSerializer k bound pair) (edgePairEmitter k bound pair)
  indexedTermAppend k (kappaEmitter k bound pair) (indexedTermAppend k inner (labelWriteEmitter k bound pair))

set_option maxHeartbeats 600000 in
theorem combinedPairEmitter_output (k bound : ℕ) (pair : Query)
    (c : ActiveChain) (name : c.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable c name cuts) (hd : IsHD c) (hro : NoReadOnly c)
    (J : Fin (nPairs c)) (t : Input) (r : ℕ)
    (raw : t = mergeTape cuts (encodedBanks c name)) (room : r < (t.length+2)^k)
    (left : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T1), (pairData c K).k1 a ≤ bound)
    (right : ∀ (K : Fin (nPairs c)) (a : (pairData c K).T2), (pairData c K).k2 a ≤ bound)
    (jVal : pair.eval t r = J.val) :
    ∃ rows : Poly (Sym c), rows.Perm (dCombSym c J) ∧
      indexedOutput k (combinedPairEmitter k bound pair) t r =
        Input.ofList (putBank (rows.map (List.map (factorSymbolicName (fun a => name a.val))))) := by
  obtain ⟨native,hn,en⟩ := nativePairScanSerializer_whole_output k bound pair
    c name inj cuts table hd hro J t r raw room jVal (right J) (left J)
  obtain ⟨edge,he,ee⟩ := edgePairBank_output k bound pair
    c name inj cuts table hd hro J t r raw room left right jVal
  obtain ⟨first,hf,ef⟩ := kappaEmitter_output k bound pair c name inj cuts table hd hro left right
    J t r raw room jVal
  obtain ⟨label,hl,el⟩ := labelWriteEmitter_output k bound pair c name inj cuts table hd hro left right
    J t r raw room jVal
  refine ⟨first++((native++edge)++label),?_,?_⟩
  · simpa only [dCombSym,Bank.sum,List.flatten_cons,List.flatten_nil,List.append_nil] using
      hf.append (((hn.append he).trans (innerSwSym_parts_perm c J)).append hl)
  · rw [combinedPairEmitter,List.map_append,List.map_append,List.map_append]
    exact indexedBankAppend_output k _ _ t r room _ _ ef
      (indexedBankAppend_output k _ _ t r room _ _
        (indexedBankAppend_output k _ _ t r room _ _ en ee) el)

/-- The request carries the pair index in the same format as the
retirement serializer. -/
def ordinaryCombinedPair (k : ℕ) : Transducer :=
  indexedPrecompose k (combinedPairEmitter k 12 (positionQuery k)) ordinaryEliminatedRaw

def ordinaryMergedBanks : Transducer :=
  ordinaryMergedBanksWithCombined (ordinaryCombinedPair (mergedCount ordinaryPairCount).outputDegree)

theorem ordinaryMergedBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := Elim.elimChain (orderedRelayChain p)
    ∃ banks : List (Poly (Sym c)), List.Forall₂ List.Perm banks (symBanks c) ∧
      ordinaryMergedBanks.output (Input.ofList (encode p).bits) =
        nestedNameTape (banks.map (List.map (List.map
          (factorSymbolicName (fun a : c.Register => eliminatedName wireName a.val))))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let t := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  let k := (mergedCount ordinaryPairCount).outputDegree
  have frame : t = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  unfold ordinaryMergedBanks
  refine ordinaryMergedBanksWithCombined_output p ordinary _ ?_
  dsimp only
  intro J
  obtain ⟨room,virtualRoom⟩ := ordinaryMergedPair_fits p ordinary J
  simp only [ordinaryCombinedPair,indexedPrecompose_output _ _ _ _ _ _ room virtualRoom]
  exact combinedPairEmitter_output k 12 (positionQuery k) c name
    (eliminatedName_injective (c := orderedRelayChain p) wireName wireName_injective)
    (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ordinary) (orderedEliminated_isHD p ordinary)
    (orderedEliminated_noReadOnly p) J t J.val frame virtualRoom (ordinaryFirstArityBound p ordinary)
    (ordinarySecondArityBound p ordinary) (positionQuery_eval _ _ _ virtualRoom)

theorem ordinaryMergedBanks_workspace :
    ∃ C, ∀ size, ordinaryMergedBanks.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ordinaryMergedBanksWithCombined_workspace _

end

end DepthReduction.Uniform.TerminalMergeSchedule
