module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCuts

/-! # Read one original cut in the ordered source

The leading bank of the raw source frame stores its cuts. An indexed
lookup at an arbitrary admissible boundary recovers the actual complete
row, including repeated entries, before elimination changes its names.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript TerminalNameFlatten TerminalNamedCut TerminalSourceOrdinaryFrame
  TerminalSourceNamedFrame TerminalSerializedChain TerminalSeedSerialize SerializedSeedNames TerminalMergeRecords
  ShorProductCoefficientStream ShorProductExtensionPacking ShorProductCandidateTape ShorWideStream

def ordinaryOldCutTape (degree : ℕ) : Transducer :=
  let bank := reindexTape degree
    (indexedPrecompose 1 (TerminalMergeBanks.indexedBank 1) ordinaryRelayRaw) (smallQuery 0)
  indexedComp degree (TerminalMergeBanks.framedRecord TerminalNamedCut.walkTerm)
    (indexedJoin degree (indexedUnaryValue degree (positionQuery degree)) bank)

theorem ordinaryOldCutTape_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (degree : ℕ) (b : Fin ((tapeRelayBanks p).length + 1))
    (inRange : b.val < ((encode p).bits.length+2)^degree) :
    let cuts := sourceCuts true n (numericSeedBanks (tapeRelayBanks p))
    indexedOutput degree (ordinaryOldCutTape degree) (Input.ofList (encode p).bits) b.val =
      Input.ofList (putTerm (cuts[b.val]'(by
        dsimp only [cuts]
        simpa only [sourceCuts_length,numericSeedBanks,List.length_map,Bool.toNat_true] using b.isLt))) := by
  let t := Input.ofList (encode p).bits
  let values := numericSeedBanks (tapeRelayBanks p)
  let cuts := sourceCuts true n values
  let m := indexedPrecompose 1 (TerminalMergeBanks.indexedBank 1) ordinaryRelayRaw
  have first : 0 < (t.length+2)^1 := Nat.pow_pos (by omega)
  have virtual : 0 < ((ordinaryRelayRaw.output t).length+2)^1 := Nat.pow_pos (by omega)
  have bank : indexedOutput degree (reindexTape degree m (smallQuery 0)) t b.val =
      Input.ofList (putBank cuts) := by
    rw [reindexTape_output _ _ _ _ _ _ _ inRange first (smallQuery_eval _ _ _)]
    dsimp only [m]
    rw [indexedPrecompose_output _ _ _ _ _ _ first virtual,ordinaryRelayRaw_output p ordinary]
    change indexedOutput 1 (TerminalMergeBanks.indexedBank 1) (nestedNameTape (cuts::values)) 0 = _
    rw [TerminalMergeBanks.indexedBank_output _ _ _ (Nat.pow_pos (by omega))]
    rfl
  have bFit : b.val < cuts.length := by
    simpa only [cuts,values,sourceCuts_length,numericSeedBanks,List.length_map,Bool.toNat_true] using b.isLt
  change indexedOutput degree (ordinaryOldCutTape degree) t b.val =
    Input.ofList (putTerm (cuts[b.val]'bFit))
  rw [ordinaryOldCutTape,indexedComp_output _ _ _ _ _ inRange,
    indexedJoin_output _ _ _ _ _ inRange,indexedUnaryValue_output _ _ _ _ inRange,
    positionQuery_eval _ _ _ inRange,bank,Input.append_ofList]
  exact TerminalMergeBanks.framedRecord_output putTerm TerminalNamedCut.walkTerm TerminalNamedCut.walkTerm_scans cuts b.val bFit

end DepthReduction.Uniform.TerminalOrdinaryElimination
