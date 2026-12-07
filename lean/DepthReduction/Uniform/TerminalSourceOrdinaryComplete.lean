module

public import DepthReduction.Uniform.TerminalSourceOrdinarySchedule
public import DepthReduction.Uniform.TerminalSeedSerializeBank
public import DepthReduction.Uniform.TerminalSeedSerializeChain
public import DepthReduction.Uniform.TerminalMergeSource

/-! # Ordinary source bytes through the named terminal compiler -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSourceOrdinaryComplete

open Circuit CircuitCode TerminalSeedSerialize TerminalNameFlatten SerializedSeedNames
open TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalNamedCut
open TerminalCompose TerminalSerializedChain ShorProductExtensionPacking

private def bankCount : Query := .arithAt .add sourceDepthQuery (smallQuery 1)

private theorem bankCount_eval {n : ℕ} (p : Program (Fin n)) :
    bankCount.eval (Input.ofList (encode p).bits) 0 = p.length+1 := by
  let t := Input.ofList (encode p).bits
  change sourceDepthQuery.eval t 0 + (smallQuery 1).eval t 0 = _
  rw [(sourceHeader_eval (encode p) 0).2, smallQuery_eval]
  simp [encode]

/-- Serialize the ordinary source banks in clock order, including the
final write-only bank. -/
@[no_expose] def ordinaryBanks : Transducer :=
  indexedRecordList bankCount (sourceBankSerializer bankCount.outputDegree)

theorem ordinaryBanks_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryBanks.output (Input.ofList (encode p).bits) =
      nestedNameTape (numericSeedBanks (tapeRelayBanks p)) := by
  let t := Input.ofList (encode p).bits
  let banks := numericSeedBanks (tapeRelayBanks p)
  let m := sourceBankSerializer bankCount.outputDegree
  have count : bankCount.eval t 0 = p.length+1 := bankCount_eval p
  have len : banks.length = p.length+1 := by
    simp [banks, numericSeedBanks, tapeRelayBanks_length]
  have positions (j : ℕ) (hj : j < p.length+1) :
      j < ((encode p).bits.length+2)^bankCount.outputDegree := by
    rw [← count] at hj
    exact hj.trans (bankCount.eval_lt t 0)
  have fieldBytes :
      (List.range (p.length+1)).map (fun j => (indexedOutput bankCount.outputDegree m t j).toList) =
        banks.map putBank := by
    apply List.ext_getElem
    · simp [len]
    · intro j hj hk
      have inside : j < p.length+1 := by simpa using hj
      have inBanks : j < banks.length := by rwa [len]
      have block : banks[j]'inBanks =
          (Seed.bank (ordinaryBlock p j) j (ordinaryPrevious p j)).map (List.map wireName) := by
        simp only [banks, numericSeedBanks, tapeRelayBanks_schedule p ordinary, List.getElem_map,
          List.getElem_ofFn]
      simp only [List.getElem_map, List.getElem_range]
      rw [show indexedOutput bankCount.outputDegree m t j = _ from
        sourceBankSerializer_output p j bankCount.outputDegree (by omega) (positions j inside) ordinary,
        Input.toList_ofList, block]
  rw [ordinaryBanks, indexedRecordList_output, bankCount_eval]
  change Input.ofList (putNat (p.length+1) ++
    (List.range (p.length+1)).flatMap (fun j => (indexedOutput bankCount.outputDegree m t j).toList)) =
    nestedNameTape banks
  rw [nestedNameTape, putList, len]
  exact congrArg (fun xs => Input.ofList (putNat (p.length+1) ++ xs)) (congrArg List.flatten fieldBytes)

/-- Named bank and cut records for the merge pass, directly from the
ordinary source. The frame includes the leading cut. -/
def ordinaryMergeFrame : Transducer :=
  sourceNamedFrameAt true logicalWidthQuery (smallQuery 0) ordinaryBanks

theorem ordinaryMergeFrame_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    ordinaryMergeFrame.output (Input.ofList (encode p).bits) =
      namedChainInput 0 (sourceCuts true n values) values :=
  ordinarySourceNamedFrame_output p true ordinaryBanks (smallQuery 0) 0
    (smallQuery_eval _ _ _) (ordinaryBanks_output p ordinary)

/-- The ordinary no-merge path compiles source bytes all the way to
numbered terminal gates on the compact name chart. -/
def ordinaryTerminal : Transducer :=
  sourceTerminalSerializer logicalWidthQuery (smallQuery 0) ordinaryBanks

theorem ordinaryTerminal_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (bound : p.length+1 ≤ 4) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let steps := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (ordinaryTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth steps, terminalChainProgram steps⟩ :=
  ordinarySourceTerminalSerializer_read p ordinary ordinaryBanks (smallQuery 0) 0
    (smallQuery_eval _ _ _) (ordinaryBanks_output p ordinary) bound

open TerminalChain in
theorem ordinaryTerminal_clean {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (bound : p.length+1 ≤ 4)
    (ψ : Ket (Fin (namedWidth 0 (numericSeedBanks (tapeRelayBanks p))))) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let steps := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (ordinaryTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth steps, terminalChainProgram steps⟩ ∧
    run (terminalChainProgram steps) (relabel (chainLayout steps) (cleanInput ψ)) =
      relabel (chainLayout steps) (cleanInput (execute steps ψ)) :=
  ordinarySourceTerminalSerializer_clean p ordinary ordinaryBanks (smallQuery 0) 0
    (smallQuery_eval _ _ _) (ordinaryBanks_output p ordinary) bound ψ

theorem ordinaryTerminal_workspace :
    ∃ C : ℕ, ∀ n, ordinaryTerminal.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, ordinaryTerminal.workspaceBits_le⟩

open Manuscript Paper.Composition TerminalMergeRecords

/-- Query the actual relay-pair routing record from the ordinary
serialized source, using its generated named banks and cuts. -/
def ordinaryMergePair : Query := sourcePairRecordQuery logicalWidthQuery ordinaryBanks

theorem ordinaryMergePair_eval {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (j : Fin (nPairs (relayChain (ofOrdinary p)))) (w : (relayChain (ofOrdinary p)).Register) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let tape := mergeTape (sourceCuts true n values) values
    ordinaryMergePair.eval (Input.ofList (encode p).bits) (mergePosition tape j.val (wireName w.val)) =
      encodePairRecord (Merge.inPair (relayChain (ofOrdinary p)) j.val w.val)
        (isTwoSided (relayChain (ofOrdinary p)) j.val w.val)
        (ownedBy (relayChain (ofOrdinary p)) j.val w.val)
        (routeTag (route (relayChain (ofOrdinary p)) j.val w.val)) :=
  sourcePairRecordQuery_relayed (ofOrdinary p) logicalWidthQuery ordinaryBanks (Input.ofList (encode p).bits)
    (tapeRelayBanks p) (sourceWidth_accepted (read_encode_bits p)) (ordinaryBanks_output p ordinary)
    (tapeRelayBanks_perm p ordinary) j w

end DepthReduction.Uniform.TerminalSourceOrdinaryComplete
