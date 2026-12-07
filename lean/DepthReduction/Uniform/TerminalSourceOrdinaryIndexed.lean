module

public import DepthReduction.Uniform.TerminalSourceOrdinaryComplete
public import DepthReduction.Uniform.TerminalIndexedNamed

/-! # Ordinary seed-to-terminal emission with an indexed chain -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSourceOrdinaryComplete

open Circuit CircuitCode TerminalSeedSerialize TerminalNameFlatten SerializedSeedNames
open TerminalSourceOrdinaryFrame TerminalSourceNamedFrame TerminalNamedCut
open TerminalCompose TerminalSerializedChain

/-- The direct ordinary source and indexed terminal path. The seed banks
and cuts are generated on demand from the native circuit bytes. -/
def ordinaryIndexedTerminal : Transducer :=
  indexedNamedSerializer.comp (sourceNamedFrameAt false logicalWidthQuery (smallQuery 0) ordinaryBanks)

/-- The indexed terminal emitter preserves the exact native bytes. -/
theorem ordinaryIndexedTerminal_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    ordinaryIndexedTerminal.output (Input.ofList (encode p).bits) =
      Input.ofList (terminalChainCode ss).bits := by
  rw [ordinaryIndexedTerminal,Transducer.comp_output,
    ordinarySourceNamedFrame_output p false ordinaryBanks (smallQuery 0) 0
      (smallQuery_eval _ _ _) (ordinaryBanks_output p ordinary)]
  exact indexedNamedSerializer_output 0 _ _ (sourceCuts_known ..) (sourceCuts_length ..)
    (tapeRelayBanks_degree p ordinary)

/-- All ordinary source clocks and the final write-only clock are
included. The emitted program is in the compact terminal chart. -/
theorem ordinaryIndexedTerminal_read {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (ordinaryIndexedTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth ss, terminalChainProgram ss⟩ := by
  rw [ordinaryIndexedTerminal_output p ordinary, Input.toList_ofList, ← terminalChainCode_encode,
    CircuitCode.read_encode_bits]

/-- The compact chart plus all private work fits a fixed polynomial of
the serialized ordinary input size. The serialized width is unary. -/
theorem ordinaryIndexedTerminal_width {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    namedWidth 0 values+privateWidth ss <
      ((encode p).bits.length+2)^ordinaryIndexedTerminal.lengthQuery.outputDegree := by
  let t := Input.ofList (encode p).bits
  let values := numericSeedBanks (tapeRelayBanks p)
  let ss := namedSteps 0 (sourceCuts false n values) values
  let c := terminalChainCode ss
  have w : namedWidth 0 values+privateWidth ss ≤ c.bits.length := by
    change c.width ≤ c.bits.length
    simp [CircuitCode.bits, putNat]
  have h := congrArg Input.length (ordinaryIndexedTerminal_output p ordinary)
  change ordinaryIndexedTerminal.lengthQuery.eval t 0 = c.bits.length at h
  apply w.trans_lt
  rw [← h]
  exact ordinaryIndexedTerminal.lengthQuery.eval_lt t 0

/-- The same width bound in logical wires, clocks, and gate occurrences. -/
theorem ordinaryIndexedTerminal_size {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    namedWidth 0 values+privateWidth ss <
      (n+4+2*p.length+(p.map fun l => l.gates.length).sum*(n*n+2*n+7))^
        ordinaryIndexedTerminal.lengthQuery.outputDegree := by
  apply (ordinaryIndexedTerminal_width p ordinary).trans_le
  apply Nat.pow_le_pow_left
  have encodeBound := bits_encode_length_le p
  omega

open TerminalChain in
/-- The direct path has one terminal tick per source clock and one
write-only tick. Its resource estimate charges all those ticks. -/
theorem ordinaryIndexedTerminal_depth {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    depth (terminalChainProgram ss) ≤ (p.length+1)*bankDepthBound := by
  let values := numericSeedBanks (tapeRelayBanks p)
  let ss := namedSteps 0 (sourceCuts false n values) values
  have len : ss.length = p.length+1 := by
    rw [namedSteps_length _ _ _ (sourceCuts_length ..)]
    simp [values, numericSeedBanks, tapeRelayBanks_length]
  have arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12 :=
    namedSteps_degree 0 _ _ (tapeRelayBanks_degree p ordinary)
  have bound := terminalChainCode_depth_bound ss arity
  rw [len, ← terminalChainCode_encode] at bound
  simpa only [encode, List.length_map, depth] using bound

open TerminalChain in
theorem ordinaryIndexedTerminal_clean {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (ψ : Ket (Fin (namedWidth 0 (numericSeedBanks (tapeRelayBanks p))))) :
    let values := numericSeedBanks (tapeRelayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (ordinaryIndexedTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth ss, terminalChainProgram ss⟩ ∧
    run (terminalChainProgram ss) (relabel (chainLayout ss) (cleanInput ψ)) =
      relabel (chainLayout ss) (cleanInput (execute ss ψ)) :=
  ⟨ordinaryIndexedTerminal_read p ordinary, terminalChainProgram_clean _ ψ⟩

theorem ordinaryIndexedTerminal_workspace :
    ∃ C : ℕ, ∀ n, ordinaryIndexedTerminal.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, ordinaryIndexedTerminal.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSourceOrdinaryComplete
