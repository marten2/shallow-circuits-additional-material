module

public import DepthReduction.Uniform.NativeSeedFrame
public import DepthReduction.Uniform.TerminalIndexedNamed

/-! # Indexed physical terminal charts for native sources

Every source bank is handled directly, so the resulting clock count is
linear in the source depth. The emitter does not perform pair reduction. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedTerminal

open Circuit CircuitCode Seed Bank TerminalCompose TerminalNamedCut TerminalSourceNamedFrame
  TerminalNameFlatten TerminalSeedSerialize TerminalSerializedChain
  NativeSeedFrame

/-- The direct native source and indexed terminal path. The seed banks
and cuts are generated on demand from the native circuit bytes. -/
def emitIndexedTerminal : Transducer :=
  indexedNamedSerializer.comp (sourceNamedFrameAt false logicalWidthQuery (smallQuery 0) emitBanks)

/-- The indexed terminal emitter preserves the exact native bytes. -/
theorem emitIndexedTerminal_output {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    emitIndexedTerminal.output (Input.ofList (encode p).bits) =
      Input.ofList (terminalChainCode ss).bits := by
  rw [emitIndexedTerminal,Transducer.comp_output,
    sourceNamedFrameAt_output false logicalWidthQuery (smallQuery 0) emitBanks _ n 0 _
      (sourceWidth_accepted (read_encode_bits p)) (smallQuery_eval _ _ _) (emitBanks_output p pos)]
  exact indexedNamedSerializer_output 0 _ _ (sourceCuts_known ..) (sourceCuts_length ..)
    (bankDegree p)

/-- All native source clocks and the final write-only clock are
included. The emitted program is in the compact terminal chart. -/
theorem emitIndexedTerminal_read {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (emitIndexedTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth ss, terminalChainProgram ss⟩ := by
  rw [emitIndexedTerminal_output p pos, Input.toList_ofList, ← terminalChainCode_encode,
    CircuitCode.read_encode_bits]

/-- The compact chart plus all private work fits a fixed polynomial of
the serialized native input size. The serialized width is unary. -/
theorem emitIndexedTerminal_width {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    namedWidth 0 values+privateWidth ss <
      ((encode p).bits.length+2)^emitIndexedTerminal.lengthQuery.outputDegree := by
  let t := Input.ofList (encode p).bits
  let values := numericSeedBanks (relayBanks p)
  let ss := namedSteps 0 (sourceCuts false n values) values
  let c := terminalChainCode ss
  have w : namedWidth 0 values+privateWidth ss ≤ c.bits.length := by
    change c.width ≤ c.bits.length
    simp [CircuitCode.bits, putNat]
  have h := congrArg Input.length (emitIndexedTerminal_output p pos)
  change emitIndexedTerminal.lengthQuery.eval t 0 = c.bits.length at h
  apply w.trans_lt
  rw [← h]
  exact emitIndexedTerminal.lengthQuery.eval_lt t 0

/-- The same polynomial width bound in logical wires, clocks, and gate
occurrences. A native fanout is one gate even at growing target width. -/
theorem emitIndexedTerminal_size {n : ℕ} (p : Program (Fin n)) (pos : 0 < n) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    namedWidth 0 values+privateWidth ss <
      (n+4+2*p.length+(p.map fun l => l.gates.length).sum*(n*n+2*n+7))^
        emitIndexedTerminal.lengthQuery.outputDegree := by
  apply (emitIndexedTerminal_width p pos).trans_le
  apply Nat.pow_le_pow_left
  have encoded := bits_encode_length_le p
  omega

open TerminalChain in
/-- The depth charges one terminal tick per physical source clock,
plus the final writing tick. -/
theorem emitIndexedTerminal_depth {n : ℕ} (p : Program (Fin n)) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    depth (terminalChainProgram ss) ≤ (p.length+1)*bankDepthBound := by
  let values := numericSeedBanks (relayBanks p)
  let ss := namedSteps 0 (sourceCuts false n values) values
  have len : ss.length = p.length+1 := by
    rw [namedSteps_length _ _ _ (sourceCuts_length ..)]
    simp [values, numericSeedBanks, relayBanks_length]
  have arity : ∀ st ∈ ss, Bank.degreeLE st.bank 12 :=
    namedSteps_degree 0 _ _ (bankDegree p)
  have bound := terminalChainCode_depth_bound ss arity
  rw [len, ← terminalChainCode_encode] at bound
  simpa only [encode, List.length_map, depth] using bound

open TerminalChain in
theorem emitIndexedTerminal_clean {n : ℕ} (p : Program (Fin n))
    (pos : 0 < n)
    (ψ : Ket (Fin (namedWidth 0 (numericSeedBanks (relayBanks p))))) :
    let values := numericSeedBanks (relayBanks p)
    let ss := namedSteps 0 (sourceCuts false n values) values
    CircuitCode.read (emitIndexedTerminal.output (Input.ofList (encode p).bits)).toList =
      some ⟨namedWidth 0 values+privateWidth ss, terminalChainProgram ss⟩ ∧
    run (terminalChainProgram ss) (relabel (chainLayout ss) (cleanInput ψ)) =
      relabel (chainLayout ss) (cleanInput (execute ss ψ)) :=
  ⟨emitIndexedTerminal_read p pos, terminalChainProgram_clean _ ψ⟩

theorem emitIndexedTerminal_workspace :
    ∃ C : ℕ, ∀ n, emitIndexedTerminal.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, emitIndexedTerminal.workspaceBits_le⟩

end DepthReduction.Uniform.NativeSeedTerminal
