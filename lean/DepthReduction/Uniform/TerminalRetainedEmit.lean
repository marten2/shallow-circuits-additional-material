module

public import DepthReduction.Uniform.TerminalInput
public import DepthReduction.Uniform.TerminalSerializedBank

/-! # Emitting the banks of actual retained terminal steps

The numbering is that of the manuscript's retained active chain.
Each literal tape is processed by the same native bank transducer.
The outer list identifies the sequence of banks at the compiler seam.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalRetainedEmit

open Circuit CircuitCode Paper.Composition
open TerminalCompose TerminalInput TerminalOriginTape TerminalOrigins TerminalSerializedBank

def retainedBankStreams (c : ActiveChain) (spectatorCount : ℕ) : List (List Bool) :=
  c.banks.map fun bank =>
    (terminalBankSerializer.output (rawTape ((activeNames c).length+spectatorCount)
      (indexedBank c bank))).toList

/-- At the actual retained-chain seam, the ordinary parser recovers
each native bank in order on its checked numbered register. -/
theorem retainedBankStreams_read (c : ActiveChain) (v : Register) {m : ℕ}
    (spectators : v.Wire ≃ Fin m) (bounded : c.Bounded) :
    (retainedBankStreams c m).map CircuitCode.read =
      (retainedSteps c v spectators).map (fun st =>
        some ⟨(activeNames c).length+m+(bankSlots st.bank).length, terminalBankProgram st.bank⟩) := by
  have streams : retainedBankStreams c m =
      (c.banks.map (fun bank => rawTape ((activeNames c).length+m) (indexedBank c bank))).map
        (fun input => (terminalBankSerializer.output input).toList) := by
    simp only [retainedBankStreams, List.map_map, Function.comp_def]
  rw [streams, ← retainedSteps_tapes c v spectators]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro st inside
  exact terminalBankSerializer_read st.bank (retainedSteps_degree c v spectators bounded st inside)

/-- On a bank accepted by the raw-tape serializer, its decoded action
is the native bank action on the canonical layout, including for
arbitrary kets of the combined data and private register. -/
theorem terminalBankSerializer_action {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : Bank.degreeLE bank 12) (ψ : Ket (Fin n ⊕ NativeBank.Work bank)) :
    let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering bank)).trans finSumFinEquiv
    CircuitCode.read (terminalBankSerializer.output (rawTape n (bank.map (List.map Fin.val)))).toList =
      some ⟨n+(bankSlots bank).length,terminalBankProgram bank⟩ ∧
    run (terminalBankProgram bank) (relabel lay ψ) =
      relabel lay (run (NativeBank.compile bank) ψ) := by
  exact ⟨terminalBankSerializer_read bank arity, terminalBankProgram_action bank ψ⟩

end DepthReduction.Uniform.TerminalRetainedEmit
