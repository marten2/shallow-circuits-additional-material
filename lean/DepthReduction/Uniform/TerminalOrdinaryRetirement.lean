module

public import DepthReduction.Uniform.TerminalOrdinaryEliminationCutValid
public import DepthReduction.Uniform.TerminalMergeCandidateSwitchGuard

/-! # First-stage retirement from the original ordinary source tape -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalOrdinaryElimination

open Circuit CircuitCode Manuscript Merge TerminalNameFlatten TerminalMergeRecords TerminalMergeSchedule
  TerminalMergeReceiver SerializedSeedNames

/-- The base and switched records for one selected pair and retirement
tag, serialized as two counted banks. The selected pair is obtained by
a fixed query on the emitted elimination frame. -/
def ordinaryFirstRetirement (bound : ℕ) (r : Ret) (pair : Query) : Transducer :=
  ((baseBankSerializer bound r pair).append (switchBankSerializer bound r pair)).comp ordinaryEliminatedRaw

theorem ordinaryFirstRetirement_output {n : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (bound : ℕ) (r : Ret) (pair : Query)
    (J : Fin (nPairs (Elim.elimChain (orderedRelayChain p))))
    (choose : pair.eval (ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)) 0 = J.val) :
    let num : Merge.Sym (Elim.elimChain (orderedRelayChain p)) → ℕ :=
      symbolicName (fun w => eliminatedName wireName w.val)
    (ordinaryFirstRetirement bound r pair).output (Input.ofList (encode p).bits) =
      Input.ofList (putBank ((baseBankSpec _ J r bound).map (List.map num)) ++
        putBank ((switchBankSpec _ J r bound).map (List.map num))) := by
  let c := Elim.elimChain (orderedRelayChain p)
  let name : c.Name → ℕ := eliminatedName wireName
  let raw := ordinaryEliminatedRaw.output (Input.ofList (encode p).bits)
  have tap : raw = mergeTape (emittedEliminatedCuts p) (encodedBanks c name) :=
    ordinaryEliminatedRaw_output p ordinary
  have ij : Function.Injective name :=
    eliminatedName_injective (c := orderedRelayChain p) (wireName (n := n)) wireName_injective
  have hd : IsHD c := orderedEliminated_isHD p ordinary
  have hro : NoReadOnly c := orderedEliminated_noReadOnly p
  have cuts : CutTable c name (emittedEliminatedCuts p) := emittedEliminatedCuts_valid p ordinary
  rw [ordinaryFirstRetirement,Transducer.comp_output,Transducer.append_output]
  rw [baseBankSerializer_output bound r pair c name ij (emittedEliminatedCuts p) hd hro cuts J raw tap choose,
    switchBankSerializer_output bound r pair c name ij (emittedEliminatedCuts p) hd hro cuts J raw tap choose,
    Input.append_ofList]

theorem ordinaryFirstRetirement_workspace (bound : ℕ) (r : Ret) (pair : Query) :
    ∃ C, ∀ n, (ordinaryFirstRetirement bound r pair).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(ordinaryFirstRetirement bound r pair).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalOrdinaryElimination
