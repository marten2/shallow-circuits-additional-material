module

public import DepthReduction.Uniform.TerminalScatterEmit
public import DepthReduction.Uniform.TerminalCompose

/-! # Exact scatter-row emission at the native bank boundary -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalScatterEmit

open Circuit CircuitCode TerminalSource TerminalOriginTape

theorem scatterRows_eq_boundary (n : ℕ) (records : List ℕ) :
    scatterRows n records = TerminalCompose.scatterRow n records := by
  apply List.ext_getElem
  · simp [scatterRows,TerminalCompose.scatterRow]
  · intro i l r
    have hi : i < n := by simpa only [scatterRows_length] using l
    simp only [scatterRows,TerminalCompose.scatterRow,List.getElem_map,List.getElem_range,
      List.finRange,List.getElem_ofFn,scatterGate]
    rw [emittedTargets_eq n records i hi]

/-- The virtual-origin transducer emits the exact serialized native
load or unload row of the checked bank layout. -/
theorem bankRowSerializer_nativeBank {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    bankRowSerializer.output (rawTape n (bank.map (List.map Fin.val))) =
      Input.ofList (putList putGate (TerminalCompose.bankScatterRow bank)) := by
  rw [bankRowSerializer,Transducer.comp_output,Serialization.originSerializer_nativeBank bank arity,
    rowSerializer_output,scatterRows_eq_boundary]
  rfl

theorem bankRowSerializer_compute {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    bankRowSerializer.compute (putNat n ++ putList putTerm (bank.map (List.map Fin.val))) =
      putList putGate (TerminalCompose.bankScatterRow bank) := by
  change (bankRowSerializer.output (rawTape n (bank.map (List.map Fin.val)))).toList = _
  rw [bankRowSerializer_nativeBank bank arity,Input.toList_ofList]

theorem bankRowSerializer_workspace : ∃ C : ℕ, ∀ size,
    bankRowSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,bankRowSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalScatterEmit
