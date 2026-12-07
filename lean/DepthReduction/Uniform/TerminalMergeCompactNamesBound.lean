module

public import DepthReduction.Uniform.TerminalMergeCompactSuccessor

/-! # Payload bounds for compact successor operands -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Paper.Composition TerminalInput TerminalMergeRecords TerminalNameFlatten

noncomputable section

/-- The unary payloads of both the leading cut bank and all literal banks
use only the compact active-wire range. -/
theorem compactMergeTape_names_lt (c : ActiveChain) (name : c.Name → ℕ) {a : ℕ}
    (occurs : a ∈ flatNames (encodedCuts c (compactMergeName c name) :: encodedBanks c (compactMergeName c name))) :
    a < (activeNames c).length := by
  have known : (encodedCuts c (compactMergeName c name)).flatten ⊆
      flatNames (encodedBanks c (compactMergeName c name)) := by
    intro x hx
    rw [flatNames_encodedBanks]
    obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_of_mem_filter hw)
  have bank : a ∈ flatNames (encodedBanks c (compactMergeName c name)) := by
    change a ∈ (encodedCuts c (compactMergeName c name)).flatten ++ flatNames (encodedBanks c (compactMergeName c name)) at occurs
    exact (List.mem_append.mp occurs).elim (fun hit => known hit) id
  rw [flatNames_encodedBanks] at bank
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp bank
  exact compactMergeName_lt c name ⟨w,List.mem_toFinset.mpr hw⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
