module

public import DepthReduction.Manuscript.Relay.StageAux1

@[expose] public section

noncomputable section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank

variable {N : ℕ} (S : Source N)

/-- The diagonal `D_{j+1}` on seed names. -/
def bankPoly (j : ℕ) : Poly (Seed.Wire N) :=
  Seed.bank (blockAt S j) j (prevAt (fun _ => []) 0 S.blocks j)

theorem steps_getElem (j : ℕ) (hj : j < S.tDepth + 1) :
    ∃ hp, (relayChain S).steps[j]? = some ⟨(relayChain S).restrictBank ⟨bankPoly S j, hp⟩,
      TerminalChain.boundary (fun a => (relayChain S).cut (j + 1) a.val)⟩ := by
  have hl : j < S.blocks.length := by rw [S.blocks_length]; exact hj
  have hb := chainBanks_getElem? 0 (fun _ => []) S.blocks j hl
  rw [Nat.zero_add] at hb
  have hbd : blockAt S j = S.blocks[j] := by
    unfold blockAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  have hmem : bankPoly S j ∈ (relayChain S).banks := by
    rw [bankPoly, hbd]; exact List.mem_of_getElem? hb
  refine ⟨hmem, ?_⟩
  unfold ActiveChain.steps
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_attach]
  have hb' : (relayChain S).banks[j]? = some (bankPoly S j) := by
    rw [bankPoly, hbd]; exact hb
  simp only [Option.pmap, Nat.zero_add]
  split
  · simp_all
  · rename_i a _ _ _ h _
    rw [hb'] at h
    cases h
    rfl

end DepthReduction.Manuscript.Relay

end
