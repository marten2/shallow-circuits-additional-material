module

public import DepthReduction.Uniform.ShorCarryLookaheadFactorEmit
public import DepthReduction.Uniform.ShorCarryLookaheadReadout

/-! # Exact local actions of the emitted carry-lookahead scatters and readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit NativeBank
open TerminalSource
open ShorParityEmit

noncomputable section

/-- Clean and dirty factor targets share the same exact XOR action. -/
theorem factorProgram_action (n : ℕ) (ψ : Ket (Fin (inputWidth n) ⊕ Fin (factorWidth n))) :
    run (factorProgram n) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (ψ ∘ Scatter.copyWord (factorOrigin n)) := by
  rw [show factorProgram n = ([generatedLayer (factorOrigin n)] : Program _).map
    (Layer.rename finSumFinEquiv.toEmbedding) from rfl,rename_run]
  congr 1
  rw [generatedLayer_action,run_singleton]
  funext v
  exact Scatter.layer_act _ _ _

/-- The factor scatter writes the prescribed conjunction-row literal
when its factor target was zero and the pads hold zero and one. -/
theorem factorProgram_literal (n : ℕ) (x : Fin (inputWidth n) ⊕ Fin (factorWidth n) → Bool)
    (g p : Fin n → Bool)
    (hl : ∀ u : Factor n, x (.inl ⟨factorAddress n u,factorAddress_lt n u⟩) = factorVal n g p u)
    (hz : ∀ j, x (.inr j) = false) (z : Terms n) (k : Fin (n+1)) :
    Scatter.copyWord (factorOrigin n) x (.inr (factorChart n (z,k))) =
      factorVal n g p (factor n z k) := by
  simp [Scatter.copyWord,factorOrigin,hz,hl]

theorem factorProgram_all (n : ℕ) (x : Fin (inputWidth n) ⊕ Fin (factorWidth n) → Bool)
    (g p : Fin n → Bool)
    (hl : ∀ u : Factor n, x (.inl ⟨factorAddress n u,factorAddress_lt n u⟩) = factorVal n g p u)
    (hz : ∀ j, x (.inr j) = false) (z : Terms n) :
    (List.finRange (n+1)).all (fun k =>
      Scatter.copyWord (factorOrigin n) x (.inr (factorChart n (z,k)))) = term n g p z := by
  simp_rw [factorProgram_literal n x g p hl hz]
  exact factor_all _ _ _ _

/-- The propagate readout is also exact on dirty output words. -/
theorem propCopyProgram_action (n : ℕ) (ψ : Ket (Fin (n+n*n) ⊕ Fin n)) :
    run (propCopyProgram n) (relabel finSumFinEquiv ψ) =
      relabel finSumFinEquiv (ψ ∘ Scatter.copyWord (propCopyOrigin n)) := by
  rw [show propCopyProgram n = ([generatedLayer (propCopyOrigin n)] : Program _).map
    (Layer.rename finSumFinEquiv.toEmbedding) from rfl,rename_run]
  congr 1
  rw [generatedLayer_action,run_singleton]
  funext v
  exact Scatter.layer_act _ _ _

/-- In a readout column with the actual term bits, the three-clock fanin
followed by the propagate XOR toggles precisely by the binary sum bit. -/
theorem readout_sum_bit (a b : BitVec n) (v : Fin (n*n) → Bool)
    (hv : ∀ j i : Fin n,
      v (finProdFinEquiv (j,i)) = term n
        (fun k => a.getLsbD k.val && b.getLsbD k.val)
        (fun k => xor (a.getLsbD k.val) (b.getLsbD k.val)) (j,i)) (i : Fin n) :
    xor (xor (a.getLsbD i.val) (b.getLsbD i.val))
      (LinearWriteFast.parityAt (target n n) v i) = (a+b).getLsbD i.val := by
  rw [parityAt_column]
  simp_rw [hv]
  have h := sum_bit a b i
  dsimp only at h
  change xor _ (Junction.parity _) = _ at h
  rw [Manuscript.Pair.parity_map_eq_bodd] at h
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at h
  exact h

end
end DepthReduction.Uniform.ShorCarryLookahead
