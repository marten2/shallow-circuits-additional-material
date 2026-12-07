module

public import DepthReduction.Uniform.ShorIntervalTreeLoadAction
public import DepthReduction.Uniform.ShorIntervalRootCopyEmit

/-! # Exact root copy on the typed interval frame -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank

def frameRootPort (w : ℕ) (r : Fin (clauseRows w)) : FrameAbstract w :=
  .inr (.inr (.inl (r,ShorCountingReadout.workChart w (ShorCountingReadout.tree w).root)))

def frameClausePort (w : ℕ) (r : Fin (clauseRows w)) : FrameAbstract w :=
  .inr (.inl (.inl (.inr r)))

theorem frameChart_root (w : ℕ) (r : Fin (clauseRows w)) : frameChart w (frameRootPort w r) = rootWire w r := by
  apply Fin.ext
  change (frameChart w (frameRootPort w r)).val = rootAddress w r.val
  rw [rootAddress_numbered w r]
  exact frameReadoutEmbedding_work w _

theorem frameChart_clause (w : ℕ) (r : Fin (clauseRows w)) :
    frameChart w (frameClausePort w r) = clauseWire w r := by
  apply Fin.ext
  exact frameReadoutEmbedding_clause w r

def frameRootCopyWord (w : ℕ) (x : FrameAbstract w → Bool) : FrameAbstract w → Bool
  | .inr (.inl (.inl (.inr r))) => xor (x (frameClausePort w r)) (x (frameRootPort w r))
  | j => x j

private theorem rootCopy_transport (w : ℕ) (x : FrameAbstract w → Bool) :
    rootCopyWord w (x ∘ (frameChart w).symm) ∘ frameChart w = frameRootCopyWord w x := by
  funext j
  by_cases on : ∃ r, j = frameClausePort w r
  · obtain ⟨r,rfl⟩ := on
    change rootCopyWord w (x ∘ (frameChart w).symm) (frameChart w (frameClausePort w r)) = _
    rw [frameChart_clause,rootCopyWord_clause,← frameChart_clause,← frameChart_root]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  · have h (r : Fin (clauseRows w)) : frameChart w j ≠ clauseWire w r := by
      rw [← frameChart_clause]
      exact fun eq => on ⟨r,(frameChart w).injective eq⟩
    change rootCopyWord w (x ∘ (frameChart w).symm) (frameChart w j) = _
    rw [rootCopyWord_untouched _ _ _ h]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rcases j with (rail|(((i|r)|k)|(a|g))) <;> try rfl
    exact (on ⟨r,rfl⟩).elim

/-- The emitted control and target addresses are exactly the typed row's root
and clause wires, with no dependence on data or other work wires. -/
theorem rootCopy_frame_exact (w : ℕ) (ψ : Ket (FrameAbstract w)) :
    run [rootCopyLayer w] (relabel (frameChart w) ψ) =
      relabel (frameChart w) (ψ ∘ frameRootCopyWord w) := by
  rw [rootCopyLayer_exact]
  funext y
  change ψ (rootCopyWord w y ∘ frameChart w) = ψ (frameRootCopyWord w (y ∘ frameChart w))
  have h := rootCopy_transport w (y ∘ frameChart w)
  have chart : (y ∘ frameChart w) ∘ (frameChart w).symm = y := by
    funext j
    simp [Function.comp_def]
  rw [chart] at h
  rw [h]

private theorem frameRootCopy_involution (w : ℕ) : Function.Involutive (frameRootCopyWord w) := by
  intro x
  funext j
  rcases j with (rail|(((i|r)|k)|(a|g))) <;> try rfl
  change xor (xor (x (frameClausePort w r)) (x (frameRootPort w r))) (x (frameRootPort w r)) =
    x (frameClausePort w r)
  cases x (frameClausePort w r) <;> cases x (frameRootPort w r) <;> rfl

theorem rootCopy_frame_basis (w : ℕ) (x : FrameAbstract w → Bool) :
    run [rootCopyLayer w] (relabel (frameChart w) (basis x)) =
      relabel (frameChart w) (basis (frameRootCopyWord w x)) := by
  rw [rootCopy_frame_exact]
  congr 1
  classical
  funext y
  have inv := frameRootCopy_involution w
  have hit : frameRootCopyWord w y = x ↔ y = frameRootCopyWord w x :=
    ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩
  by_cases eq : y = frameRootCopyWord w x
  · simp [basis,eq,inv x]
  · have neq' := mt hit.mp eq
    simp [basis,eq,neq']

end DepthReduction.Uniform.ShorIntervalSource
