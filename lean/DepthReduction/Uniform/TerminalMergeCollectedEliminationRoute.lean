module

public import DepthReduction.Uniform.TerminalMergeCollectedElimination
public import DepthReduction.Uniform.TerminalMergeRuntimeGlobalExitAxis

/-! # Dense addresses for elimination-copy gates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Manuscript TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem ordinaryEliminationDenseRoute_of_fits (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length) (Input.ofList (encode p).bits))
    (k : ℕ) (valid : k ≤ j+1) (i : Fin k) :
    let root := Input.ofList (encode p).bits
    let N := CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord i.val).state
    ∃ dense : Fin N ⊕ ordinaryOriginCopies p i.val ↪ Fin (ordinaryCollectedDenseWidth p ord k),
      dense.trans (ordinaryDenseCollectedChart p ord k) = ordinaryEliminationPlacement p ord k i ∧
      (∀ a, (dense (.inl a)).val = RuntimeAddress.portValue p ord k i.val a.val) ∧
      ∀ a, (dense (.inr a)).val = RuntimeAddress.parentValue root k i.val (Nat.pair 2 a.val) := by
  intro root N
  obtain ⟨parent,hp,addr⟩ := GlobalExitAxis.ordinaryPortValue_placement_of_fits C E j p ord fits k valid i
  let f : Fin N ⊕ ordinaryOriginCopies p i.val → Fin (ordinaryCollectedDenseWidth p ord k) :=
    Sum.elim parent (ordinaryDenseCopyPort p ord k i)
  have chart (u) : ordinaryDenseCollectedChart p ord k (f u) = ordinaryEliminationPlacement p ord k i u := by
    cases u with
    | inl a => exact DFunLike.congr_fun hp a
    | inr a => exact ordinaryDenseCollectedChart_copy p ord k i a
  let dense : Fin N ⊕ ordinaryOriginCopies p i.val ↪ Fin (ordinaryCollectedDenseWidth p ord k) :=
    ⟨f,fun {a b} h => (ordinaryEliminationPlacement p ord k i).injective ((chart a).symm.trans
      ((congrArg (ordinaryDenseCollectedChart p ord k) h).trans (chart b)))⟩
  refine ⟨dense,Function.Embedding.ext chart,fun a => (addr a).symm,?_⟩
  intro a
  change (ordinaryDenseCopyPort p ord k i a).val = _
  rw [ordinaryDenseCopyPort_val]
  simp only [RuntimeAddress.parentValue,Nat.unpair_pair,show (2 : ℕ) ≠ 1 by decide,ite_false,root,
    RuntimeAddress.ordinaryStagedWidth_eq p ord,RuntimeAddress.ordinarySeedWidth_eq p ord,
    RuntimeAddress.prefixValue,← Fin.sum_univ_eq_sum_range]

end
end DepthReduction.Uniform.TerminalMergeReceiver
