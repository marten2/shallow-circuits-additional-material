module

public import DepthReduction.Uniform.TerminalMergePrepHeadPosition
public import DepthReduction.Uniform.TerminalMergeGraphHadamard

/-! # The aligned port placement preserves the graph scratch coordinates -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem alignedPrepAmbient_graphPort (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (p : GraphPort s.chain) :
    alignedPrepAmbient s h rows order old inj (.inr (graphPortRes p)) =
      cutHeadAmbient s h rows order old inj (.inr (graphPortRes p)) := by
  let w := graphPortRes p
  have fixed : resourceRelabel h w = w := rfl
  have off : ¬ (isCutPairHead (resourceRelabel h w) = true ∧ resourceRelabel h w ∉ retireRoster rows) := by
    rw [fixed]
    apply not_and_of_not_left
    rintro eq
    cases eq
  have inverse : (resourceRelabel h).symm w = w :=
    (Equiv.symm_apply_eq _).mpr fixed.symm
  change prepHeadAmbient s h rows order old inj (.inr ((resourceRelabel h).symm w)) = _
  rw [inverse]
  change finSumFinEquiv (.inr (prepHeadNumbering h rows order old inj w)) = _
  rw [prepHeadNumbering_fixed h rows order old inj w off]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
