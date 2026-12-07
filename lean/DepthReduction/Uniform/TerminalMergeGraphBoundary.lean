module

public import DepthReduction.Uniform.TerminalMergeGraphManuscript
public import DepthReduction.Uniform.TerminalMergePrepGraphState
public import DepthReduction.Uniform.TerminalMergePrepWriteCleanSlice

/-! # The common chart at the graph preparation boundary -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Merge.decRes

/-- On the common chart, the physical graph stage leads exactly to the
input of the verified coherent writer. -/
theorem physicalGraph_beforeWrite {c : ActiveChain} {A : Type} [DecidableEq A] {n : ℕ}
    (old : c.Register → ℕ) (inj : Function.Injective old) (chart : A ⊕ Res c ≃ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap) (ψ : Ket A) :
    let place := Function.Embedding.inr.trans chart.toEmbedding
    let init := NativeBank.basis (fun _ : Res c => false)
    run (physicalGraphPreparation old inj place cap)
      (relabel chart (tensor ψ (run (beforeMergeGraph c) init))) =
      relabel chart (tensor ψ (run (beforeMergeWrite c) init)) := by
  let place := Function.Embedding.inr.trans chart.toEmbedding
  let init := NativeBank.basis (fun _ : Res c => false)
  change run (physicalGraphPreparation old inj place cap)
    (relabel chart (tensor ψ (run (beforeMergeGraph c) init))) = _
  rw [physicalGraphPreparation_manuscript old inj place cap covers,manuscriptGraphFamily,
    pairFamily_joint_chart chart]
  apply congrArg (fun ξ => relabel chart (tensor ψ ξ))
  exact placedFamily_serial_run (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) _ _ init

end

end DepthReduction.Uniform.TerminalMergeReceiver
