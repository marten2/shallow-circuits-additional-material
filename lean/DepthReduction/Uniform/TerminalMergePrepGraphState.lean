module

public import DepthReduction.Uniform.TerminalMergePrepFamilySerial
public import DepthReduction.Uniform.TerminalMergePrepTelAction

/-! # The manuscript pair family before graph preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Merge.decRes

/-- The state preparation before the graph is the parallel family of
teleportation resource preparations and their controlled swaps. -/
def beforeMergeGraph (c : ActiveChain) : Program (Res c) :=
  FamilyPreparation.program (fun J : Fin (nPairs c) => (pairData c J).PWire) (pairPlace c)
    (List.finRange (nPairs c)) (List.nodup_finRange _) fun J => (pairData c J).uTelProg ++ (pairData c J).uSwProg

/-- Run a pair family on the pair resources of a joint chart. The old
and spectator ket may be arbitrarily superposed. -/
theorem pairFamily_joint_chart {c : ActiveChain} {A : Type} [DecidableEq A] {n : ℕ}
    (chart : A ⊕ Res c ≃ Fin n) (p : (J : Fin (nPairs c)) → Program (pairData c J).PWire)
    (ψ : Ket A) (η : Ket (Res c)) :
    let W := fun J : Fin (nPairs c) => (pairData c J).PWire
    let e := Function.Embedding.inr.trans chart.toEmbedding
    let js := List.finRange (nPairs c)
    let nd := List.nodup_finRange (nPairs c)
    run (FamilyPreparation.program W ((pairPlace c).trans e) js nd p) (relabel chart (tensor ψ η)) =
      relabel chart (tensor ψ (run (FamilyPreparation.program W (pairPlace c) js nd p) η)) := by
  let W := fun J : Fin (nPairs c) => (pairData c J).PWire
  let e := Function.Embedding.inr.trans chart.toEmbedding
  let js := List.finRange (nPairs c)
  let nd := List.nodup_finRange (nPairs c)
  let localP := FamilyPreparation.program W (pairPlace c) js nd p
  change run (FamilyPreparation.program W ((pairPlace c).trans e) js nd p) _ =
    relabel chart (tensor ψ (run localP η))
  rw [← TelFamily.program_widen W (pairPlace c) js nd e p]
  change run (localP.map (Layer.rename e)) _ = _
  rw [← Pair.map_rename_rename,← Pair.nil_parallel_eq,rename_run,parallel_run,run_nil]

end

end DepthReduction.Uniform.TerminalMergeReceiver
