module

public import DepthReduction.Uniform.TerminalMergeGraphPreparation

/-! # Exact phase and zero-work action of the source-emitted graph preparation -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

attribute [local instance] graphPortDecidableEq graphDataFintype

def physicalGraphOddData {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ) (inj : Function.Injective old)
    (place : Res c ↪ Fin n) (cap : ℕ) : Layer (GraphData place) :=
  let wire := graphDataControl place true
  have distinct : Function.Injective wire := fun _ _ eq =>
    graphControlHead_injective c true (Sum.inl.inj (place.injective (congrArg Subtype.val eq)))
  ⟨(graphEdgesInKeyOrder old cap).map (fun p => Gate.H (wire p)), List.Pairwise.map _
    (fun _ _ diff => Finset.disjoint_singleton.mpr (distinct.ne diff)) (graphEdgesInKeyOrder_nodup old inj cap)⟩

private theorem physicalGraphOdd_clean {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ) (ψ : Ket (GraphData place)) :
    run [physicalGraphOdd old inj place cap] (relabel (graphScratchLayout place) (cleanInput ψ)) =
      relabel (graphScratchLayout place) (cleanInput (run [physicalGraphOddData old inj place cap] ψ)) := by
  let e := graphScratchLayout place
  let l := physicalGraphOddData old inj place cap
  let emb : GraphData place ↪ GraphData place ⊕ GraphPort c := Function.Embedding.inl
  have gates : (physicalGraphOdd old inj place cap).gates =
      (l.rename emb).gates.map (Gate.rename e.toEmbedding) := by
    simp only [physicalGraphOdd,l,physicalGraphOddData,Layer.rename,List.map_map,Function.comp_def,Gate.rename,
      Equiv.coe_toEmbedding]
    rfl
  change sweep (physicalGraphOdd old inj place cap).gates (relabel e (cleanInput ψ)) =
    relabel e (cleanInput (run [l] ψ))
  rw [gates,rename_sweep]
  exact congrArg (relabel e) (run_inl_clean [l] ψ)

/-- The placed six-clock stage applies the original odd-catalyst
Hadamards and the phase of the original graph edges on the common
layout. It restores the graph scratch to zero and accepts an arbitrary ket on the
other wires. -/
theorem physicalGraphPreparation_clean {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket (GraphData place)) :
    run (physicalGraphPreparation old inj place cap) (relabel (graphScratchLayout place) (cleanInput ψ)) =
      relabel (graphScratchLayout place) (cleanInput (fun x =>
        GraphPhase.phase (graphDataControl place false) (graphDataControl place true) x *
          run [physicalGraphOddData old inj place cap] ψ x)) := by
  change run (physicalGraphPhaseProgram old inj place cap)
    (run [physicalGraphOdd old inj place cap] (relabel (graphScratchLayout place) (cleanInput ψ))) = _
  rw [physicalGraphOdd_clean,physicalGraphPhaseProgram_clean old inj place cap covers]

end

end DepthReduction.Uniform.TerminalMergeReceiver
