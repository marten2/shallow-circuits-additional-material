module

public import DepthReduction.Uniform.TerminalMergeGraphPreparationAction
public import DepthReduction.Uniform.TerminalMergePrepCopyRows
public import DepthReduction.Uniform.TerminalMergePrepWriteManuscriptAction

/-! # The graph phase on the original pair work wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] graphPortDecidableEq graphDataFintype Merge.decRes

/-- The diagonal of the native graph circuit even when the graph
ports are dirty. This stronger formula allows direct comparison of
the source-emitted and manuscript graph stages by linearity. -/
theorem graphCompile_diagonal {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (u v : B → A) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (GraphPhase.compile u v) ψ x =
      (∏ j, Slots.phase ((x (.inr j) ^^ x (.inl (v j))) && x (.inl (u j)))) * ψ x := by
  let L := Scatter.layer (some ∘ v)
  have shape : GraphPhase.compile u v = [L] ++ GraphPhase.ports u ++ [L] := rfl
  rw [shape,run_append,run_append,run_singleton,Scatter.layer_act,GraphPhase.ports_action,
    run_singleton,Scatter.layer_act,Scatter.copy_twice]
  rfl

/-- The full physical scatter and phase block is diagonal on the common
numbered register. The formula includes the current value of each actual
graph scratch wire. -/
theorem physicalGraphPhase_diagonal {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket (Fin n)) (x : Fin n → Bool) :
    run (physicalGraphPhaseProgram old inj place cap) ψ x =
      (∏ p : GraphPort c, Slots.phase ((x (place (graphPortRes p)) ^^
        x (place (.inl (graphControlHead true p)))) &&
        x (place (.inl (graphControlHead false p))))) * ψ x := by
  let E := graphScratchLayout place
  let ξ := relabel E.symm ψ
  have same : relabel E ξ = ψ := Kernels.relabel_relabel_symm E ψ
  rw [← same,physicalGraphPhaseProgram_run_eq old inj place cap covers]
  change run (GraphPhase.compile (graphDataControl place false) (graphDataControl place true)) ξ (x ∘ E) = _
  rw [graphCompile_diagonal]
  rfl

/-- The diagonal multiplier in the physical graph stage. -/
def nativeGraphPhaseFactor {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (x : Fin n → Bool) : ℂ :=
  ∏ p : GraphPort c, Slots.phase ((x (place (graphPortRes p)) ^^
    x (place (.inl (graphControlHead true p)))) && x (place (.inl (graphControlHead false p))))

theorem physicalGraphPhase_diagonal_factor {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap) (ψ : Ket (Fin n)) (x : Fin n → Bool) :
    run (physicalGraphPhaseProgram old inj place cap) ψ x = nativeGraphPhaseFactor place x * ψ x :=
  physicalGraphPhase_diagonal old inj place cap covers ψ x

/-- A placed graph circuit has the same diagonal even when the remaining
ambient wires are entangled with the edge endpoints. -/
theorem placedGraph_diagonal {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    [Fintype A] [Fintype B] [Fintype W] (e : A ⊕ B ↪ W)
    (u v : B → A) (ψ : Ket W) (x : W → Bool) :
    run (placeProg e (GraphPhase.compile u v)) ψ x =
      (∏ p, Slots.phase ((x (e (.inr p)) ^^ x (e (.inl (v p)))) && x (e (.inl (u p))))) * ψ x := by
  rw [placeProg_apply,graphCompile_diagonal]
  have same : glue e (x ∘ e) x = x := by
    funext w
    by_cases inside : w ∈ Set.range e
    · obtain ⟨z,rfl⟩ := inside
      exact glue_e e _ _ _
    · exact glue_out e _ _ _ inside
  rw [same]
  rfl

section
local instance (priority := 1200) (k : ℕ) : Fintype (CatalystSplitting.Subsets k) :=
  Subtype.fintype Finset.Nonempty

/-- The manuscript local graph phase uses the same dirty-port formula. -/
theorem pairGraph_diagonal (P : PairData) (ψ : Ket P.PWire) (x : P.PWire → Bool) :
    run P.graphProg ψ x =
      (∏ p : P.QEdge, Slots.phase ((x (.inr (P.graphEw p)) ^^ x (.inl (P.qV p))) &&
        x (.inl (P.qU p)))) * ψ x := by
  unfold PairData.graphProg
  exact placedGraph_diagonal P.graphEmb P.qU P.qV ψ x

end

end

end DepthReduction.Uniform.TerminalMergeReceiver
