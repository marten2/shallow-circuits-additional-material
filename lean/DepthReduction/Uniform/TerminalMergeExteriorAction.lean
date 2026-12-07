module

public import DepthReduction.Uniform.TerminalMergeExteriorCIn

/-! # Exact arbitrary-ket action of the emitted input routing row -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Merge.decRes

/-- Sorting the physical input routing H row preserves its exact action. -/
theorem inputRoutingRow_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    run [sortedBoundary (physicalInputRoutingCut s h rows name inj)] ψ =
      run [@Layer.rename (Wl s.chain s.spectators.Wire) _ (inferInstance : DecidableEq (Wl s.chain s.spectators.Wire))
        _ (endpointAmbient s h rows name inj).toEmbedding (cInLayer s.chain s.spectators.Wire)] ψ := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
  let pred : Wl s.chain s.spectators.Wire → Bool := fun w => match w with
    | .inl (.inl a) => cInHadamard s.chain (.inl a)
    | .inl (.inr _) => false
    | .inr r => cInHadamard s.chain (.inr r)
  let given := (Finset.univ.filter (fun w : Wl s.chain s.spectators.Wire => pred w = true)).toList
  have gates : ((cInLayer s.chain s.spectators.Wire).rename e.toEmbedding).gates =
      (given.map e).map Gate.H := by
    simp only [Layer.rename,cInLayer,TerminalChain.boundary,List.map_map,Function.comp_def]
    apply congrArg₂ List.map
    · funext w
      rfl
    · unfold given
      apply congrArg Finset.toList
      ext w
      rcases w with (a | v) | r <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and,pred]
  change run [sortedBoundary (physicalInputRoutingCut s h rows name inj)] ψ =
    run [(cInLayer s.chain s.spectators.Wire).rename e.toEmbedding] ψ
  apply hadamard_layer_eq
  · intro g member
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
    exact ⟨w,rfl⟩
  · intro g member
    rw [gates] at member
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
    exact ⟨w,rfl⟩
  · have wires_of_H {W : Type} [DecidableEq W] (ws : List W) : wires (ws.map Gate.H) = ws := by
      induction ws with
      | nil => rfl
      | cons w tail ih => simp [wires]
    simp only [sortedBoundary,gates,wires_of_H]
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,List.mem_map,
      given,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ]
    change pred (e.symm i) = true ↔ _
    exact ⟨fun on => ⟨e.symm i,on,e.apply_symm_apply i⟩,fun ⟨w,on,eq⟩ => by
      rw [← eq,Equiv.symm_apply_apply]
      exact on⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
