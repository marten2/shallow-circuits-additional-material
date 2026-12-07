module

public import DepthReduction.Uniform.TerminalMergeExtractionContract
public import DepthReduction.Uniform.TerminalMergeExteriorEnterAction

/-! # The input Clifford on the common extraction chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput TerminalChain

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem enter_rename (s : RoundState)
    (e f : Wl s.chain s.spectators.Wire ≃ Fin
      ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))
    (data : ∀ a, e (.inl a) = f (.inl a))
    (endpoint : ∀ J a work, e (.inr (endpointRes s.chain J a work)) =
      f (.inr (endpointRes s.chain J a work))) :
    (enterProg s.chain s.spectators.Wire).map (Layer.rename e.toEmbedding) =
      (enterProg s.chain s.spectators.Wire).map (Layer.rename f.toEmbedding) := by
  let c := s.chain
  have work (J : Fin (nPairs c)) (a : ActiveY c J) :
      e (wl (workPos J a)) = f (wl (workPos J a)) := endpoint J a true
  have port (J : Fin (nPairs c)) (a : ActiveY c J) :
      e (wl (portPos J a)) = f (wl (portPos J a)) := endpoint J a false
  have bell (J : Fin (nPairs c)) (a : ActiveY c J) :
      e (wl (dataPos J a)) = f (wl (dataPos J a)) := by
    rcases J with ⟨j,hj⟩
    cases j with
    | zero => exact data _
    | succ j =>
      change e (wl (symHead (dataPosN c (j+1) hj a))) =
        f (wl (symHead (dataPosN c (j+1) hj a)))
      rw [dataPosN]
      split
      · exact work _ _
      · exact data _
  have inputH (w : Wl c s.spectators.Wire) (on :
      (match w with
      | .inl (.inl a) => cInHadamard s.chain (.inl a)
      | .inl (.inr _) => false
      | .inr r => cInHadamard s.chain (.inr r)) = true) : e w = f w := by
    rcases w with v | ⟨J,⟨a,ha⟩⟩ | b | x | z
    · exact data v
    · cases a <;> try cases on
      case work a => exact endpoint J a true
    · cases on
    · cases on
    · cases on
  unfold enterProg
  rw [List.map_append,List.map_append]
  congr 1
  · simp only [List.map_singleton,Layer.rename,cInLayer,boundary,List.map_map]
    congr 2
    apply List.map_congr_left
    intro w hw
    apply congrArg Gate.H
    apply inputH
    have := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
    rcases w with (a | v) | r <;> exact this
  · unfold bellAll bellPair
    rw [List.map_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro J _
    rw [List.map_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro a _
    simp only [Teleport.bellMeasure,List.map_cons,List.map_nil,Layer.rename,Gate.rename]
    simp [port J a,bell J a]

/-- The previously emitted input program can use the extraction chart.
The two placements agree on every wire touched by the input Clifford. -/
theorem exteriorEnterOnExtractionChart_action (s : RoundState)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e := extractionAmbient s h rows order old inj
    run (sortedBoundary (physicalInputRoutingCut s h rows old inj) ::
      ((List.finRange _).flatMap (exteriorSiteProgram false s h rows old inj))) (relabel e ψ) =
      relabel e (run (ι := Wl s.chain s.spectators.Wire) (enterProg s.chain s.spectators.Wire) ψ) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order old inj
  let f : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows old inj
  let φ := relabel e ψ
  have eq := exteriorEnterProgram_action s h rows old inj (relabel f.symm φ)
  change _ = relabel f (run (enterProg s.chain s.spectators.Wire) (relabel f.symm φ)) at eq
  rw [← rename_run f, Kernels.relabel_relabel_symm] at eq
  rw [enter_rename s f e (fun _ => rfl)
    (fun J a work => (extractionAmbient_endpoint s h rows order old inj J a work).symm)] at eq
  exact eq.trans (rename_run e _ ψ)

end

end DepthReduction.Uniform.TerminalMergeReceiver
