module

public import DepthReduction.Uniform.TerminalMergeExtractionPhysical
public import DepthReduction.Uniform.TerminalMergeExteriorPre

/-! # The existing raw pre-stage on the refined extraction chart -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Merge Paper.Composition TerminalInput TerminalMergeRecords
  ExtractionClifford HadamardFusion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] Merge.decRes

def extractionOutH (c : ActiveChain) (V : Type) : Wl c V → Bool
  | .inl _ => false
  | .inr r => outHadamard c r

private theorem extractionChart_outH_off (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (w : Wl s.chain s.spectators.Wire) (off : extractionOutH s.chain s.spectators.Wire w = false) :
    extractionAmbient s h rows order name inj w = cutHeadAmbient s h rows order name inj w := by
  cases w with
  | inl v => rfl
  | inr r =>
    let c := s.chain
    have outputOn (hc : isCutRes c r = true) (dead : (Sum.inr r : Pos c) ∉ (mergeChain c).wires) :
        outHadamard c r = true := by
      simp [outHadamard,hc,dead]
    have noRet : ¬ (isRetRes c r = true ∧ (Sum.inr r : Pos c) ∉ (mergeChain c).wires) := by
      intro q
      have retCut : isCutRes c r = true := by
        rcases r with w | ⟨w,j⟩ | b | x <;> simp [isRetRes,isCutRes] at q ⊢
      have impossible : outHadamard c r = false := off
      rw [outputOn retCut q.2] at impossible
      contradiction
    have noHead : ¬ (isCutPairHead (resourceRelabel h r) = true ∧ resourceRelabel h r ∉ retireRoster rows) := by
      intro yes
      have inside := (cutHeadNumbering_cover h rows order name inj r).mpr yes
      let start := (activeNames s.chain).length + Fintype.card s.spectators.Wire
      have foot : (cutHeadAmbient s h rows order name inj (.inr r)).val =
          start + (cutHeadNumbering h rows order name inj r).val := rfl
      have cut := (cutHeadAmbient_cover s h rows order name inj r).mp (by
        rw [foot]
        change start + graphTail h rows ≤ start + (cutHeadNumbering h rows order name inj r).val ∧
          start + (cutHeadNumbering h rows order name inj r).val < start + graphTail h rows + Fintype.card (InactiveCutHead rows)
        exact ⟨Nat.add_le_add_left inside.1 _,by
          simpa only [Nat.add_assoc] using Nat.add_lt_add_left inside.2 start⟩)
      have impossible : outHadamard c r = false := off
      rw [outputOn cut.1 cut.2.1] at impossible
      contradiction
    change finSumFinEquiv (.inr (extractionFreshNumbering h rows order name inj r)) = _
    rw [extractionFreshNumbering,extractionRetireNumbering_fixed _ _ _ _ _ _ noRet,
      prepHeadNumbering_fixed h rows order name inj r noHead]
    rfl

theorem extractionChart_outputMask (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name) :
    let e := extractionAmbient s h rows order name inj
    ∀ i, physicalOutputHadamardCut s h rows order name inj i =
      extractionOutH s.chain s.spectators.Wire (e.symm i) := by
  let e := extractionAmbient s h rows order name inj
  let f := cutHeadAmbient s h rows order name inj
  let on := extractionOutH s.chain s.spectators.Wire
  change ∀ i, physicalOutputHadamardCut s h rows order name inj i = on (e.symm i)
  intro i
  have shape : physicalOutputHadamardCut s h rows order name inj i = on (f.symm i) := by
    unfold physicalOutputHadamardCut
    cases f.symm i <;> rfl
  rw [shape]
  by_cases a : on (f.symm i) = false
  · have eq := extractionChart_outH_off s h rows order name inj (f.symm i) a
    have same : f.symm i = e.symm i := e.injective (eq.trans (f.apply_symm_apply i) |>.trans
      (e.apply_symm_apply i).symm)
    rw [same]
  · have a' : on (f.symm i) = true := Bool.eq_true_of_not_eq_false a
    by_cases b : on (e.symm i) = false
    · have eq := extractionChart_outH_off s h rows order name inj (e.symm i) b
      have same : e.symm i = f.symm i := f.injective (eq.symm.trans (e.apply_symm_apply i) |>.trans
        (f.apply_symm_apply i).symm)
      exact (a (same ▸ b)).elim
    · rw [a',Bool.eq_true_of_not_eq_false b]

private theorem extractionChart_swapMap (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
    let f : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
    (outSwaps s.chain s.spectators.Wire).map (Layer.rename f.toEmbedding) =
      (outSwaps s.chain s.spectators.Wire).map (Layer.rename e.toEmbedding) := by
  let c := s.chain
  let e : Wl c s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
  let f : Wl c s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let swap (a : c.Register) : Program (Wl c s.spectators.Wire) :=
    (outRes c a).elim [] (fun r => swapProg (.inl (.inl a)) (.inr r) (by simp))
  change (_ : List _) = (List.flatMap swap _).map _
  change (List.flatMap swap _).map _ = _
  rw [List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  unfold swap
  cases own : outOwner c a with
  | none => simp [outRes,own]
  | some b =>
    let r := endpointRes c b.1 b.2 true
    have hit : outRes c a = some r := by rw [outRes,own]; rfl
    have first : f (.inl (.inl a)) = e (.inl (.inl a)) := rfl
    have next : f (.inr r) = e (.inr r) := (cutHeadAmbient_endpoint s h rows order name inj b.1 b.2 true).trans
      (extractionAmbient_endpoint s h rows order name inj b.1 b.2 true).symm
    rw [hit,Option.elim_some]
    simp only [swapProg,Circuit.serial,List.map_cons,List.map_nil,Layer.rename,Gate.rename]
    change [_,_,_] = [_,_,_]
    simp
    exact ⟨⟨first,next⟩,⟨next,first⟩,first,next⟩

private theorem extractionChart_boundaryAction (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Fin ((activeNames s.chain).length + Fintype.card s.spectators.Wire + Fintype.card (Res s.chain)))) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
    run [sortedBoundary (physicalOutputHadamardCut s h rows order name inj)] ψ =
      run [(outLayer s.chain s.spectators.Wire).rename e.toEmbedding] ψ := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
  let pred := extractionOutH s.chain s.spectators.Wire
  let given := (Finset.univ.filter (fun w : Wl s.chain s.spectators.Wire => pred w = true)).toList
  have gates : ((outLayer s.chain s.spectators.Wire).rename e.toEmbedding).gates =
      (given.map e).map Gate.H := by
    simp only [Layer.rename,outLayer,TerminalChain.boundary,List.map_map,Function.comp_def]
    apply congrArg₂ List.map
    · funext w
      rfl
    · unfold given
      apply congrArg Finset.toList
      ext w
      cases w <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and,pred,extractionOutH]
  change run [sortedBoundary (physicalOutputHadamardCut s h rows order name inj)] ψ =
    run [(outLayer s.chain s.spectators.Wire).rename e.toEmbedding] ψ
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
      given,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,
      extractionChart_outputMask s h rows order name inj i]
    change pred (e.symm i) = true ↔ _
    exact ⟨fun on => ⟨e.symm i,on,e.apply_symm_apply i⟩,fun ⟨w,on,eq⟩ => by
      rw [← eq,Equiv.symm_apply_apply]
      exact on⟩

/-- The already emitted boundary and swaps are valid on the refined chart
used by the physical extraction interactions. -/
theorem exteriorPreOnExtractionChart_action (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
    run (sortedBoundary (physicalOutputHadamardCut s h rows order name inj) ::
      ((List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj))) (relabel e ψ) =
      relabel e (run (preProg s.chain s.spectators.Wire) ψ) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
  let f : Wl s.chain s.spectators.Wire ≃ _ := cutHeadAmbient s h rows order name inj
  let src := outSwaps s.chain s.spectators.Wire
  let dst := (List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj)
  have swaps (ξ : Ket _) : run dst ξ = run (src.map (Layer.rename e.toEmbedding)) ξ := by
    have kept := exteriorSwapStage_action s hd h rows order name inj (relabel f.symm ξ)
    change run dst (relabel f (relabel f.symm ξ)) = relabel f (run src (relabel f.symm ξ)) at kept
    rw [← rename_run f,Manuscript.Kernels.relabel_relabel_symm,extractionChart_swapMap s h rows order name inj] at kept
    exact kept
  let boundary := sortedBoundary (physicalOutputHadamardCut s h rows order name inj)
  change run ([boundary] ++ dst) (relabel e ψ) = _
  rw [run_append,extractionChart_boundaryAction s h rows order name inj,swaps]
  rw [← run_append]
  change run ((preProg s.chain s.spectators.Wire).map (Layer.rename e.toEmbedding)) (relabel e ψ) = _
  exact rename_run e _ ψ


/-- Join the decoded extraction rows to the existing native pre-program.
Both parts act on the same numbered workspace and the equality holds on
arbitrary ambient kets. -/
theorem exteriorLeaveOnExtractionChart_action (s : RoundState) (hd : IsHD s.chain)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
    ∃ p,
      (CircuitCode.mk _ (numberedExtractionClocks e
        ((List.finRange _).flatMap (extractionSiteAxes s.chain s.spectators.Wire)))).decode = some p ∧
      run ((sortedBoundary (physicalOutputHadamardCut s h rows order name inj) ::
        ((List.finRange _).flatMap (exteriorSiteProgram true s h rows name inj))) ++ p) (relabel e ψ) =
        relabel e (run (preProg s.chain s.spectators.Wire ++
          interactions (mergeAxes s.chain s.spectators.Wire).reverse) ψ) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := extractionAmbient s h rows order name inj
  obtain ⟨p,decode,act⟩ := decodedExtractionSiteClocks_action s hd e (run (preProg s.chain s.spectators.Wire) ψ)
  refine ⟨p,decode,?_⟩
  rw [run_append,exteriorPreOnExtractionChart_action s hd h rows order name inj ψ,act,run_append]

end

end DepthReduction.Uniform.TerminalMergeReceiver
