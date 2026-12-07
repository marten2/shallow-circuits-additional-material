module

public import DepthReduction.Uniform.TerminalMergeExteriorDecode
public import DepthReduction.Uniform.TerminalMergeExteriorBellOrder
public import DepthReduction.Uniform.TerminalMergeExteriorAction

/-! # Exact arbitrary-ket action of the source-ordered input Clifford -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Paper.Composition TerminalInput

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Merge.decRes

private def bellOption {c : ActiveChain} (J : Fin (nPairs c)) (q : Fin (activeNames c).length) :
    Option (ActiveY c J) :=
  let a := (activeDepthLayout c).symm q
  if live : inPair c J.val a.val = true then some ⟨a,live⟩ else none

private theorem bellOption_spec {c : ActiveChain} (J : Fin (nPairs c)) (q : Fin (activeNames c).length)
    (a : ActiveY c J) : bellOption J q = some a ↔ (activeDepthLayout c).symm q = a.val := by
  let w := (activeDepthLayout c).symm q
  change (if live : inPair c J.val w.val = true then some ⟨w,live⟩ else none) = some a ↔ w = a.val
  constructor
  · intro hm
    split at hm
    · exact congrArg Subtype.val (Option.some.inj hm)
    · contradiction
  · intro val
    have live : inPair c J.val w.val = true := val ▸ a.property
    rw [dite_eq_left live]
    exact congrArg some (Subtype.ext val)

private theorem orderedBellSites_perm (c : ActiveChain) (J : Fin (nPairs c)) :
    ((List.finRange (activeNames c).length).filterMap (bellOption J)).Perm
      (Finset.univ : Finset (ActiveY c J)).toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro q r a first second
    exact (activeDepthLayout c).symm.injective (((bellOption_spec J q a).mp first).trans
      ((bellOption_spec J r a).mp second).symm)
  · exact Finset.nodup_toList _
  · ext a
    simp only [List.mem_toFinset,Finset.mem_toList,Finset.mem_univ,iff_true,List.mem_filterMap,List.mem_finRange,true_and]
    exact ⟨activeDepthLayout c a.val,(bellOption_spec _ _ _).mpr (Equiv.symm_apply_apply _ _)⟩

private theorem rectangle_flatMap {A : Type} {m n : ℕ} (f : Fin (m*n) → List A) :
    (List.finRange (m*n)).flatMap f =
      (List.finRange m).flatMap (fun i => (List.finRange n).flatMap (fun j => f (finProdFinEquiv (i,j)))) := by
  have table := congrArg List.flatten (List.ofFn_mul f)
  rw [List.ofFn_eq_map] at table
  simp only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,List.flatMap_assoc] at table
  rw [table]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro j _
  apply congrArg f
  apply Fin.ext
  change i.val*n+j.val = j.val+n*i.val
  rw [Nat.mul_comm,Nat.add_comm]

private def namedBellSite (c : ActiveChain) (V : Type) [DecidableEq V]
    (J : Fin (nPairs c)) (a : ActiveY c J) : Program (Wl c V) :=
  Teleport.bellMeasure (wl (dataPos J a)) (wl (portPos J a)) (wl_injective.ne (dataPos_ne_portPos J a))

private theorem run_flatMap_congr {I W : Type} [DecidableEq W] (ls : List I) (f g : I → Program W)
    (step : ∀ i ψ, run (f i) ψ = run (g i) ψ) (ψ : Ket W) :
    run (ls.flatMap f) ψ = run (ls.flatMap g) ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons i ls ih => rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,step,ih]

set_option maxHeartbeats 650000 in
theorem exteriorBellStage_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
    run ((List.finRange _).flatMap (exteriorSiteProgram false s h rows name inj)) (relabel e ψ) =
      relabel e (run (bellAll s.chain s.spectators.Wire) ψ) := by
  let c := s.chain
  let e : Wl c s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
  let bell := namedBellSite c s.spectators.Wire
  let ordered (J : Fin (nPairs c)) := ((List.finRange (activeNames c).length).filterMap (bellOption J)).flatMap (bell J)
  have byPair (J : Fin (nPairs c)) :
      ((List.finRange (activeNames c).length).flatMap fun q =>
        exteriorSiteProgram false s h rows name inj (finProdFinEquiv (J,q))) =
      (ordered J).map (Layer.rename e.toEmbedding) := by
    unfold ordered
    rw [List.map_flatMap]
    generalize (List.finRange (activeNames c).length) = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,exteriorSiteProgram_bell]
      let a := (activeDepthLayout c).symm q
      by_cases good : inPair c J.val a.val = true
      · have code : bellOption J q = some (⟨a,good⟩ : ActiveY c J) :=
          (bellOption_spec J q _).mpr rfl
        rw [List.filterMap_cons,code,List.flatMap_cons,ih]
        have selected : inPair s.chain J.val ((activeDepthLayout s.chain).symm q).val = true := good
        rw [dite_eq_left selected]
        rfl
      · have code : bellOption J q = none := by unfold bellOption; exact dite_eq_right good
        rw [List.filterMap_cons,code,ih]
        have unselected : ¬inPair s.chain J.val ((activeDepthLayout s.chain).symm q).val = true := good
        rw [dite_eq_right unselected,List.nil_append]
  change run ((List.finRange (nPairs c * (activeNames c).length)).flatMap
    (exteriorSiteProgram false s h rows name inj)) (relabel e ψ) = _
  rw [rectangle_flatMap]
  have flat : ((List.finRange (nPairs c)).flatMap fun i =>
      (List.finRange (activeNames c).length).flatMap fun j =>
        exteriorSiteProgram false s h rows name inj (finProdFinEquiv (i,j))) =
      ((List.finRange (nPairs c)).flatMap ordered).map (Layer.rename e.toEmbedding) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun i _ => byPair i)
  rw [flat,rename_run]
  apply congrArg (relabel e)
  apply run_flatMap_congr
  intro J χ
  exact exteriorBellPair_perm_action c s.spectators.Wire J _ _ (orderedBellSites_perm c J) χ


/-- The two emitted input stages realize the whole manuscript input
Clifford with exact phase on every ket in the physical chart. -/
theorem exteriorEnterProgram_action (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (name : s.chain.Register → ℕ) (inj : Function.Injective name)
    (ψ : Ket (Wl s.chain s.spectators.Wire)) :
    let e : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
    run (sortedBoundary (physicalInputRoutingCut s h rows name inj) ::
      ((List.finRange _).flatMap (exteriorSiteProgram false s h rows name inj))) (relabel e ψ) =
      relabel e (run (enterProg s.chain s.spectators.Wire) ψ) := by
  let e : Wl s.chain s.spectators.Wire ≃ _ := endpointAmbient s h rows name inj
  let physicalH := sortedBoundary (physicalInputRoutingCut s h rows name inj)
  let sourceH := cInLayer s.chain s.spectators.Wire
  let bell := (List.finRange _).flatMap (exteriorSiteProgram false s h rows name inj)
  change run ([physicalH] ++ bell) (relabel e ψ) =
    relabel e (run ([sourceH] ++ bellAll s.chain s.spectators.Wire) ψ)
  rw [run_append [physicalH],inputRoutingRow_action s h rows name inj]
  have changeChart := rename_run e [sourceH] ψ
  change run bell (run ([sourceH].map (Layer.rename e.toEmbedding)) (relabel e ψ)) = _
  rw [changeChart,exteriorBellStage_action s h rows name inj,run_append [sourceH]]

end

end DepthReduction.Uniform.TerminalMergeReceiver
