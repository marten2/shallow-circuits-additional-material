module

public import DepthReduction.Uniform.TerminalMergePrepSwapGlobalModel

/-! # Source-numbered swap links are the placed global scatter layer -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair Efficient ControlledSwap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def placedGlobalSwapLinks (c : ActiveChain) (inner : Bool) {N : ℕ} (place : Res c ↪ Fin N) :
    Program (Fin N) := by
  classical
  exact placeProg ((globalSwapResource c inner).trans place)
    [ControlledSwap.links (C := globalSwapCtl c inner) (D := globalSwapPair c inner)]

private theorem swapScatter_singleton {C D : Type} [DecidableEq C] [DecidableEq D]
    [Fintype C] [Fintype D] (d : D) :
    Scatter.targets (rightTarget (C := C) (D := D)) d = {Sum.inr (Sum.inr d)} := by
  ext x
  rcases x with (a | a | a) <;> simp [Scatter.targets,rightTarget]

/-- The selected source list of CNOTs is exactly the global link action,
despite the possibly different enumeration and singleton fanout lowering. -/
theorem physicalCatalystSwapLinks_global_action {c : ActiveChain} {N : ℕ} (place : Res c ↪ Fin N)
    (old : c.Register → ℕ) (inj : Function.Injective old) (bound cap : ℕ)
    (bounded : DegreeLE c bound) (inner : Bool)
    (covers : ∀ a : CatalystSite c, catalystSiteKey old a < cap) (ψ : Ket (Fin N)) :
    run [physicalCatalystSwapLinks place old inj bound cap inner] ψ =
      run (placedGlobalSwapLinks c inner place) ψ := by
  classical
  let C := globalSwapCtl c inner
  let D := globalSwapPair c inner
  let e := (globalSwapResource c inner).trans place
  let scatter := (Equiv.sumComm D (C ⊕ D)).toEmbedding.trans e
  let glink : D → Gate (Fin N) := fun d =>
    (Scatter.gate (rightTarget (C := C) (D := D)) d).rename scatter
  have move (d : D) (φ : Ket (Fin N)) :
      (catalystSwapLink place (globalSwapSite c inner d)).act φ = (glink d).act φ := by
    change (fun x => φ (flipTargets (place (catalystSwapRes (globalSwapSite c inner d) true))
      {place (catalystSwapRes (globalSwapSite c inner d) false)} x)) =
      (fun x => φ (flipTargets (scatter (.inl d)) ((Scatter.targets rightTarget d).map scatter) x))
    rw [swapScatter_singleton,Finset.map_singleton]
    have hi : scatter (.inl d) = place (catalystSwapRes (globalSwapSite c inner d) true) :=
      congrArg place (globalSwapResource_high c inner d)
    have lo : scatter (.inr (.inr d)) = place (catalystSwapRes (globalSwapSite c inner d) false) :=
      congrArg place (globalSwapResource_low c inner d)
    rw [hi,lo]
  let P := physicalCatalystSwapLinks place old inj bound cap inner
  change sweep ((catalystSwapRoster old bound cap inner).map (catalystSwapLink place)) ψ = _
  have reindex := (catalystSwapRoster_perm old inj bound cap bounded inner covers).trans
    (manuscriptSwapSites_perm_global c inner)
  rw [copySweep_perm (reindex.map (catalystSwapLink place)) P.disjoint ψ,List.map_map]
  have same (ds : List D) (φ : Ket (Fin N)) :
      sweep (ds.map (catalystSwapLink place ∘ globalSwapSite c inner)) φ = sweep (ds.map glink) φ := by
    induction ds generalizing φ with
    | nil => rfl
    | cons d rest ih =>
      rw [List.map_cons,List.map_cons,sweep_cons,sweep_cons,Function.comp_apply,move d]
      exact ih _
  rw [same]
  rw [placedGlobalSwapLinks,placeProg_eq]
  change sweep (CoherentWrite.controls.map glink) ψ = _
  simp only [ControlledSwap.links,Scatter.layer, List.map_cons,List.map_nil,run_singleton,
    Layer.rename,List.map_map,Function.comp_def,gate_rename_rename,glink,scatter,CoherentWrite.controls]
  rfl

end

end DepthReduction.Uniform.TerminalMergeReceiver
