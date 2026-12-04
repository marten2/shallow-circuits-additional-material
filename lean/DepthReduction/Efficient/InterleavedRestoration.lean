module

public import DepthReduction.Efficient.FactoryPivotSchedule
public import DepthReduction.Efficient.RelayCleanupPrefix

/-! # Interleave the cleanup prefix and final relay retirement -/

@[expose] public section
namespace DepthReduction.Efficient.Turn

open Circuit Paper Paper.Composition Paper.Restoration NativeBank
open Relay.ExitPrefill

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

private theorem relabel_cancel {A B : Type} (e : A ≃ B) (ψ : Ket A) :
    relabel e.symm (relabel e ψ) = ψ := by
  funext x
  apply congrArg ψ
  funext w
  simp [Function.comp_def]

private theorem relabel_scale {A B : Type} (e : A ≃ B) (z : ℂ) (ψ : Ket A) :
    relabel e (z • ψ) = z • relabel e ψ := rfl

private theorem vacuum_pair (A B : Type) [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum,Relay.vacuum,Relay.vacuum,← tensor_basis]
  congr 1
  funext x
  cases x <;> rfl

private theorem padded_relabel {L A B : Type} [Fintype A] [Fintype B]
    (e : L ⊕ A ≃ L ⊕ B) (fixed : ∀ x, e (.inl x) = .inl x) (ψ : Ket L) :
    relabel e (cleanInput ψ) = cleanInput ψ := by
  have data (w : L ⊕ B → Bool) : (w ∘ e) ∘ Sum.inl = w ∘ Sum.inl := funext fun x => congrArg w (fixed x)
  have zero (w : L ⊕ B → Bool) : (∀ a : A, w (e (.inr a)) = false) ↔ ∀ b : B, w (.inr b) = false := by
    constructor
    · intro h b
      obtain ⟨a, ha⟩ := e.surjective (.inr b)
      cases a with
      | inl l => rw [fixed] at ha; cases ha
      | inr a => exact ha ▸ h a
    · intro h a
      obtain ⟨b, hb⟩ := Relay.fixed_right e fixed a
      rw [hb]
      exact h b
  funext w
  simp only [relabel,cleanInput,data,Function.comp_apply,zero]

private def oldFirst {L R W K : Type} (e : L ⊕ R ≃ W) :
    W ⊕ (W ⊕ K) ≃ L ⊕ (R ⊕ (W ⊕ K)) :=
  ((Equiv.sumAssoc W W K).symm.trans ((Equiv.sumCongr (Equiv.sumComm W W) (Equiv.refl K)).trans
    (Equiv.sumAssoc W W K))).trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumAssoc L R _))

private theorem pack_returned {L R W K : Type} [Fintype R] [Fintype W] [Fintype K]
    (e : L ⊕ R ≃ W) (ψ : Ket L) :
    relabel (oldFirst (K := K) e)
      (tensor (Relay.vacuum W) (tensor (relabel e (tensor ψ (Relay.vacuum R))) (Relay.vacuum K))) =
      cleanInput ψ := by
  rw [clean_tensor,← show Relay.vacuum (R ⊕ (W ⊕ K)) = NativeBank.basis _ from rfl,
    vacuum_pair R (W ⊕ K),vacuum_pair W K]
  have new (w : W) : oldFirst (K := K) e (.inl w) = .inr (.inr (.inl w)) := rfl
  have data (l : L) : oldFirst (K := K) e (.inr (.inl (e (.inl l)))) = .inl l := by simp [oldFirst]
  have resources (r : R) : oldFirst (K := K) e (.inr (.inl (e (.inr r)))) = .inr (.inl r) := by simp [oldFirst]
  have rest (k : K) : oldFirst e (.inr (.inr k)) = .inr (.inr (.inr k)) := rfl
  funext x
  simp only [relabel,tensor,Function.comp_def,new,data,resources,rest]
  ring

private theorem rename_twice {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (l : Layer A) : (l.rename f).rename g = l.rename (f.trans g) := by
  cases l with
  | mk gs h =>
    simp only [Layer.rename, List.map_map]
    congr 1
    apply List.map_congr_left
    intro gate _
    cases gate <;> simp [Gate.rename, Finset.map_map]

private theorem cleanup_on_tensor {L R W : Type} [DecidableEq L] [DecidableEq R]
    [Fintype W] [DecidableEq W] (s : Relay.Exterior (Fintype.card W)) (e : L ⊕ R ≃ W)
    (p : Program R) (ψ : Ket L) (ρ : Ket R) (η : Ket (W ⊕ Relay.HandoffRest s)) :
    let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
    let f := r.trans (Fintype.equivFin W).toEmbedding
    let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
      (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
    Circuit.run (livePrefix s (p.map (Layer.rename f))) (tensor (relabel e (tensor ψ ρ)) η) =
      tensor (relabel e (tensor ψ (Circuit.run p ρ))) η := by
  let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
  let f := r.trans (Fintype.equivFin W).toEmbedding
  let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
    (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
  have same : f.trans (Fintype.equivFin W).symm.toEmbedding = r := by
    ext i
    exact Equiv.symm_apply_apply _ _
  have pad : parallel ([] : Program L) p = p.map (Layer.rename Function.Embedding.inr) := by
    simp [parallel, parallelLayer, idle, Layer.rename]
  have mapped : (p.map (Layer.rename f)).map (Layer.rename (Fintype.equivFin W).symm.toEmbedding) =
      (parallel ([] : Program L) p).map (Layer.rename e.toEmbedding) := by
    simp [pad, List.map_map, Function.comp_def, rename_twice, same, r]
  change Circuit.run (livePrefix s (p.map (Layer.rename f))) (tensor (relabel e (tensor ψ ρ)) η) = _
  rw [livePrefix, mapped, parallel_run, rename_run, parallel_run, run_nil, run_nil]

/-- The first three factory clocks also retire the physical output rails of
    the second relay. The rest of the factory runs during data restoration. -/
theorem run_with_relocated_cleanup_interleaved {L R W : Type} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    (e : L ⊕ R ≃ W) (prep unprep : Program R) (clocks : CleanupPrefix unprep)
    (ρ : Ket R) (undo : Circuit.run unprep ρ = Relay.vacuum R)
    (left mid right : Program W) (leftCliff : GeneralClifford.IsClifford left)
    (rightCliff : GeneralClifford.IsClifford right) (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (exactAction : ∀ ψ, β • Circuit.run right (Circuit.run mid (Circuit.run left (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Register) (q : Program (L ⊕ a.Wire)), Clean q U ∧
      depth q = max (depth prep) 26 + (13 + max (depth mid) 5) + max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*(Fintype.card W)^2+47*Fintype.card W := by
  let s := Relay.numberedExteriors left right leftCliff rightCliff
  let a : Register := ⟨R ⊕ s.Scratch,inferInstance,inferInstance⟩
  let E := (Equiv.sumAssoc L R s.Scratch).symm.trans (Equiv.sumCongr e (Equiv.refl s.Scratch))
  let exit := E.trans (namedExitHandoffLayout s)
  let _ : DecidableEq (Relay.HandoffRest s) := inferInstanceAs
    (DecidableEq (Relay.ReturnScratch _ s.InWork s.OutWork ⊕ Relay.Retired _))
  let pre := parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))
  let r := (Function.Embedding.inr : R ↪ L ⊕ R).trans e.toEmbedding
  let f := r.trans (Fintype.equivFin W).toEmbedding
  let c := clocks.rename f
  let early : Program R := [clocks.first, clocks.second, clocks.third]
  let folded := namedExitHandoff s mid ++ boundary (namedCoreInto s) c.selected c.first c.second c.third c.phase c.separate
  let core := folded.map (Layer.rename E.symm.toEmbedding)
  let post := (Relay.selectiveReturn e.symm clocks.rest (Relay.retireHandoff s)).map
    (Layer.rename exit.symm.toEmbedding)
  let ρ' := Circuit.run early ρ
  have finishes : Circuit.run clocks.rest ρ' = Relay.vacuum R := by
    rw [← run_append]
    exact (congrArg (fun q => Circuit.run q ρ) clocks.tape).symm.trans undo
  obtain ⟨γ,γunit,relayExact⟩ := Relay.named_handoff_exact left right mid leftCliff rightCliff
  have nonzero : β ≠ 0 := by intro h; simp [h] at βunit
  refine ⟨a, pre ++ core ++ post, ⟨γ*β⁻¹,by rw [norm_mul,norm_inv,γunit,βunit,inv_one,one_mul],?_⟩, ?_, ?_⟩
  · intro ψ
    have ready : Circuit.run pre (cleanInput ψ) = tensor ψ (tensor (Circuit.run prep (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))) := by
      change Circuit.run (parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))) (cleanInput ψ) = _
      rw [clean_tensor, show (basis fun _ : R ⊕ s.Scratch => false) = Relay.vacuum (R ⊕ s.Scratch) from rfl,
        vacuum_pair, parallel_run, parallel_run, run_nil, Relay.prepare_resources_fused_eq]
    have renamed (ξ : Ket R) (η : Ket s.Scratch) : relabel E (tensor ψ (tensor ξ η)) = tensor (relabel e (tensor ψ ξ)) η := by
      funext x
      exact (mul_assoc ..).symm
    have coreOut : relabel exit (Circuit.run core (Circuit.run pre (cleanInput ψ))) = (γ*β⁻¹) •
        tensor (relabel e (tensor (U ψ) ρ')) (tensor (Relay.vacuum W) (Relay.handoffResidual s)) := by
      have unscale : Circuit.run right (Circuit.run mid (Circuit.run left (relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))))) =
          β⁻¹ • relabel e (tensor (U ψ) ρ) := by
        rw [← exactAction ψ, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
      rw [ready, ← relabel_cancel E (tensor ψ (tensor (Circuit.run prep (Relay.vacuum R))
        (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch)))), renamed]
      change relabel exit (Circuit.run (folded.map (Layer.rename E.symm.toEmbedding)) _) = _
      rw [rename_run, show exit = E.trans (namedExitHandoffLayout s) from rfl]
      change relabel (namedExitHandoffLayout s) (relabel E (relabel E.symm _)) = _
      rw [show ∀ v : Ket (W ⊕ s.Scratch), relabel E (relabel E.symm v) = v from relabel_cancel E.symm]
      let χ := relabel e (tensor ψ (Circuit.run prep (Relay.vacuum R)))
      let ξ := tensor χ (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))
      change relabel (namedExitHandoffLayout s) (Circuit.run folded ξ) = _
      have scheduled := named_prefix_exact s mid c.selected c.first c.second c.third c.phase c.safe c.separate ξ
      change relabel (namedExitHandoffLayout s) (Circuit.run folded ξ) = _ at scheduled
      rw [scheduled]
      change Circuit.run (livePrefix s [c.first,c.second,c.third])
        (relabel (Relay.namedHandoffLayout s) (Circuit.run (Relay.namedHandoff s mid)
          (tensor χ (Circuit.run (Relay.prepareResources s) (Relay.vacuum s.Scratch))))) = _
      rw [relayExact χ, show Circuit.run right (Circuit.run mid (Circuit.run left χ)) = _ from unscale]
      rw [← linearRun_apply, map_smul, linearRun_apply]
      have moveFactor (η : Ket (W ⊕ Relay.HandoffRest s)) (χ : Ket W) :
          tensor (β⁻¹ • χ) η = β⁻¹ • tensor χ η := by
        funext x
        simp only [tensor, Pi.smul_apply, smul_eq_mul]
        ring
      rw [moveFactor, ← linearRun_apply, map_smul, linearRun_apply, smul_smul]
      congr 1
      exact cleanup_on_tensor s e early (U ψ) ρ _
    have returnAction : Circuit.run post (Circuit.run core (Circuit.run pre (cleanInput ψ))) = (γ*β⁻¹) •
        relabel exit.symm (tensor (Relay.vacuum W)
          (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))) := by
      conv_lhs => arg 2; rw [← relabel_cancel exit (Circuit.run core (Circuit.run pre (cleanInput ψ))), coreOut]
      change Circuit.run ((Relay.selectiveReturn e.symm clocks.rest (Relay.retireHandoff s)).map (Layer.rename exit.symm.toEmbedding)) _ = _
      have ret := Relay.selective_return_exact e.symm clocks.rest (Relay.retireHandoff s) (U ψ) ρ'
        (Relay.handoffResidual s) finishes (Relay.retire_handoff_exact s)
      rw [Equiv.symm_symm] at ret
      rw [rename_run, ← linearRun_apply,map_smul,linearRun_apply,ret,relabel_scale]
    rw [run_append, run_append, returnAction]
    have ecomp : ∀ x : L, ((oldFirst (K := Relay.HandoffRest s) e).symm.trans exit.symm) (.inl x) = .inl x := by
      intro x
      apply exit.injective
      change exit (exit.symm ((oldFirst e).symm (.inl x))) = exit (.inl x)
      rw [Equiv.apply_symm_apply]
      show (oldFirst e).symm (.inl x) = namedExitHandoffLayout s (E (.inl x))
      change Sum.inr (Sum.inl (e (.inl x))) = namedExitHandoffLayout s (.inl (e (.inl x)))
      rw [named_exit_layout_old]
    congr 1
    let returned := tensor (Relay.vacuum W)
      (tensor (relabel e (tensor (U ψ) (Relay.vacuum R))) (Relay.vacuum (Relay.HandoffRest s)))
    change relabel exit.symm returned = _
    rw [← relabel_cancel (oldFirst (K := Relay.HandoffRest s) e) returned, pack_returned]
    exact padded_relabel _ ecomp _
  · have hpre : depth pre = max (depth prep) 26 := by
      change depth (parallel ([] : Program L) (parallel prep (Relay.prepareResourcesFused s))) = _
      rw [parallel_depth,parallel_depth,Relay.prepare_resources_fused_depth]
      exact Nat.zero_max _
    have hcore : depth core = (13 + max (depth mid) 5) + 3 := by
      rw [show depth core = depth folded from List.length_map _]
      have add (p q : Program (W ⊕ s.Scratch)) : depth (p ++ q) = depth p + depth q := List.length_append
      change depth (namedExitHandoff s mid ++ boundary (namedCoreInto s) c.selected c.first c.second c.third c.phase c.separate) = _
      rw [add, named_exit_handoff_depth, boundary_depth]
    have hpost : depth post = max 5 (depth clocks.rest) := by
      have hrename : depth post = depth (Relay.selectiveReturn e.symm clocks.rest (Relay.retireHandoff s)) :=
        List.length_map _
      rw [hrename,Relay.selective_return_depth,Relay.retire_handoff_depth]
      omega
    calc
      depth (pre ++ core ++ post) = depth pre + depth core + depth post := by
        simp only [depth,List.length_append]
      _ = _ := by rw [hpre,hcore,hpost]; have len := clocks.rest_depth; omega
  · change Fintype.card (L ⊕ (R ⊕ s.Scratch)) ≤ _
    let numbered := Equiv.sumCongr (Fintype.equivFin W) (Equiv.refl s.Scratch)
    rw [Fintype.card_congr (E.trans numbered)]
    exact s.total_width

end
end DepthReduction.Efficient.Turn

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit NativeBank

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {A L R : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

private theorem tensor_vacuum_pair (I J : Type) [Fintype I] [Fintype J] :
    Relay.vacuum (I ⊕ J) = tensor (Relay.vacuum I) (Relay.vacuum J) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem clean_tensor_scalar {I J : Type} [Fintype J] (z : ℂ) (ψ : Ket I) :
    z • cleanInput (A := J) ψ = cleanInput (z • ψ) := by
  funext w
  simp [cleanInput, Pi.smul_apply, smul_eq_mul, mul_ite]

/-- Charge the first three cleanup clocks only once, by retiring the second
relay rails in those same layers. -/
theorem compile_with_factories_interleaved {q : ℕ} (c : NamedClocks A (q+1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R) (clocks : Relay.ExitPrefill.CleanupPrefix unprep)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out = max (depth prep) 26 + (13 + max (q+1+5*q) 5) + max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*c.liveCount^2+47*c.liveCount := by
  let E : L ⊕ (R ⊕ c.Workspace) ≃ A ⊕ c.Workspace :=
    (Equiv.sumAssoc L R c.Workspace).symm.trans (Equiv.sumCongr e (Equiv.refl c.Workspace))
  let pre : Program (R ⊕ c.Workspace) := parallel prep []
  let post : Program (R ⊕ c.Workspace) := parallel unprep []
  let σ := tensor ρ (Relay.vacuum c.Workspace)
  have assembled (ψ : Ket L) (χ : Ket R) :
      relabel E (tensor ψ (tensor χ (Relay.vacuum c.Workspace))) =
        cleanInput (relabel e (tensor ψ χ)) := by
    rw [clean_tensor]
    funext w
    exact (mul_assoc ..).symm
  have clearAll : run post σ = Relay.vacuum (R ⊕ c.Workspace) := by
    change run (parallel unprep []) (tensor ρ (Relay.vacuum c.Workspace)) = _
    rw [parallel_run, clear, run_nil, tensor_vacuum_pair R c.Workspace]
  have exactAction (ψ : Ket L) :
      β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
        (tensor ψ (run pre (Relay.vacuum (R ⊕ c.Workspace))))))) =
        relabel E (tensor (U ψ) σ) := by
    change β • run c.lastPivot (run c.middlePivot (run c.firstPivot (relabel E
      (tensor ψ (run (parallel prep []) (Relay.vacuum (R ⊕ c.Workspace))))))) = _
    rw [tensor_vacuum_pair R c.Workspace, parallel_run, run_nil, assembled, ← run_append, ← run_append,
      ← List.append_assoc,
      c.pivot_exact, clean_tensor_scalar, action]
    exact (assembled (U ψ) ρ).symm
  obtain ⟨a, out, exact, dep, width⟩ := Turn.run_with_relocated_cleanup_interleaved E pre post (clocks.extendRight (R := c.Workspace)) σ clearAll
    c.firstPivot c.middlePivot c.lastPivot c.firstPivot_clifford c.lastPivot_clifford
    U β βunit exactAction
  refine ⟨a,out,exact,?_,width⟩
  have preDepth : depth pre = depth prep := by
    change depth (parallel prep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  have postDepth : depth post = depth unprep := by
    change depth (parallel unprep ([] : Program c.Workspace)) = _
    rw [parallel_depth, show depth ([] : Program c.Workspace) = 0 from rfl, Nat.max_zero]
  rw [dep, preDepth, postDepth, c.middlePivot_depth]

/-- The supported cleanup schedule also covers very short programs, using
the ordinary handoff when three cleanup layers are unavailable. -/
theorem compile_with_factories_exit_clocks {q : ℕ} (c : NamedClocks A (q+1)) (e : L ⊕ R ≃ A)
    (prep unprep : Program R) (clocks : Factory.Schedule.TreeClock.ExitClocks unprep)
    (ρ : Ket R) (clear : run unprep ρ = Relay.vacuum R)
    (U : Ket L → Ket L) (β : ℂ) (βunit : ‖β‖ = 1)
    (action : ∀ ψ, β • run c.program (relabel e (tensor ψ (run prep (Relay.vacuum R)))) =
      relabel e (tensor (U ψ) ρ)) :
    ∃ (a : Paper.Composition.Register) (out : Program (L ⊕ a.Wire)),
      Clean out U ∧
      depth out ≤ max (depth prep) 26 + (13 + max (q+1+5*q) 5) + max 8 (depth unprep) ∧
      Fintype.card (L ⊕ a.Wire) ≤ 200*c.liveCount^2+47*c.liveCount := by
  by_cases long : 3 ≤ depth unprep
  · obtain ⟨a, out, exact, dep, width⟩ := compile_with_factories_interleaved c e prep unprep
      (Relay.ExitPrefill.CleanupPrefix.ofExitClocks clocks long) ρ clear U β βunit action
    exact ⟨a, out, exact, dep.le, width⟩
  · obtain ⟨a, out, exact, dep, width⟩ :=
      compile_with_factories_exact_depth c e prep unprep ρ clear U β βunit action
    exact ⟨a, out, exact, by omega, width⟩

end
end DepthReduction.Efficient.Pivots.NamedClocks
