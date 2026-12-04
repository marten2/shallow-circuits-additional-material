module

public import DepthReduction.Efficient.RelayExitClocks
public import DepthReduction.Efficient.RelayExitHandoff
public import DepthReduction.Efficient.RelayRailDelay

/-! # A three-clock cleanup prefix shared with relay retirement -/

@[expose] public section
namespace DepthReduction.Efficient.Relay.ExitPrefill

open Circuit

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {W : Type} [DecidableEq W]

def railInto (e : Core n ↪ W) : (Fin n ⊕ Fin n) ↪ W where
  toFun := e ∘ Sum.elim outputWire retiredWire
  inj' := by
    intro a b same
    have h := e.injective same
    cases a <;> cases b <;> simp_all [outputWire, retiredWire]

def liveInto (e : Core n ↪ W) : Fin n ↪ W := Function.Embedding.inl.trans (railInto e)

private theorem layer_eq {A : Type} [DecidableEq A] {l r : Layer A}
    (h : l.gates = r.gates) : l = r := by
  cases l
  cases r
  cases h
  rfl

private theorem rename_trans {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (g : Gate A) : (g.rename e).rename f = g.rename (e.trans f) := by
  cases g <;> simp [Gate.rename, Finset.map_map]

private theorem rename_layer_trans {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e : A ↪ B) (f : B ↪ C) (l : Layer A) : (l.rename e).rename f = l.rename (e.trans f) := by
  apply layer_eq
  simp [Layer.rename, List.map_map, Function.comp_def, rename_trans]

private theorem copy_compat (e : Core n ↪ W) (selected : Finset (Fin n)) :
    (RailDelay.copyLayer selected).rename (railInto e) = (flipOn selected).rename e := by
  apply layer_eq
  simp only [RailDelay.copyLayer, flipOn, Layer.rename, List.map_map]
  apply List.map_congr_left
  intro i _
  rfl

private theorem flip_has_support (e : Core n ↪ W) (selected : Finset (Fin n))
    (g : Gate W) (hg : g ∈ ((flipOn selected).rename e).gates) (q : W) (hq : q ∈ g.support) :
    ∃ i ∈ selected, q = e (outputWire i) ∨ q = e (retiredWire i) := by
  change g ∈ (flipOn selected).gates.map (Gate.rename e) at hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  change orig ∈ selected.toList.map flipGate at ho
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
  rw [Gate.support_rename, flipGate_support] at hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
  exact ⟨i, Finset.mem_toList.mp hi, (Finset.mem_insert.mp ha).imp (congrArg e) (congrArg e ∘ Finset.mem_singleton.mp)⟩

theorem flip_layer_disjoint (e : Core n ↪ W) (selected : Finset (Fin n)) (l : Layer (Fin n))
    (away : ∀ g ∈ l.gates, Disjoint g.support selected) :
    ∀ f ∈ ((flipOn selected).rename e).gates, ∀ g ∈ (l.rename (liveInto e)).gates,
      Disjoint f.support g.support := by
  intro f hf g hg
  change g ∈ l.gates.map (Gate.rename (liveInto e)) at hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  refine Finset.disjoint_left.mpr fun q hq hr => ?_
  obtain ⟨i, hi, eq | eq⟩ := flip_has_support e selected f hf q hq <;>
    rw [Gate.support_rename] at hr <;>
    obtain ⟨j, hj, link⟩ := Finset.mem_map.mp hr
  · have ij : j = i := by
      have rel : e (outputWire j) = e (outputWire i) := link.trans eq
      simpa [outputWire] using e.injective rel
    subst j
    exact (Finset.disjoint_left.mp (away orig ho)) hj hi
  · have bad : outputWire j = retiredWire i := e.injective (link.trans eq)
    simp [outputWire, retiredWire] at bad

private theorem phase_spec (e : Core n ↪ W) (selected : Finset (Fin n))
    (l : Layer (Fin n)) (pure : ∀ g ∈ l.gates, ∃ i ∈ selected, g = .T i) :
    ∀ g ∈ (l.rename (liveInto e)).gates, ∃ q, g = .T q ∧ ∀ i ∈ selected, q ≠ e (retiredWire i) := by
  intro g hg
  change g ∈ l.gates.map (Gate.rename (liveInto e)) at hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  obtain ⟨j, _, rfl⟩ := pure orig ho
  refine ⟨e (outputWire j), rfl, ?_⟩
  intro i _ h
  have bad := e.injective h
  simp [outputWire, retiredWire] at bad

variable (e : Core n ↪ W) (selected : Finset (Fin n)) (one two three : Layer (Fin n))
variable (pure : ∀ g ∈ one.gates, ∃ i ∈ selected, g = .T i)
variable (last : ∀ g ∈ three.gates, Disjoint g.support selected)

include pure in
theorem first_phase_disjoint : ∀ g ∈ one.gates, Disjoint g.support selectedᶜ := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := pure g hg
  simpa [Gate.support] using hi

/-- A phase clock, a fanout clock, and the next disjoint clock consume the
same three slots when the final relay CNOTs are attached. -/
def boundary : Program W :=
  interleave ((flipOn selectedᶜ).rename e) ((flipOn selected).rename e)
    (one.rename (liveInto e)) (three.rename (liveInto e))
    [(RailDelay.layer selected two).rename (railInto e)] []
    (flip_layer_disjoint e selectedᶜ one (first_phase_disjoint selected one pure)) (flip_layer_disjoint e selected three last)

theorem boundary_depth : depth (boundary e selected one two three pure last) = 3 := rfl

theorem boundary_exact [Fintype W]
    (safe : ∀ g ∈ two.gates, RailDelay.CanDelay selected g) (ψ : Ket W) :
    run (boundary e selected one two three pure last) ψ =
      run ((flipLayer.rename e) :: [one, two, three].map (Layer.rename (liveInto e))) ψ := by
  let front := (flipOn selectedᶜ).rename e
  let deferred := (flipOn selected).rename e
  let phase := one.rename (liveInto e)
  let mid := two.rename (liveInto e)
  let mid' := (RailDelay.layer selected two).rename (railInto e)
  let finish := three.rename (liveInto e)
  have moved (φ : Ket W) : run ([mid'] ++ [deferred]) φ = run (deferred :: [mid]) φ := by
    have h := RailDelay.delay_placed (railInto e) selected [two] (by
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact safe) φ
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, rename_layer_trans,
      copy_compat, front, deferred, mid, mid', liveInto] using h.symm
  have exchange (φ : Ket W) : run [phase, deferred] φ = run [deferred, phase] φ :=
    phase_runs_before_flip e selected phase (phase_spec e selected one pure) φ
  have disFront : ∀ f ∈ front.gates, ∀ g ∈ phase.gates, Disjoint f.support g.support :=
    flip_layer_disjoint e selectedᶜ one (first_phase_disjoint selected one pure)
  have disBack : ∀ f ∈ deferred.gates, ∀ g ∈ finish.gates, Disjoint f.support g.support :=
    flip_layer_disjoint e selected three last
  have split : run [front, deferred] ψ = run [flipLayer.rename e] ψ := by
    simpa only [front, deferred, List.map_cons, List.map_nil] using
      RailDelay.run_renamed_eq e [flipOn selectedᶜ, flipOn selected] [flipLayer] (split_last_flip selected) ψ
  change run (interleave front deferred phase finish [mid'] [] disFront disBack) ψ = _
  rw [interleave_exact front deferred phase finish [mid] [mid'] [] disFront disBack exchange moved]
  change run ([front, deferred] ++ [phase, mid, finish]) ψ =
    run ([flipLayer.rename e] ++ [phase, mid, finish]) ψ
  rw [run_append, run_append, split]

section Named

variable [Fintype W]
variable (s : Exterior (Fintype.card W))

local instance restEq : DecidableEq (HandoffRest s) :=
  inferInstanceAs (DecidableEq (ReturnScratch _ s.InWork s.OutWork ⊕ Retired _))

/-- A numbered cleanup prefix on the relocated live wires, restored to the
logical register's names. -/
def livePrefix (p : Program (Fin (Fintype.card W))) : Program (W ⊕ (W ⊕ HandoffRest s)) :=
  parallel (p.map (Layer.rename (Fintype.equivFin W).symm.toEmbedding)) []

private theorem layout_prefix (p : Program (Fin (Fintype.card W))) :
    p.map (Layer.rename (liveInto (namedCoreInto s))) =
      (livePrefix s p).map (Layer.rename (namedExitHandoffLayout s).symm.toEmbedding) := by
  have pad (q : Program W) : parallel q ([] : Program (W ⊕ HandoffRest s)) = q.map (parallelLayer · idle) := by
    cases q <;> rfl
  simp only [livePrefix, pad, List.map_map]
  apply List.map_congr_left
  intro l _
  apply layer_eq
  simp only [Function.comp_apply, parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil,
    List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply, rename_trans]
  apply congrArg (fun f : Fin (Fintype.card W) ↪ (W ⊕ s.Scratch) => g.rename f)
  ext i
  apply (namedExitHandoffLayout s).injective
  calc
    _ = Sum.inl ((Fintype.equivFin W).symm i) := named_exit_layout_live s i
    _ = _ := by simp

private theorem relabel_back {A B : Type} (e : A ≃ B) (φ : Ket A) :
    relabel e.symm (relabel e φ) = φ := by
  funext w
  apply congrArg φ
  funext j
  simp [Function.comp_def]

theorem named_prefix_exact (m : Program W) (chosen : Finset (Fin (Fintype.card W)))
    (a b c : Layer (Fin (Fintype.card W))) (ha : ∀ g ∈ a.gates, ∃ i ∈ chosen, g = .T i)
    (hb : ∀ g ∈ b.gates, RailDelay.CanDelay chosen g) (hc : ∀ g ∈ c.gates, Disjoint g.support chosen)
    (φ : Ket (W ⊕ s.Scratch)) :
    relabel (namedExitHandoffLayout s)
      (run (namedExitHandoff s m ++ boundary (namedCoreInto s) chosen a b c ha hc) φ) =
      run (livePrefix s [a,b,c]) (relabel (namedHandoffLayout s) (run (namedHandoff s m) φ)) := by
  let q := livePrefix s [a,b,c]
  let E := namedExitHandoffLayout s
  let ξ := run (namedExitHandoff s m) φ
  rw [run_append, boundary_exact (namedCoreInto s) chosen a b c ha hc hb,
    layout_prefix s [a,b,c]]
  change relabel E (run ([namedLeaveRear s] ++ q.map (Layer.rename E.symm.toEmbedding)) ξ) = _
  rw [run_append]
  have placed (χ : Ket (W ⊕ s.Scratch)) :
      relabel E (run (q.map (Layer.rename E.symm.toEmbedding)) χ) = run q (relabel E χ) := by
    conv_lhs => arg 2; arg 2; rw [← relabel_back E χ]
    rw [rename_run]
    simpa only [Equiv.symm_symm] using relabel_back E.symm (run q (relabel E χ))
  rw [placed, ← run_append]
  exact congrArg (run q) (named_exit_handoff_exact s m φ)

end Named
end
end DepthReduction.Efficient.Relay.ExitPrefill
