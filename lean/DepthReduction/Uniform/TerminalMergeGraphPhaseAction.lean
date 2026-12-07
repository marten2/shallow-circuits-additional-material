module

public import DepthReduction.Uniform.TerminalMergeGraphScatterSchedule
public import DepthReduction.Uniform.TerminalMergeGraphScatterAction

/-! # Identify the numbered program with the exact native GraphPhase construction -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev GraphData {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) :=
  {i : Fin n // ∀ p : GraphPort c, place (graphPortRes p) ≠ i}

attribute [local instance] graphPortDecidableEq

local instance graphDataFintype {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) : Fintype (GraphData place) :=
  Fintype.ofFinite _

/-- Split off precisely the graph scratch, retaining every other wire
as part of the arbitrary ambient state. -/
def graphScratchLayout {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) : GraphData place ⊕ GraphPort c ≃ Fin n := by
  let f : GraphData place ⊕ GraphPort c → Fin n := Sum.elim Subtype.val (fun p => place (graphPortRes p))
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    rcases a with a | p <;> rcases b with b | q
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (a.property q eq.symm).elim
    · exact (b.property p eq).elim
    · exact congrArg Sum.inr (graphPortRes_injective c (place.injective eq))
  · intro i
    by_cases has : ∃ p : GraphPort c, place (graphPortRes p) = i
    · obtain ⟨p,eq⟩ := has
      exact ⟨.inr p,eq⟩
    · exact ⟨.inl ⟨i,fun p eq => has ⟨p,eq⟩⟩,rfl⟩

@[simp] theorem graphScratchLayout_left {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (i : GraphData place) :
    graphScratchLayout place (.inl i) = i.val := rfl

@[simp] theorem graphScratchLayout_right {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (p : GraphPort c) :
    graphScratchLayout place (.inr p) = place (graphPortRes p) := rfl

def graphDataControl {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool) (p : GraphPort c) :
    GraphData place :=
  ⟨place (.inl (graphControlHead second p)),fun q eq => graphPortRes_ne_control second q p (place.injective eq)⟩

theorem physicalGraphScatter_run_eq {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (second : Bool) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket ((GraphData place) ⊕ GraphPort c)) :
    run [physicalGraphScatter old inj place second cap] (relabel (graphScratchLayout place) ψ) =
      relabel (graphScratchLayout place)
        (run [Scatter.layer (some ∘ graphDataControl place second)] ψ) := by
  let e := graphScratchLayout place
  let edges := graphEdgesInKeyOrder old cap
  funext x
  rw [physicalGraphScatter_action]
  change ψ (graphScatterWord place second edges x ∘ e) =
    sweep (Scatter.layer (some ∘ graphDataControl place second)).gates ψ (x ∘ e)
  rw [Scatter.layer_act]
  apply congrArg ψ
  funext i
  cases i with
  | inl a =>
    change graphScatterWord place second edges x a.val = x a.val
    exact graphScatterWord_outside place second edges x a.val a.property
  | inr p =>
    change graphScatterWord place second edges x (place (graphPortRes p)) =
      (x (place (graphPortRes p)) ^^ x (place (.inl (graphControlHead second p))))
    rw [graphScatterWord_port,ite_eq_left ((graphEdgesInKeyOrder_mem old inj cap p).mpr (covers p))]

private theorem hadamard_sweep_perm {W : Type*} [DecidableEq W] {xs ys : List W}
    (order : xs.Perm ys) (ψ : Ket W) : sweep (xs.map Gate.H) ψ = sweep (ys.map Gate.H) ψ := by
  induction order generalizing ψ with
  | nil => rfl
  | cons x _ ih => simpa only [List.map_cons,sweep_cons] using ih ((Gate.H x).act ψ)
  | swap x y zs =>
    simp only [List.map_cons,sweep_cons]
    by_cases same : x = y
    · subst y; rfl
    · rw [ExtractionOrdering.gate_commute (.H x) (.H y) (by simp [Gate.support,same])]
  | trans _ _ ih ih' => exact (ih ψ).trans (ih' ψ)

private theorem physicalGraphHadamard_run_eq {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n)
    (ls : List (GraphPort c)) (nd : ls.Nodup) (cover : ∀ p : GraphPort c, p ∈ ls)
    (ψ : Ket (GraphData place ⊕ GraphPort c)) :
    run [physicalGraphHadamard old inj place] (relabel (graphScratchLayout place) ψ) =
      relabel (graphScratchLayout place)
        (run [CoherentWrite.boundary (A := GraphData place) ls nd] ψ) := by
  let rank := descriptorRank (graphPortKey old) (graphPortKey_injective old inj)
  let wire := fun p : GraphPort c => place (graphPortRes p)
  let order := (List.finRange _).map rank.symm
  have perm : order.Perm ls := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map rank.symm.injective) nd).mpr
    intro p
    have appears : p ∈ order := List.mem_map.mpr ⟨rank p,List.mem_finRange _,rank.symm_apply_apply _⟩
    exact ⟨fun _ => cover p,fun _ => appears⟩
  rw [run_singleton,run_singleton,← rename_sweep]
  have left : (physicalGraphHadamard old inj place).gates = (order.map wire).map Gate.H := by
    simp only [physicalGraphHadamard,order,wire,rank,List.map_map,Function.comp_def]
  have right : (CoherentWrite.boundary (A := GraphData place) ls nd).gates.map
      (Gate.rename (graphScratchLayout place).toEmbedding) = (ls.map wire).map Gate.H := by
    simp only [CoherentWrite.boundary,CoherentWrite.had,wire,List.map_map,Function.comp_def,Gate.rename,
      Equiv.coe_toEmbedding,graphScratchLayout_right]
  rw [left,right]
  exact hadamard_sweep_perm (perm.map wire) _

/-- The placed five clocks agree on every joint input with the original
GraphPhase construction, which supplies the exact phase and scratch
cleanup under its usual zero-scratch condition. -/
theorem physicalGraphPhaseProgram_run_eq {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket (GraphData place ⊕ GraphPort c)) :
    run (physicalGraphPhaseProgram old inj place cap) (relabel (graphScratchLayout place) ψ) =
      relabel (graphScratchLayout place) (run
        (GraphPhase.compile (graphDataControl place false) (graphDataControl place true)) ψ) := by
  let e := graphScratchLayout place
  let u := physicalGraphScatter old inj place false cap
  let v := physicalGraphScatter old inj place true cap
  let hd := physicalGraphHadamard old inj place
  let localV := Scatter.layer (some ∘ graphDataControl place true)
  let localU := Scatter.layer (some ∘ graphDataControl place false)
  let bs : List (GraphPort c) := CoherentWrite.controls
  have nd : bs.Nodup := Finset.nodup_toList _
  have mem (p : GraphPort c) : p ∈ bs := Finset.mem_toList.mpr (Finset.mem_univ _)
  let hdRev := CoherentWrite.boundary (A := GraphData place) bs.reverse (List.nodup_reverse.mpr nd)
  let hdFwd := CoherentWrite.boundary (A := GraphData place) bs nd
  have load (χ : Ket (GraphData place ⊕ GraphPort c)) :
      sweep v.gates (relabel e χ) = relabel e (sweep localV.gates χ) :=
    physicalGraphScatter_run_eq old inj place true cap covers χ
  have middle (χ : Ket (GraphData place ⊕ GraphPort c)) :
      sweep u.gates (relabel e χ) = relabel e (sweep localU.gates χ) :=
    physicalGraphScatter_run_eq old inj place false cap covers χ
  have hadRev (χ : Ket (GraphData place ⊕ GraphPort c)) :
      sweep hd.gates (relabel e χ) = relabel e (sweep hdRev.gates χ) :=
    physicalGraphHadamard_run_eq old inj place bs.reverse (List.nodup_reverse.mpr nd)
      (fun p => List.mem_reverse.mpr (mem p)) χ
  have hadFwd (χ : Ket (GraphData place ⊕ GraphPort c)) :
      sweep hd.gates (relabel e χ) = relabel e (sweep hdFwd.gates χ) :=
    physicalGraphHadamard_run_eq old inj place bs nd mem χ
  change sweep v.gates (sweep hd.gates (sweep u.gates (sweep hd.gates (sweep v.gates (relabel e ψ))))) =
    relabel e (sweep localV.gates (sweep hdFwd.gates (sweep localU.gates (sweep hdRev.gates (sweep localV.gates ψ)))))
  rw [load,hadRev,middle,hadFwd,load]

theorem physicalGraphPhaseProgram_clean {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (cap : ℕ)
    (covers : ∀ p : GraphPort c, graphPortKey old p < cap)
    (ψ : Ket (GraphData place)) :
    run (physicalGraphPhaseProgram old inj place cap) (relabel (graphScratchLayout place) (cleanInput ψ)) =
      relabel (graphScratchLayout place) (cleanInput (fun x =>
        GraphPhase.phase (graphDataControl place false) (graphDataControl place true) x * ψ x)) := by
  rw [physicalGraphPhaseProgram_run_eq old inj place cap covers,GraphPhase.exact_action]

end

end DepthReduction.Uniform.TerminalMergeReceiver
