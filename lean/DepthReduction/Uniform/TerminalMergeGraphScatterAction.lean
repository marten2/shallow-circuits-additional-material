module

public import DepthReduction.Uniform.TerminalMergeGraphScatterChart

/-! # Exact arbitrary-ket action of a numbered graph scatter clock -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData CircuitCode

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local instance graphPortDecidableEq (c : ActiveChain) : DecidableEq (GraphPort c) := Classical.decEq _

/-- The basis-word change copies the selected control into each graph
port. Wires outside the port set retain their values. -/
def graphScatterWord {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool)
    (edges : List (GraphPort c)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x i ^^ (by
    classical
    exact if h : ∃ p ∈ edges, place (graphPortRes p) = i then
      x (place (.inl (graphControlHead second h.choose))) else false)

theorem graphScatterWord_port {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool)
    (edges : List (GraphPort c)) (x : Fin n → Bool) (p : GraphPort c) :
    graphScatterWord place second edges x (place (graphPortRes p)) =
      (x (place (graphPortRes p)) ^^ (if p ∈ edges then x (place (.inl (graphControlHead second p))) else false)) := by
  classical
  by_cases on : p ∈ edges
  · have existsP : ∃ q ∈ edges, place (graphPortRes q) = place (graphPortRes p) := ⟨p,on,rfl⟩
    have same := graphPortRes_injective c (place.injective existsP.choose_spec.2)
    simp only [graphScatterWord,dite_eq_left existsP,ite_eq_left on,same]
  · have absent : ¬∃ q ∈ edges, place (graphPortRes q) = place (graphPortRes p) := by
      rintro ⟨q,hq,eq⟩
      exact on ((graphPortRes_injective c (place.injective eq)) ▸ hq)
    simp only [graphScatterWord,dite_eq_right absent,ite_eq_right on]

theorem graphScatterWord_outside {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool)
    (edges : List (GraphPort c)) (x : Fin n → Bool) (i : Fin n)
    (outside : ∀ p : GraphPort c, place (graphPortRes p) ≠ i) :
    graphScatterWord place second edges x i = x i := by
  classical
  have none : ¬ ∃ p ∈ edges, place (graphPortRes p) = i := fun ⟨p,_,eq⟩ => outside p eq
  simp only [graphScatterWord,dite_eq_right none,Bool.xor_false]

private theorem graphScatterWord_cons {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool)
    (edges : List (GraphPort c)) (x : Fin n → Bool) (p : GraphPort c) (fresh : p ∉ edges) :
    flipTargets (place (.inl (graphControlHead second p))) {place (graphPortRes p)}
      (graphScatterWord place second edges x) =
        graphScatterWord place second (p :: edges) x := by
  classical
  let ctrl := place (.inl (graphControlHead second p))
  let wire := fun q : GraphPort c => place (graphPortRes q)
  have ctrlValue : graphScatterWord place second edges x ctrl = x ctrl :=
    graphScatterWord_outside place second edges x ctrl fun q eq => graphPortRes_ne_control second q p (place.injective eq)
  funext w
  by_cases target : ∃ q : GraphPort c, wire q = w
  · obtain ⟨q,rfl⟩ := target
    by_cases same : q = p
    · subst q
      change flipTargets ctrl {wire p} (graphScatterWord place second edges x) (wire p) = _
      rw [flipTargets,ite_eq_left (Finset.mem_singleton_self _),ctrlValue]
      change (graphScatterWord place second edges x (place (graphPortRes p)) ^^ x ctrl) =
        graphScatterWord place second (p :: edges) x (place (graphPortRes p))
      rw [graphScatterWord_port,graphScatterWord_port,ite_eq_right fresh,ite_eq_left (List.mem_cons_self ..),Bool.xor_false]
    · have off : wire q ≠ wire p := fun h => same (graphPortRes_injective c (place.injective h))
      change flipTargets ctrl {wire p} (graphScatterWord place second edges x) (wire q) = _
      simp only [flipTargets,Finset.mem_singleton,off,ite_false,wire,graphScatterWord_port,List.mem_cons,same,false_or]
  · have unchanged : w ≠ wire p := fun h => target ⟨p,h.symm⟩
    change flipTargets ctrl {wire p} (graphScatterWord place second edges x) w = _
    rw [graphScatterWord_outside place second (p :: edges) x w (fun q eq => target ⟨q,eq⟩)]
    simp only [flipTargets,Finset.mem_singleton,unchanged,ite_false]
    exact graphScatterWord_outside place second edges x w (fun q eq => target ⟨q,eq⟩)

theorem graphScatter_sweep_action {c : ActiveChain} {n : ℕ} (place : Res c ↪ Fin n) (second : Bool)
    (edges : List (GraphPort c)) (distinct : edges.Nodup) (ψ : Ket (Fin n)) (x : Fin n → Bool) :
    sweep (edges.map (graphScatterGate place second)) ψ x = ψ (graphScatterWord place second edges x) := by
  induction edges generalizing ψ with
  | nil =>
    simp only [List.map_nil,sweep_nil]
    apply congrArg ψ
    funext w
    have none : ¬∃ p : GraphPort c, p ∈ ([] : List (GraphPort c)) ∧ place (graphPortRes p) = w :=
      fun ⟨_,bad,_⟩ => List.not_mem_nil bad
    simp only [graphScatterWord,dite_eq_right none,Bool.xor_false]
  | cons p edges ih =>
    rw [List.map_cons,sweep_cons,ih distinct.of_cons]
    change ψ (flipTargets (place (.inl (graphControlHead second p))) {place (graphPortRes p)}
      (graphScatterWord place second edges x)) = _
    rw [graphScatterWord_cons place second edges x p (List.nodup_cons.mp distinct).1]

/-- Every gate applies its exact native action to arbitrary ambient kets,
including kets entangled across different graph edges. -/
theorem physicalGraphScatter_action {c : ActiveChain} {n : ℕ} (old : c.Register → ℕ)
    (inj : Function.Injective old) (place : Res c ↪ Fin n) (second : Bool) (cap : ℕ)
    (ψ : Ket (Fin n)) (x : Fin n → Bool) :
    run [physicalGraphScatter old inj place second cap] ψ x =
      ψ (graphScatterWord place second (graphEdgesInKeyOrder old cap) x) :=
  graphScatter_sweep_action place second _ (graphEdgesInKeyOrder_nodup old inj cap) ψ x

end

end DepthReduction.Uniform.TerminalMergeReceiver
