module

public import DepthReduction.Spectator

/-! # Delaying the coherent relay's return CNOTs

A CNOT can be moved past a diagonal gate on its control. It can also be
moved past a fanout that changes its control by adding the old relay rail
to that fanout's targets.
-/

@[expose] public section

namespace DepthReduction.Efficient.Relay.RailDelay
open Circuit

variable {A : Type} [DecidableEq A]

noncomputable section

def copyGate (a : A) : Gate (A ⊕ A) := .cnot (.inl a) (.inr a) (by simp)

/-- XOR selected live wires back into their old relay rails. -/
def copyLayer (selected : Finset A) : Layer (A ⊕ A) :=
  ⟨selected.toList.map copyGate, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b ne
    refine Finset.disjoint_left.mpr ?_
    rintro (w|w) ha hb <;> simp [copyGate, Gate.support] at ha hb <;> exact ne (ha.symm.trans hb)⟩

def copyWord (selected : Finset A) (v : A ⊕ A → Bool) : A ⊕ A → Bool :=
  Sum.elim (v ∘ Sum.inl) fun i => if i ∈ selected then xor (v (.inr i)) (v (.inl i)) else v (.inr i)

private theorem copy_sweep (as : List A) (distinct : as.Nodup) (ψ : Ket (A ⊕ A)) (v : A ⊕ A → Bool) :
    sweep (as.map copyGate) ψ v =
      ψ (Sum.elim (v ∘ Sum.inl) fun i => if i ∈ as then xor (v (.inr i)) (v (.inl i)) else v (.inr i)) := by
  induction as generalizing ψ with
  | nil =>
    simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
    congr 1
    funext q
    cases q <;> rfl
  | cons a as ih =>
    obtain ⟨anot, nd⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, sweep_cons, ih nd, copyGate, Gate.act]
    congr 1
    funext q
    cases q with
    | inl i => simp [flipTargets]
    | inr i =>
      by_cases ia : i = a
      · subst i
        simp [flipTargets, anot]
      · simp [flipTargets, ia]

theorem copy_action (selected : Finset A) (ψ : Ket (A ⊕ A)) :
    sweep (copyLayer selected).gates ψ = ψ ∘ copyWord selected := by
  funext v
  simpa only [copyLayer, copyWord, Function.comp_apply, Finset.mem_toList] using
    copy_sweep selected.toList (Finset.nodup_toList _) ψ v

/-- The live half of a fanout stays fixed. For every selected live target,
add the old relay rail of that target to the same fanout. -/
def fanTargets (selected targets : Finset A) : Finset (A ⊕ A) :=
  targets.map Function.Embedding.inl ∪ (targets ∩ selected).map Function.Embedding.inr

private theorem inl_fanTargets (selected targets : Finset A) (i : A) :
    Sum.inl i ∈ fanTargets selected targets ↔ i ∈ targets := by
  simp [fanTargets]

private theorem inr_fanTargets (selected targets : Finset A) (i : A) :
    Sum.inr i ∈ fanTargets selected targets ↔ i ∈ targets ∧ i ∈ selected := by
  simp [fanTargets]

def fanFrame (selected : Finset A) (c : A) (qs : Finset A) (hc : c ∉ qs) :
    Gate (A ⊕ A) :=
  .fanout (.inl c) (fanTargets selected qs) (by simpa only [inl_fanTargets] using hc)

/-- Extend the live action of a clock to the old relay rails during the delay. -/
def gate (selected : Finset A) : Gate A → Gate (A ⊕ A)
  | .H q => .H (.inl q)
  | .S q => .S (.inl q)
  | .T q => .T (.inl q)
  | .cnot c q h => fanFrame selected c {q} (by simpa using h)
  | .fanout c qs h => fanFrame selected c qs h

private theorem fan_support (selected : Finset A) (c : A) (qs : Finset A) (hc : c ∉ qs)
    (x : A ⊕ A) (h : x ∈ (fanFrame selected c qs hc).support) :
    Sum.elim id id x ∈ insert c qs := by
  cases x with
  | inl i => simpa [fanFrame, Gate.support, inl_fanTargets] using h
  | inr i => exact Finset.mem_insert_of_mem ((inr_fanTargets _ _ _).mp (by simpa [fanFrame, Gate.support] using h)).1

theorem gate_support (selected : Finset A) (g : Gate A) (x : A ⊕ A)
    (h : x ∈ (gate selected g).support) :
    Sum.elim id id x ∈ g.support := by
  cases g with
  | H q | S q | T q => cases x <;> simp_all [gate, Gate.support]
  | cnot c q ne => exact fan_support selected c {q} (by simpa using ne) x h
  | fanout c qs hc => exact fan_support selected c qs hc x h

/-- Extending the fanout preserves the pairwise disjointness of a layer. -/
def layer (selected : Finset A) (clock : Layer A) : Layer (A ⊕ A) :=
  ⟨clock.gates.map (gate selected), by
    apply List.Pairwise.map _ _ clock.disjoint
    intro g h dis
    exact Finset.disjoint_left.mpr fun q gq hq =>
      (Finset.disjoint_left.mp dis) (gate_support selected g q gq) (gate_support selected h q hq)⟩

/-- Only a Hadamard on a live copy control obstructs this change of rails. -/
def CanDelay (selected : Finset A) : Gate A → Prop
  | .H q => q ∉ selected
  | _ => True

private theorem fan_move (selected : Finset A) (c : A) (qs : Finset A) (v : A ⊕ A → Bool) :
    copyWord selected (flipTargets (Sum.inl c) (qs.map Function.Embedding.inl) v) =
      flipTargets (Sum.inl c) (fanTargets selected qs) (copyWord selected v) := by
  funext q
  cases q with
  | inl i => simp [copyWord, flipTargets, inl_fanTargets]
  | inr i =>
    by_cases hi : i ∈ qs <;> by_cases hs : i ∈ selected <;>
      simp [copyWord, flipTargets, inr_fanTargets, hi, hs, Bool.xor_comm]

private theorem move_gate (selected : Finset A) (g : Gate A) (h : CanDelay selected g)
    (ψ : Ket (A ⊕ A)) :
    (g.rename Function.Embedding.inl).act (ψ ∘ copyWord selected) =
      (gate selected g).act ψ ∘ copyWord selected := by
  funext v
  cases g with
  | H q =>
    have off : q ∉ selected := h
    have same (b : Bool) : copyWord selected (Function.update v (.inl q) b) =
        Function.update (copyWord selected v) (.inl q) b := by
      funext w
      cases w with
      | inl i => simp [copyWord]
      | inr i =>
        by_cases ei : i = q
        · subst i
          simp [copyWord, off]
        · simp [copyWord, ei]
    simp only [Gate.rename, Function.Embedding.inl_apply, Gate.act, Function.comp_apply, gate, same]
    rfl
  | S q | T q => rfl
  | cnot c q _ =>
    simpa only [Gate.rename, Function.Embedding.inl_apply, Gate.act, Function.comp_apply,
      gate, fanFrame, Finset.map_singleton] using congrArg ψ (fan_move selected c {q} v)
  | fanout c qs _ =>
    exact congrArg ψ (fan_move selected c qs v)

private theorem move_sweep (selected : Finset A) (gs : List (Gate A))
    (h : ∀ g ∈ gs, CanDelay selected g) (ψ : Ket (A ⊕ A)) :
    sweep (gs.map (Gate.rename Function.Embedding.inl)) (ψ ∘ copyWord selected) =
      sweep (gs.map (gate selected)) ψ ∘ copyWord selected := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.map_cons, sweep_cons, sweep_cons, move_gate selected g (h g (by simp))]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) _

/-- Move a return CNOT layer past a clock of diagonal gates and extended
fanouts. The identity holds for arbitrary input kets, including entanglement
between the live and old relay registers. -/
theorem delay (selected : Finset A) (clock : Layer A) (h : ∀ g ∈ clock.gates, CanDelay selected g)
    (ψ : Ket (A ⊕ A)) :
    run [copyLayer selected, clock.rename Function.Embedding.inl] ψ =
      run [layer selected clock, copyLayer selected] ψ := by
  simp only [run_cons, run_nil, copy_action]
  exact move_sweep selected clock.gates h ψ

theorem delay_program (selected : Finset A) (p : Program A)
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, CanDelay selected g) (ψ : Ket (A ⊕ A)) :
    run (copyLayer selected :: p.map (Layer.rename Function.Embedding.inl)) ψ =
      run (p.map (layer selected) ++ [copyLayer selected]) ψ := by
  have move (φ : Ket (A ⊕ A)) :
      run (p.map (Layer.rename Function.Embedding.inl)) (φ ∘ copyWord selected) =
        run (p.map (layer selected)) φ ∘ copyWord selected := by
    induction p generalizing φ with
    | nil => rfl
    | cons l p ih =>
      simp only [List.map_cons, run_cons]
      change run _ (sweep (l.gates.map (Gate.rename Function.Embedding.inl))
        (φ ∘ copyWord selected)) = _
      rw [move_sweep selected l.gates (h l (by simp))]
      apply ih
      exact fun q hq => h q (List.mem_cons_of_mem _ hq)
  simp only [run_cons, run_append, run_nil, copy_action]
  exact move ψ

theorem copy_support (selected : Finset A) (g : Gate (A ⊕ A))
    (hg : g ∈ (copyLayer selected).gates) (q : A ⊕ A) (hq : q ∈ g.support) :
    Sum.elim id id q ∈ selected := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  cases q <;> simp_all [copyGate, Gate.support]

section Ambient

variable {W : Type} [Fintype W] [DecidableEq W]

private abbrev remainder (e : A ↪ W) := {w : W // w ∉ Set.range e}

private noncomputable def ambientLayout (e : A ↪ W) : A ⊕ remainder e ≃ W := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

omit [Fintype W] in
private theorem map_parallel_ambient (e : A ↪ W) (p : Program A) :
    (parallel p ([] : Program (remainder e))).map (Layer.rename (ambientLayout e).toEmbedding) =
      p.map (Layer.rename e) := by
  classical
  have pad (q : Program A) : parallel q ([] : Program (remainder e)) =
      q.map (parallelLayer · idle) := by
    cases q <;> rfl
  rw [pad, List.map_map]
  congr 1
  funext l
  cases l
  simp only [Function.comp_apply, parallelLayer, idle, Layer.rename, List.map_nil, List.append_nil,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  have composed : (Function.Embedding.inl : A ↪ A ⊕ remainder e).trans
      (ambientLayout e).toEmbedding = e := by
    ext q
    rfl
  cases g <;> try rfl
  simp only [Function.comp_apply, Gate.rename, Finset.map_map, composed]
  rfl


/-- Two equal native maps stay equal when their register is embedded in a
larger circuit. The remaining wires can be entangled with that register. -/
theorem run_renamed_eq (e : A ↪ W) (left right : Program A)
    (h : ∀ φ, run left φ = run right φ) (ψ : Ket W) :
    run (left.map (Layer.rename e)) ψ = run (right.map (Layer.rename e)) ψ := by
  classical
  let E := ambientLayout e
  have lifted : ψ = relabel E (relabel E.symm ψ) := by
    funext x
    change ψ x = ψ ((x ∘ E) ∘ E.symm)
    congr 1
    funext w
    simp [Function.comp_apply]
  rw [← map_parallel_ambient e left, ← map_parallel_ambient e right, lifted, rename_run, rename_run]
  congr 1
  funext x
  have pair : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext w
    cases w <;> rfl
  have exactAt := congrFun (h (Spectator.slice (relabel E.symm ψ) (x ∘ Sum.inr))) (x ∘ Sum.inl)
  rw [← Spectator.parallel_slice left, ← Spectator.parallel_slice right] at exactAt
  simpa only [Spectator.slice, pair] using exactAt

/-- The delay can be applied to live and old rails inside a larger circuit,
while the other wires remain spectators. -/
theorem delay_placed (e : (A ⊕ A) ↪ W) (selected : Finset A) (p : Program A)
    (h : ∀ l ∈ p, ∀ g ∈ l.gates, CanDelay selected g) (ψ : Ket W) :
    run (((copyLayer selected :: p.map (Layer.rename Function.Embedding.inl)).map (Layer.rename e))) ψ =
      run (((p.map (layer selected) ++ [copyLayer selected]).map (Layer.rename e))) ψ :=
  run_renamed_eq e _ _ (delay_program selected p h) ψ

end Ambient

end
end DepthReduction.Efficient.Relay.RailDelay
