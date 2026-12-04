module

public import DepthReduction.Efficient.RelayExitPrefill
public import DepthReduction.Efficient.FactoryFront

/-! # Place the last relay flips on independent cleanup clocks -/

@[expose] public section
namespace DepthReduction.Efficient.Relay.ExitPrefill

open Circuit Circuit.CoherentWrite
open DepthReduction.Efficient.Factory.Schedule (mergeHead merge_head_run)

noncomputable section
set_option synthInstance.maxSize 4096

variable {n : ℕ}

def outputWire (i : Fin n) : Core n := .inr (.inl (.inl i))
def retiredWire (i : Fin n) : Core n := .inl (.inl i)

def flipGate (i : Fin n) : Gate (Core n) := .cnot (outputWire i) (retiredWire i) (by simp [outputWire, retiredWire])

theorem flipGate_support (i : Fin n) : (flipGate i).support = {outputWire i, retiredWire i} := rfl

def flipOn (is : Finset (Fin n)) : Layer (Core n) :=
  ⟨is.toList.map flipGate, by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro i j ne
    simp [flipGate_support, outputWire, retiredWire, Ne.symm ne]⟩

def partialFlip (is : Finset (Fin n)) (x : Bits (Core n)) : Bits (Core n)
  | .inl (.inl i) => if i ∈ is then xor (x (retiredWire i)) (x (outputWire i)) else x (retiredWire i)
  | j => x j

private theorem flip_on_word (is : Finset (Fin n)) (ψ : Ket (Core n)) (x : Bits (Core n)) :
    sweep (flipOn is).gates ψ x = ψ (partialFlip is x) := by
  have h (indices : List (Fin n)) (nd : indices.Nodup) (φ : Ket (Core n)) (w : Bits (Core n)) :
      sweep (indices.map flipGate) φ w = φ (partialFlip indices.toFinset w) := by
    induction indices generalizing φ w with
    | nil =>
      simp only [List.map_nil, sweep_nil]
      apply congrArg φ
      funext j
      rcases j with ((i | z) | ((m | a) | r)) <;> simp [partialFlip, retiredWire]
    | cons i indices ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change φ (flipTargets (outputWire i) {retiredWire i} (partialFlip indices.toFinset w)) = _
      apply congrArg φ
      funext j
      have fresh : i ∉ indices := (List.nodup_cons.mp nd).1
      rcases j with ((j | z) | ((m | a) | r)) <;>
        simp [flipTargets, partialFlip, outputWire, retiredWire]
      · by_cases e : j = i
        · subst j
          simp [fresh]
        · simp [e]
  have hs : is.toList.toFinset = is := by ext i; simp
  simpa only [flipOn, hs] using h is.toList (Finset.nodup_toList _) ψ x

theorem split_last_flip (is : Finset (Fin n)) (ψ : Ket (Core n)) :
    run [flipOn isᶜ, flipOn is] ψ = run [flipLayer] ψ := by
  funext x
  simp only [run_cons, run_nil, flip_on_word, flipLayer_action]
  apply congrArg ψ
  funext j
  rcases j with ((i | z) | ((m | a) | r)) <;> simp [partialFlip, flipWord, outputWire, retiredWire]
  by_cases h : i ∈ is <;> simp [h]

section Scheduling

variable {W : Type} [DecidableEq W]

/-- A gate diagonal on the new output can precede a retirement CNOT from
that wire. Diagonal gates must stay off the CNOT's retired target. -/
theorem diagonal_before_flip (e : Core n ↪ W) (i : Fin n) (q : W)
    (h : q ≠ e (retiredWire i)) (ψ : Ket W) :
    ((flipGate i).rename e).act ((Gate.T q).act ψ) =
      (Gate.T q).act (((flipGate i).rename e).act ψ) := by
  funext x
  simp [flipGate, Gate.rename, Gate.act, flipTargets, h]

private theorem sweep_exchange (p q : List (Gate W)) (ψ : Ket W)
    (commute : ∀ f ∈ p, ∀ g ∈ q, ∀ φ, f.act (g.act φ) = g.act (f.act φ)) :
    sweep p (sweep q ψ) = sweep q (sweep p ψ) := by
  have one (f : Gate W) (gs : List (Gate W)) (φ : Ket W)
      (h : ∀ g ∈ gs, ∀ χ, f.act (g.act χ) = g.act (f.act χ)) :
      f.act (sweep gs φ) = sweep gs (f.act φ) := by
    induction gs generalizing φ with
    | nil => rfl
    | cons g gs ih =>
      rw [sweep_cons, sweep_cons, ih (g.act φ) (fun a ha => h a (by simp [ha])), h g (by simp)]
  induction p generalizing ψ with
  | nil => rfl
  | cons f p ih =>
    rw [sweep_cons, sweep_cons, one f q ψ (commute f (by simp)),
      ih _ (fun a ha => commute a (by simp [ha]))]

theorem phase_runs_before_flip (e : Core n ↪ W) (is : Finset (Fin n)) (phase : Layer W)
    (pure : ∀ g ∈ phase.gates, ∃ q, g = .T q ∧ ∀ i ∈ is, q ≠ e (retiredWire i))
    (ψ : Ket W) :
    run [phase, (flipOn is).rename e] ψ = run [(flipOn is).rename e, phase] ψ := by
  simp only [run_cons, run_nil]
  apply sweep_exchange
  intro f hf g hg φ
  obtain ⟨q, rfl, away⟩ := pure g hg
  change f ∈ (flipOn is).gates.map (Gate.rename e) at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  change f₀ ∈ is.toList.map flipGate at hf₀
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf₀
  exact diagonal_before_flip e i q (away i (Finset.mem_toList.mp hi)) φ

variable (front deferred one two : Layer W) (middle middle' tail : Program W)
variable (frontDisjoint : ∀ f ∈ front.gates, ∀ g ∈ one.gates, Disjoint f.support g.support)
variable (tailDisjoint : ∀ f ∈ deferred.gates, ∀ g ∈ two.gates, Disjoint f.support g.support)

/-- Start the cleanup while retiring the wires outside its first phase
layer. Move the other retirement gates through the phase and place them
on the next clock that can accept them. `middle'` may route additional
copies when moving across linear gates. -/
def interleave : Program W :=
  mergeHead front [one] (by simpa using frontDisjoint) ++ middle' ++
    mergeHead deferred (two :: tail) (by simpa using tailDisjoint)

theorem interleave_depth (sameDepth : depth middle' = depth middle) :
    depth (interleave front deferred one two middle' tail frontDisjoint tailDisjoint) =
      depth ([one] ++ middle ++ two :: tail) := by
  simp only [interleave, mergeHead, List.headD_cons, List.tail_cons, depth, List.length_append, List.length_cons,
    List.length_nil] at *
  omega

theorem interleave_exact
    (phaseCommutes : ∀ φ, run [one, deferred] φ = run [deferred, one] φ)
    (pushPast : ∀ φ, run (middle' ++ [deferred]) φ = run (deferred :: middle) φ)
    (ψ : Ket W) :
    run (interleave front deferred one two middle' tail frontDisjoint tailDisjoint) ψ =
      run ([front, deferred, one] ++ middle ++ two :: tail) ψ := by
  unfold interleave
  rw [run_append, run_append, merge_head_run, merge_head_run]
  simp only [List.cons_append, List.nil_append, run_append, run_cons, run_nil]
  have pushed := pushPast (sweep one.gates (sweep front.gates ψ))
  simp only [run_append, run_cons, run_nil] at pushed
  rw [pushed]
  have moved := phaseCommutes (sweep front.gates ψ)
  simp only [run_cons, run_nil] at moved
  rw [moved]

end Scheduling
end
end DepthReduction.Efficient.Relay.ExitPrefill
