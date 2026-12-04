module

public import DepthReduction.Efficient.ClockSequence

/-! # Relabel and align named clock tapes -/

@[expose] public section
namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit

variable {A B : Type} [DecidableEq A] [DecidableEq B] {q : ℕ}

def rename (c : NamedClocks A q) (e : A ↪ B) : NamedClocks B q where
  before s := (c.before s).map (Layer.rename e)
  before_clifford s := CubicStage.map_clifford e (c.before_clifford s)
  clock s := (c.clock s).rename e
  clock_only_T s g hg := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, rfl⟩ := c.clock_only_T s f hf
    exact ⟨e a, rfl⟩
  after := c.after.map (Layer.rename e)
  after_clifford := CubicStage.map_clifford e c.after_clifford

theorem rename_program (c : NamedClocks A q) (e : A ↪ B) :
    (c.rename e).program = c.program.map (Layer.rename e) := by
  simp only [program, rename, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]

theorem rename_exact (c : NamedClocks A q) (e : A ≃ B) (ψ : Ket A) :
    run (c.rename e.toEmbedding).program (relabel e ψ) = relabel e (run c.program ψ) := by
  rw [rename_program, rename_run]

/-- Independent tapes share each designated T clock. -/
def parallel (p : NamedClocks A q) (r : NamedClocks B q) : NamedClocks (A ⊕ B) q where
  before s := Circuit.parallel (p.before s) (r.before s)
  before_clifford s := CubicStage.clifford_parallel _ _ (p.before_clifford s) (r.before_clifford s)
  clock s := parallelLayer (p.clock s) (r.clock s)
  clock_only_T s g hg := by
    rcases List.mem_append.mp hg with left | right
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp left
      obtain ⟨a, rfl⟩ := p.clock_only_T s f hf
      exact ⟨.inl a, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp right
      obtain ⟨b, rfl⟩ := r.clock_only_T s f hf
      exact ⟨.inr b, rfl⟩
  after := Circuit.parallel p.after r.after
  after_clifford := CubicStage.clifford_parallel _ _ p.after_clifford r.after_clifford

theorem parallel_exact (p : NamedClocks A q) (r : NamedClocks B q) (ψ : Ket A) (η : Ket B) :
    run (p.parallel r).program (tensor ψ η) = tensor (run p.program ψ) (run r.program η) := by
  let segment {X : Type} [DecidableEq X] (c : NamedClocks X q) (i : ℕ) := c.before i ++ [c.clock i]
  have clocks (i : ℕ) (φ : Ket A) (ξ : Ket B) :
      run (segment (p.parallel r) i) (tensor φ ξ) =
        tensor (run (segment p i) φ) (run (segment r i) ξ) := by
    simp only [segment, parallel, run_append, parallel_run]
    exact parallel_run [p.clock i] [r.clock i] _ _
  have timeline (indices : List ℕ) (φ : Ket A) (ξ : Ket B) :
      run (indices.flatMap (segment (p.parallel r))) (tensor φ ξ) =
        tensor (run (indices.flatMap (segment p)) φ) (run (indices.flatMap (segment r)) ξ) := by
    induction indices generalizing φ ξ with
    | nil => rfl
    | cons i rest ih => simp only [List.flatMap_cons, run_append, clocks, ih]
  simp only [program, run_append]
  change run (Circuit.parallel p.after r.after)
      (run ((List.range q).flatMap (segment (p.parallel r))) (tensor ψ η)) = _
  rw [timeline, parallel_run]

theorem parallel_idle_exact (c : NamedClocks B q) (ψ : Ket A) (η : Ket B) :
    run ((idleClocks A q).parallel c).program (tensor ψ η) = tensor ψ (run c.program η) := by
  rw [parallel_exact, idleClocks_exact]

end DepthReduction.Efficient.Pivots.NamedClocks
