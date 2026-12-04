module

public import DepthReduction.Efficient.PivotNumbered

/-! # A Clifford suffix on an independent register -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots.NamedClocks

open Circuit GeneralClifford
open CubicStage (clifford_parallel)

variable {L B : Type} [DecidableEq L] [DecidableEq B] {q : ℕ}

/-- Keep the left register idle at all named T clocks and run its Clifford
circuit alongside the right register's final Clifford word. -/
def adjoinClifford (high : NamedClocks B q) (low : Program L) (hp : IsClifford low) :
    NamedClocks (L ⊕ B) q where
  before s := parallel [] (high.before s)
  before_clifford s := clifford_parallel [] _ (by simp [IsClifford]) (high.before_clifford s)
  clock s := parallelLayer idle (high.clock s)
  clock_only_T s g hg := by
    change g ∈ (high.clock s).gates.map (Gate.rename Function.Embedding.inr) at hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, rfl⟩ := high.clock_only_T s u hu
    exact ⟨Sum.inr a, rfl⟩
  after := parallel low high.after
  after_clifford := clifford_parallel _ _ hp high.after_clifford

theorem adjoinClifford_before_depth (high : NamedClocks B q) (low : Program L) (hp : IsClifford low)
    (s : ℕ) : depth ((high.adjoinClifford low hp).before s) = depth (high.before s) := by
  change depth (parallel ([] : Program L) (high.before s)) = _
  rw [parallel_depth]
  simp [depth]

theorem adjoinClifford_after_depth (high : NamedClocks B q) (low : Program L) (hp : IsClifford low) :
    depth (high.adjoinClifford low hp).after = max (depth low) (depth high.after) :=
  parallel_depth _ _

theorem adjoinClifford_program (high : NamedClocks B q) (low : Program L) (hp : IsClifford low) :
    (high.adjoinClifford low hp).program =
      parallel [] ((List.range q).flatMap (fun s => high.before s ++ [high.clock s])) ++
        parallel low high.after := by
  simp [program, adjoinClifford, parallel, List.map_flatMap, List.map_append]

/-- The final Clifford word on the left has exact tensor action with the
independent named-clock circuit on the right. -/
theorem adjoinClifford_exact (high : NamedClocks B q) (low : Program L) (hp : IsClifford low)
    (ψ : Ket L) (φ : Ket B) :
    run (high.adjoinClifford low hp).program (tensor ψ φ) =
      tensor (run low ψ) (run high.program φ) := by
  rw [adjoinClifford_program, run_append, parallel_run, run_nil, parallel_run, program, run_append]

end DepthReduction.Efficient.Pivots.NamedClocks
