module

public import DepthReduction.Efficient.PivotExtract

/-! # Pivot compilation on a named finite register -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots
open Circuit CubicStage GeneralClifford

variable {A : Type} [DecidableEq A] {q : ℕ}

/-- T clocks and their surrounding Clifford words on the original wire names. -/
structure NamedClocks (A : Type) [DecidableEq A] (q : ℕ) where
  before : ℕ → Program A
  before_clifford : ∀ s, IsClifford (before s)
  clock : ℕ → Layer A
  clock_only_T : ∀ s g, g ∈ (clock s).gates → ∃ a, g = Gate.T a
  after : Program A
  after_clifford : IsClifford after

namespace NamedClocks

section Source
variable (c : NamedClocks A q)

def program : Program A :=
  (List.range q).flatMap (fun s => c.before s ++ [c.clock s]) ++ c.after

variable [Fintype A]

noncomputable def number : NativeClocks (Fintype.card A) q where
  before s := numbered (c.before s)
  before_clifford s := numbered_clifford (c.before_clifford s)
  clock s := (c.clock s).rename (Fintype.equivFin A).toEmbedding
  clock_only_T s g hg := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨a,rfl⟩ := c.clock_only_T s f hf
    exact ⟨_,rfl⟩
  after := numbered c.after
  after_clifford := numbered_clifford c.after_clifford

theorem number_program : c.number.program = numbered c.program := by
  simp [number,NativeClocks.program,program,numbered,List.map_flatMap,List.map_append]

end Source

variable [Fintype A]
variable (c : NamedClocks A (q+1))

abbrev Workspace := c.number.normalize.Workspace

noncomputable def restoreNames : Fin (Fintype.card A) ⊕ c.Workspace ≃ A ⊕ c.Workspace :=
  Equiv.sumCongr (Fintype.equivFin A).symm (Equiv.refl _)

noncomputable def firstPivot : Program (A ⊕ c.Workspace) :=
  c.number.normalize.firstFlat.map (Layer.rename c.restoreNames.toEmbedding)

noncomputable def middlePivot : Program (A ⊕ c.Workspace) :=
  c.number.normalize.bodyFlat.map (Layer.rename c.restoreNames.toEmbedding)

noncomputable def lastPivot : Program (A ⊕ c.Workspace) :=
  c.number.normalize.lastFlat.map (Layer.rename c.restoreNames.toEmbedding)

theorem middlePivot_depth : depth c.middlePivot = q+1+5*q := by
  simpa only [middlePivot,depth,List.length_map] using c.number.normalize.bodyFlat_depth

theorem firstPivot_clifford : IsClifford c.firstPivot := map_clifford _ c.number.normalize.firstFlat_clifford

theorem lastPivot_clifford : IsClifford c.lastPivot := map_clifford _ c.number.normalize.lastFlat_clifford

private theorem restore_clean (ψ : Ket A) : relabel c.restoreNames
    (cleanInput (relabel (Fintype.equivFin A) ψ)) = cleanInput ψ := by
  funext x
  have eq : ((x ∘ c.restoreNames) ∘ Sum.inl) ∘ Fintype.equivFin A = x ∘ Sum.inl := by
    funext a
    simp [restoreNames,Function.comp_def]
  simp only [relabel,cleanInput,eq]
  rfl

theorem pivot_exact (ψ : Ket A) :
    run (c.firstPivot ++ c.middlePivot ++ c.lastPivot) (cleanInput ψ) =
      cleanInput (run c.program ψ) := by
  obtain back := c.restore_clean ψ
  rw [← back,firstPivot,middlePivot,lastPivot,← List.map_append,← List.map_append,rename_run,
    c.number.normalize.flat_action,c.number.normalization_exact,c.number_program,numbered,
    rename_run,c.restore_clean]

end NamedClocks

end DepthReduction.Efficient.Pivots
