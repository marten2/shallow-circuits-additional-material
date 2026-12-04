module

public import DepthReduction.Efficient.ProbeSixPlacement
public import DepthReduction.Efficient.FamilyClocks

/-! # One shared native T clock for the whole placed six-qubit family -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix.Placement

open Circuit FamilyPreparation CubicStage GeneralClifford Pivots

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

abbrev rowSigns (j : RoundJob ps cut) := signs (List.finRange (selectors ps cut j).length)

def localHad (j : RoundJob ps cut) : Program (Local ps cut j) :=
  parallel (parallel ([] : Program (Control ps cut j)) [Seed.Native.allH 6]) []

private theorem had_clifford (n : ℕ) : IsClifford [Seed.Native.allH n] := by
  intro l hl g hg i
  rw [List.mem_singleton.mp hl] at hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  simp [NativePauli.Kind.gate]

theorem localHad_clifford (j : RoundJob ps cut) : IsClifford (localHad ps cut j) := by
  unfold localHad
  apply clifford_parallel _ _ _ (by simp [IsClifford])
  exact clifford_parallel _ _ (by simp [IsClifford]) (had_clifford 6)

def localClocks (j : RoundJob ps cut) : NamedClocks (Local ps cut j) 1 where
  before _ := Fast.before (rowSigns ps cut j)
  before_clifford _ := Fast.before_clifford _
  clock _ := Fast.clock (rowSigns ps cut j)
  clock_only_T _ := Fast.clock_only_T _
  after := (show Program (Local ps cut j) from Fast.after (rowSigns ps cut j)) ++ localHad ps cut j
  after_clifford := clifford_append (Fast.after_clifford _) (localHad_clifford ps cut j)

theorem localClocks_program (j : RoundJob ps cut) :
    (localClocks ps cut j).program = localReadout ps cut j := by
  simp [NamedClocks.program,localClocks,localReadout,runReadout,Fast.compile_split,
    rowSigns,localHad,List.append_assoc]

abbrev BatchWire := Bundle (Local ps cut) (jobs ps cut)

def batchClocks : NamedClocks (BatchWire ps cut) 1 :=
  FamilyClocks.batch (Local ps cut) (localClocks ps cut) (jobs ps cut)

def placedLayer (l : Layer (BatchWire ps cut)) : Layer (Physical ps cut) :=
  (parallelLayer l (idle : Layer (Unused ps cut))).rename (layout ps cut).toEmbedding

private theorem pad_program (p : Program (BatchWire ps cut)) :
    p.map (placedLayer ps cut) =
      (parallel p ([] : Program (Unused ps cut))).map (Layer.rename (layout ps cut).toEmbedding) := by
  have h : parallel p ([] : Program (Unused ps cut)) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  rw [h,List.map_map]
  rfl

theorem placed_clifford (p : Program (BatchWire ps cut)) (h : IsClifford p) :
    IsClifford (p.map (placedLayer ps cut)) := by
  rw [pad_program]
  have noop : IsClifford ([] : Program (Unused ps cut)) := fun _ h => (List.not_mem_nil h).elim
  exact map_clifford (layout ps cut).toEmbedding (clifford_parallel p [] h noop)

theorem placed_only_T (l : Layer (BatchWire ps cut))
    (h : ∀ g ∈ l.gates, ∃ i, g = Gate.T i) :
    ∀ g ∈ (placedLayer ps cut l).gates, ∃ i, g = Gate.T i := by
  intro g hg
  simp only [placedLayer,Layer.rename,parallelLayer,idle,List.map_nil,List.append_nil] at hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,rfl⟩ := h u hu
  exact ⟨_,rfl⟩

/-- The disjoint detector phase graphs occupy the same T layer on the
augmented native round register. -/
def placedClocks : NamedClocks (Physical ps cut) 1 where
  before s := ((batchClocks ps cut).before s).map (placedLayer ps cut)
  before_clifford s := placed_clifford ps cut _ ((batchClocks ps cut).before_clifford s)
  clock s := placedLayer ps cut ((batchClocks ps cut).clock s)
  clock_only_T s := placed_only_T ps cut _ ((batchClocks ps cut).clock_only_T s)
  after := (batchClocks ps cut).after.map (placedLayer ps cut)
  after_clifford := placed_clifford ps cut _ (batchClocks ps cut).after_clifford

theorem placedClocks_program :
    (placedClocks ps cut).program =
      (parallel (batchClocks ps cut).program ([] : Program (Unused ps cut))).map
        (Layer.rename (layout ps cut).toEmbedding) := by
  rw [← pad_program]
  simp [placedClocks,NamedClocks.program,List.map_append]

theorem placedClocks_exact (χ : (j : RoundJob ps cut) → Ket (Local ps cut j))
    (φ : Ket (Unused ps cut)) :
    let input := relabel (layout ps cut) (tensor (product (Local ps cut) χ (jobs ps cut)) φ)
    run (placedClocks ps cut).program input = run (readout ps cut) input := by
  dsimp only
  rw [placedClocks_program, rename_run, parallel_run, run_nil]
  change relabel (layout ps cut) (tensor
    (run (FamilyClocks.batch (Local ps cut) (localClocks ps cut) (jobs ps cut)).program
      (product (Local ps cut) χ (jobs ps cut))) φ) = _
  rw [FamilyClocks.batch_exact,readout_exact]
  simp only [localClocks_program]

end

end DepthReduction.Efficient.ProbeSix.Placement
