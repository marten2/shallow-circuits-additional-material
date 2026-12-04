module

public import DepthReduction.FamilyPreparation
public import DepthReduction.Efficient.PivotNumbered

/-! # Batching named T clocks on disjoint registers -/

@[expose] public section

namespace DepthReduction.Efficient.FamilyClocks

open Circuit Circuit.FamilyPreparation Pivots CubicStage GeneralClifford

variable {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)] {q : ℕ}

/-- Zip the same clock across all members of the disjoint family. -/
def layer (ls : (i : I) → Layer (W i)) : (is : List I) → Layer (Bundle W is)
  | [] => idle
  | i :: is => parallelLayer (ls i) (layer ls is)

theorem layer_exact (ls : (i : I) → Layer (W i)) (is : List I) (ψ : (i : I) → Ket (W i)) :
    run [layer W ls is] (product W ψ is) = product W (fun i => run [ls i] (ψ i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change run (parallel [ls i] [layer W ls is]) (tensor (ψ i) (product W ψ is)) = _
    rw [parallel_run, ih]
    rfl

theorem layer_only_T (ls : (i : I) → Layer (W i)) (is : List I)
    (T : ∀ i, ∀ g ∈ (ls i).gates, ∃ j, g = Gate.T j) :
    ∀ g ∈ (layer W ls is).gates, ∃ j, g = Gate.T j := by
  induction is with
  | nil => simp [layer,idle]
  | cons i is ih =>
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,rfl⟩ := T i f hf
      exact ⟨_,rfl⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,rfl⟩ := ih f hf
      exact ⟨_,rfl⟩

theorem together_clifford (ps : (i : I) → Program (W i)) (is : List I)
    (h : ∀ i, IsClifford (ps i)) : IsClifford (runTogether W ps is) := by
  induction is with
  | nil => simp [runTogether,IsClifford]
  | cons i is ih => exact clifford_parallel _ _ (h i) ih

/-- Clifford segments are zipped independently, so unequal depths within
a segment do not split the disjoint T clocks. -/
noncomputable def batch (cs : (i : I) → NamedClocks (W i) q) (is : List I) :
    NamedClocks (Bundle W is) q where
  before s := runTogether W (fun i => (cs i).before s) is
  before_clifford s := together_clifford W _ is (fun i => (cs i).before_clifford s)
  clock s := layer W (fun i => (cs i).clock s) is
  clock_only_T s := layer_only_T W _ is (fun i => (cs i).clock_only_T s)
  after := runTogether W (fun i => (cs i).after) is
  after_clifford := together_clifford W _ is (fun i => (cs i).after_clifford)

private theorem timeline_exact (cs : (i : I) → NamedClocks (W i) q) (is : List I)
    (clocks : List ℕ) (ψ : (i : I) → Ket (W i)) :
    run (clocks.flatMap (fun s => (batch W cs is).before s ++ [(batch W cs is).clock s]))
        (product W ψ is) =
      product W (fun i => run (clocks.flatMap (fun s => (cs i).before s ++ [(cs i).clock s])) (ψ i)) is := by
  induction clocks generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,run_append]
    rw [show (batch W cs is).before s = runTogether W (fun i => (cs i).before s) is from rfl,
      runTogether_exact, show (batch W cs is).clock s = layer W (fun i => (cs i).clock s) is from rfl,
      layer_exact, ih]

theorem batch_exact (cs : (i : I) → NamedClocks (W i) q) (is : List I) (ψ : (i : I) → Ket (W i)) :
    run (batch W cs is).program (product W ψ is) =
      product W (fun i => run (cs i).program (ψ i)) is := by
  simp only [NamedClocks.program,run_append,timeline_exact]
  rw [show (batch W cs is).after = runTogether W (fun i => (cs i).after) is from rfl,runTogether_exact]

end DepthReduction.Efficient.FamilyClocks
