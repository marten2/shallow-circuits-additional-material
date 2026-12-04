module

public import DepthReduction.Efficient.FastCliffordState
public import DepthReduction.Efficient.CubicStage
public import DepthReduction.NativeChoi

/-! # Preparing the Clifford relay resources concurrently with the factories -/

@[expose] public section
namespace DepthReduction.Efficient.Relay
open Circuit Seed Seed.Native
open Circuit.GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel scatter_clifford)

variable {n : ℕ}

theorem choi_clifford (p : Program (Fin n)) (cl : IsClifford p) :
    IsClifford (choiProgram p) := by
  have h : IsClifford [allH n] := by
    intro l hl g hg i
    rw [List.mem_singleton.mp hl] at hg
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
    intro bad
    cases bad
  have nil : IsClifford ([] : Program (Fin n)) := by intro _ hm; simp at hm
  exact clifford_append
    (clifford_append (clifford_parallel _ _ h nil) (scatter_clifford some))
    (clifford_parallel _ _ nil cl)

noncomputable abbrev ChoiWork (p : Program (Fin n)) (cl : IsClifford p) :=
  FastCliffordState.WorkW (choiProgram p) (choi_clifford p cl)

/-- The relay Choi resource can share the entire 36-clock factory interval. -/
noncomputable def prepareChoi (p : Program (Fin n)) (cl : IsClifford p) :
    Program (Register n ⊕ ChoiWork p cl) :=
  FastCliffordState.compileW (choiProgram p) (choi_clifford p cl)

theorem prepareChoi_depth (p : Program (Fin n)) (cl : IsClifford p) :
    depth (prepareChoi p cl) = 36 :=
  FastCliffordState.compileW_depth _ _

theorem prepareChoi_exact (p : Program (Fin n)) (cl : IsClifford p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      run (prepareChoi p cl) (cleanInput (NativeBank.basis (fun _ : Register n => false))) =
        c • cleanInput (choiState p) := by
  simpa only [prepareChoi,choi_prepare] using
    FastCliffordState.compileW_exact (choiProgram p) (choi_clifford p cl)

theorem prepareChoi_width (p : Program (Fin n)) (cl : IsClifford p) :
    Fintype.card (ChoiWork p cl) ≤ 14*n+88*n^2 := by
  have h := FastCliffordState.compileW_work_width (choiProgram p) (choi_clifford p cl)
  have card : Fintype.card (Register n) = 2*n := by simp [Register,Fintype.card_sum,two_mul]
  rw [card] at h
  convert h using 1
  ring

end DepthReduction.Efficient.Relay
