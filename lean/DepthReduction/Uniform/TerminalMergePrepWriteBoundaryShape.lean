module

public import DepthReduction.Manuscript.PairPrograms

/-! # The initial Hadamards of a pair's actual coherent write -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Manuscript Manuscript.Pair PairData

/-- All logical targets, including empty shift rows, get a Hadamard
in the first native clock of the actual coherent write. -/
theorem uFProg_first_gates (P : PairData) :
    (P.uFProg.headD idle).gates =
      (CoherentWrite.controls (B := P.RecT)).map (fun b => Gate.H (.inl (P.uFEa (.inr b)))) := by
  rw [uFProg,placeProg_eq,CoherentWrite.compile,parallel_nil_eq]
  simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.headD_cons,
    Layer.rename,CoherentWrite.boundary,CoherentWrite.had,List.map_map,Function.comp_def,Gate.rename]
  rfl

theorem uFProg_first_H_mem (P : PairData) (b : P.RecT) :
    Gate.H (.inl (P.uFEa (.inr b))) ∈ (P.uFProg.headD idle).gates := by
  rw [uFProg_first_gates]
  exact List.mem_map.mpr ⟨b,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩

end DepthReduction.Uniform.TerminalMergeReceiver
