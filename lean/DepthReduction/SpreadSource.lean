module

public import DepthReduction.SpreadGateSize
public import DepthReduction.PaperCompiled

/-! # Native offline Choi preparation and bounded-support online Clifford -/

@[expose] public section
namespace DepthReduction.Seed.Native.Spread
open Circuit NativeBank Paper.Composition
noncomputable section
variable {n : ℕ} (p : Program (Fin n)) (cl : GeneralClifford.IsClifford p)

include cl in
theorem choi_clifford : GeneralClifford.IsClifford (choiProgram p) := by
  have h : CliffordProgram p := by
    intro l hl g hg
    cases g <;> first | rfl | exact (cl l hl _ hg _ rfl).elim
  apply CliffordProgram.general
  apply CliffordProgram.append
  · apply CliffordProgram.append
    · apply CliffordProgram.pad
      intro l hl g hg; obtain rfl := List.mem_singleton.mp hl
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg; rfl
    · intro l hl g hg; obtain rfl := List.mem_singleton.mp hl
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg; rfl
  · intro l hl g hg
    obtain ⟨l,hm,rfl⟩ := List.mem_map.mp hl
    simp only [parallelLayer,idle,Circuit.Layer.rename,List.map_nil,List.nil_append] at hg
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hg
    have t := h l hm g hg'
    cases g <;> first | rfl | contradiction

abbrev ChoiWork := GeneralClifford.WorkW (choiProgram p) (choi_clifford p cl)
def prepare := GeneralClifford.compileW (choiProgram p) (choi_clifford p cl)

theorem prepare_exact :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ run (prepare p cl) (basis fun _ => false) = ζ • cleanInput (choiState p) := by
  obtain ⟨⟨ζ,h,apply⟩,_,_⟩ := GeneralClifford.finite_depth_reduction (choiProgram p) (choi_clifford p cl)
  have base : basis (fun _ : Register n ⊕ ChoiWork p cl => false) = cleanInput (basis fun _ => false) := by
    rw [clean_tensor,←tensor_basis]
    congr 1; funext i; cases i <;> rfl
  refine ⟨ζ,h,?_⟩
  rw [base,prepare,apply,choi_prepare]

theorem preparation_cost : depth (prepare p cl) ≤ GeneralClifford.depthBound ∧
    Fintype.card (Register n ⊕ ChoiWork p cl) ≤ 69*(2*n)+86*(2*n)^2 := by
  obtain ⟨_,hd,hw⟩ := GeneralClifford.finite_depth_reduction (choiProgram p) (choi_clifford p cl)
  refine ⟨hd,?_⟩
  have card : Fintype.card (Register n) = 2*n := by simp [Register,Fintype.card_sum,two_mul]
  simpa only [card] using hw

end
end DepthReduction.Seed.Native.Spread
