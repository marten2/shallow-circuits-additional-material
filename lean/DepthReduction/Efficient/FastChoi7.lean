module

public import DepthReduction.Efficient.FastCliffordState7
public import DepthReduction.Efficient.NamedRelays

/-! # Seven-layer preparation of the two relay Choi resources -/

@[expose] public section

namespace DepthReduction.Efficient.Relay

open Circuit NativeBank Seed Seed.Native
open Circuit.GeneralClifford (IsClifford)

noncomputable section
set_option synthInstance.maxSize 4096

variable {n : ℕ}

private theorem vacuum_sum (A B : Type) [Fintype A] [Fintype B] :
    vacuum (A ⊕ B) = tensor (vacuum A) (vacuum B) := by
  rw [vacuum, vacuum, vacuum, ← tensor_basis]
  congr 1
  funext j
  cases j <;> rfl

private theorem vacuum_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) :
    relabel e (vacuum A) = vacuum B := by
  classical
  funext x
  have test : x ∘ e = (fun _ => false) ↔ x = (fun _ => false) := by
    simp only [funext_iff, Function.comp_apply]
    constructor
    · intro h j; simpa only [Equiv.apply_symm_apply] using h (e.symm j)
    · intro h j; exact h (e j)
  simp [relabel, vacuum, basis, test]

private theorem tensor_smul_left {A B : Type} (c : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (c • ψ) φ = c • tensor ψ φ := by
  funext x
  simp [tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem tensor_smul_both {A B : Type} (c d : ℂ) (ψ : Ket A) (φ : Ket B) :
    tensor (c • ψ) (d • φ) = (c * d) • tensor ψ φ := by
  funext x
  simp [tensor, Pi.smul_apply, smul_eq_mul]
  ring

private theorem relabel_smul {A B : Type} (e : A ≃ B) (c : ℂ) (ψ : Ket A) :
    relabel e (c • ψ) = c • relabel e ψ := rfl

/-- Prepare the same Clifford Choi resource on the original relay wires in 7 layers. -/
def prepareChoi7 (p : Program (Fin n)) (cl : IsClifford p) :
    Program (Register n ⊕ ChoiWork p cl) :=
  FastCliffordState7.compileW7OriginalWork (choiProgram p) (choi_clifford p cl)

theorem prepare_choi7_depth (p : Program (Fin n)) (cl : IsClifford p) :
    depth (prepareChoi7 p cl) = 7 :=
  FastCliffordState7.compileW7_original_work_depth _ _

theorem prepare_choi7_exact (p : Program (Fin n)) (cl : IsClifford p) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      run (prepareChoi7 p cl) (cleanInput (vacuum (Register n))) =
        ζ • run (prepareChoi p cl) (cleanInput (vacuum (Register n))) :=
  FastCliffordState7.compileW7_original_work_exact _ _

def prepareSlot7 (p : Program (Fin n)) (cl : IsClifford p) : Program (RelaySlot p cl) :=
  ScheduleGlues.overlap (prepLayout p cl) (prepareChoi7 p cl) []

theorem prepare_slot7_depth (p : Program (Fin n)) (cl : IsClifford p) :
    depth (prepareSlot7 p cl) = 7 := by
  rw [prepareSlot7, ScheduleGlues.overlap_depth, prepare_choi7_depth]
  rfl

theorem prepare_slot7_exact (p : Program (Fin n)) (cl : IsClifford p) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      run (prepareSlot7 p cl) (vacuum (RelaySlot p cl)) =
        ζ • run (prepareSlot p cl) (vacuum (RelaySlot p cl)) := by
  have input : relabel (prepLayout p cl).symm
      (tensor (vacuum (Register n ⊕ ChoiWork p cl)) (vacuum (RetiredCore n))) = vacuum (RelaySlot p cl) := by
    rw [← vacuum_sum, vacuum_relabel]
  have state : vacuum (Register n ⊕ ChoiWork p cl) = cleanInput (vacuum (Register n)) := by
    rw [vacuum_sum, clean_tensor]
    rfl
  obtain ⟨ζ, hζ, eq⟩ := prepare_choi7_exact p cl
  refine ⟨ζ, hζ, ?_⟩
  rw [← input, prepareSlot7, prepareSlot, ScheduleGlues.overlap_exact, ScheduleGlues.overlap_exact,
    state, eq, tensor_smul_left, relabel_smul]

/-- Both Choi states are prepared in parallel in 7 layers on the original relay scratch. -/
def prepareResources7 (s : Exterior n) : Program s.Scratch :=
  parallel (prepareSlot7 s.first s.first_clifford) (prepareSlot7 s.last s.last_clifford)

theorem prepare_resources7_depth (s : Exterior n) : depth (prepareResources7 s) = 7 := by
  rw [prepareResources7, parallel_depth, prepare_slot7_depth, prepare_slot7_depth, max_self]

/-- Replacing the relay preparation preserves the resulting state up to a unit global phase. -/
theorem prepare_resources7_exact (s : Exterior n) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      run (prepareResources7 s) (vacuum s.Scratch) =
        ζ • run (prepareResources s) (vacuum s.Scratch) := by
  obtain ⟨ζ₁, h₁, eq₁⟩ := prepare_slot7_exact s.first s.first_clifford
  obtain ⟨ζ₂, h₂, eq₂⟩ := prepare_slot7_exact s.last s.last_clifford
  refine ⟨ζ₁ * ζ₂, by rw [norm_mul, h₁, h₂, one_mul], ?_⟩
  rw [prepareResources7, prepareResources,
    vacuum_sum (RelaySlot s.first s.first_clifford) (RelaySlot s.last s.last_clifford),
    parallel_run, parallel_run, eq₁, eq₂, tensor_smul_both]

end
end DepthReduction.Efficient.Relay
