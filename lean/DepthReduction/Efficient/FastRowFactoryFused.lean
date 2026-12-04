module

public import DepthReduction.Efficient.FastRowFactory
public import DepthReduction.Efficient.FactorySeedClock

/-! # Fusing seed preparation into the coded factory's three setup clocks -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit NativeBank

noncomputable section

local instance fusedFactorySeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance fusedFactorySiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

def fusedRowProgram (k : ℕ) : Program (Seed k ⊕ FactoryWork k) :=
  SeedClock.leadingWith SignedCube.uniformLayer (codedPhases k) (codedWrites k) ++
    finish (codedPhases k) (codedWrites k)

theorem fused_row_run (k : ℕ) (ψ : Ket (Seed k ⊕ FactoryWork k)) :
    run (fusedRowProgram k) ψ = run (rowProgram k) ψ := by
  simp only [fusedRowProgram, rowProgram, run_append, SeedClock.leading_with_run, uniform]

def fusedPrepare (k : ℕ) : Program (Register k) :=
  placeRows k (fusedRowProgram k) ++ correct k ++ erase k

theorem fused_prepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (fusedPrepare k) ≤ 51 := by
  have hl := SeedClock.leading_with_depth (X := Seed k) SignedCube.uniformLayer
    (codedPhases k) (codedWrites k) (coded_height k lo hi)
  have hf := finish_depth _ _ (coded_height k lo hi)
  have hc := correct_depth k
  have he := erase_depth k
  simp only [fusedPrepare, depth, List.length_append] at ⊢
  change depth (placeRows k (fusedRowProgram k)) + (depth (correct k) + depth (erase k)) ≤ _
  rw [place_depth]
  simp only [fusedRowProgram, depth, List.length_append] at *
  omega

private theorem placed_same (k : ℕ) (ψ : Ket (Register k)) :
    run (placeRows k (fusedRowProgram k)) ψ = run (placeRows k (rowProgram k)) ψ := by
  let e := rowLayout k
  have e_id : relabel e (relabel e.symm ψ) = ψ := by
    funext y
    apply congrArg ψ
    funext j
    simp [Function.comp_def, e]
  rw [← e_id, placeRows, placeRows, rename_run, rename_run]
  congr 1
  classical
  let left := Seed k ⊕ FactoryWork k
  let right := DecoderWork k
  let φ : Ket (left ⊕ right) := relabel e.symm ψ
  have expansion : φ = ∑ x : left ⊕ right → Bool, φ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, mul_ite]
  change run (parallel (fusedRowProgram k) ([] : Program right)) φ =
    run (parallel (rowProgram k) ([] : Program right)) φ
  rw [← linearRun_apply, ← linearRun_apply, expansion, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  have split := tensor_basis (x ∘ Sum.inl) (x ∘ Sum.inr)
  have split_word : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  rw [split_word] at split
  rw [map_smul, map_smul, linearRun_apply, linearRun_apply, split, parallel_run, parallel_run, fused_row_run]

theorem fused_prepare_run (k : ℕ) (ψ : Ket (Register k)) :
    run (fusedPrepare k) ψ = run (prepare k) ψ := by
  simp only [fusedPrepare, prepare, run_append, placed_same]

theorem fused_prepare_exact (k : ℕ) (lo : 3 ≤ k+1) :
    run (fusedPrepare (k+1)) (basis fun _ => false) =
      (eighthRoot ^ phaseConstant (codedPhasePolys (k+1)))⁻¹ •
        tensor (tensor (basis (fun _ : Seed (k+1) => false))
          (siteState (codedAmplitude k (Encoded.normalization k))))
          (basis (fun _ : Work (k+1) => false)) := by
  rw [fused_prepare_run, prepare_site_exact _ lo]

def fusedUnprepare (k : ℕ) : Program (Register k) := Inverse.program (fusedPrepare k)

theorem fused_unprepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (fusedUnprepare k) ≤ 204 := by
  rw [fusedUnprepare, Inverse.depth_program]
  exact Nat.mul_le_mul_left 4 (fused_prepare_depth k lo hi)

theorem fused_unprepare_exact (k : ℕ) (ψ : Ket (Register k)) :
    run (fusedUnprepare k) (run (fusedPrepare k) ψ) = ψ := Inverse.cancel (fusedPrepare k) ψ

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
