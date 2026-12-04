module

public import DepthReduction.Efficient.FastRowFactorySplit
public import DepthReduction.Efficient.FastRowFactoryDepth
public import DepthReduction.Efficient.FactoryInverseTiming

/-! # Native reversal of the local coded factory without idle corrections -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit
open Circuit.Inverse (phaseClock)
open Pairing.PreparationUndo

noncomputable section

local instance compactSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance compactSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private theorem count_map {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) (e : A ↪ B) :
    (p.map (Layer.rename e)).countP phaseClock = p.countP phaseClock := by
  rw [List.countP_map]
  simp [Function.comp_def]

private theorem count_parallel_left {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program B) :
    (parallel ([] : Program A) p).countP phaseClock = p.countP phaseClock := by
  simp [parallel, List.countP_map, Function.comp_def]

private theorem count_parallel_right {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    (parallel p ([] : Program B)).countP phaseClock = p.countP phaseClock := by
  have hh : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  simp [hh, List.countP_map, Function.comp_def]

private theorem count_reflection {A : Type} [DecidableEq A] {p : Program A}
    (hp : reflectionProgram p) : p.countP phaseClock = 0 := by
  rw [List.countP_eq_zero]
  intro l hl
  simp [(Inverse.phaseClock_off_iff l).mpr (hp l hl)]

private theorem uniformLayer_reflection (k : ℕ) :
    ∀ g ∈ (SignedCube.uniformLayer (A := Seed k)).gates, Reflection g := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  trivial

private theorem uniform_reflection (k : ℕ) : reflectionProgram (uniform k) := by
  unfold uniform
  apply reflection_parallel _ reflection_nil
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact uniformLayer_reflection k

private theorem erase_reflection (k : ℕ) : reflectionProgram (erase k) :=
  reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)

private theorem hadClock_off {n : ℕ} (a : Fin n → Bool) : phaseClock (NativePauli.gates .H a) = false := by
  rw [Inverse.phaseClock_off_iff]
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  trivial

theorem correct_phase_count (k : ℕ) : (correct k).countP phaseClock ≤ 2 := by
  rw [correct, count_parallel_right, count_parallel_left, toggleSite, count_map]
  let m := columnBias k ∘ (Fintype.equivFin (Site k)).symm
  change ([NativePauli.gates .H m, NativePauli.gates .S m,
    NativePauli.gates .S m, NativePauli.gates .H m] : Program _).countP phaseClock ≤ 2
  cases h : phaseClock (NativePauli.gates .S m) <;>
    simp [hadClock_off, h]

private theorem place_count (k : ℕ) (p : Program (Seed k ⊕ FactoryWork k)) :
    (placeRows k p).countP phaseClock = p.countP phaseClock := by
  rw [placeRows, count_map, count_parallel_right]

theorem phase_prefix_count (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    (phasePrefix k).countP phaseClock ≤ 11 := by
  rw [phasePrefix, place_count]
  exact leading_with_phase_count _ (uniformLayer_reflection k) _ _ (coded_height k lo hi)

theorem clifford_tail_phase_count (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    (cliffordTail k).countP phaseClock ≤ 2 := by
  have h := coded_height k lo hi
  rw [cliffordTail]
  simp only [List.countP_append, place_count, count_reflection (Rows.finish_reflection _ _ h),
    count_reflection (erase_reflection k), Nat.zero_add, Nat.add_zero]
  exact correct_phase_count k

/-- Invert the fused preparation, omitting every idle correction clock. -/
noncomputable def fusedCompactUnprepare (k : ℕ) : Program (Register k) :=
  Inverse.compact (fusedPrepare k)

theorem fused_compact_unprepare_exact (k : ℕ) (ψ : Ket (Register k)) :
    run (fusedCompactUnprepare k) (run (fusedPrepare k) ψ) = ψ :=
  Inverse.compact_cancel (fusedPrepare k) ψ

theorem fused_compact_unprepare_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (fusedCompactUnprepare k) ≤ 90 := by
  have hp := phase_prefix_count k lo hi
  have ht := clifford_tail_phase_count k lo hi
  have hdp := phase_prefix_depth k lo hi
  have hdt := clifford_tail_depth k lo hi
  exact (Inverse.compact_depth (fusedPrepare k)).trans (by
    simp only [split_physical, depth, List.length_append, List.countP_append] at *
    omega)

/-- Inverting the affine correction clocks takes two supplementary S clocks
each. No T correction occurs in the exterior. -/
theorem fused_compact_unprepare_depth_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    depth (fusedCompactUnprepare k) ≤ 88 := by
  have hp := phase_prefix_count k lo hi
  have ht := clifford_tail_phase_count k lo hi
  have hdp := phase_prefix_depth k lo hi
  have hdt := clifford_tail_depth k lo hi
  have hiP := Inverse.compact_depth (phasePrefix k)
  have hiT := Inverse.compact_depth_noT (cliffordTail k) (tail_clifford k lo hi)
  rw [fusedCompactUnprepare, split_physical, Inverse.compact_append]
  simp only [depth, List.length_append] at *
  omega

/-- The same optimization for the local factory including arities eleven and twelve. -/
noncomputable def compactUnprepare (k : ℕ) : Program (Register k) :=
  Inverse.compact (prepare k)

theorem compact_unprepare_exact (k : ℕ) (ψ : Ket (Register k)) :
    run (compactUnprepare k) (run (prepare k) ψ) = ψ :=
  Inverse.compact_cancel (prepare k) ψ

theorem compact_unprepare_depth_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) :
    depth (compactUnprepare k) ≤ 115 := by
  have hr := complete_phase_count_seven _ _ (coded_height_twelve k lo hi)
  have hc := correct_phase_count k
  have hd := prepare_depth_twelve k lo hi
  have hp : (prepare k).countP phaseClock ≤ 17 := by
    simp only [prepare, place_count, rowProgram, List.append_assoc, List.countP_append,
      count_reflection (uniform_reflection k), count_reflection (erase_reflection k),
      Nat.zero_add, Nat.add_zero] at hr ⊢
    omega
  exact (Inverse.compact_depth (prepare k)).trans (by omega)

/-- Even at arity twelve, the final affine corrections and decoder are
Clifford, so their inverse costs two extra clocks per S-bearing clock. -/
theorem compact_unprepare_depth_twelve_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) :
    depth (compactUnprepare k) ≤ 113 := by
  have hrows := complete_phase_count_seven _ _ (coded_height_twelve k lo hi)
  have hr : (placeRows k (rowProgram k)).countP phaseClock ≤ 15 := by
    simpa only [rowProgram, place_count, List.countP_append, count_reflection (uniform_reflection k),
      Nat.zero_add, Nat.add_assoc] using hrows
  have hc := correct_phase_count k
  have hd := prepare_depth_twelve k lo hi
  have hiR := Inverse.compact_depth (placeRows k (rowProgram k))
  have hiC := Inverse.compact_depth_noT (correct k) (correct_clifford k)
  have hiE := Inverse.compact_depth_reflection (erase k) (erase_reflection k)
  rw [compactUnprepare, prepare, Inverse.compact_append, Inverse.compact_append]
  simp only [prepare, depth, List.length_append] at *
  omega

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
