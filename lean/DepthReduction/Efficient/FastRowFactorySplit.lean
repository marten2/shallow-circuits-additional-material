module

public import DepthReduction.Efficient.FastRowFactoryFused
public import DepthReduction.Efficient.CubicStage

/-! # Physical split at the last T clock of the coded row factory -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement

open Circuit FamilyPreparation GeneralClifford
open Pairing.PreparationUndo
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)

noncomputable section

local instance splitSeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance splitSiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

private theorem reflection_reverse {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : reflectionProgram (reverse p) := by
  intro l hl g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact h r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg)

private theorem setup_phase_reflection {X : Type} (ts : Trees X) :
    reflectionProgram (setupWithPointer (forestSetup ts)) := by
  unfold setupWithPointer
  apply reflection_parallel _ (reflection_parallel (forestSetup_reflection ts) reflection_nil)
  apply reflection_serial
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  trivial

private theorem unsetup_write_reflection {X : Type} (ts : Trees X) :
    reflectionProgram (unsetupWrite ts) := by
  exact reflection_parallel reflection_nil
    (reflection_parallel (reflection_reverse (forestSetup_reflection ts)) reflection_nil)

private theorem unsetup_reflection {X : Type} (ps ws : Polys X) :
    reflectionProgram (unsetup ps ws) := by
  apply reflection_parallel reflection_nil
  induction ps with
  | nil => exact reflection_together _ _ _ (fun ts _ => unsetup_write_reflection ts)
  | cons ts ps ih =>
    change reflectionProgram (parallel (unsetupPhase ts) (unsetupBank ps ws))
    exact reflection_parallel (reflection_reverse (setup_phase_reflection ts)) ih

private theorem finish_reflection {X : Type} [Fintype X] [DecidableEq X] (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) : reflectionProgram (finish ps ws) := by
  apply reflection_append (Rows.tail_clifford ps ws h)
  apply reflection_append (reflection_parallel reflection_nil (unsetup_reflection ps ws))
  exact reflection_scatter _

private theorem reflection_clifford {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : IsClifford p := by
  intro l hl g hg i e
  subst g
  exact h l hl _ hg

private theorem no_gates_clifford {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

private theorem placed_clifford (k : ℕ) (p : Program (Seed k ⊕ FactoryWork k))
    (h : IsClifford p) : IsClifford (placeRows k p) :=
  map_clifford _ (clifford_parallel _ _ h no_gates_clifford)

private theorem pauli_clifford (n : ℕ) (a b : Fin n → Bool) : IsClifford (NativePauli.program a b) := by
  have kind (s : NativePauli.Kind) (x : Fin n → Bool) :
      ∀ g ∈ (NativePauli.gates s x).gates, ∀ i, g ≠ .T i := by
    intro g hg i
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    cases s <;> simp [NativePauli.Kind.gate]
  intro l hl
  simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> exact kind _ _

theorem correct_clifford (k : ℕ) : IsClifford (correct k) := by
  unfold correct
  apply clifford_parallel _ _ _ no_gates_clifford
  apply clifford_parallel _ _ no_gates_clifford
  unfold toggleSite
  apply map_clifford
  intro l hl
  exact pauli_clifford _ _ _ l (List.mem_of_mem_take hl)

theorem erase_clifford (k : ℕ) : IsClifford (erase k) := by
  apply reflection_clifford
  unfold erase
  exact reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)

private theorem place_append (k : ℕ) (p q : Program (Seed k ⊕ FactoryWork k)) :
    placeRows k (p ++ q) = placeRows k p ++ placeRows k q := by
  have h (u : Program (Seed k ⊕ FactoryWork k)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

/-- The first 36 clocks include the uniform seed Hadamards and all T gates. -/
def phasePrefix (k : ℕ) : Program (Register k) :=
  placeRows k (SeedClock.leadingWith SignedCube.uniformLayer (codedPhases k) (codedWrites k))

/-- This exterior unwinds private copies and erases the seed. -/
def cliffordTail (k : ℕ) : Program (Register k) :=
  placeRows k (finish (codedPhases k) (codedWrites k)) ++ correct k ++ erase k

theorem split_physical (k : ℕ) : fusedPrepare k = phasePrefix k ++ cliffordTail k := by
  simp only [fusedPrepare, phasePrefix, cliffordTail, fusedRowProgram, place_append, List.append_assoc]

theorem phase_prefix_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (phasePrefix k) ≤ 36 := by
  rw [phasePrefix, place_depth]
  exact SeedClock.leading_with_depth _ _ _ (coded_height k lo hi)

theorem clifford_tail_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : depth (cliffordTail k) ≤ 15 := by
  have hf := finish_depth _ _ (coded_height k lo hi)
  have hc := correct_depth k
  have he := erase_depth k
  simp only [cliffordTail, depth, List.length_append] at ⊢
  change depth (placeRows k (finish (codedPhases k) (codedWrites k))) + (depth (correct k) + depth (erase k)) ≤ _
  rw [place_depth]
  omega

theorem tail_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) : IsClifford (cliffordTail k) := by
  simpa only [cliffordTail] using
    clifford_append (clifford_append (placed_clifford k _ (reflection_clifford
      (finish_reflection _ _ (coded_height k lo hi)))) (correct_clifford k)) (erase_clifford k)

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement
