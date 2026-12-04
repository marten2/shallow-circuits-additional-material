module

public import DepthReduction.CircuitInverseCompact
public import DepthReduction.Efficient.FactoryRowsCleanup
public import DepthReduction.Efficient.FactorySeedClock

/-! # Compact native reversal of the row factory -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo
open Circuit.Inverse (phaseClock)

variable {X : Type}

private theorem withData_reflection {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : reflectionProgram (withData p) :=
  reflection_parallel reflection_nil (reflection_parallel hp reflection_nil)

private theorem setupWithPointer_reflection' {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : reflectionProgram (setupWithPointer p) := by
  unfold setupWithPointer
  apply reflection_parallel _ (reflection_parallel hp reflection_nil)
  apply reflection_serial
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  trivial

private theorem reverse_reflection {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : reflectionProgram (reverse p) := by
  intro l hl g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact hp q (List.mem_reverse.mp hq) g (List.mem_reverse.mp hg)

theorem unsetup_reflection (ps ws : Polys X) : reflectionProgram (unsetup ps ws) := by
  unfold unsetup
  apply reflection_parallel reflection_nil
  induction ps with
  | nil =>
    apply reflection_together
    intro ts _
    exact withData_reflection (reverse_reflection (forestSetup_reflection ts))
  | cons ts ps ih =>
    change reflectionProgram (parallel (unsetupPhase ts) (unsetupBank ps ws))
    apply reflection_parallel _ ih
    exact reverse_reflection (setupWithPointer_reflection' (forestSetup_reflection ts))

theorem setup_reflection (ps : Trees X) (ws : Polys X) : reflectionProgram (setup ps ws) := by
  unfold setup
  apply reflection_parallel
  · apply reflection_together
    intro t _
    exact setupWithPointer_reflection' (treeSetup_reflection t)
  · apply reflection_together
    intro ts _
    exact setupWithPointer_reflection' (forestSetup_reflection ts)

theorem merge_reflection {W : Type} [DecidableEq W] {l : Layer W} {p : Program W}
    (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support)
    (hl : ∀ g ∈ l.gates, Reflection g) (hp : reflectionProgram p) :
    reflectionProgram (mergeHead l p cross) := by
  intro q hq g hg
  rw [mergeHead] at hq
  rcases List.mem_cons.mp hq with eq|h
  · subst q
    rcases List.mem_append.mp hg with h|h
    · exact hl g h
    · cases p with
      | nil => exact False.elim (List.not_mem_nil h)
      | cons r p => exact hp r (by simp) g h
  · exact hp q (List.mem_of_mem_tail h) g hg

variable [Fintype X] [DecidableEq X]

theorem cleanup_reflection (ps ws : Polys X) : reflectionProgram (cleanup ps ws) := by
  unfold cleanup
  exact reflection_append (reflection_parallel reflection_nil (unsetup_reflection ps ws))
    (reflection_scatter _)

theorem finish_reflection (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    reflectionProgram (finish ps ws) :=
  reflection_append (tail_clifford ps ws h) (cleanup_reflection ps ws)

/-- The setup at the head of the leading circuit needs no correction clocks. -/
theorem leading_head_reflection (ps ws : Polys X) :
    reflectionProgram (mergeHead (copyLiterals [] (ps ++ ws))
      (parallel ([] : Program X) (setup [] (ps ++ ws))) (copy_separate [] (ps ++ ws))) := by
  apply merge_reflection
  · unfold copyLiterals
    exact reflection_scatter (workOrigin [] (ps ++ ws)) _ (List.mem_singleton_self _)
  · exact reflection_parallel reflection_nil (setup_reflection [] (ps ++ ws))

theorem phase_count_reflection {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : p.countP phaseClock = 0 := by
  rw [List.countP_eq_zero]
  intro l hl
  simp [(Inverse.phaseClock_off_iff l).mpr (hp l hl)]

/-- Only clocks in AND evaluation, the pointer bank, and partial erasure
can incur phase corrections. -/
theorem leading_phase_count_le (ps ws : Polys X) (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) :
    (leading ps ws).countP phaseClock ≤ 33 := by
  rw [leading, List.countP_append, phase_count_reflection (leading_head_reflection ps ws), Nat.zero_add]
  apply List.countP_le_length.trans
  change depth (parallel ([] : Program X) (up [] (ps ++ ws) ++ center ps ws ++
    (down [] (ps ++ ws)).take 13)) ≤ 33
  have hu := up_depth ([] : Trees X) (ps ++ ws) (by simp) h
  have hm := center_depth ps ws
  rw [parallel_depth]
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

private theorem head_reflection {W : Type} [DecidableEq W] {p : Program W}
    (hp : reflectionProgram p) : ∀ g ∈ (p.headD idle).gates, Reflection g := by
  cases p with
  | nil => intro g hg; exact False.elim (List.not_mem_nil hg)
  | cons l p => exact hp l (by simp)

private theorem reflection_singleton {W : Type} [DecidableEq W] {l : Layer W}
    (h : ∀ g ∈ l.gates, Reflection g) : reflectionProgram [l] := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h

/-- The fused uniform-seed clock and the fused copy clock are reflection layers. -/
theorem leading_with_head_reflection (seed : Layer X)
    (hs : ∀ g ∈ seed.gates, Reflection g) (ps ws : Polys X) :
    reflectionProgram
      (let p := setup [] (ps ++ ws)
       parallelLayer seed (p.headD idle) :: mergeHead (copyLiterals [] (ps ++ ws))
          ((parallel [] p).drop 1) (SeedClock.copy_second [] (ps ++ ws))) := by
  let p := setup [] (ps ++ ws)
  have hp : reflectionProgram p := setup_reflection [] (ps ++ ws)
  have hfirst : reflectionProgram [parallelLayer seed (p.headD idle)] :=
    reflection_parallel (reflection_singleton hs) (reflection_singleton (head_reflection hp))
  have htail : reflectionProgram ((parallel ([] : Program X) p).drop 1) := by
    intro l hl
    exact reflection_parallel reflection_nil hp l (List.mem_of_mem_drop hl)
  change reflectionProgram ([parallelLayer seed (p.headD idle)] ++ _)
  apply reflection_append hfirst
  exact merge_reflection (SeedClock.copy_second [] (ps ++ ws))
    (reflection_scatter (workOrigin [] (ps ++ ws)) _ (List.mem_singleton_self _)) htail

end DepthReduction.Efficient.Factory.Schedule.Rows
