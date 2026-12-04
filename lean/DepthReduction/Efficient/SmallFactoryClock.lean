module

public import DepthReduction.Efficient.FactoryInverseCompact

/-! # Cutting the fused row factory after its last phase clock -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.SmallClock

open Circuit
open Pairing.PreparationUndo

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Choose how many clocks of the downward pass remain in the phase prefix. -/
noncomputable def leadingWithAt (cut : ℕ) (seed : Layer X) (ps ws : Polys X) :
    Program (X ⊕ Work ps ws) :=
  let p := setup [] (ps ++ ws)
  (parallelLayer seed (p.headD idle) :: mergeHead (copyLiterals [] (ps ++ ws))
    ((parallel [] p).drop 1) (SeedClock.copy_second [] (ps ++ ws))) ++
    parallel [] (up [] (ps ++ ws) ++ center ps ws ++ (down [] (ps ++ ws)).take cut)

/-- Finish the downward pass before clearing the private work. -/
noncomputable def tailAt (cut : ℕ) (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  parallel [] ((down [] (ps ++ ws)).drop cut)

noncomputable def finishAt (cut : ℕ) (ps ws : Polys X) : Program (X ⊕ Work ps ws) :=
  tailAt cut ps ws ++ cleanup ps ws

private theorem parallel_left_append {A B : Type} [DecidableEq A] [DecidableEq B]
    (p q : Program B) : parallel ([] : Program A) (p ++ q) = parallel [] p ++ parallel [] q := by
  simp [parallel]

/-- Moving the boundary changes only which block contains each clock. -/
theorem split_same (cut : ℕ) (seed : Layer X) (ps ws : Polys X) :
    leadingWithAt cut seed ps ws ++ finishAt cut ps ws =
      SeedClock.leadingWith seed ps ws ++ finish ps ws := by
  let p := setup [] (ps ++ ws)
  let init := parallelLayer seed (p.headD idle) :: mergeHead (copyLiterals [] (ps ++ ws))
    ((parallel [] p).drop 1) (SeedClock.copy_second [] (ps ++ ws))
  let u := up [] (ps ++ ws) ++ center ps ws
  let d := down [] (ps ++ ws)
  let clean := cleanup ps ws
  change init ++ parallel [] (u ++ d.take cut) ++ (parallel [] (d.drop cut) ++ clean) =
    init ++ parallel [] (u ++ d.take 13) ++ (parallel [] (d.drop 13) ++ clean)
  have stitch (i : ℕ) :
      parallel ([] : Program X) (u ++ d.take i) ++ parallel [] (d.drop i) =
        parallel [] (u ++ d) := by
    rw [← parallel_left_append, List.append_assoc, List.take_append_drop]
  calc
    _ = init ++ (parallel [] (u ++ d.take cut) ++ parallel [] (d.drop cut)) ++ clean := by
      simp only [List.append_assoc]
    _ = init ++ (parallel [] (u ++ d.take 13) ++ parallel [] (d.drop 13)) ++ clean := by
      rw [stitch cut, stitch 13]
    _ = _ := by simp only [List.append_assoc]

/-- The existing exact row-factory theorem applies at every cut. -/
theorem run_finishAt_same (cut : ℕ) (seed : Layer X) (ps ws : Polys X) (ψ : Ket (X ⊕ Work ps ws)) :
    run (finishAt cut ps ws) (run (leadingWithAt cut seed ps ws) ψ) =
      run (finish ps ws) (run (SeedClock.leadingWith seed ps ws) ψ) := by
  rw [← run_append, split_same, run_append]

theorem leadingWithAt_depth (cut levels : ℕ) (seed : Layer X) (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ levels) :
    depth (leadingWithAt cut seed ps ws) ≤ 8 + 3 * levels + cut := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
  have hu := up_depth [] (ps ++ ws) (by simp) h
  have hm := Rows.center_depth ps ws
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
      depth (mergeHead l p cross) = max 1 (depth p) := by
    cases p <;> simp [mergeHead, depth]
  unfold leadingWithAt
  simp only [show ∀ (l : Layer (X ⊕ Work ps ws)) p q, depth ((l :: p) ++ q) =
    depth p + 1 + depth q from fun _ _ _ => by simp [depth, Nat.add_assoc, Nat.add_comm]]
  rw [merge, parallel_depth]
  have hdrop : depth ((parallel ([] : Program X) (setup [] (ps ++ ws))).drop 1) ≤ 2 := by
    have h := parallel_depth ([] : Program X) (setup [] (ps ++ ws))
    simp only [depth, List.length_drop, List.length_nil, Nat.zero_max] at *
    omega
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

omit [Fintype X] in
theorem tailAt_depth (cut levels : ℕ) (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ levels) :
    depth (tailAt cut ps ws) ≤ 3 * levels - cut := by
  have hd := down_depth ([] : Trees X) (ps ++ ws) (by simp) h
  rw [tailAt, parallel_depth]
  simp only [depth, List.length_nil, Nat.zero_max, List.length_drop] at *
  omega

omit [Fintype X] in
theorem tailAt_reflection (levels : ℕ) (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ levels) :
    reflectionProgram (tailAt (3 * levels - 2) ps ws) :=
  reflection_parallel reflection_nil (down_tail [] (ps ++ ws) levels (by simp) h)

theorem finishAt_reflection (levels : ℕ) (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ levels) :
    reflectionProgram (finishAt (3 * levels - 2) ps ws) :=
  reflection_append (tailAt_reflection levels ps ws h) (cleanup_reflection ps ws)

/-- Three AND levels need twenty-four clocks through the last phase clock. -/
theorem leading_three_depth (seed : Layer X) (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 3) :
    depth (leadingWithAt 7 seed ps ws) ≤ 24 :=
  leadingWithAt_depth 7 3 seed ps ws h

omit [Fintype X] in
theorem tail_three_depth (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 3) :
    depth (tailAt 7 ps ws) ≤ 2 :=
  tailAt_depth 7 3 ps ws h

theorem finish_three_depth (ps ws : Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 3) :
    depth (finishAt 7 ps ws) ≤ 6 := by
  have ht := tail_three_depth ps ws h
  have hc := cleanup_depth ps ws
  simp only [finishAt, depth, List.length_append] at *
  omega

end DepthReduction.Efficient.Factory.Schedule.Rows.SmallClock
