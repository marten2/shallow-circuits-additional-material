module

public import DepthReduction.Efficient.FactorySetup
public import DepthReduction.Efficient.FactorySchedule
public import DepthReduction.RoundUndo

/-! # The last non-Clifford clock in the factory

Every node's inverse begins with T, then uses a Hadamard and a fanout. At
each tree level the T clock therefore precedes two Clifford clocks. The
five-level factory can leave its last two clocks in the following exterior
Clifford.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule

open Circuit TemporaryAnd FamilyPreparation
open Pairing.PreparationUndo

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem drop_parallel (p : Program A) (q : Program B) (n : ℕ) :
    (parallel p q).drop n = parallel (p.drop n) (q.drop n) := by
  have left (u : Program A) :
      parallel u ([] : Program B) = u.map (parallelLayer · idle) := by cases u <;> rfl
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => simp [parallel, ← List.map_drop]
    | cons l p =>
      cases q with
      | nil => simp only [left, ← List.map_drop, List.drop_nil]
      | cons r q => exact ih p q

theorem drop_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I) (n : ℕ) :
    (runTogether W p is).drop n = runTogether W (fun i => (p i).drop n) is := by
  induction is with
  | nil => simp [runTogether]
  | cons i is ih =>
    change (parallel (p i) (runTogether W p is)).drop n = _
    rw [drop_parallel, ih]
    rfl

theorem reflection_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (p : (i : I) → Program (W i)) (is : List I)
    (h : ∀ i ∈ is, reflectionProgram (p i)) :
    reflectionProgram (runTogether W p is) := by
  induction is with
  | nil => exact reflection_nil
  | cons i is ih =>
    change reflectionProgram (parallel (p i) (runTogether W p is))
    exact reflection_parallel (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem reflection_drop {p : Program A} (h : reflectionProgram p) (n : ℕ) :
    reflectionProgram (p.drop n) := by
  intro l hl
  exact h l (List.mem_of_mem_drop hl)

private theorem drop_drop_add (p : Program A) (k n : ℕ) :
    ((p.drop k).drop n) = p.drop (k+n) := List.drop_drop

variable [Fintype A] [Fintype B]

theorem backward_length (useLeft : A → Bool) (useRight : B → Bool) :
    depth (backward useLeft useRight) = 3 := by
  have lengths (is : List Query) :
      depth (runTogether (fun _ => Port A B) (reversePort useLeft useRight) is) =
        if is = [] then 0 else 3 := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change depth (parallel (reversePort useLeft useRight i)
        (runTogether (fun _ => Port A B) (reversePort useLeft useRight) is)) = _
      rw [parallel_depth, show depth (reversePort useLeft useRight i) = 3 from rfl, ih]
      cases is <;> simp
  rw [backward, parallel_depth, lengths]
  rfl

theorem backward_tail (useLeft : A → Bool) (useRight : B → Bool) (n : ℕ) (h : 1 ≤ n) :
    reflectionProgram ((backward useLeft useRight).drop n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← drop_drop_add]
  apply reflection_drop
  rw [backward, drop_parallel, drop_together]
  apply reflection_parallel reflection_nil
  apply reflection_together
  intro i _
  change reflectionProgram (serial [had, fan useLeft useRight i])
  apply reflection_serial
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl <;> trivial

omit [Fintype A] [Fintype B] in
theorem onChildren_tail {p : Program A} {q : Program B} (n : ℕ)
    (hp : reflectionProgram (p.drop n)) (hq : reflectionProgram (q.drop n)) :
    reflectionProgram ((onChildren p q).drop n) := by
  rw [onChildren, drop_parallel, drop_together]
  simp only [List.drop_nil]
  apply reflection_parallel reflection_nil
  apply reflection_together
  intro i _
  rw [drop_parallel, drop_parallel]
  simp only [List.drop_nil]
  exact reflection_parallel reflection_nil (reflection_parallel hp hq)

omit [Fintype A] [Fintype B] in
private theorem withData_tail {p : Program A} (n : ℕ) (h : reflectionProgram (p.drop n)) :
    reflectionProgram ((withData p).drop n) := by
  rw [withData, drop_parallel, drop_parallel]
  simp only [List.drop_nil]
  exact reflection_parallel reflection_nil (reflection_parallel h reflection_nil)

namespace TreeClock

variable {X : Type}

theorem uncompute_tail (t : AndTree X) (d : ℕ) (h : t.height ≤ d) :
    reflectionProgram ((Tree.uncompute t).drop (3*d-2)) := by
  induction t generalizing d with
  | leaf _ =>
    change reflectionProgram (([] : Program Unit).drop _)
    simp only [List.drop_nil]
    exact reflection_nil
  | node l r hl hr =>
    have bounds : max l.height r.height + 1 ≤ d := h
    let p := backward (Tree.maskOn l) (Tree.maskOn r)
    let q := onChildren (Tree.uncompute l) (Tree.uncompute r)
    change reflectionProgram ((p++q).drop (3*d-2))
    rw [List.drop_append]
    apply reflection_append
    · exact backward_tail _ _ _ (by omega)
    · have plen : p.length = 3 := backward_length _ _
      have eq : 3*d-2-p.length = 3*(d-1)-2 := by omega
      rw [eq]
      exact onChildren_tail _ (hl _ (by omega)) (hr _ (by omega))

end TreeClock

variable {X : Type}

theorem down_tail (ps : Trees X) (ws : List (Trees X)) (d : ℕ)
    (hp : ∀ t ∈ ps, t.height ≤ d) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ d) :
    reflectionProgram ((down ps ws).drop (3*d-2)) := by
  rw [down, drop_parallel, drop_together, drop_together]
  apply reflection_parallel
  · apply reflection_together
    intro t ht
    exact withData_tail _ (TreeClock.uncompute_tail t d (hp t ht))
  · apply reflection_together
    intro ts ht
    apply withData_tail
    rw [uncompute, drop_together]
    apply reflection_together
    exact fun t ht' => TreeClock.uncompute_tail t d (hw ts ht t ht')

/-- All native phases lie in the leading. The remaining two clocks are
Hadamards and fanouts on the same private wires. -/
theorem five_level_tail (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    reflectionProgram ((down ps ws).drop 13) :=
  down_tail ps ws 5 hp hw

/-- The first three clocks furnish the tree, followed by five levels up,
the common phase and write clocks, and the first thirteen inverse clocks. -/
noncomputable def leading (ps : Trees X) (ws : List (Trees X)) : Program (Work ps ws) :=
  setup ps ws ++ up ps ws ++ center ps ws ++ (down ps ws).take 13

noncomputable def tail (ps : Trees X) (ws : List (Trees X)) : Program (Work ps ws) :=
  (down ps ws).drop 13

theorem scheduled (ps : Trees X) (ws : List (Trees X)) :
    leading ps ws ++ tail ps ws = initialProgram ps ws := by
  simp only [leading, tail, initialProgram, program, List.append_assoc, List.take_append_drop]

theorem prefix_depth (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (leading ps ws) ≤ 36 := by
  have hs := initialize_depth ps ws
  have hu := up_depth ps ws hp hw
  have hm := center_depth ps ws
  simp only [leading, depth, List.length_append, List.length_take] at *
  omega

theorem tail_depth (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (tail ps ws) ≤ 2 := by
  have hd := down_depth ps ws hp hw
  simp only [tail, depth, List.length_drop] at *
  omega

theorem tail_clifford (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    reflectionProgram (tail ps ws) :=
  five_level_tail ps ws hp hw

/-- The split schedule implements the phase and write functions on every
configuration of the copied computational literals. -/
theorem scheduled_exact (x : X → Bool) (ps : Trees X) (ws : List (Trees X)) :
    run (tail ps ws)
      (run (leading ps ws) (NativeBank.basis (fun w => ((workOrigin ps ws w).map x).getD false))) =
      eighthRoot ^ power x ps • output x ps ws := by
  rw [← run_append, scheduled, initial_program_exact]

end DepthReduction.Efficient.Factory.Schedule
