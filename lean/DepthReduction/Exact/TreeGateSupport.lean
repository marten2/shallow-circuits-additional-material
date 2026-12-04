module

public import DepthReduction.NativeBank

/-! # Local support bounds in the balanced AND-tree compiler -/

@[expose] public section

namespace DepthReduction.Exact.TreeGateSupport

open Circuit

/-- Programs in which each gate touches at most three wires. -/
abbrev BoundedThree {W : Type} [DecidableEq W] (p : Program W) :=
  ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 3

theorem bounded_append {W : Type} [DecidableEq W] {p q : Program W}
    (hp : BoundedThree p) (hq : BoundedThree q) : BoundedThree (p ++ q) :=
  fun l hl => (List.mem_append.mp hl).elim (hp l) (hq l)

theorem bounded_serial {W : Type} [DecidableEq W] {gs : List (Gate W)}
    (h : ∀ g ∈ gs, g.support.card ≤ 3) : BoundedThree (serial gs) := by
  intro l hl g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  exact h _ hf

theorem bounded_parallel {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) (q : Program B) (hp : BoundedThree p) (hq : BoundedThree q) :
    BoundedThree (parallel p q) := by
  have layer {l : Layer A} {r : Layer B}
      (hl : ∀ g ∈ l.gates, g.support.card ≤ 3) (hr : ∀ g ∈ r.gates, g.support.card ≤ 3) :
      ∀ g ∈ (parallelLayer l r).gates, g.support.card ≤ 3 := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      simpa [Gate.support_rename] using hl _ hf
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      simpa [Gate.support_rename] using hr _ hf
  induction p generalizing q with
  | nil =>
    intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact layer (by simp [idle]) (hq r hr)
  | cons l p ih =>
    cases q with
    | nil =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact layer (hp l (by simp)) (by simp [idle])
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        exact layer (hp r (List.mem_cons_of_mem _ hr)) (by simp [idle])
    | cons r q =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact layer (hp l (by simp)) (hq r (by simp))
      · exact ih q (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun a ha => hq a (List.mem_cons_of_mem _ ha)) a ha

theorem cnot_small {W : Type} [DecidableEq W] (c t : W) (h : c ≠ t) :
    (Gate.cnot c t h).support.card ≤ 3 :=
  (Finset.card_insert_le c ({t} : Finset W)).trans (by simp)

theorem ccz_small {W : Type} [DecidableEq W] (a b t : W)
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    BoundedThree (cczLayers a b t ab at' bt) := by
  intro l hl g hg
  have hm := List.mem_flatMap.mpr ⟨l, hl, hg⟩
  rw [cczLayers_gates] at hm
  simp only [cczClocks, List.flatten_cons, List.flatten_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | (rfl | rfl) | rfl | (rfl | rfl | rfl) | (rfl | rfl) |
    (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl)
  all_goals first | apply cnot_small |
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
      (Finset.card_insert_le a ({t} : Finset W)) 1).trans (by simp)) |
    simp [Gate.support]


private theorem bounded_join {α : Type} (l r : AndTree α) : BoundedThree (AndTree.join l r) := by
  unfold AndTree.join toffoliLayers
  apply bounded_append (bounded_append ?_ ?_) ?_
  · intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [Gate.support]
    · obtain rfl := List.mem_singleton.mp hg
      apply cnot_small
  · intro l hl
    exact ccz_small _ _ _ _ _ _ l (List.mem_of_mem_drop hl)
  · intro l hl g hg
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp hg
    simp [Gate.support]

theorem bounded_tree {α : Type} (t : AndTree α) : BoundedThree t.up ∧ BoundedThree t.down := by
  induction t with
  | leaf => exact ⟨by simp [AndTree.up, BoundedThree], by simp [AndTree.down, BoundedThree]⟩
  | node l r hl hr =>
    exact ⟨bounded_append (bounded_parallel _ _ (bounded_parallel _ _ hl.1 hr.1) (by simp [BoundedThree]))
        (bounded_join l r),
      bounded_append (bounded_join l r) (bounded_parallel _ _ (bounded_parallel _ _ hl.2 hr.2) (by simp [BoundedThree]))⟩

private theorem bounded_z {W : Type} [DecidableEq W] (q : W) : BoundedThree (serial (zGate q)) := by
  apply bounded_serial
  intro g hg
  simp only [zGate, List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
  subst g
  simp [Gate.support]

private theorem bounded_sign {α : Type} (t : AndTree α) : BoundedThree t.sign := by
  cases t with
  | leaf => exact bounded_z ()
  | node l r =>
    unfold AndTree.sign
    refine bounded_append (bounded_append ?_ ?_) ?_
    · exact bounded_parallel _ _ (bounded_parallel _ _ (bounded_tree l).1 (bounded_tree r).1) (by simp [BoundedThree])
    · unfold czLayers
      apply bounded_serial
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · simp [Gate.support]
      · apply cnot_small
      · simp [Gate.support]
    · exact bounded_parallel _ _ (bounded_parallel _ _ (bounded_tree l).2 (bounded_tree r).2) (by simp [BoundedThree])

private theorem bounded_triple {α : Type} (t : AndTree.Triple α) : BoundedThree t.sign := by
  unfold AndTree.Triple.sign
  exact bounded_append (bounded_append
      (bounded_parallel _ _
        (bounded_parallel _ _ (bounded_tree t.first).1 (bounded_tree t.second).1)
        (bounded_tree t.third).1)
      (show BoundedThree t.rootSign from ccz_small _ _ _ _ _ _))
    (bounded_parallel _ _
      (bounded_parallel _ _ (bounded_tree t.first).2 (bounded_tree t.second).2)
      (bounded_tree t.third).2)

private theorem bounded_local {α : Type} (t : List α) : BoundedThree (NativeBank.localProgram t) := by
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  · apply bounded_serial
    intro g hg
    change Gate Unit at g
    exact (Finset.card_le_univ g.support).trans (by decide)
  · exact bounded_sign (AndTree.ofList a [])
  · exact bounded_sign (AndTree.ofList a [b])
  · exact bounded_triple (AndTree.Triple.ofList a b c [])
  · let ok (m : NativeBank.MonomialCircuit (a :: b :: c :: d :: tail)) := @BoundedThree m.Wire m.wireEq m.program
    change ok (NativeBank.MonomialCircuit.ofList (a :: b :: c :: d :: tail))
    simp only [NativeBank.MonomialCircuit.ofList]
    by_cases h : 6 ≤ (d :: tail).length ∧ (d :: tail).length ≤ 9
    · rw [dite_eq_left h]
      exact bounded_triple (AndTree.Triple.ofList a b c (d :: tail))
    · rw [dite_eq_right h]
      exact bounded_sign (AndTree.ofList a (b :: c :: d :: tail))

/-- The internal tree evaluation of a phase bank uses at most three wires
per gate. Its separate loading and unloading layers can have wide fanout. -/
theorem bounded_private {α : Type} (p : Bank.Poly α) : BoundedThree (NativeBank.privateProgram p) := by
  induction p with
  | nil => simp [NativeBank.privateProgram, BoundedThree]
  | cons t p ih => exact bounded_parallel _ _ (bounded_local t) ih

end DepthReduction.Exact.TreeGateSupport
