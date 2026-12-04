module

public import DepthReduction.Efficient.FactoryRows
public import DepthReduction.ExtractionOrdering

/-! # Loading seed bits in the repetition fanout clock

The first clock prepares the seed and all repetition anchors. The second
clock loads the seed copies and repeats the anchors on disjoint supports.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.SeedClock
open Circuit TemporaryAnd FamilyPreparation
variable {X : Type}

private def supportsOnly {W : Type} [DecidableEq W] (P : W → Prop) (l : Layer W) : Prop :=
  ∀ g ∈ l.gates, ∀ w ∈ g.support, P w

private theorem supports_idle {W : Type} [DecidableEq W] (P : W → Prop) :
    supportsOnly P idle := by
  simp [supportsOnly, idle]

private theorem supports_rename {U V : Type} [DecidableEq U] [DecidableEq V]
    {P : U → Prop} {Q : V → Prop} {l : Layer U} (e : U ↪ V)
    (h : supportsOnly P l) (he : ∀ w, P w → Q (e w)) :
    supportsOnly Q (l.rename e) := by
  intro g hg v hv
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
  exact he w (h f hf w hw)

private theorem supports_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    {P : U → Prop} {Q : V → Prop} {l : Layer U} {r : Layer V}
    (hl : supportsOnly P l) (hr : supportsOnly Q r) :
    supportsOnly (Sum.elim P Q) (parallelLayer l r) := by
  intro g hg w hw
  rcases List.mem_append.mp hg with hg|hg
  · exact supports_rename Function.Embedding.inl hl (fun _ h => h) g hg w hw
  · exact supports_rename Function.Embedding.inr hr (fun _ h => h) g hg w hw

abbrev second {U : Type} [DecidableEq U] (p : Program U) : Layer U :=
  (p.drop 1).headD idle

private theorem head_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) :
    (parallel p q).headD idle = parallelLayer (p.headD idle) (q.headD idle) := by
  cases p <;> cases q <;> rfl

private theorem head_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (e : U ↪ V) :
    (p.map (Layer.rename e)).headD idle = (p.headD idle).rename e := by
  cases p <;> rfl

private theorem second_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) :
    second (parallel p q) = parallelLayer (second p) (second q) := by
  simp only [second, drop_parallel, head_parallel]

private theorem second_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (e : U ↪ V) : second (p.map (Layer.rename e)) = (second p).rename e := by
  simp only [second, ← List.map_drop, head_map]

set_option backward.isDefEq.respectTransparency false in
private theorem supports_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (P : (i : I) → W i → Prop) (p : (i : I) → Program (W i)) (is : List I)
    (h : ∀ i ∈ is, supportsOnly (P i) (second (p i))) :
    supportsOnly (fun w => P (index W is w).1 (index W is w).2) (second (runTogether W p is)) := by
  induction is with
  | nil => exact supports_idle _
  | cons i is ih =>
    change supportsOnly (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2)
      (second (parallel (p i) (runTogether W p is)))
    have he : (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2) =
        Sum.elim (P i) (fun w => P (index W is w).1 (index W is w).2) := by
      funext w
      cases w <;> rfl
    rw [he, second_parallel]
    exact supports_parallel (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private def childOrigin (l r : AndTree X) : Tree.Wires l ⊕ Tree.Wires r → Option X :=
  Sum.elim (TreeSetup.origin l) (TreeSetup.origin r)

private def rowOrigin (l r : AndTree X) (is : List Query)
    (w : Bundle (fun _ => Port (Tree.Wires l) (Tree.Wires r)) is) : Option X :=
  match (index (fun _ => Port (Tree.Wires l) (Tree.Wires r)) is w).2 with
  | .inl _ => none
  | .inr c => childOrigin l r c

private theorem join_rows_control (l r : AndTree X) (is : List Query) (w : Controls is) :
    rowOrigin l r is (joinRows _ _ is (.inl w)) = none := by
  induction is with
  | nil => exact nomatch w
  | cons i is ih =>
    cases w with
    | inl c => rfl
    | inr q => exact ih q

private theorem join_rows_child (l r : AndTree X) (is : List Query)
    (w : Children (Tree.Wires l) (Tree.Wires r) is) :
    rowOrigin l r is (joinRows _ _ is (.inr w)) =
      childOrigin l r (index (fun _ => Tree.Wires l ⊕ Tree.Wires r) is w).2 := by
  induction is with
  | nil => exact nomatch w
  | cons i is ih =>
    cases w with
    | inl c => rfl
    | inr q => exact ih q

private theorem origin_node_inr (l r : AndTree X)
    (w : Bundle (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries) :
    TreeSetup.origin (.node l r) (.inr w) = rowOrigin l r queries w := by
  cases h : (index (fun _ : Query => Port (Tree.Wires l) (Tree.Wires r)) queries w).2 with
  | inl q => simp [TreeSetup.origin, rowOrigin, h]
  | inr q => cases q <;> simp [TreeSetup.origin, rowOrigin, childOrigin, h]

private theorem tree_head (t : AndTree X) :
    supportsOnly (fun w => TreeSetup.origin t w = none) (second (TreeSetup.setup t)) := by
  induction t with
  | leaf a => exact supports_idle _
  | node l r hl hr =>
    change supportsOnly _ (second (setupNode (TreeSetup.setup l) (TreeSetup.setup r)))
    rw [setupNode, second_map, second_parallel]
    refine supports_rename (Q := fun w => TreeSetup.origin (.node l r) w = none)
      (P := Sum.elim (fun _ => True) (fun w =>
        childOrigin l r (index (fun _ => Tree.Wires l ⊕ Tree.Wires r) queries w).2 = none))
      (joinNode (Tree.Wires l) (Tree.Wires r)).toEmbedding ?_ ?_
    · apply supports_parallel
      · exact fun _ _ _ _ => trivial
      · apply supports_together (P := fun _ w => childOrigin l r w = none)
        intro i hi
        rw [second_parallel]
        have hs := supports_parallel hl hr
        intro g hg w hw
        have hh := hs g hg w hw
        cases w <;> exact hh
    · intro w hw
      cases w with
      | inl w =>
        cases w with
        | inl u => rfl
        | inr q =>
          change TreeSetup.origin (.node l r) (.inr (joinRows _ _ queries (.inl q))) = none
          rw [origin_node_inr]
          exact join_rows_control l r queries q
      | inr w =>
        change TreeSetup.origin (.node l r) (.inr (joinRows _ _ queries (.inr w))) = none
        rw [origin_node_inr, join_rows_child]
        exact hw

private def pointerOff {W : Type} (src : W → Option X) : Port W Empty → Prop :=
  Sum.elim (fun _ => True) (Sum.elim (fun w => src w = none) (fun _ => True))

private theorem pointer_head {W : Type} [DecidableEq W] (p : Program W) (src : W → Option X)
    (h : supportsOnly (fun w => src w = none) (second p)) :
    supportsOnly (pointerOff src) (second (setupWithPointer p)) := by
  rw [setupWithPointer, second_parallel, second_parallel]
  have hh : supportsOnly (fun _ : Unit => True) (second (serial [.H ()])) :=
    fun _ _ _ _ => trivial
  have hl : supportsOnly (fun _ : Empty => True) idle := supports_idle _
  exact supports_parallel hh (supports_parallel h hl)

private theorem setup_head (ps : Trees X) (ws : List (Trees X)) :
    supportsOnly (fun w => workOrigin ps ws w = none) (second (setup ps ws)) := by
  rw [setup, second_parallel]
  have hp := supports_together PhaseWire
    (fun t => pointerOff (TreeSetup.origin t))
    (fun t => setupWithPointer (TreeSetup.setup t)) ps
    (fun t _ => pointer_head _ _ (tree_head t))
  have hw := supports_together WriteWire
    (fun ts => pointerOff (fun q => TreeSetup.origin (index Tree.Wires ts q).1 (index Tree.Wires ts q).2))
    (fun ts => setupWithPointer (forestSetup ts)) ws
    (fun ts _ => pointer_head _ _ (supports_together Tree.Wires
      (fun t q => TreeSetup.origin t q = none) TreeSetup.setup ts (fun t _ => tree_head t)))
  have all := supports_parallel hp hw
  intro g hg w hh
  have here := all g hg w hh
  cases w with
  | inl w =>
    cases he : (index PhaseWire ps w).2 with
    | inl _ => simp [workOrigin, he]
    | inr u =>
      cases u with
      | inl q => simpa [workOrigin, pointerOff, he] using here
      | inr e => exact nomatch e
  | inr w =>
    cases he : (index WriteWire ws w).2 with
    | inl _ => simp [workOrigin, he]
    | inr u =>
      cases u with
      | inl q => simpa [workOrigin, pointerOff, he] using here
      | inr e => exact nomatch e

variable [Fintype X] [DecidableEq X]

theorem copy_second (ps : Trees X) (ws : List (Trees X)) :
    ∀ f ∈ (copyLiterals ps ws).gates,
      ∀ g ∈ (second (parallel ([] : Program X) (setup ps ws))).gates,
        Disjoint f.support g.support := by
  rw [second_parallel]
  intro f hf g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  refine Finset.disjoint_left.mpr ?_
  intro w hcopy hprep
  have off := supports_parallel (supports_idle (fun _ : X => False)) (setup_head ps ws) g hg w hprep
  have used := (Scatter.covers (workOrigin ps ws) a w).mp hcopy
  cases w with
  | inl q => exact off
  | inr q => simp [show workOrigin ps ws q = none from off] at used


private theorem merge_run {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
    (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) (ψ : Ket W) :
    run (mergeHead l p cross) ψ = run (l :: p) ψ := by
  cases p <;> simp [mergeHead, run_cons, sweep_append, idle]

omit [Fintype X] in
private theorem layer_split {W : Type} [DecidableEq W] (seed : Layer X) (l : Layer W) :
    (parallelLayer seed l).gates = (parallelLayer seed idle).gates ++ (parallelLayer idle l).gates := by
  simp [parallelLayer, Layer.rename, idle]

omit [Fintype X] in
theorem copy_on_second_clock {W : Type} [DecidableEq W] (seed : Layer X) (copy : Layer (X ⊕ W)) (p : Program W)
    (first : ∀ f ∈ copy.gates,
      ∀ g ∈ ((parallel ([] : Program X) p).headD idle).gates, Disjoint f.support g.support)
    (next : ∀ f ∈ copy.gates,
      ∀ g ∈ (second (parallel ([] : Program X) p)).gates, Disjoint f.support g.support)
    (ψ : Ket (X ⊕ W)) :
    run (parallelLayer seed (p.headD idle) :: mergeHead copy ((parallel [] p).drop 1) next) ψ =
      run (mergeHead copy (parallel [] p) first) (run (parallel [seed] []) ψ) := by
  rw [run_cons, merge_run, merge_run]
  cases p with
  | nil => rfl
  | cons l p =>
    simp only [List.headD_cons]
    rw [layer_split seed l]
    simp only [sweep_append, run_cons]
    change run (parallel [] p) (sweep copy.gates
        (sweep (parallelLayer idle l).gates (sweep (parallelLayer seed idle).gates ψ))) =
      run (parallel [] p) (sweep (parallelLayer idle l).gates
        (sweep copy.gates (sweep (parallelLayer seed idle).gates ψ)))
    have off : ∀ f ∈ copy.gates, ∀ g ∈ (parallelLayer idle l).gates,
        Disjoint f.support g.support := first
    rw [ExtractionOrdering.sweep_commute _ _ off]

/-- Prepare the seed with the initial Hadamards. Its literal fanout shares
the second clock with all repetition-control fanouts. -/
noncomputable def leadingWith (seed : Layer X) (ps ws : Rows.Polys X) : Program (X ⊕ Rows.Work ps ws) :=
  let p := setup [] (ps ++ ws)
  (parallelLayer seed (p.headD idle) :: mergeHead (copyLiterals [] (ps ++ ws))
    ((parallel [] p).drop 1) (copy_second [] (ps ++ ws))) ++
    parallel [] (up [] (ps ++ ws) ++ Rows.center ps ws ++ (down [] (ps ++ ws)).take 13)

theorem leading_with_run (seed : Layer X) (ps ws : Rows.Polys X) (ψ : Ket (X ⊕ Rows.Work ps ws)) :
    run (leadingWith seed ps ws) ψ = run (Rows.leading ps ws) (run (parallel [seed] []) ψ) := by
  rw [leadingWith, Rows.leading, run_append, run_append]
  rw [copy_on_second_clock seed (copyLiterals [] (ps ++ ws)) (setup [] (ps ++ ws))
    (copy_separate [] (ps ++ ws)) (copy_second [] (ps ++ ws))]

theorem leading_with_depth (seed : Layer X) (ps ws : Rows.Polys X)
    (h : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ 5) : depth (leadingWith seed ps ws) ≤ 36 := by
  have hs := initialize_depth ([] : Trees X) (ps ++ ws)
  have hu := up_depth [] (ps ++ ws) (by simp) h
  have hm := Rows.center_depth ps ws
  have merge {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
      (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
      depth (mergeHead l p cross) = max 1 (depth p) := by
    cases p <;> simp [mergeHead, depth]
  unfold leadingWith
  simp only [show ∀ (l : Layer (X ⊕ Rows.Work ps ws)) p q, depth ((l :: p) ++ q) =
    depth p + 1 + depth q from fun l p q => by simp [depth, Nat.add_assoc, Nat.add_comm]]
  rw [merge, parallel_depth]
  have hdrop : depth ((parallel ([] : Program X) (setup [] (ps ++ ws))).drop 1) ≤ 2 := by
    have h := parallel_depth ([] : Program X) (setup [] (ps ++ ws))
    simp only [depth, List.length_drop, List.length_nil, Nat.zero_max] at *
    omega
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

end DepthReduction.Efficient.Factory.Schedule.SeedClock
