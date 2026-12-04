module

public import DepthReduction.Efficient.FactoryClock

/-! # Coherent literal loading at a factory boundary -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule

open Circuit TemporaryAnd FamilyPreparation

variable {X : Type}

/-! ## Coherent loading of private literal occurrences -/

instance phaseBankFinite : (ps : Trees X) → Fintype (PhaseBank ps)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ps => by
    letI := phaseBankFinite ps
    exact inferInstanceAs (Fintype (PhaseWire t ⊕ PhaseBank ps))

instance writeBankFinite : (ws : List (Trees X)) → Fintype (WriteBank ws)
  | [] => inferInstanceAs (Fintype Empty)
  | ts :: ws => by
    letI := writeBankFinite ws
    exact inferInstanceAs (Fintype (WriteWire ts ⊕ WriteBank ws))

instance phaseBankEq (ps : Trees X) : DecidableEq (PhaseBank ps) :=
  bundleEq PhaseWire ps

instance writeBankEq (ws : List (Trees X)) : DecidableEq (WriteBank ws) :=
  bundleEq WriteWire ws

section Supplied

variable [Fintype X] [DecidableEq X]

/-- Fan each data bit out to its private literal occurrences in one clock. -/
noncomputable def copyLiterals (ps : Trees X) (ws : List (Trees X)) : Layer (X ⊕ Work ps ws) :=
  Scatter.layer (workOrigin ps ws)

theorem copy_literals_exact (x : X → Bool) (ps : Trees X) (ws : List (Trees X)) :
    run [copyLiterals ps ws] (NativeBank.basis (Sum.elim x (fun _ => false))) =
      tensor (NativeBank.basis x)
        (NativeBank.basis (fun w => ((workOrigin ps ws w).map x).getD false)) := by
  rw [← NativeBank.tensor_basis, copyLiterals, run_singleton]
  funext y
  rw [Scatter.layer_act]
  let src := workOrigin ps ws
  let v : X ⊕ Work ps ws → Bool := Sum.elim x (fun _ => false)
  have loaded := show Scatter.copyWord src v =
      Sum.elim x (fun w => ((src w).map x).getD false) by
    funext w
    cases w <;> simp [Scatter.copyWord, v, Function.comp_def]
  have e : Scatter.copyWord src y = v ↔ y = Scatter.copyWord src v :=
    ⟨fun h => by rw [← h, Scatter.copy_twice], fun h => by rw [h, Scatter.copy_twice]⟩
  classical
  change NativeBank.basis v (Scatter.copyWord src y) =
    NativeBank.basis (Sum.elim x (fun w => ((src w).map x).getD false)) y
  rw [← loaded]
  simp [NativeBank.basis, e]

/-- This entry point includes the seed fanout as its own leading clock. -/
noncomputable def copiedPrefix (ps : Trees X) (ws : List (Trees X)) : Program (X ⊕ Work ps ws) :=
  [copyLiterals ps ws] ++ parallel [] (leading ps ws)

noncomputable def copiedTail (ps : Trees X) (ws : List (Trees X)) : Program (X ⊕ Work ps ws) :=
  parallel [] (tail ps ws)

theorem copied_prefix_depth (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (copiedPrefix ps ws) ≤ 37 := by
  have h := prefix_depth ps ws hp hw
  unfold copiedPrefix
  change ([copyLiterals ps ws] ++ parallel [] (leading ps ws)).length ≤ _
  rw [List.length_append, List.length_singleton]
  change 1 + depth (parallel [] (leading ps ws)) ≤ _
  rw [parallel_depth]
  exact Nat.add_le_add_left (by simpa [depth] using h) _

/-- By linearity the bit copying, phase, and writes apply to arbitrary
coherent superpositions of the supplied literal configurations. -/
theorem copied_exact (ψ : Ket X) (ps : Trees X) (ws : List (Trees X)) :
    run (copiedTail ps ws) (run (copiedPrefix ps ws) (cleanInput ψ)) =
      ∑ x : X → Bool, (ψ x * eighthRoot ^ power x ps) • tensor (NativeBank.basis x) (output x ps ws) := by
  classical
  let basis0 (x : X → Bool) := NativeBank.basis (Sum.elim x (fun _ : Work ps ws => false))
  have expand : cleanInput ψ = ∑ x : X → Bool, ψ x • basis0 x := by
    funext y
    simp only [basis0, NativeBank.tensor_basis, clean_tensor, tensor,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp [NativeBank.basis, mul_ite]
  rw [← run_append, expand, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, run_append, copiedPrefix, run_append, copy_literals_exact,
    parallel_run, run_nil, copiedTail, parallel_run, run_nil, scheduled_exact]
  have move (c : ℂ) (f : Ket X) (g : Ket (Work ps ws)) : tensor f (c • g) = c • tensor f g := by
    funext z
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring
  rw [move, smul_smul]

end Supplied

/-! ## Scheduling literal fanout during repetition setup -/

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

private theorem head_parallel {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (q : Program V) :
    (parallel p q).headD idle = parallelLayer (p.headD idle) (q.headD idle) := by
  cases p <;> cases q <;> rfl

private theorem head_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (p : Program U) (e : U ↪ V) :
    (p.map (Layer.rename e)).headD idle = (p.headD idle).rename e := by
  cases p <;> rfl

private theorem supports_together {I : Type} (W : I → Type) [∀ i, DecidableEq (W i)]
    (P : (i : I) → W i → Prop) (p : (i : I) → Program (W i)) (is : List I)
    (h : ∀ i ∈ is, supportsOnly (P i) ((p i).headD idle)) :
    supportsOnly (fun w => P (index W is w).1 (index W is w).2) ((runTogether W p is).headD idle) := by
  induction is with
  | nil => exact supports_idle _
  | cons i is ih =>
    change supportsOnly (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2)
      ((parallel (p i) (runTogether W p is)).headD idle)
    have he : (fun w => P (index W (i :: is) w).1 (index W (i :: is) w).2) =
        Sum.elim (P i) (fun w => P (index W is w).1 (index W is w).2) := by
      funext w
      cases w <;> rfl
    rw [he, head_parallel]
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
    supportsOnly (fun w => TreeSetup.origin t w = none) ((TreeSetup.setup t).headD idle) := by
  induction t with
  | leaf a => exact supports_idle _
  | node l r hl hr =>
    change supportsOnly _ ((setupNode (TreeSetup.setup l) (TreeSetup.setup r)).headD idle)
    rw [setupNode, head_map, head_parallel]
    refine supports_rename (Q := fun w => TreeSetup.origin (.node l r) w = none)
      (P := Sum.elim (fun _ => True) (fun w =>
        childOrigin l r (index (fun _ => Tree.Wires l ⊕ Tree.Wires r) queries w).2 = none))
      (joinNode (Tree.Wires l) (Tree.Wires r)).toEmbedding ?_ ?_
    · apply supports_parallel
      · exact fun _ _ _ _ => trivial
      · apply supports_together (P := fun _ w => childOrigin l r w = none)
        intro i hi
        rw [head_parallel]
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
    (h : supportsOnly (fun w => src w = none) (p.headD idle)) :
    supportsOnly (pointerOff src) ((setupWithPointer p).headD idle) := by
  rw [setupWithPointer, head_parallel, head_parallel]
  have hh : supportsOnly (fun _ : Unit => True) ((serial [.H ()]).headD idle) :=
    fun _ _ _ _ => trivial
  have hl : supportsOnly (fun _ : Empty => True) idle := supports_idle _
  exact supports_parallel hh (supports_parallel h hl)

private theorem setup_head (ps : Trees X) (ws : List (Trees X)) :
    supportsOnly (fun w => workOrigin ps ws w = none) ((setup ps ws).headD idle) := by
  rw [setup, head_parallel]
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

theorem copy_separate (ps : Trees X) (ws : List (Trees X)) :
    ∀ f ∈ (copyLiterals ps ws).gates,
      ∀ g ∈ (parallel ([] : Program X) (setup ps ws)).headD idle |>.gates,
        Disjoint f.support g.support := by
  rw [head_parallel]
  intro f hf g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  refine Finset.disjoint_left.mpr ?_
  intro w hcopy hprep
  have off := supports_parallel (supports_idle (fun _ : X => False)) (setup_head ps ws) g hg w hprep
  have used := (Scatter.covers (workOrigin ps ws) a w).mp hcopy
  cases w with
  | inl q => exact off
  | inr q => simp [show workOrigin ps ws q = none from off] at used

def mergeHead {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
    (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) : Program W :=
  ⟨l.gates ++ (p.headD idle).gates, List.pairwise_append.mpr ⟨l.disjoint,(p.headD idle).disjoint,cross⟩⟩ :: p.tail

theorem merge_head_run {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
    (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) (ψ : Ket W) :
    run (mergeHead l p cross) ψ = run (l :: p) ψ := by
  cases p <;> simp [mergeHead, run_cons, sweep_append, idle]

theorem merge_head_depth {W : Type} [DecidableEq W] (l : Layer W) (p : Program W)
    (cross : ∀ f ∈ l.gates, ∀ g ∈ (p.headD idle).gates, Disjoint f.support g.support) :
    depth (mergeHead l p cross) = max 1 (depth p) := by
  cases p <;> simp [mergeHead, depth]

omit [Fintype X] in
private theorem parallel_id_append {W : Type} [DecidableEq W] (p q : Program W) :
    parallel ([] : Program X) (p ++ q) = parallel [] p ++ parallel [] q := by
  simp [parallel]

/-- Literal fanout and the first clock of repetition setup share disjoint wires. -/
noncomputable def fusedPrefix (ps : Trees X) (ws : List (Trees X)) : Program (X ⊕ Work ps ws) :=
  mergeHead (copyLiterals ps ws) (parallel [] (setup ps ws)) (copy_separate ps ws) ++
    parallel [] (up ps ws ++ center ps ws ++ (down ps ws).take 13)

theorem fused_prefix_depth (ps : Trees X) (ws : List (Trees X))
    (hp : ∀ t ∈ ps, t.height ≤ 5) (hw : ∀ ts ∈ ws, ∀ t ∈ ts, t.height ≤ 5) :
    depth (fusedPrefix ps ws) ≤ 36 := by
  have hs := initialize_depth ps ws
  have hu := up_depth ps ws hp hw
  have hm := center_depth ps ws
  simp only [fusedPrefix, show ∀ (p q : Program (X ⊕ Work ps ws)),
    depth (p ++ q) = depth p + depth q from fun p q => List.length_append]
  rw [merge_head_depth, parallel_depth, parallel_depth]
  simp only [depth, List.length_nil, zero_le, max_eq_right, List.length_append, List.length_take] at *
  omega

theorem fused_prefix_run {ps : Trees X} {ws : List (Trees X)} (ψ : Ket (X ⊕ Work ps ws)) :
    run (fusedPrefix ps ws) ψ = run (copiedPrefix ps ws) ψ := by
  rw [fusedPrefix, run_append, merge_head_run, copiedPrefix, leading]
  simp only [List.append_assoc, parallel_id_append, run_append, List.singleton_append, run_cons]

/-- The fused schedule accepts an arbitrary coherent input using at most
36 leading clocks and at most two trailing Clifford clocks. -/
theorem fused_exact (ψ : Ket X) (ps : Trees X) (ws : List (Trees X)) :
    run (copiedTail ps ws) (run (fusedPrefix ps ws) (cleanInput ψ)) =
      ∑ x : X → Bool, (ψ x * eighthRoot ^ power x ps) • tensor (NativeBank.basis x) (output x ps ws) := by
  rw [fused_prefix_run, copied_exact]

end DepthReduction.Efficient.Factory.Schedule
