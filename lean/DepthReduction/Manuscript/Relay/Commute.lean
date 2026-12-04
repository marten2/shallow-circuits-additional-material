module

public import DepthReduction.ExtractionOrdering
public import DepthReduction.HadamardFree
public import DepthReduction.FamilyPreparation
public import DepthReduction.SeedConnections
public import DepthReduction.Manuscript.Basic
public import DepthReduction.Spectator

/-! # Commuting disjoint pieces of the relayed circuit

Generic commutation facts used to reorder the relayed seed pass
(`lem:relayed`): the native
shift parities and Bell connections of stage `j + 1` act on wires that the
diagonals `D_1, …, D_{j+1}` and their boundary Hadamards never touch, so they
commute past them; and a parallel family of programs on disjoint wires runs
like the same programs one after another.

* `run_comm`: two programs on disjoint wires commute (from
  `ExtractionOrdering.gate_commute`).
* `gate_diag_comm`, `run_diag_comm`, `action_run_comm`: a diagonal operator
  commutes with gates on wires it does not read.
* `step_run_comm`: one chain step (diagonal bank, then its Hadamard boundary)
  commutes with a program on other wires.
* `parallel_seq`: a placed `parallel P Q` runs as `P` then `Q` (arbitrary
  states);
* `family_seq`: a `FamilyPreparation.program` runs as its placed members in
  sequence;
* `placed_apply`: a placed program on an arbitrary state, slice by slice of
  the other wires.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Relay

open Circuit Bank TerminalChain

section Generic

variable {W : Type} [DecidableEq W]

/-- The program `p` acts on wire `w`. -/
def Touches (p : Program W) (w : W) : Prop := ∃ l ∈ p, ∃ g ∈ l.gates, w ∈ g.support

theorem touches_append {p q : Program W} {w : W} :
    Touches (p ++ q) w ↔ Touches p w ∨ Touches q w := by
  simp only [Touches, List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, h⟩
    · exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr ⟨l, hl, h⟩
  · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
    · exact ⟨l, Or.inl hl, h⟩
    · exact ⟨l, Or.inr hl, h⟩

/-- Programs on disjoint wires commute, on arbitrary (entangled) states. -/
theorem run_comm (p q : Program W) (h : ∀ w, Touches p w → ¬ Touches q w) (ψ : Ket W) :
    run p (run q ψ) = run q (run p ψ) := by
  rw [HadamardFree.flatten_run, HadamardFree.flatten_run, HadamardFree.flatten_run,
    HadamardFree.flatten_run]
  apply ExtractionOrdering.sweep_commute
  intro g hg g' hg'
  obtain ⟨l, hl, hgl⟩ := List.mem_flatMap.mp hg
  obtain ⟨l', hl', hgl'⟩ := List.mem_flatMap.mp hg'
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact h w ⟨l, hl, g, hgl, hw⟩ ⟨l', hl', g', hgl', hw'⟩

/-- `c` only reads wires outside `s`. -/
def IgnoresSet (s : Finset W) (c : (W → Bool) → ℂ) : Prop :=
  ∀ x x' : W → Bool, (∀ w, w ∉ s → x w = x' w) → c x = c x'

/-- A diagonal operator commutes with a gate on wires it does not read. -/
theorem gate_diag_comm (g : Gate W) (c : (W → Bool) → ℂ) (hc : IgnoresSet g.support c)
    (ψ : Ket W) : g.act (diagOp c ψ) = diagOp c (g.act ψ) := by
  have flip (a : W) (qs : Finset W) (hqs : qs ⊆ g.support) (x : W → Bool) :
      c (flipTargets a qs x) = c x := by
    apply hc
    intro w hw
    have : w ∉ qs := fun h => hw (hqs h)
    simp [flipTargets, this]
  cases g with
  | H q =>
    funext x
    have hq : ∀ b, c (Function.update x q b) = c x := fun b => by
      apply hc
      intro w hw
      have : w ≠ q := fun h => hw (by simp [Gate.support, h])
      simp [Function.update_of_ne this]
    simp only [Gate.act, diagOp, hq, Slots.H]
    ring
  | S q => funext x; simp only [Gate.act, diagOp]; ring
  | T q => funext x; simp only [Gate.act, diagOp]; ring
  | cnot a t h =>
    funext x
    simp only [Gate.act, diagOp]
    rw [flip a {t} (by simp [Gate.support]) x]
  | fanout a qs h =>
    funext x
    simp only [Gate.act, diagOp]
    rw [flip a qs (by simp [Gate.support]) x]

/-- `eval p` only depends on the wires of `p`. -/
theorem eval_congr {α : Type*} (p : Poly α) (x x' : α → Bool) (h : ∀ t ∈ p, ∀ w ∈ t, x w = x' w) :
    eval p x = eval p x' := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [eval, List.foldr_cons] at ih ⊢
    have ht : t.all x = t.all x' := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor
      · intro H w hw
        rw [← h t (List.mem_cons_self ..) w hw]
        exact H w hw
      · intro H w hw
        rw [h t (List.mem_cons_self ..) w hw]
        exact H w hw
    rw [ht, ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]

/-- A diagonal operator commutes with a program on wires it does not read. -/
theorem run_diag_comm (p : Program W) (c : (W → Bool) → ℂ)
    (hc : ∀ x x' : W → Bool, (∀ w, ¬ Touches p w → x w = x' w) → c x = c x') (ψ : Ket W) :
    run p (diagOp c ψ) = diagOp c (run p ψ) := by
  rw [HadamardFree.flatten_run, HadamardFree.flatten_run]
  have hg : ∀ g ∈ p.flatMap Layer.gates, IgnoresSet g.support c := by
    intro g hg x x' hx
    obtain ⟨l, hl, hgl⟩ := List.mem_flatMap.mp hg
    exact hc x x' (fun w hw => hx w (fun hs => hw ⟨l, hl, g, hgl, hs⟩))
  generalize p.flatMap Layer.gates = gs at hg
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep_cons, sweep_cons, gate_diag_comm g c (hg g (List.mem_cons_self ..)),
      ih _ (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))]

/-- A Boolean phase commutes with a program on wires its polynomial does not
read. -/
theorem action_run_comm (q : Poly W) (p : Program W) (h : ∀ t ∈ q, ∀ w ∈ t, ¬ Touches p w)
    (ψ : Ket W) : NativeBank.action q (run p ψ) = run p (NativeBank.action q ψ) := by
  have := run_diag_comm p (fun x => Slots.phase (eval q x)) (fun x x' hx => by
    rw [eval_congr q x x' (fun t ht w hw => hx w (h t ht w hw))]) ψ
  exact this.symm

/-- One chain step (bank, then boundary Hadamards) commutes with a program on
other wires. -/
theorem step_run_comm (st : Step W) (p : Program W)
    (h₁ : ∀ t ∈ st.bank, ∀ w ∈ t, ¬ Touches p w)
    (h₂ : ∀ w, Touches [st.boundary] w → ¬ Touches p w) (ψ : Ket W) :
    action st (run p ψ) = run p (action st ψ) := by
  unfold action
  rw [action_run_comm st.bank p h₁, run_comm [st.boundary] p h₂]

end Generic

section Family

open FamilyPreparation

variable {I : Type} (Wf : I → Type) [∀ i, DecidableEq (Wf i)] {B : Type} [DecidableEq B]

theorem touches_rename {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ↪ B) (p : Program A) {w : B}
    (h : Touches (p.map (Layer.rename e)) w) : ∃ a, Touches p a ∧ e a = w := by
  obtain ⟨l, hl, g, hg, hw⟩ := h
  obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename, Finset.mem_map] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  exact ⟨a, ⟨l, hl', g, hg', ha⟩, rfl⟩

theorem touches_parallel_nil {A C : Type} [DecidableEq A] [DecidableEq C] (p : Program A) {w : A ⊕ C}
    (h : Touches (parallel p ([] : Program C)) w) : ∃ a, w = .inl a := by
  have eq : parallel p ([] : Program C) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [eq] at h
  obtain ⟨l, hl, g, hg, hw⟩ := h
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
  simp only [parallelLayer, Layer.rename, idle, List.map_nil, List.append_nil] at hg
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename, Finset.mem_map] at hw
  obtain ⟨a, _, rfl⟩ := hw
  exact ⟨a, rfl⟩

/-! ### Parallel programs run in sequence -/

theorem gate_rename_rename {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (x : Gate A) :
    (x.rename f).rename g = x.rename (f.trans g) := by
  cases x <;> simp [Gate.rename, Finset.map_map]

theorem touches_renamed {A C : Type} [DecidableEq A] [DecidableEq C] (e : A ↪ C) (P : Program A)
    {w : C} (h : Touches (P.map (Layer.rename e)) w) : w ∈ Set.range e := by
  obtain ⟨a, _, rfl⟩ := touches_rename e P h
  exact ⟨a, rfl⟩

theorem rename_inl_inr_disjoint {A B' C : Type} [DecidableEq A] [DecidableEq B'] [DecidableEq C]
    (e : A ⊕ B' ↪ C) (P : Program A) (Q : Program B') (w : C) :
    Touches (P.map (Layer.rename (Function.Embedding.inl.trans e))) w →
      ¬ Touches (Q.map (Layer.rename (Function.Embedding.inr.trans e))) w := by
  intro hP hQ
  obtain ⟨a, rfl⟩ := touches_renamed _ _ hP
  obtain ⟨b, hb⟩ := touches_renamed _ _ hQ
  have := e.injective hb
  simp at this

theorem run_rename_cons {A C : Type} [DecidableEq A] [DecidableEq C] (e : A ↪ C) (l : Layer A)
    (P : Program A) (ψ : Ket C) :
    run ((l :: P).map (Layer.rename e)) ψ =
      run (P.map (Layer.rename e)) (run [l.rename e] ψ) := rfl

theorem par_nil_run {A B' C : Type} [DecidableEq A] [DecidableEq B'] [DecidableEq C]
    (e : A ⊕ B' ↪ C) (P : Program A) (ψ : Ket C) :
    run ((P.map (parallelLayer · (idle : Layer B'))).map (Layer.rename e)) ψ =
      run (P.map (Layer.rename (Function.Embedding.inl.trans e))) ψ := by
  induction P generalizing ψ with
  | nil => rfl
  | cons l P ih =>
    rw [List.map_cons, run_rename_cons, run_rename_cons, ih]
    congr 1
    simp only [run_singleton, Layer.rename, parallelLayer, idle, List.map_nil, List.append_nil,
      List.map_map, Function.comp_def, gate_rename_rename]

theorem nil_par_run {A B' C : Type} [DecidableEq A] [DecidableEq B'] [DecidableEq C]
    (e : A ⊕ B' ↪ C) (Q : Program B') (ψ : Ket C) :
    run ((Q.map (parallelLayer (idle : Layer A))).map (Layer.rename e)) ψ =
      run (Q.map (Layer.rename (Function.Embedding.inr.trans e))) ψ := by
  induction Q generalizing ψ with
  | nil => rfl
  | cons l Q ih =>
    rw [List.map_cons, run_rename_cons, run_rename_cons, ih]
    congr 1
    simp only [run_singleton, Layer.rename, parallelLayer, idle, List.map_nil, List.nil_append,
      List.map_map, Function.comp_def, gate_rename_rename]

/-- A parallel program, placed by `e`, runs as its left part then its right
part (on arbitrary states). -/
theorem parallel_seq {A B' C : Type} [DecidableEq A] [DecidableEq B'] [DecidableEq C]
    (e : A ⊕ B' ↪ C) (P : Program A) (Q : Program B') (ψ : Ket C) :
    run ((parallel P Q).map (Layer.rename e)) ψ =
      run (Q.map (Layer.rename (Function.Embedding.inr.trans e)))
        (run (P.map (Layer.rename (Function.Embedding.inl.trans e))) ψ) := by
  induction P generalizing Q ψ with
  | nil => exact nil_par_run e Q ψ
  | cons l P ih =>
    cases Q with
    | nil => exact par_nil_run e (l :: P) ψ
    | cons h Q =>
      change run ((parallelLayer l h :: parallel P Q).map (Layer.rename e)) ψ = _
      rw [run_rename_cons, ih, run_rename_cons, run_rename_cons]
      have hs : run [(parallelLayer l h).rename e] ψ =
          run [h.rename (Function.Embedding.inr.trans e)]
            (run [l.rename (Function.Embedding.inl.trans e)] ψ) := by
        simp only [run_singleton, Layer.rename, parallelLayer, List.map_append, List.map_map,
          Function.comp_def, gate_rename_rename, sweep_append]
      rw [hs]
      congr 1
      exact run_comm _ _ (fun w h1 h2 =>
        rename_inl_inr_disjoint e P [h] w h1 h2) _

theorem run_rename_congr {A C : Type} [DecidableEq A] [DecidableEq C] (e e' : A ↪ C)
    (h : ∀ a, e a = e' a) (P : Program A) :
    P.map (Layer.rename e) = P.map (Layer.rename e') := by
  rw [show e = e' from Function.Embedding.ext h]

/-- Member `i` of a family placed on the shared register. -/
def member (place : ((i : I) × Wf i) ↪ B) (i : I) : Wf i ↪ B :=
  ⟨fun w => place ⟨i, w⟩, fun a b h => by simpa using place.injective h⟩

/-- A parallel family runs as its placed members one after another (all
members act on disjoint wires). -/
theorem family_seq (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (Wf i)) (ψ : Ket B) :
    run (program Wf place is nd p) ψ =
      is.foldl (fun φ i => run (Seed.Native.Spatial.placed (member Wf place i) (p i)) φ) ψ := by
  classical
  have hplaced : ∀ (i : I) (φ : Ket B),
      run (Seed.Native.Spatial.placed (member Wf place i) (p i)) φ =
        run ((p i).map (Layer.rename (member Wf place i))) φ := by
    intro i φ
    unfold Seed.Native.Spatial.placed
    rw [parallel_seq]
    simp only [List.map_nil, run_nil]
    congr 1
  have key : ∀ (js : List I) (E : FamilyPreparation.Bundle Wf js ↪ B),
      (∀ q, E q = place (FamilyPreparation.index Wf js q)) → ∀ φ : Ket B,
      run ((FamilyPreparation.runTogether Wf p js).map (Layer.rename E)) φ =
        js.foldl (fun φ i => run (Seed.Native.Spatial.placed (member Wf place i) (p i)) φ) φ := by
    intro js
    induction js with
    | nil => intro E _ φ; rfl
    | cons i js ih =>
      intro E hE φ
      refine (parallel_seq (A := Wf i) (B' := FamilyPreparation.Bundle Wf js) E (p i)
        (FamilyPreparation.runTogether Wf p js) φ).trans ?_
      rw [List.foldl_cons, hplaced,
        ih _ (fun q => hE (Sum.inr q : FamilyPreparation.Bundle Wf (i :: js)))]
      congr 2
      apply run_rename_congr
      intro a
      exact hE (Sum.inl a : FamilyPreparation.Bundle Wf (i :: js))
  unfold FamilyPreparation.program
  rw [parallel_seq]
  simp only [List.map_nil, run_nil]
  apply key
  intro q
  simp [FamilyPreparation.layout, FamilyPreparation.embedding]
  rfl

/-- A placed program only touches the image of its embedding. -/
theorem touches_placed {A : Type} [DecidableEq A] (e : A ↪ B) (p : Program A) {w : B}
    (h : Touches (Seed.Native.Spatial.placed e p) w) : w ∈ Set.range e := by
  classical
  unfold Seed.Native.Spatial.placed at h
  obtain ⟨u, hu, rfl⟩ := touches_rename _ _ h
  obtain ⟨a, rfl⟩ := touches_parallel_nil _ hu
  exact ⟨a, by simp [Seed.Native.Spatial.complete]⟩

/-- A placed program on an arbitrary (entangled) state: it runs on the image of
its embedding, slice by slice of the other wires (`Spectator.parallel_slice`).
The input for the branch at `y` reads `a` on the image and `y` elsewhere. -/
theorem placed_apply {A : Type} [DecidableEq A] [Fintype B] (e : A ↪ B) (p : Program A)
    (Φ : Ket B) (y : B → Bool) :
    run (Seed.Native.Spatial.placed e p) Φ y =
      run p (fun a => Φ (fun b => Sum.elim a (fun o : Seed.Native.Spatial.Outside e => y o.val)
        ((Seed.Native.Spatial.complete e).symm b))) (y ∘ e) := by
  classical
  have hΦ : Φ = relabel (Seed.Native.Spatial.complete e)
      (relabel (Seed.Native.Spatial.complete e).symm Φ) := by
    funext x; simp [relabel, Function.comp_def]
  unfold Seed.Native.Spatial.placed
  conv_lhs => rw [hΦ]
  rw [rename_run]
  have hs := congrFun (Spectator.parallel_slice p (relabel (Seed.Native.Spatial.complete e).symm Φ)
    ((y ∘ Seed.Native.Spatial.complete e) ∘ Sum.inr)) (y ∘ e)
  simp only [Spectator.slice] at hs
  have hy : Sum.elim (y ∘ e) ((y ∘ Seed.Native.Spatial.complete e) ∘ Sum.inr) =
      y ∘ Seed.Native.Spatial.complete e := by
    funext w; rcases w with a | o
    · simp [Seed.Native.Spatial.complete]
    · rfl
  rw [hy] at hs
  simp only [relabel] at hs ⊢
  convert hs using 2
  funext a
  simp only [Spectator.slice, relabel]
  rfl

/-- A family only touches the images of its members. -/
theorem touches_family (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (Wf i)) {w : B} (h : Touches (program Wf place is nd p) w) :
    ∃ i ∈ is, w ∈ Set.range (member Wf place i) := by
  classical
  unfold FamilyPreparation.program at h
  obtain ⟨u, hu, rfl⟩ := touches_rename _ _ h
  obtain ⟨a, rfl⟩ := touches_parallel_nil _ hu
  refine ⟨(FamilyPreparation.index Wf is a).1, FamilyPreparation.index_mem Wf is a,
    (FamilyPreparation.index Wf is a).2, ?_⟩
  rfl

end Family

end DepthReduction.Manuscript.Relay
