module

public import DepthReduction.Manuscript.PairData
public import DepthReduction.Spectator
public import DepthReduction.FamilyPreparation

/-! # Placement facts for the compiled preparation `P_res`

Generic bookkeeping used by `Manuscript.PairPrograms` (`lem:general-merge`(a)):

* `placeProg e p`: a program run on the image of an embedding, with
  `placeProg_eq` (it is the renamed program), `placeProg_apply` (its action on
  an arbitrary, entangled state, slice by slice of the other wires) and
  `placeProg_clean` (a clean program with private workspace, placed on part of
  the logical wires and part of a larger clean scratch, stays clean);
* `run_inl_clean`: a program on the logical wires leaves a clean scratch
  clean;
* `parallel_seq`, `family_seq`: a parallel program (a
  `FamilyPreparation.program`) runs as its parts one after another.
-/

@[expose] public section

namespace DepthReduction.Manuscript.Pair

open Circuit Bank Slots SwitchedReadout

noncomputable section

/-! ## Placing a program along an embedding -/

section Place

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The wires outside the image of an embedding. -/
abbrev PlaceOut (e : A ↪ B) := {b : B // b ∉ Set.range e}

/-- `B ≃ A ⊕ (B \ e(A))`. -/
noncomputable def placeEquiv (e : A ↪ B) : A ⊕ PlaceOut e ≃ B := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl _)

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem placeEquiv_inl (e : A ↪ B) (a : A) : placeEquiv e (.inl a) = e a := by
  classical
  simp [placeEquiv]

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem placeEquiv_inr (e : A ↪ B) (b : PlaceOut e) : placeEquiv e (.inr b) = b.1 := by
  classical
  simp [placeEquiv]

/-- A program on `A` run on the wires `e(A)` of `B` (a copy of
`Seed.Native.Spatial.placed`, which lives under heavier imports). -/
noncomputable def placeProg (e : A ↪ B) (p : Program A) : Program B :=
  (parallel p ([] : Program (PlaceOut e))).map (Layer.rename (placeEquiv e).toEmbedding)

theorem placeProg_depth (e : A ↪ B) (p : Program A) : depth (placeProg e p) = depth p := by
  unfold placeProg
  change (List.map _ _).length = _
  rw [List.length_map]
  change depth (parallel _ _) = _
  rw [parallel_depth]
  exact Nat.max_zero _

/-- A placed program runs on the image and leaves the outside wires as they
are. -/
theorem placeProg_run (e : A ↪ B) (p : Program A) (ψ : Ket A) (φ : Ket (PlaceOut e)) :
    run (placeProg e p) (relabel (placeEquiv e) (tensor ψ φ)) =
      relabel (placeEquiv e) (tensor (run p ψ) φ) := by
  rw [placeProg, rename_run, parallel_run, run_nil]

theorem layer_eq_of_gates {l l' : Layer A} (h : l.gates = l'.gates) : l = l' := by
  cases l; cases l'; cases h; rfl

theorem gate_rename_rename (f : A ↪ B) (g : B ↪ C) (x : Gate A) :
    (x.rename f).rename g = x.rename (f.trans g) := by
  cases x <;> simp [Gate.rename, Finset.map_map]

theorem layer_rename_rename (f : A ↪ B) (g : B ↪ C) (l : Layer A) :
    (l.rename f).rename g = l.rename (f.trans g) :=
  layer_eq_of_gates (by simp [Layer.rename, List.map_map, Function.comp_def, gate_rename_rename])

theorem map_rename_rename (f : A ↪ B) (g : B ↪ C) (p : Program A) :
    (p.map (Layer.rename f)).map (Layer.rename g) = p.map (Layer.rename (f.trans g)) := by
  simp [List.map_map, Function.comp_def, layer_rename_rename]

theorem rename_congr (e e' : A ↪ B) (h : ∀ a, e a = e' a) (p : Program A) :
    p.map (Layer.rename e) = p.map (Layer.rename e') := by
  rw [Function.Embedding.ext h]

theorem parallel_nil_eq (p : Program A) :
    parallel p ([] : Program B) = p.map (Layer.rename Function.Embedding.inl) := by
  have : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by cases p <;> rfl
  rw [this]
  apply List.map_congr_left
  intro l _
  apply layer_eq_of_gates
  simp [parallelLayer, idle, Layer.rename]

theorem nil_parallel_eq (q : Program B) :
    parallel ([] : Program A) q = q.map (Layer.rename Function.Embedding.inr) := by
  change q.map (parallelLayer idle) = _
  apply List.map_congr_left
  intro l _
  apply layer_eq_of_gates
  simp [parallelLayer, idle, Layer.rename]

/-- A placed program is the renamed program. -/
theorem placeProg_eq (e : A ↪ B) (p : Program A) : placeProg e p = p.map (Layer.rename e) := by
  rw [placeProg, parallel_nil_eq, map_rename_rename]
  exact rename_congr _ _ (fun a => by simp) p

/-- The basis word reading `a` on the image of `e` and `y` elsewhere. -/
def glue (e : A ↪ B) (a : A → Bool) (y : B → Bool) : B → Bool :=
  fun b => Sum.elim a (fun o : PlaceOut e => y o.1) ((placeEquiv e).symm b)

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem glue_e (e : A ↪ B) (a : A → Bool) (y : B → Bool) (x : A) :
    glue e a y (e x) = a x := by
  have : (placeEquiv e).symm (e x) = .inl x := by rw [Equiv.symm_apply_eq, placeEquiv_inl]
  simp [glue, this]

omit [DecidableEq A] [DecidableEq B] in
theorem glue_out (e : A ↪ B) (a : A → Bool) (y : B → Bool) (b : B) (hb : b ∉ Set.range e) :
    glue e a y b = y b := by
  have : (placeEquiv e).symm b = .inr ⟨b, hb⟩ := by rw [Equiv.symm_apply_eq, placeEquiv_inr]
  simp [glue, this]

/-- A placed program on an arbitrary (entangled) state: it runs on the image
of its embedding, slice by slice of the other wires. -/
theorem placeProg_apply [Fintype B] (e : A ↪ B) (p : Program A) (Φ : Ket B) (y : B → Bool) :
    run (placeProg e p) Φ y = run p (fun a => Φ (glue e a y)) (y ∘ e) := by
  classical
  have hΦ : Φ = relabel (placeEquiv e) (relabel (placeEquiv e).symm Φ) := by
    funext x; simp [relabel, Function.comp_def]
  unfold placeProg
  conv_lhs => rw [hΦ]
  rw [rename_run]
  have hs := congrFun (Spectator.parallel_slice p (relabel (placeEquiv e).symm Φ)
    ((y ∘ placeEquiv e) ∘ Sum.inr)) (y ∘ e)
  simp only [Spectator.slice] at hs
  have hy : Sum.elim (y ∘ e) ((y ∘ placeEquiv e) ∘ Sum.inr) = y ∘ placeEquiv e := by
    funext w; rcases w with a | o <;> simp
  rw [hy] at hs
  simp only [relabel] at hs ⊢
  rw [hs]
  congr 1

/-- Appending zero workspace is a tensor product with `|0⟩`. -/
theorem cleanInput_eq_tensor {L E : Type} [Fintype E] (ψ : Ket L) :
    (cleanInput ψ : Ket (L ⊕ E)) = tensor ψ (NativeBank.basis fun _ => false) := by
  classical
  funext x
  simp only [cleanInput, tensor, NativeBank.basis]
  by_cases h : ∀ a, x (.inr a) = false
  · have : x ∘ Sum.inr = fun _ => false := funext h
    simp [h, this]
  · have : x ∘ Sum.inr ≠ fun _ => false := fun h' => h (fun a => congrFun h' a)
    simp [h, this]

/-- A program on the logical wires leaves a clean scratch clean. -/
theorem run_inl_clean {L E : Type} [DecidableEq L] [DecidableEq E] [Fintype E] (q : Program L)
    (ψ : Ket L) :
    run (q.map (Layer.rename (Function.Embedding.inl : L ↪ L ⊕ E))) (cleanInput ψ) =
      cleanInput (run q ψ) := by
  rw [← parallel_nil_eq, cleanInput_eq_tensor, cleanInput_eq_tensor, parallel_run, run_nil]

theorem run_zero (p : Program A) : run p (fun _ => 0) = fun _ => 0 := by
  have := (linearRun p).map_zero
  rw [linearRun_apply] at this
  exact this

/-- **Clean placement.** A clean program on `A ⊕ W` (logical wires `A`,
private workspace `W`) placed on `A ⊆ L` and `W ⊆ S` keeps a clean scratch `S`
clean, and acts on every slice of the other logical wires. -/
theorem placeProg_clean {L S A W : Type} [DecidableEq L] [DecidableEq S] [DecidableEq A]
    [DecidableEq W] [Fintype L] [Fintype S] [Fintype W]
    (e : A ⊕ W ↪ L ⊕ S) (ea : A ↪ L) (ew : W ↪ S) (he : ∀ x, e x = Sum.map ea ew x)
    (p : Program (A ⊕ W)) (U : Ket A → Ket A)
    (hp : ∀ χ, run p (cleanInput χ) = cleanInput (U χ)) (ψ : Ket L) :
    run (placeProg e p) (cleanInput ψ) =
      cleanInput (fun x => U (fun a => ψ (glue ea a x)) (x ∘ ea)) := by
  classical
  have hr : ∀ s, Sum.inr (ew s) = e (.inr s) := fun s => by rw [he]; rfl
  have hl : ∀ s, Sum.inl (ea s) = e (.inl s) := fun s => by rw [he]; rfl
  have hnotr : ∀ s, s ∉ Set.range ew → (Sum.inr s : L ⊕ S) ∉ Set.range e := by
    rintro s hs ⟨x, hx⟩
    rw [he] at hx
    rcases x with x | x
    · simp at hx
    · exact hs ⟨x, by simpa using hx⟩
  have hnotl : ∀ s, s ∉ Set.range ea → (Sum.inl s : L ⊕ S) ∉ Set.range e := by
    rintro s hs ⟨x, hx⟩
    rw [he] at hx
    rcases x with x | x
    · exact hs ⟨x, by simpa using hx⟩
    · simp at hx
  funext y
  rw [placeProg_apply]
  by_cases hout : ∀ s, s ∉ Set.range ew → y (.inr s) = false
  · have hin : (fun a => (cleanInput ψ : Ket (L ⊕ S)) (glue e a y)) =
        cleanInput (fun a' => ψ (glue ea a' (y ∘ Sum.inl))) := by
      funext a
      have h1 : (∀ s, glue e a y (.inr s) = false) ↔ ∀ w, a (.inr w) = false := by
        constructor
        · intro h w
          have := h (ew w)
          rwa [hr, glue_e] at this
        · intro h s
          by_cases hs : s ∈ Set.range ew
          · obtain ⟨w, rfl⟩ := hs
            rw [hr, glue_e]
            exact h w
          · rw [glue_out _ _ _ _ (hnotr s hs)]
            exact hout s hs
      have h2 : glue e a y ∘ Sum.inl = glue ea (a ∘ Sum.inl) (y ∘ Sum.inl) := by
        funext l
        simp only [Function.comp_apply]
        by_cases hls : l ∈ Set.range ea
        · obtain ⟨x, rfl⟩ := hls
          rw [hl, glue_e, glue_e]
          rfl
        · rw [glue_out _ _ _ _ hls, glue_out _ _ _ _ (hnotl l hls)]
          rfl
      simp only [cleanInput, h1, h2]
    rw [hin, hp]
    simp only [cleanInput]
    have hc : (∀ w, (y ∘ e) (.inr w) = false) ↔ ∀ s, y (.inr s) = false := by
      constructor
      · intro h s
        by_cases hs : s ∈ Set.range ew
        · obtain ⟨w, rfl⟩ := hs
          have := h w
          rwa [Function.comp_apply, ← hr] at this
        · exact hout s hs
      · intro h w
        rw [Function.comp_apply, ← hr]
        exact h _
    have hy : (y ∘ e) ∘ Sum.inl = (y ∘ Sum.inl) ∘ ea := by
      funext a
      simp only [Function.comp_apply]
      rw [← hl]
    rw [hy]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hc.mp h1) h2
    · exact absurd (hc.mpr h2) h1
    · rfl
  · push Not at hout
    obtain ⟨s, hs, hys⟩ := hout
    have hys : y (.inr s) = true := by simpa using hys
    have hz : (fun a => (cleanInput ψ : Ket (L ⊕ S)) (glue e a y)) = fun _ => 0 := by
      funext a
      simp only [cleanInput]
      refine ite_eq_right (fun h => ?_)
      have := h s
      rw [glue_out _ _ _ _ (hnotr s hs), hys] at this
      exact Bool.noConfusion this
    rw [hz, run_zero]
    simp only [cleanInput]
    refine (ite_eq_right (fun h => ?_)).symm
    rw [h s] at hys
    exact Bool.noConfusion hys

/-- Hadamards on the wires `s` commute with a renaming of the wires. -/
theorem boundary_relabel_equiv [Fintype A] [Fintype B] (e : A ≃ B) (s : B → Bool) (Ψ : Ket A) :
    run [TerminalChain.boundary s] (relabel e Ψ) =
      relabel e (run [TerminalChain.boundary (s ∘ e)] Ψ) := by
  rw [boundary_sweep, boundary_sweep]
  funext x
  simp only [relabel]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ (fun y => ?_)
  have hy : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) y = y ∘ e := by
    funext a; simp [Equiv.arrowCongr]
  rw [hy]
  congr 1
  unfold hKernel
  exact (Fintype.prod_equiv e (fun a => hFactor (s (e a)) (x (e a)) (y (e a))) _
    (fun a => rfl)).symm

/-! ## Parallel programs run in sequence -/

theorem suppIn_rename (e : A ↪ B) (p : Program A) :
    Kernels.SuppIn (p.map (Layer.rename e)) (Set.range e) := by
  intro l hl g hg w hw
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename, Finset.mem_map] at hw
  obtain ⟨a, _, rfl⟩ := hw
  exact ⟨a, rfl⟩

/-- A parallel program, placed by `e`, runs as its left part then its right
part (on arbitrary states). -/
theorem parallel_seq (e : A ⊕ B ↪ C) (p : Program A) (q : Program B) (ψ : Ket C) :
    run ((parallel p q).map (Layer.rename e)) ψ =
      run (p.map (Layer.rename (Function.Embedding.inl.trans e)) ++
        q.map (Layer.rename (Function.Embedding.inr.trans e))) ψ := by
  induction p generalizing q ψ with
  | nil => rw [nil_parallel_eq, map_rename_rename]; rfl
  | cons l p ih =>
    cases q with
    | nil => rw [parallel_nil_eq, map_rename_rename, List.map_nil, List.append_nil]
    | cons h q =>
      have hd : Disjoint (Set.range (Function.Embedding.inl.trans e))
          (Set.range (Function.Embedding.inr.trans e)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        have := e.injective hb
        simp at this
      change run ((parallelLayer l h :: parallel p q).map (Layer.rename e)) ψ = _
      rw [List.map_cons, run_cons, ih, List.map_cons, List.map_cons, List.cons_append, run_cons,
        run_append, run_append, run_cons]
      have hs : sweep ((parallelLayer l h).rename e).gates ψ =
          sweep (h.rename (Function.Embedding.inr.trans e)).gates
            (sweep (l.rename (Function.Embedding.inl.trans e)).gates ψ) := by
        simp only [Layer.rename, parallelLayer, List.map_append, List.map_map, Function.comp_def,
          gate_rename_rename, sweep_append]
      rw [hs]
      congr 1
      have := Kernels.run_comm_of_suppIn (suppIn_rename _ p) (suppIn_rename _ [h]) hd
        (sweep (l.rename (Function.Embedding.inl.trans e)).gates ψ)
      simpa only [run_append, List.map_cons, List.map_nil, run_singleton] using this.symm

end Place

section Family

variable {I : Type} (Wf : I → Type) [∀ i, DecidableEq (Wf i)] {B : Type} [DecidableEq B]

/-- Member `i` of a family placed on the shared register. -/
def member (place : ((i : I) × Wf i) ↪ B) (i : I) : Wf i ↪ B :=
  ⟨fun w => place ⟨i, w⟩, fun a b h => by simpa using place.injective h⟩

/-- A parallel family runs as its placed members one after another. -/
theorem family_seq (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (p : (i : I) → Program (Wf i)) (ψ : Ket B) :
    run (FamilyPreparation.program Wf place is nd p) ψ =
      run (is.flatMap fun i => (p i).map (Layer.rename (member Wf place i))) ψ := by
  classical
  have key : ∀ (js : List I) (E : FamilyPreparation.Bundle Wf js ↪ B),
      (∀ q, E q = place (FamilyPreparation.index Wf js q)) → ∀ φ : Ket B,
      run ((FamilyPreparation.runTogether Wf p js).map (Layer.rename E)) φ =
        run (js.flatMap fun i => (p i).map (Layer.rename (member Wf place i))) φ := by
    intro js
    induction js with
    | nil => intro E _ φ; rfl
    | cons i js ih =>
      intro E hE φ
      change run ((parallel (p i) (FamilyPreparation.runTogether Wf p js)).map
        (Layer.rename E)) φ = _
      refine (parallel_seq (A := Wf i) (B := FamilyPreparation.Bundle Wf js) E (p i)
        (FamilyPreparation.runTogether Wf p js) φ).trans ?_
      rw [List.flatMap_cons, run_append, run_append, ih _ (fun q => hE (Sum.inr q))]
      congr 2
      exact rename_congr _ _ (fun a => hE (Sum.inl a)) _
  unfold FamilyPreparation.program
  rw [parallel_nil_eq, map_rename_rename]
  apply key
  intro q
  simp [FamilyPreparation.layout, FamilyPreparation.embedding]
  rfl

omit [∀ i, DecidableEq (Wf i)] in
theorem index_surj : ∀ (is : List I) (i : I), i ∈ is → ∀ w : Wf i,
    ∃ q, FamilyPreparation.index Wf is q = ⟨i, w⟩
  | [], _, h, _ => absurd h List.not_mem_nil
  | _ :: is, i, h, w => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨.inl w, rfl⟩
    · obtain ⟨q, hq⟩ := index_surj is i h' w
      exact ⟨.inr q, hq⟩

omit [∀ i, DecidableEq (Wf i)] [DecidableEq B] in
theorem layout_inl (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (q : FamilyPreparation.Bundle Wf is) :
    FamilyPreparation.layout Wf place is nd (.inl q) = place (FamilyPreparation.index Wf is q) := by
  classical
  simp [FamilyPreparation.layout, FamilyPreparation.embedding]
  rfl

omit [∀ i, DecidableEq (Wf i)] [DecidableEq B] in
theorem layout_inr (place : ((i : I) × Wf i) ↪ B) (is : List I) (nd : is.Nodup)
    (u : FamilyPreparation.Unused Wf place is nd) :
    FamilyPreparation.layout Wf place is nd (.inr u) = u.1 := by
  classical
  simp [FamilyPreparation.layout]

omit [∀ i, DecidableEq (Wf i)] [DecidableEq B] in
/-- The amplitude of a product of member states. -/
theorem product_apply (ψ : (i : I) → Ket (Wf i)) (place : ((i : I) × Wf i) ↪ B) (y : B → Bool) :
    ∀ (is : List I) (z : FamilyPreparation.Bundle Wf is → Bool),
      (∀ q, z q = y (place (FamilyPreparation.index Wf is q))) →
      FamilyPreparation.product Wf ψ is z = (is.map fun i => ψ i (fun w => y (place ⟨i, w⟩))).prod
  | [], _, _ => rfl
  | i :: is, z, hz => by
    change ψ i (z ∘ Sum.inl) * FamilyPreparation.product Wf ψ is (z ∘ Sum.inr) = _
    rw [List.map_cons, List.prod_cons,
      product_apply ψ place y is (z ∘ Sum.inr) (fun q => hz (.inr q))]
    congr 2
    funext w
    exact hz (.inl w)

end Family

end

end DepthReduction.Manuscript.Pair
