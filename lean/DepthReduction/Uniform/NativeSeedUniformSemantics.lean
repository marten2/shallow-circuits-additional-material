module

public import DepthReduction.Uniform.NativeSeedUniformGrid
public import DepthReduction.Uniform.LinearExitCircuit
public import DepthReduction.Uniform.TerminalMergeTransportTerminal
public import DepthReduction.Uniform.TerminalMergeCollectedSeed
public import DepthReduction.ExtractionOrdering

/-! # Exact grid-level relay semantics (arbitrary native circuits with fanout)

Defines the four constant-depth exterior programs on the uniform grid
`Fin (gridWidth m q.length)`:
* `gridPrepProg q` (depth `35`): 3-clock direct Choi preparation, 31-clock `T`-gadget
  preparation, and 1-clock label-target Hadamards;
* `gridBellProg q` (depth `2`): all Bell connections in parallel;
* `gridRowsProg q` (depth `5`): routed `LinearExitCircuit.write` computing all native
  shift parities `s_{j+1} = M_{j+1} b^{conn}_j + b^T_j`;
* `gridAfterProg q` (depth `7`): final Pauli frame removal and swap onto `[0, m)`.

Proves `gridRelay_exact` directly by transport through `CoreGlob (ofOrdinary q)` from
`Manuscript.Relay.exact (ofOrdinary q)`, with NO `Seed.ordinary` restriction.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit Circuit.TerminalChain Manuscript Manuscript.Relay
  Paper.Composition Seed SerializedSeedNames NativeSeedFrame NativeSeedReadOnly
  TerminalMergeRecords TerminalSeedSerialize TerminalSourceNamedFrame
  TerminalMergeReceiver LinearExitCircuit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Generic disjoint-gate permutation and parallel-family lemmas -/

theorem sweep_perm_disjoint {W : Type*} [DecidableEq W] {xs ys : List (Gate W)}
    (hperm : xs.Perm ys)
    (hdisj : xs.Pairwise (fun g h => Disjoint g.support h.support)) (ψ : Ket W) :
    sweep xs ψ = sweep ys ψ := by
  induction hperm generalizing ψ with
  | nil => rfl
  | cons x _ ih =>
    rw [List.pairwise_cons] at hdisj
    simpa only [sweep_cons] using ih hdisj.2 (x.act ψ)
  | swap x y zs =>
    rw [List.pairwise_cons] at hdisj
    have hxy : Disjoint y.support x.support := hdisj.1 x List.mem_cons_self
    simp only [sweep_cons]
    rw [ExtractionOrdering.gate_commute y x hxy]
  | trans p1 p2 ih1 ih2 =>
    have hdisj_mid : _ := hdisj.perm p1 (fun h => h.symm)
    exact (ih1 hdisj ψ).trans (ih2 hdisj_mid ψ)

theorem layer_perm_run {W : Type*} [DecidableEq W] (l₁ l₂ : Layer W)
    (hperm : l₁.gates.Perm l₂.gates) (ψ : Ket W) :
    run [l₁] ψ = run [l₂] ψ := by
  simp only [run_singleton]
  exact sweep_perm_disjoint hperm l₁.disjoint ψ

theorem layer_run_append_disjoint {W : Type*} [DecidableEq W] (gs hs : List (Gate W))
    (hdisj : (gs ++ hs).Pairwise (fun g h => Disjoint g.support h.support))
    (hgs : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (hhs : hs.Pairwise (fun g h => Disjoint g.support h.support)) (ψ : Ket W) :
    run [⟨gs ++ hs, hdisj⟩] ψ = run [⟨gs, hgs⟩, ⟨hs, hhs⟩] ψ := by
  simp only [run_cons, run_nil, sweep_append]

private theorem gate_rename_disjoint {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) {g h : Gate A} (hd : Disjoint g.support h.support) :
    Disjoint (g.rename e).support (h.rename e).support := by
  rw [Circuit.Gate.support_rename, Circuit.Gate.support_rename]
  exact Finset.disjoint_map e |>.mpr hd

private theorem gate_rename_disjoint_range {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e₁ : A ↪ C) (e₂ : B ↪ C) (hdisj : ∀ a b, e₁ a ≠ e₂ b) (g : Gate A) (h : Gate B) :
    Disjoint (g.rename e₁).support (h.rename e₂).support := by
  rw [Circuit.Gate.support_rename, Circuit.Gate.support_rename, Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw1
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hw2
  exact hdisj a b hb.symm

/-- Build one combined layer by placing each member's layer along disjoint embeddings. -/
def familyLayer {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (is : List I) (nd : is.Nodup) (place : I → A ↪ B)
    (hdisj : ∀ i j, i ≠ j → ∀ a b, place i a ≠ place j b)
    (l : I → Layer A) : Layer B where
  gates := is.flatMap fun i => (l i).gates.map (Gate.rename (place i))
  disjoint := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at nd
      simp only [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih nd.2, ?_⟩
      · exact ((l i).disjoint.map _ fun _ _ hd => gate_rename_disjoint (place i) hd)
      · intro g hg h hh
        obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        obtain ⟨j, hj, hh'⟩ := List.mem_flatMap.mp hh
        obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hh'
        exact gate_rename_disjoint_range (place i) (place j) (hdisj i j (fun eq => nd.1 (eq ▸ hj))) g₀ h₀

private theorem layer_eq_of_gates {W : Type*} [DecidableEq W] {l₁ l₂ : Layer W}
    (h : l₁.gates = l₂.gates) : l₁ = l₂ := by
  cases l₁; cases l₂; simp_all

/-- Running a sequence of `familyLayer` clocks equals running each member's program sequentially. -/
theorem run_familyLayers {I A B : Type} [DecidableEq A] [DecidableEq B]
    (is : List I) (nd : is.Nodup) (place : I → A ↪ B)
    (hdisj : ∀ i j, i ≠ j → ∀ a b, place i a ≠ place j b)
    (k : ℕ) (ps : I → Program A) (hlen : ∀ i ∈ is, (ps i).length = k) (ψ : Ket B) :
    run ((List.finRange k).map fun c =>
      familyLayer is nd place hdisj fun i => (ps i).getD c.val idle) ψ =
      is.foldl (fun φ i => run ((ps i).map (Layer.rename (place i))) φ) ψ := by
  induction k generalizing ps ψ with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, run_nil]
    have hnil : ∀ i ∈ is, ps i = [] := fun i hi => List.eq_nil_of_length_eq_zero (hlen i hi)
    clear hlen
    induction is generalizing ψ with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldl_cons, hnil i List.mem_cons_self, List.map_nil, run_nil]
      exact ih (List.nodup_cons.mp nd).2 ψ (fun x hx => hnil x (List.mem_cons_of_mem _ hx))
  | succ k ih =>
    have hstep (φ : Ket B) :
        run [familyLayer is nd place hdisj fun i => (ps i).getD 0 idle] φ =
          is.foldl (fun χ i => run [((ps i).getD 0 idle).rename (place i)] χ) φ := by
      simp only [run_singleton, familyLayer]
      clear ih hlen
      induction is generalizing φ with
      | nil => rfl
      | cons i is ihs =>
        simp only [List.flatMap_cons, sweep_append, List.foldl_cons]
        exact ihs (List.nodup_cons.mp nd).2 _
    have hsplit : (List.finRange (k + 1)).map (fun c =>
        familyLayer is nd place hdisj fun i => (ps i).getD c.val idle) =
        familyLayer is nd place hdisj (fun i => (ps i).getD 0 idle) ::
        (List.finRange k).map (fun c =>
          familyLayer is nd place hdisj fun i => ((ps i).tail).getD c.val idle) := by
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      apply layer_eq_of_gates
      simp only [familyLayer, Function.comp_apply, Fin.val_succ]
      apply List.flatMap_congr
      intro i hi
      cases hpi : ps i with
      | nil => have := hlen i hi; simp [hpi] at this
      | cons l ls => rfl
    rw [hsplit, run_cons, show sweep (familyLayer is nd place hdisj (fun i => (ps i).getD 0 idle)).gates ψ =
      run [familyLayer is nd place hdisj fun i => (ps i).getD 0 idle] ψ from rfl, hstep]
    have htail : ∀ i ∈ is, (ps i).tail.length = k := fun i hi => by
      have := hlen i hi; cases hpi : ps i <;> simp_all
    rw [ih (fun i => (ps i).tail) htail]
    have hcomm : ∀ (js : List I), js.Nodup → (∀ j ∈ js, j ∈ is) →
        ∀ φ, js.foldl (fun χ i => run (((ps i).tail).map (Layer.rename (place i))) χ)
          (js.foldl (fun χ i => run [((ps i).getD 0 idle).rename (place i)] χ) φ) =
          js.foldl (fun χ i => run ((ps i).map (Layer.rename (place i))) χ) φ := by
      intro js hnd hsub φ
      induction js generalizing φ with
      | nil => rfl
      | cons j js ihj =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons]
        have hpassTail : ∀ (ks : List I), (∀ x ∈ ks, x ≠ j) →
            ∀ χ, run (((ps j).tail).map (Layer.rename (place j)))
              (ks.foldl (fun ξ i => run [((ps i).getD 0 idle).rename (place i)] ξ) χ) =
              ks.foldl (fun ξ i => run [((ps i).getD 0 idle).rename (place i)] ξ)
                (run (((ps j).tail).map (Layer.rename (place j))) χ) := by
          intro ks hne χ
          induction ks generalizing χ with
          | nil => rfl
          | cons a ks ihk =>
            simp only [List.foldl_cons]
            rw [ihk (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
            congr 1
            apply Manuscript.Relay.run_comm
            intro w hw1 hw2
            obtain ⟨l1, hl1, g1, hg1, hw1⟩ := hw1
            obtain ⟨l2, hl2, g2, hg2, hw2⟩ := hw2
            obtain ⟨l1', _, rfl⟩ := List.mem_map.mp hl1
            obtain ⟨g1', _, rfl⟩ := List.mem_map.mp hg1
            obtain rfl := List.mem_singleton.mp hl2
            obtain ⟨g2', _, rfl⟩ := List.mem_map.mp hg2
            rw [Circuit.Gate.support_rename] at hw1 hw2
            obtain ⟨a1, _, rfl⟩ := Finset.mem_map.mp hw1
            obtain ⟨a2, _, h2⟩ := Finset.mem_map.mp hw2
            exact hdisj j a (hne a List.mem_cons_self).symm a1 a2 h2.symm
        have hne : ∀ x ∈ js, x ≠ j := fun x hx eq => hnd.1 (eq ▸ hx)
        have hcons (χ : Ket B) : run (((ps j).tail).map (Layer.rename (place j)))
            (run [((ps j).getD 0 idle).rename (place j)] χ) =
            run ((ps j).map (Layer.rename (place j))) χ := by
          cases hpi : ps j with
          | nil => have := hlen j (hsub j List.mem_cons_self); simp [hpi] at this
          | cons l ls =>
            simp only [List.getD_cons_zero, List.tail_cons, List.map_cons, run_cons, run_nil]
        rw [hpassTail js hne, hcons]
        exact ihj hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _
    exact hcomm is nd (fun _ h => h) ψ

/-! ## `liftGlob` and `liftGrid` transport on `CoreGlob` -/

section CoreTransport

variable {m : ℕ} (q : Program (Fin m))

/-- Embed a `CoreGlob (ofOrdinary q)` ket into `Glob (ofOrdinary q)` with `|0⟩` on `DroppedAux`. -/
def liftGlob (Φ : Ket (CoreGlob (ofOrdinary q))) : Ket (Glob (ofOrdinary q)) :=
  relabel (globSplitEquiv (ofOrdinary q)).symm (cleanInput Φ)

/-- Embed a `CoreGlob (ofOrdinary q)` ket into `Fin (gridWidth m q.length)` with `|0⟩` on `UnusedGrid`. -/
def liftGrid (Φ : Ket (CoreGlob (ofOrdinary q))) : Ket (Fin (gridWidth m q.length)) :=
  relabel (gridDecomp q) (cleanInput Φ)

/-- Embedding `CoreGlob S ↪ Glob S` matching `globSplitEquiv.symm ∘ inl`. -/
def coreToGlob : CoreGlob (ofOrdinary q) ↪ Glob (ofOrdinary q) :=
  Function.Embedding.inl.trans (globSplitEquiv (ofOrdinary q)).symm.toEmbedding

theorem liftGlob_run (P : Program (CoreGlob (ofOrdinary q))) (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (P.map (Layer.rename (coreToGlob q))) (liftGlob q Φ) = liftGlob q (run P Φ) := by
  let S := ofOrdinary q
  have hprog : P.map (Layer.rename (coreToGlob q)) =
      (parallel P ([] : Program (DroppedAux S))).map (Layer.rename (globSplitEquiv S).symm.toEmbedding) := by
    rw [Manuscript.Pair.parallel_nil_eq, Manuscript.Pair.map_rename_rename]; rfl
  rw [liftGlob, liftGlob, hprog, rename_run, clean_tensor, parallel_run, run_nil, ← clean_tensor]

theorem liftGrid_run (P : Program (CoreGlob (ofOrdinary q))) (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (P.map (Layer.rename (coreToGrid q))) (liftGrid q Φ) = liftGrid q (run P Φ) := by
  have hprog : P.map (Layer.rename (coreToGrid q)) =
      (parallel P ([] : Program (UnusedGrid q))).map (Layer.rename (gridDecomp q).toEmbedding) := by
    rw [Manuscript.Pair.parallel_nil_eq, Manuscript.Pair.map_rename_rename]; rfl
  rw [liftGrid, liftGrid, hprog, rename_run, clean_tensor, parallel_run, run_nil, ← clean_tensor]

/-! ## Ordered native relay chain action on `CoreGlob` and on `Fin (gridWidth m q.length)` -/

private theorem orderedNative_restrict
    (a : {p // p ∈ (orderedNativeRelayChain q).banks})
    (b : {p // p ∈ (relayChain (ofOrdinary q)).banks})
    (perm : a.val.Perm b.val) :
    ((orderedNativeRelayChain q).restrictBank a).Perm
      (Manuscript.rename (orderedNativeRelayRegisterEquiv q).symm
        ((relayChain (ofOrdinary q)).restrictBank b)) := by
  apply (List.map_perm_map_iff (List.map_injective_iff.mpr Subtype.val_injective)).mp
  rw [restrictBank_erase, Manuscript.rename, List.map_map]
  have erase : (List.map Subtype.val) ∘ (List.map (orderedNativeRelayRegisterEquiv q).symm) =
      (List.map Subtype.val : List (relayChain (ofOrdinary q)).Register → List (Seed.Wire m)) := by
    funext row; rw [Function.comp_apply, List.map_map]; rfl
  rwa [erase, restrictBank_erase]

private theorem H_wires_eq {W : Type} [DecidableEq W] (ls : List W) :
    HadamardFusion.wires (ls.map Gate.H) = ls := by
  induction ls with
  | nil => rfl
  | cons _ _ _ => simp [HadamardFusion.wires]

private theorem orderedNative_boundary (r : Paper.Composition.Register) (clock : ℕ)
    (u : Poly (orderedNativeRelayChain q).Register)
    (v : Poly (relayChain (ofOrdinary q)).Register)
    (ψ : Ket ((orderedNativeRelayChain q).Register ⊕ r.Wire)) :
    let e := (orderedNativeRelayRegisterEquiv q).symm.sumCongr (Equiv.refl r.Wire)
    let a := retain r ⟨u, boundary (fun x => (orderedNativeRelayChain q).cut clock x.val)⟩
    let b := retain r ⟨v, boundary (fun x => (relayChain (ofOrdinary q)).cut clock x.val)⟩
    run [a.boundary] ψ = run [(renameStep e b).boundary] ψ := by
  intro e a b
  let eq := (orderedNativeRelayRegisterEquiv q).symm
  let ls := (Finset.univ.filter (fun x : (orderedNativeRelayChain q).Register =>
    (orderedNativeRelayChain q).cut clock x.val)).toList
  let rs := (Finset.univ.filter (fun x : (relayChain (ofOrdinary q)).Register =>
    (relayChain (ofOrdinary q)).cut clock x.val)).toList
  have la : a.boundary.gates = (ls.map Sum.inl).map Gate.H := by
    change (ls.map Gate.H).map (Gate.rename Function.Embedding.inl) ++ [] = _
    simp only [List.append_nil, List.map_map, Function.comp_def]; rfl
  have lb : (renameStep e b).boundary.gates = (rs.map (Sum.inl ∘ eq)).map Gate.H := by
    change (((rs.map Gate.H).map (Gate.rename Function.Embedding.inl)) ++ []).map
      (Gate.rename e.toEmbedding) = _
    simp only [List.append_nil, List.map_map, Function.comp_def]; rfl
  apply hadamard_layer_eq
  · rw [HadamardFusion.Pure, la]; intro g hg; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; exact ⟨w, rfl⟩
  · rw [HadamardFusion.Pure, lb]; intro g hg; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; exact ⟨w, rfl⟩
  · rw [la, lb, H_wires_eq, H_wires_eq]
    ext w
    simp only [List.mem_toFinset, List.mem_map, ls, rs, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨w', h, rfl⟩; exact ⟨eq.symm w', h, congrArg Sum.inl (eq.apply_symm_apply w')⟩
    · rintro ⟨w', h, rfl⟩; exact ⟨eq w', h, rfl⟩

private theorem orderedNative_step (r : Paper.Composition.Register) (clock : ℕ)
    (a : {p // p ∈ (orderedNativeRelayChain q).banks})
    (b : {p // p ∈ (relayChain (ofOrdinary q)).banks}) (perm : a.val.Perm b.val)
    (ψ : Ket ((orderedNativeRelayChain q).Register ⊕ r.Wire)) :
    let e := (orderedNativeRelayRegisterEquiv q).symm.sumCongr (Equiv.refl r.Wire)
    let x := retain r ⟨(orderedNativeRelayChain q).restrictBank a,
      boundary (fun w => (orderedNativeRelayChain q).cut clock w.val)⟩
    let y := retain r ⟨(relayChain (ofOrdinary q)).restrictBank b,
      boundary (fun w => (relayChain (ofOrdinary q)).cut clock w.val)⟩
    action x ψ = action (renameStep e y) ψ := by
  intro e x y
  have bank : x.bank.Perm (renameStep e y).bank := by
    have same := (orderedNative_restrict q a b perm).map (List.map (Sum.inl (β := r.Wire)))
    have right : (renameStep e y).bank = ((relayChain (ofOrdinary q)).restrictBank b).map
        (List.map (fun w => (Sum.inl ((orderedNativeRelayRegisterEquiv q).symm w) :
          (orderedNativeRelayChain q).Register ⊕ r.Wire))) := by
      simp only [y, retain, renameStep, List.map_map, Function.comp_def]; rfl
    rw [right]
    simpa only [x, retain, Manuscript.rename, List.map_map, Function.comp_def] using same
  have phase : NativeBank.action x.bank ψ = NativeBank.action (renameStep e y).bank ψ := by
    funext w; simp only [NativeBank.action, eval_eq_of_perm bank]
  rw [action, action, phase]
  exact orderedNative_boundary q r clock _ _ _

private theorem execute_congr_steps {W : Type} [DecidableEq W] (a b : List (Step W))
    (len : a.length = b.length)
    (step : ∀ (i : ℕ) {x y : Step W}, a[i]? = some x → b[i]? = some y → ∀ ψ, action x ψ = action y ψ)
    (ψ : Ket W) : execute a ψ = execute b ψ := by
  induction a generalizing b ψ with
  | nil => cases b <;> simp_all
  | cons x rest ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      change execute rest (action x ψ) = execute ys (action y ψ)
      rw [step 0 rfl rfl ψ]
      exact ih ys (by simpa using len) (fun i _ _ hx hy => step (i + 1) hx hy) _

/-- The ordered native relay banks implement the exact same coherent operator as `relayChain`,
retained alongside any spectator register `r`, with NO `Seed.ordinary` assumption. -/
theorem orderedNativeRelay_action_any (r : Paper.Composition.Register)
    (ψ : Ket ((relayChain (ofOrdinary q)).Register ⊕ r.Wire)) :
    let e := (orderedNativeRelayRegisterEquiv q).symm.sumCongr (Equiv.refl r.Wire)
    execute ((orderedNativeRelayChain q).steps.map (retain r)) (relabel e ψ) =
      relabel e (execute ((relayChain (ofOrdinary q)).steps.map (retain r)) ψ) := by
  intro e
  let a := orderedNativeRelayChain q
  let b := relayChain (ofOrdinary q)
  have rel : List.Forall₂ List.Perm a.banks b.banks := orderedNativeRelayChain_perm q
  rw [← rename_execute]
  apply execute_congr_steps
  · simp only [List.length_map, ActiveChain.steps_length]
    exact (List.forall₂_iff_get.mp rel).1
  · intro i x y hx hy φ
    have ai : i < a.banks.length := by
      simpa only [List.length_map, ActiveChain.steps_length] using (List.getElem?_eq_some_iff.mp hx).1
    have bi : i < b.banks.length := (List.forall₂_iff_get.mp rel).1 ▸ ai
    have same := (List.forall₂_iff_get.mp rel).2 i ai bi
    have aa := retained_step_at a r i (List.getElem?_eq_getElem ai)
    have bb := retained_step_at b r i (List.getElem?_eq_getElem bi)
    rw [hx, Option.some.injEq] at aa
    rw [List.getElem?_map, bb, Option.map_some, Option.some.injEq] at hy
    rw [aa, ← hy]
    exact orderedNative_step q r (i + 1) _ _ same φ

/-- Core chain steps transported to `CoreGlob (ofOrdinary q) = ChainWire S ⊕ (Fin m ⊕ CoreAux S)`. -/
def coreSpectator : Paper.Composition.Register :=
  ⟨Fin m ⊕ CoreAux (ofOrdinary q), inferInstance, inferInstance⟩

def coreChainEquiv :
    (relayChain (ofOrdinary q)).Register ⊕ (coreSpectator q).Wire ≃ CoreGlob (ofOrdinary q) :=
  (chainEquiv (ofOrdinary q)).symm.sumCongr (Equiv.refl _)

def coreChainOp (Φ : Ket (CoreGlob (ofOrdinary q))) : Ket (CoreGlob (ofOrdinary q)) :=
  relabel (coreChainEquiv q)
    (execute ((relayChain (ofOrdinary q)).steps.map (retain (coreSpectator q)))
      (relabel (coreChainEquiv q).symm Φ))

private theorem execute_smul_ket {W : Type} [DecidableEq W] [Fintype W]
    (ss : List (Step W)) (c : ℂ) (ψ : Ket W) : execute ss (c • ψ) = c • execute ss ψ := by
  rw [← executeLinear_apply, map_smul, executeLinear_apply]

private theorem execute_zero_ket {W : Type} [DecidableEq W] [Fintype W]
    (ss : List (Step W)) : execute ss (0 : Ket W) = 0 := by
  rw [← executeLinear_apply, map_zero]

private theorem gate_rename_refl {W : Type} [DecidableEq W] (g : Gate W) :
    g.rename (Function.Embedding.refl W) = g := by
  cases g with
  | H _ | S _ | T _ => rfl
  | cnot _ _ _ => rfl
  | fanout c ts _ =>
    simp only [Gate.rename, Function.Embedding.refl_apply, Finset.map_refl]

/-- Stage 3 on `Glob S`: `(activeOf (relayChain S) (spectators S)).op` matches `coreChainOp`. -/
theorem glob_middle_eq (Φ : Ket (CoreGlob (ofOrdinary q))) :
    relabel (globEquiv (ofOrdinary q)).symm
      ((activeOf (relayChain (ofOrdinary q)) (Relay.spectators (ofOrdinary q))).op
        (relabel (globEquiv (ofOrdinary q)) (liftGlob q Φ))) =
      liftGlob q (coreChainOp q Φ) := by
  let S := ofOrdinary q
  let eS : (coreSpectator q).Wire ⊕ DroppedAux S ≃ (Relay.spectators S).Wire :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (auxSplitEquiv S).symm)
  rw [← Kernels.relabel_symm_relabel (globEquiv S) (liftGlob q (coreChainOp q Φ))]
  apply congrArg (relabel (globEquiv S).symm)
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have hx : x = Sum.elim a b := by funext w; cases w <;> rfl
  have hglob := congrFun (retained_slices (Relay.spectators S) (relayChain S).steps
    (relabel (globEquiv S) (liftGlob q Φ)) b) a
  rw [← hx] at hglob
  change execute ((relayChain S).steps.map (retain (Relay.spectators S)))
    (relabel (globEquiv S) (liftGlob q Φ)) x = _ at hglob
  change execute ((relayChain S).steps.map (retain (Relay.spectators S)))
    (relabel (globEquiv S) (liftGlob q Φ)) x = relabel (globEquiv S) (liftGlob q (coreChainOp q Φ)) x
  rw [hglob]
  let bCore : (coreSpectator q).Wire → Bool := fun w => b (eS (.inl w))
  let bDrop : DroppedAux S → Bool := fun d => b (eS (.inr d))
  have hDropIff : (∀ d : DroppedAux (ofOrdinary q),
      x (globEquiv (ofOrdinary q) ((globSplitEquiv (ofOrdinary q)).symm (.inr d))) = false) ↔
      (∀ d, bDrop d = false) := by
    refine forall_congr' fun d => ?_
    rfl
  by_cases hD : ∀ d, bDrop d = false
  · have hslice : (fun u : (relayChain S).Register → Bool =>
        relabel (globEquiv S) (liftGlob q Φ) (Sum.elim u b)) =
        (fun u => relabel (coreChainEquiv q).symm Φ (Sum.elim u bCore)) := by
      funext u
      simp only [relabel, liftGlob, cleanInput, Function.comp_apply]
      have hc : ∀ d : DroppedAux (ofOrdinary q),
          Sum.elim u b (globEquiv (ofOrdinary q) ((globSplitEquiv (ofOrdinary q)).symm (.inr d))) = false :=
        fun d => hD d
      rw [ite_eq_left hc]
      congr 1
      funext w
      rcases w with c | r | ca
      · rfl
      · rfl
      · rfl
    rw [hslice]
    have hcore := congrFun (retained_slices (coreSpectator q) (relayChain S).steps
      (relabel (coreChainEquiv q).symm Φ) bCore) a
    rw [← hcore]
    simp only [relabel, liftGlob, cleanInput, coreChainOp, Function.comp_apply]
    rw [ite_eq_left (hDropIff.mpr hD)]
    congr 1
    funext w
    rcases w with c | s
    · exact congrArg (fun u => x (.inl u)) (Equiv.apply_symm_apply (chainEquiv S) c).symm
    · rcases s with r | ca <;> rfl
  · have hzero : (fun u : (relayChain S).Register → Bool =>
        relabel (globEquiv S) (liftGlob q Φ) (Sum.elim u b)) = 0 := by
      funext u
      simp only [relabel, liftGlob, cleanInput, Function.comp_apply, Pi.zero_apply]
      have hne : ¬ ∀ d : DroppedAux (ofOrdinary q),
          Sum.elim u b (globEquiv (ofOrdinary q) ((globSplitEquiv (ofOrdinary q)).symm (.inr d))) = false :=
        fun h => hD h
      rw [ite_eq_right hne]
    rw [hzero, execute_zero_ket]
    simp only [Pi.zero_apply, relabel, liftGlob, cleanInput, Function.comp_apply]
    rw [ite_eq_right (mt hDropIff.mp hD)]

/-- Stage 3 on `Fin (gridWidth m q.length)`: executing `(nativeGridState q).steps` matches `coreChainOp`. -/
theorem grid_middle_eq (Φ : Ket (CoreGlob (ofOrdinary q))) :
    relabel (gridEquiv q)
      (execute (nativeGridState q).steps
        (relabel (gridEquiv q).symm (liftGrid q Φ))) =
      liftGrid q (coreChainOp q Φ) := by
  let S := ofOrdinary q
  let ordEq := (orderedNativeRelayRegisterEquiv q).symm.sumCongr (Equiv.refl (GridSpectator q).Wire)
  have hord := orderedNativeRelay_action_any q (GridSpectator q)
    (relabel ordEq.symm (relabel (gridEquiv q).symm (liftGrid q Φ)))
  dsimp only at hord
  rw [Kernels.relabel_relabel_symm] at hord
  change relabel (gridEquiv q)
    (execute ((orderedNativeRelayChain q).steps.map (retain (GridSpectator q)))
      (relabel (gridEquiv q).symm (liftGrid q Φ))) = _
  rw [hord]
  have hSpecCore (s : (coreSpectator q).Wire) :
      ∀ w : (orderedNativeRelayChain q).Register, seedGridEmb q w ≠ coreToGrid q (.inr s) := by
    intro w hw
    have h1 : seedGridEmb q w = coreToGrid q (.inl ((chainEquiv S).symm (orderedNativeRelayRegisterEquiv q w))) := rfl
    rw [h1] at hw
    exact Sum.inl_ne_inr ((coreToGrid q).injective hw)
  have hSpecUnused (u : UnusedGrid q) :
      ∀ w : (orderedNativeRelayChain q).Register, seedGridEmb q w ≠ u.val := by
    intro w hw
    exact u.property (.inl ((chainEquiv S).symm (orderedNativeRelayRegisterEquiv q w))) hw
  let eSpec : (coreSpectator q).Wire ⊕ UnusedGrid q → (GridSpectator q).Wire :=
    Sum.elim (fun s => ⟨coreToGrid q (.inr s), hSpecCore s⟩) (fun u => ⟨u.val, hSpecUnused u⟩)
  have eSpec_bij : Function.Bijective eSpec := by
    refine ⟨?_, ?_⟩
    · rintro (s1 | u1) (s2 | u2) h
      · exact congrArg Sum.inl (Sum.inr.inj ((coreToGrid q).injective
          (congrArg (Subtype.val : (GridSpectator q).Wire → _) h)))
      · exact (u2.property (.inr s1) (congrArg (Subtype.val : (GridSpectator q).Wire → _) h)).elim
      · exact (u1.property (.inr s2) (congrArg (Subtype.val : (GridSpectator q).Wire → _) h).symm).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : (GridSpectator q).Wire → _) h))
    · rintro ⟨x, hx⟩
      obtain ⟨c | u, rfl⟩ := (gridDecomp q).surjective x
      · rcases c with cw | s
        · exfalso
          exact hx ((orderedNativeRelayRegisterEquiv q).symm (chainEquiv (ofOrdinary q) cw)) (by
            simp [seedGridEmb, coreToGrid, coreToGridFun])
        · exact ⟨.inl s, rfl⟩
      · exact ⟨.inr u, rfl⟩
  let eS : (coreSpectator q).Wire ⊕ UnusedGrid q ≃ (GridSpectator q).Wire := Equiv.ofBijective eSpec eSpec_bij
  funext x
  let x' := x ∘ gridEquiv q ∘ ordEq
  let a := x' ∘ Sum.inl
  let b := x' ∘ Sum.inr
  have hx' : x' = Sum.elim a b := by funext w; cases w <;> rfl
  have hret := congrFun (retained_slices (GridSpectator q) (relayChain S).steps
    (relabel ordEq.symm (relabel (gridEquiv q).symm (liftGrid q Φ))) b) a
  rw [← hx'] at hret
  change execute ((relayChain S).steps.map (retain (GridSpectator q)))
    (relabel ordEq.symm (relabel (gridEquiv q).symm (liftGrid q Φ))) x' = _
  rw [hret]
  let bCore : (coreSpectator q).Wire → Bool := fun s => b (eS (.inl s))
  let bUn : UnusedGrid q → Bool := fun u => b (eS (.inr u))
  have hUnIff : (∀ u : UnusedGrid q, x (gridDecomp q (.inr u)) = false) ↔ (∀ u, bUn u = false) := by
    refine forall_congr' fun u => ?_
    rfl
  have hGridAgree (u : (relayChain (ofOrdinary q)).Register → Bool) :
      ∀ w : CoreGlob (ofOrdinary q) ⊕ UnusedGrid q,
        Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q w))) =
          match w with
          | .inl (.inl cw) => u (chainEquiv (ofOrdinary q) cw)
          | .inl (.inr s) => bCore s
          | .inr v => bUn v := by
    intro w
    rcases w with (cw | s) | v
    · have h1 : gridDecomp q (.inl (.inl cw)) =
          gridEquiv q (ordEq (.inl (chainEquiv (ofOrdinary q) cw))) := by
        simp [gridDecomp, coreToGrid, coreToGridFun, gridEquiv, ordEq, seedGridEmb]
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
    · have h1 : gridDecomp q (.inl (.inr s)) = gridEquiv q (ordEq (.inr (eS (.inl s)))) := rfl
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
    · have h1 : gridDecomp q (.inr v) = gridEquiv q (ordEq (.inr (eS (.inr v)))) := rfl
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  by_cases hU : ∀ u, bUn u = false
  · have hslice : (fun u : (relayChain (ofOrdinary q)).Register → Bool =>
        relabel ordEq.symm (relabel (gridEquiv q).symm (liftGrid q Φ)) (Sum.elim u b)) =
        (fun u => relabel (coreChainEquiv q).symm Φ (Sum.elim u bCore)) := by
      funext u
      simp only [relabel, liftGrid, cleanInput, Function.comp_apply]
      have hclean : ∀ v : UnusedGrid q,
          Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inr v)))) = false := by
        intro v; rw [hGridAgree u (.inr v)]; exact hU v
      change (if ∀ v : UnusedGrid q,
          Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inr v)))) = false then _ else 0) = _
      rw [ite_eq_left hclean]
      congr 1
      funext c
      rcases c with cw | s
      · change Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inl (.inl cw))))) = _
        rw [hGridAgree u (.inl (.inl cw))]; rfl
      · change Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inl (.inr s))))) = _
        rw [hGridAgree u (.inl (.inr s))]; rfl
    rw [hslice]
    have hcore := congrFun (retained_slices (coreSpectator q) (relayChain S).steps
      (relabel (coreChainEquiv q).symm Φ) bCore) a
    rw [← hcore]
    simp only [relabel, liftGrid, cleanInput, coreChainOp, Function.comp_apply]
    rw [ite_eq_left (hUnIff.mpr hU)]
    congr 1
    funext w
    rcases w with c | s
    · have h1 : gridDecomp q (.inl (.inl ((chainEquiv (ofOrdinary q)).symm c))) =
          gridEquiv q (ordEq (.inl c)) := by
        simp [gridDecomp, coreToGrid, coreToGridFun, gridEquiv, ordEq, seedGridEmb]
      simp only [Sum.elim_inl, coreChainEquiv, Function.comp_apply, a, x']
      exact congrArg x h1.symm
    · rfl
  · have hzero : (fun u : (relayChain (ofOrdinary q)).Register → Bool =>
        relabel ordEq.symm (relabel (gridEquiv q).symm (liftGrid q Φ)) (Sum.elim u b)) = 0 := by
      funext u
      simp only [relabel, liftGrid, cleanInput, Function.comp_apply, Pi.zero_apply]
      have hne : ¬ ∀ v : UnusedGrid q,
          Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inr v)))) = false := by
        intro h; exact hU (fun v => by simpa only [hGridAgree u (.inr v)] using h v)
      change (if ∀ v : UnusedGrid q,
          Sum.elim u b (ordEq.symm ((gridEquiv q).symm (gridDecomp q (.inr v)))) = false then _ else 0) = 0
      rw [ite_eq_right hne]
    rw [hzero, execute_zero_ket]
    simp only [Pi.zero_apply, relabel, liftGrid, cleanInput, Function.comp_apply]
    rw [ite_eq_right (mt hUnIff.mp hU)]

end CoreTransport

/-! ## Explicit grid exterior programs: `gridPrepProg`, `gridBellProg`, `gridRowsProg`, `gridAfterProg` -/

section GridPrograms

variable {m : ℕ} (q : Program (Fin m))

/-- Clifford part of stage `j`: `FlagEncoding.selected (fun _ => false) q[j]` for `j < q.length`,
and `idle` for the write-only stage `j = q.length`. -/
def stageCliffordLayer (j : Fin (q.length + 1)) : Layer (Fin m) :=
  if h : j.val < q.length then FlagEncoding.selected (fun _ => false) q[j.val] else idle

/-- Embedding of `Seed.Native.Register m = Fin m ⊕ Fin m` onto `(choiIn j, choiOut j)` on `CoreGlob`. -/
def coreChoiEmb (j : Fin ((ofOrdinary q).tDepth + 1)) :
    Seed.Native.Register m ↪ CoreGlob (ofOrdinary q) where
  toFun r := .inr (.inr (.inl (j, r)))
  inj' _ _ h := by cases h; rfl

/-- Embedding of `Relay.GW` onto `(tIn g, gadgetVert g)` on `CoreGlob`. -/
def coreGadgetEmb (g : (ofOrdinary q).TSite) : Relay.GW ↪ CoreGlob (ofOrdinary q) where
  toFun
    | none => .inr (.inr (.inr (.inl g)))
    | some (k, J) =>
      if hk : k.val < 4 then .inl (.inr (.inr (g, ⟨k.val, hk⟩, railBit J)))
      else .inr (.inr (.inr (.inr (g, railBit J))))
  inj' := by
    rintro (_ | ⟨k, J⟩) (_ | ⟨k', J'⟩) h
    · rfl
    · simp only at h; split_ifs at h <;> cases h
    · simp only at h; split_ifs at h <;> cases h
    · simp only at h
      by_cases h1 : k.val < 4 <;> by_cases h2 : k'.val < 4 <;> simp only [h1, h2, dite_true, dite_false] at h
      · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
        exact congrArg some (Prod.ext (Fin.ext (by simpa using congrArg Fin.val h.1)) (railBit_injective h.2))
      · cases h
      · cases h
      · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
        exact congrArg some (Prod.ext (by fin_cases k <;> fin_cases k' <;> simp_all) (railBit_injective h))

/-- Embedding of `Unit` onto `write (j, i)` on `CoreGlob`. -/
def coreWriteEmb (ji : Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m) :
    Unit ↪ CoreGlob (ofOrdinary q) where
  toFun _ := .inl (.inr (.inl ji))
  inj' _ _ _ := rfl

/-- Direct 3-clock Choi preparation on `Fin m ⊕ Fin m` for a single layer `l`. -/
def directChoiProg (l : Layer (Fin m)) : Program (Seed.Native.Register m) :=
  let hL : Layer (Seed.Native.Register m) :=
    ⟨(List.finRange m).map fun r => Gate.H (.inl r), by
      exact (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [List.length_map, List.length_finRange] at ha hb
        simp only [List.getElem_map, List.getElem_finRange, Gate.support, Finset.disjoint_singleton]
        intro eq; exact Nat.ne_of_lt hab (congrArg Fin.val (Sum.inl.inj eq)))⟩
  let cxL : Layer (Seed.Native.Register m) :=
    ⟨(List.finRange m).map fun r => Gate.cnot (.inl r) (.inr r) (by simp), by
      exact (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [List.length_map, List.length_finRange] at ha hb
        simp only [List.getElem_map, List.getElem_finRange, Gate.support]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact Nat.ne_of_lt hab (congrArg Fin.val (Sum.inl.inj h))
        · exact Sum.inl_ne_inr h
        · exact Sum.inr_ne_inl h
        · exact Nat.ne_of_lt hab (congrArg Fin.val (Sum.inr.inj h)))⟩
  [hL, cxL, l.rename Function.Embedding.inr]

theorem directChoiProg_length (l : Layer (Fin m)) : (directChoiProg l).length = 3 := rfl

private theorem sweep_cnot_pairs (ls : List (Fin m)) (hnd : ls.Nodup) (ψ : Ket (Seed.Native.Register m)) :
    sweep (ls.map fun r => Gate.cnot (.inl r) (.inr r) (by simp)) ψ =
      fun u => ψ (fun w => match w with
        | .inl r => u (.inl r)
        | .inr r => if r ∈ ls then xor (u (.inr r)) (u (.inl r)) else u (.inr r)) := by
  induction ls generalizing ψ with
  | nil =>
    funext u; simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
    congr 1; funext w; cases w <;> rfl
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, sweep_cons, ih hnd.2]
    funext u
    simp only [Gate.act]
    congr 1
    funext w
    rcases w with r | r
    · simp [Circuit.flipTargets]
    · by_cases ha : r = a
      · subst ha
        simp [Circuit.flipTargets, hnd.1, Bool.xor_comm]
      · simp [Circuit.flipTargets, ha]

theorem directChoiProg_prepare (j : Fin ((ofOrdinary q).tDepth + 1)) :
    let l := stageCliffordLayer q (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q)))
    run (directChoiProg l) (NativeBank.basis fun _ => false) =
      Seed.Native.choiState ((ofOrdinary q).cliff j) := by
  intro l
  rw [← Seed.Native.choi_prepare]
  simp only [directChoiProg, Seed.Native.choiProgram, run_append, run_cons, run_nil]
  have h1 : sweep ((List.finRange m).map fun r => Gate.H (.inl r))
      (NativeBank.basis fun _ : Seed.Native.Register m => false) =
      run (parallel [Seed.Native.allH m] ([] : Program (Fin m)))
        (NativeBank.basis fun _ => false) := by
    rw [Manuscript.Pair.parallel_nil_eq, List.map_cons, List.map_nil, run_singleton]
    apply sweep_perm_disjoint
    · have hnd1 : ((List.finRange m).map fun r => Gate.H (Sum.inl r : Seed.Native.Register m)).Nodup :=
        (List.nodup_finRange m).map fun _ _ h => Sum.inl.inj (Gate.H.inj h)
      have hnd2 : ((Seed.Native.allH m).rename (Function.Embedding.inl : Fin m ↪ Seed.Native.Register m)).gates.Nodup := by
        have hd := ((Seed.Native.allH m).rename (Function.Embedding.inl : Fin m ↪ Seed.Native.Register m)).disjoint
        exact hd.imp fun {g h} hdisj eq => by
          subst eq
          cases g with
          | H w | S w | T w => simp [Gate.support] at hdisj
          | cnot c t _ => simp [Gate.support] at hdisj
          | fanout c ts _ => simp [Gate.support] at hdisj
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro g
      simp only [List.mem_map, List.mem_finRange, true_and, Layer.rename, Seed.Native.allH,
        NativePauli.gates, List.mem_filter, and_true]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨Gate.H r, ⟨r, rfl⟩, rfl⟩
      · rintro ⟨g₀, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
    · exact (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [List.length_map, List.length_finRange] at ha hb
        simp only [List.getElem_map, List.getElem_finRange, Gate.support, Finset.disjoint_singleton]
        intro eq; exact Nat.ne_of_lt hab (congrArg Fin.val (Sum.inl.inj eq)))
  rw [h1]
  have h2 (ψ : Ket (Seed.Native.Register m)) :
      sweep ((List.finRange m).map fun r => Gate.cnot (.inl r) (.inr r) (by simp)) ψ =
        run [Seed.Native.copy] ψ := by
    rw [sweep_cnot_pairs _ (List.nodup_finRange m), run_singleton, Seed.Native.copy]
    funext u
    rw [Scatter.layer_act]
    congr 1; funext w
    rcases w with r | r
    · rfl
    · simp [Scatter.copyWord]
  rw [h2]
  have h3 (ψ : Ket (Seed.Native.Register m)) :
      sweep (l.rename Function.Embedding.inr).gates ψ =
        run (parallel ([] : Program (Fin m)) ((ofOrdinary q).cliff j)) ψ := by
    unfold Source.cliff
    by_cases hj : j.val < (ofOrdinary q).tDepth
    · have hj' : j.val < q.length := by have := ofOrdinary_tDepth q; omega
      have hcliff : (ofOrdinary q).stage ⟨j.val, hj⟩ = ordinaryStage q[j.val] := by
        simp [Source.stage, ofOrdinary]
      have hl : l = FlagEncoding.selected (fun _ => false) q[j.val] := by
        simp [l, stageCliffordLayer, hj']
      simp only [hj, dite_true, hcliff, ordinaryStage, hl, parallel, List.map_cons, List.map_nil,
        parallelLayer, idle, Layer.rename, List.map_nil, List.nil_append, run_cons, run_nil]
    · have hj' : ¬ j.val < q.length := by have := ofOrdinary_tDepth q; omega
      have hl : l = idle := by simp [l, stageCliffordLayer, hj']
      rw [dite_eq_right hj]
      simp only [ofOrdinary, hl, idle, Layer.rename, List.map_nil, sweep_nil, parallel, List.map_nil, run_nil]
  exact h3 _

theorem coreChoiEmb_disj :
    ∀ i j : Fin ((ofOrdinary q).tDepth + 1), i ≠ j → ∀ a b, coreChoiEmb q i a ≠ coreChoiEmb q j b :=
  fun _ _ hij _ _ h => hij (by cases h; rfl)

theorem coreGadgetEmb_disj :
    ∀ g g' : (ofOrdinary q).TSite, g ≠ g' → ∀ a b, coreGadgetEmb q g a ≠ coreGadgetEmb q g' b := by
  intro g g' hne a b h
  rcases a with _ | ⟨k, J⟩ <;> rcases b with _ | ⟨k', J'⟩ <;>
    simp only [coreGadgetEmb, Function.Embedding.coeFn_mk] at h <;>
    (try split_ifs at h) <;> simp_all

theorem coreWriteEmb_disj :
    ∀ a b : Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m, a ≠ b →
      ∀ u v, coreWriteEmb q a u ≠ coreWriteEmb q b v :=
  fun _ _ hne _ _ h => hne (by cases h; rfl)

/-- Core-level 3-clock Choi prep for all `j : Fin (D + 1)`. -/
def coreChoiPrepProg : Program (CoreGlob (ofOrdinary q)) :=
  (List.finRange 3).map fun c =>
    familyLayer (List.finRange ((ofOrdinary q).tDepth + 1)) (List.nodup_finRange _)
      (coreChoiEmb q) (coreChoiEmb_disj q)
      (fun j => (directChoiProg (stageCliffordLayer q (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))))).getD c.val idle)

/-- Core-level 31-clock gadget prep for all `T`-sites of `ofOrdinary q`. -/
def coreGadgetPrepProg : Program (CoreGlob (ofOrdinary q)) :=
  (List.finRange 31).map fun c =>
    familyLayer (Finset.univ.toList : List (ofOrdinary q).TSite) (Finset.nodup_toList _)
      (coreGadgetEmb q) (coreGadgetEmb_disj q)
      (fun _ => (Relay.gadgetPrep .T).getD c.val idle)

/-- Core-level 1-clock Hadamards on all `write` wires. -/
def coreWriteHProg : Program (CoreGlob (ofOrdinary q)) :=
  (List.finRange 1).map fun c =>
    familyLayer (Finset.univ.toList : List (Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m))
      (Finset.nodup_toList _)
      (coreWriteEmb q) (coreWriteEmb_disj q)
      (fun _ => ([⟨[Gate.H ()], by simp⟩] : Program Unit).getD c.val idle)

/-- Combined 35-clock core preparation program. -/
def corePrepProg : Program (CoreGlob (ofOrdinary q)) :=
  coreChoiPrepProg q ++ coreGadgetPrepProg q ++ coreWriteHProg q

theorem corePrepProg_depth : depth (corePrepProg q) = 35 := by
  simp [corePrepProg, coreChoiPrepProg, coreGadgetPrepProg, coreWriteHProg, depth]

/-- The 35-clock grid preparation program (`corePrepProg` placed via `coreToGrid`). -/
def gridPrepProg : Program (Fin (gridWidth m q.length)) :=
  (corePrepProg q).map (Layer.rename (coreToGrid q))

theorem gridPrepProg_depth : depth (gridPrepProg q) = 35 := by
  simpa only [gridPrepProg, depth, List.length_map] using corePrepProg_depth q

/-- Core wire of a `StageBit (ofOrdinary q) j`. -/
def coreBitWire (j : Fin ((ofOrdinary q).tDepth + 1)) :
    StageBit (ofOrdinary q) j → CoreGlob (ofOrdinary q)
  | .inl (r, .X) => .inr (.inr (.inl (j, .inl r)))
  | .inl (r, .Z) => (globSplit_entry q j r).choose
  | .inr (r, .X) => .inr (.inr (.inr (.inl (Relay.site (ofOrdinary q) r))))
  | .inr (r, .Z) => .inr (.inr (.inl (j, .inr r.1)))

theorem coreToGlob_coreBitWire (j : Fin ((ofOrdinary q).tDepth + 1))
    (b : StageBit (ofOrdinary q) j) :
    coreToGlob q (coreBitWire q j b) = Relay.bitWire (ofOrdinary q) j b := by
  rcases b with ⟨r, ax⟩ | ⟨r, ax⟩
  · cases ax
    · rfl
    · have h := (globSplit_entry q j r).choose_spec.1
      change (globSplitEquiv (ofOrdinary q)).symm (.inl (globSplit_entry q j r).choose) = _
      rw [← h, Equiv.symm_apply_apply]; rfl
  · cases ax <;> rfl

theorem coreToGrid_coreBitWire (j : Fin ((ofOrdinary q).tDepth + 1))
    (b : StageBit (ofOrdinary q) j) :
    let j' := j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
    coreToGrid q (coreBitWire q j b) = match b with
      | .inl (r, .X) => choiInWire m q.length j' r
      | .inl (r, .Z) => entryWire q j' r
      | .inr (r, .X) => tInWire m q.length j' r.1
      | .inr (r, .Z) => choiOutWire m q.length j' r.1 := by
  rcases b with ⟨r, ax⟩ | ⟨r, ax⟩
  · cases ax
    · rfl
    · exact (globSplit_entry q j r).choose_spec.2
  · cases ax
    · simp [coreBitWire, coreToGrid, coreToGridFun, tInWire, stageOfSite, Relay.site]
    · rfl

theorem coreBitWire_injective :
    Function.Injective (fun b : (Σ j : Fin ((ofOrdinary q).tDepth + 1), StageBit (ofOrdinary q) j) =>
      coreBitWire q b.1 b.2) := by
  intro a b h
  dsimp only at h
  apply Relay.bitWire_injective (ofOrdinary q)
  change Relay.bitWire (ofOrdinary q) a.1 a.2 = Relay.bitWire (ofOrdinary q) b.1 b.2
  rw [← coreToGlob_coreBitWire q a.1 a.2, ← coreToGlob_coreBitWire q b.1 b.2, h]

/-- Placement of each Bell pair on `CoreGlob (ofOrdinary q)`. -/
def coreBellEmb (p : BellJob (ofOrdinary q)) : Bool ↪ CoreGlob (ofOrdinary q) where
  toFun b := coreBitWire q p.1 (Relay.pairBit (ofOrdinary q) p.2 b)
  inj' b₁ b₂ h := by
    have h' : (⟨p.1, Relay.pairBit (ofOrdinary q) p.2 b₁⟩ :
        Σ j : Fin ((ofOrdinary q).tDepth + 1), StageBit (ofOrdinary q) j) =
        ⟨p.1, Relay.pairBit (ofOrdinary q) p.2 b₂⟩ :=
      coreBitWire_injective q h
    have h'' := Relay.pairBit_injective (ofOrdinary q) (a₁ := (p.2, b₁)) (a₂ := (p.2, b₂))
      (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
    exact (Prod.mk.inj h'').2

/-- Core-level 2-clock Bell connection program. -/
def coreBellProg : Program (CoreGlob (ofOrdinary q)) :=
  (List.finRange 2).map fun c =>
    familyLayer (Finset.univ.toList : List (BellJob (ofOrdinary q))) (Finset.nodup_toList _)
      (coreBellEmb q) (fun p₁ p₂ hne b₁ b₂ h => by
        have h' : (⟨p₁.1, Relay.pairBit (ofOrdinary q) p₁.2 b₁⟩ :
            Σ j : Fin ((ofOrdinary q).tDepth + 1), StageBit (ofOrdinary q) j) =
            ⟨p₂.1, Relay.pairBit (ofOrdinary q) p₂.2 b₂⟩ :=
          coreBitWire_injective q h
        obtain ⟨hj, hpb⟩ := Sigma.mk.inj_iff.mp h'
        rcases p₁ with ⟨j₁, r₁⟩; rcases p₂ with ⟨j₂, r₂⟩
        dsimp only at hj hpb; subst hj
        have h'' := Relay.pairBit_injective (ofOrdinary q) (a₁ := (r₁, b₁)) (a₂ := (r₂, b₂))
          (eq_of_heq hpb)
        exact hne (by rw [(Prod.mk.inj h'').1]))
      (fun _ => Relay.bellProg.getD c.val idle)

theorem coreBellProg_depth : depth (coreBellProg q) = 2 := by
  simp [coreBellProg, depth]

/-- Grid-level 2-clock Bell connection program. -/
def gridBellProg : Program (Fin (gridWidth m q.length)) :=
  (coreBellProg q).map (Layer.rename (coreToGrid q))

theorem gridBellProg_depth : depth (gridBellProg q) = 2 := by
  simpa only [gridBellProg, depth, List.length_map] using coreBellProg_depth q

/-- Placement of `Relay.afterMember` on `CoreGlob (ofOrdinary q)`. -/
def coreAfterEmb (r : Fin m) : Fin 4 ↪ CoreGlob (ofOrdinary q) where
  toFun k :=
    ![.inl (.inr (.inl (Fin.last _, (r, .Z)))),
      .inl (.inr (.inl (Fin.last _, (r, .X)))),
      .inr (.inr (.inl (Fin.last _, .inr r))),
      .inr (.inl r)] k
  inj' a b h := by fin_cases a <;> fin_cases b <;> first | rfl | cases h

/-- Core-level 7-clock exit program (`C_out` and output swap). -/
def coreAfterProg : Program (CoreGlob (ofOrdinary q)) :=
  (List.finRange 7).map fun c =>
    familyLayer (List.finRange m) (List.nodup_finRange m)
      (coreAfterEmb q) (fun r₁ r₂ hne a b h => by
        fin_cases a <;> fin_cases b <;> simp [coreAfterEmb] at h <;> exact hne h)
      (fun _ => Relay.afterMember.getD c.val idle)

theorem coreAfterProg_depth : depth (coreAfterProg q) = 7 := by
  simp [coreAfterProg, depth]

/-- Grid-level 7-clock exit program. -/
def gridAfterProg : Program (Fin (gridWidth m q.length)) :=
  (coreAfterProg q).map (Layer.rename (coreToGrid q))

theorem gridAfterProg_depth : depth (gridAfterProg q) = 7 := by
  simpa only [gridAfterProg, depth, List.length_map] using coreAfterProg_depth q

/-! ## `gridRowsProg`: 5-clock routed `LinearExitCircuit.write` for all native shift parities -/

section GridRows

variable (hm : 0 < m)

/-- Boolean test whether `(j, r)` is a `T`-gate site of `q`. -/
def isTSiteBit (j : Fin (q.length + 1)) (r : Fin m) : Bool :=
  if hj : j.val < q.length then decide ((Seed.ofPhysical q[j.val]).rotation r = .T) else false

theorem isTSiteBit_eq_true_iff (j : Fin (q.length + 1)) (r : Fin m) :
    isTSiteBit q j r = true ↔ ∃ hj : j.val < q.length, (Seed.ofPhysical q[j.val]).rotation r = .T := by
  unfold isTSiteBit
  split_ifs with hj
  · simp [hj]
  · simp [hj]

/-- Closed-form routing address for `LinearExitCircuit.write` (width `w + w + w*w`)
into `Fin (gridWidth m q.length)`, where `w = rowWidth m q.length = 4 * (D + 1) * m`. -/
def gridRowsRouteFun (idx : Fin (LinearExitCircuit.width (rowWidth m q.length))) :
    Fin (gridWidth m q.length) :=
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  if h1 : idx.val < w then
    let kind := idx.val / N
    let rem := idx.val % N
    let j : Fin (D + 1) := ⟨rem / m, by
      have hN : 0 < N := Nat.mul_pos (Nat.succ_pos D) hm
      have hrem : rem < (D + 1) * m := Nat.mod_lt idx.val hN
      exact (Nat.div_lt_iff_lt_mul hm).mpr hrem⟩
    let r : Fin m := ⟨rem % m, Nat.mod_lt rem hm⟩
    if kind = 0 then choiInWire m D j r
    else if kind = 1 then entryWire q j r
    else if kind = 2 then tInWire m D j r
    else if isTSiteBit q j r then choiOutWire m D j r
    else dummyReadWire m D j r
  else if h2 : idx.val < w + w then
    let k := idx.val - w
    if hk : k < 2 * N then
      let j : Fin (D + 1) := ⟨k / (2 * m), by
        have h2m : 0 < 2 * m := by omega
        have hk' : k < (D + 1) * (2 * m) := by dsimp only [N, blockSize] at hk; linarith
        exact (Nat.div_lt_iff_lt_mul h2m).mpr hk'⟩
      let c := k % (2 * m)
      let r : Fin m := ⟨c / 2, by
        have hc : c < 2 * m := Nat.mod_lt k (by omega)
        omega⟩
      let ax : Seed.Axis := if c % 2 = 0 then .X else .Z
      sourceWire m D j (r, ax)
    else
      dummyTargetWire m D ⟨k - 2 * N, by dsimp only [k, w, N, rowWidth] at h2 ⊢; omega⟩
  else
    parityWorkWire m D ⟨idx.val - (w + w), by
      have hlt := idx.isLt
      dsimp only [w, D, LinearExitCircuit.width] at hlt h2 ⊢
      omega⟩

theorem gridRowsRouteFun_injective : Function.Injective (gridRowsRouteFun q hm) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos D) hm
  have h2m : 0 < 2 * m := by omega
  have hcoord (k : ℕ) (hk : k < 2 * N) :
      let j : Fin (D + 1) := ⟨k / (2 * m), (Nat.div_lt_iff_lt_mul h2m).mpr (by dsimp only [N, blockSize] at hk; linarith)⟩
      let c := k % (2 * m)
      let r : Fin m := ⟨c / 2, by have := Nat.mod_lt k h2m; omega⟩
      let ax : Seed.Axis := if c % 2 = 0 then .X else .Z
      j.val * (2 * m) + coordCode (r, ax) = k := by
    dsimp only
    have hc : coordCode ((⟨k % (2 * m) / 2, by have := Nat.mod_lt k h2m; omega⟩ : Fin m),
        if k % (2 * m) % 2 = 0 then .X else .Z) = k % (2 * m) := by
      have hcc : ∀ c (hc : c < 2 * m),
          coordCode ((⟨c / 2, by omega⟩ : Fin m), if c % 2 = 0 then .X else .Z) = c := by
        intro c hc; by_cases he : c % 2 = 0 <;> simp [coordCode, he] <;> omega
      exact hcc (k % (2 * m)) (Nat.mod_lt k h2m)
    rw [hc, Nat.mul_comm, Nat.div_add_mod]
  have hReadBound (x : Fin (LinearExitCircuit.width w)) (hx : x.val < w) :
      (gridRowsRouteFun q hm x).val < m + 13 * N ∨
      (m + 17 * N ≤ (gridRowsRouteFun q hm x).val ∧ (gridRowsRouteFun q hm x).val < m + 18 * N) := by
    dsimp only [w, N, D] at hx ⊢
    simp only [gridRowsRouteFun, hx, dite_true]
    have hdivlt : x.val % blockSize m q.length / m < q.length + 1 :=
      (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt x.val (Nat.mul_pos (Nat.succ_pos q.length) hm))
    split_ifs with h0 h1 h2 hT
    · left
      have hsq := stageQubit_lt (⟨x.val % blockSize m q.length / m, hdivlt⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
      simp only [choiInWire, offChoiIn, Fin.val_mk] at hsq ⊢; omega
    · left; unfold entryWire
      split_ifs with he0 heT
      · simp only [dataWire, Fin.val_mk]; have := Nat.mod_lt (x.val % blockSize m q.length) hm; omega
      · have hsg := stageGadget_lt (⟨(x.val % blockSize m q.length / m) - 1, by omega⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩ 4 false
        simp only [gadgetWire, offGadget, Fin.val_mk] at hsg ⊢; omega
      · have hsq := stageQubit_lt (⟨(x.val % blockSize m q.length / m) - 1, by omega⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
        simp only [choiOutWire, offChoiOut, Fin.val_mk] at hsq ⊢; omega
    · left
      have hsq := stageQubit_lt (⟨x.val % blockSize m q.length / m, hdivlt⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
      simp only [tInWire, offTIn, Fin.val_mk] at hsq ⊢; omega
    · left
      have hsq := stageQubit_lt (⟨x.val % blockSize m q.length / m, hdivlt⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
      simp only [choiOutWire, offChoiOut, Fin.val_mk] at hsq ⊢; omega
    · right
      have hsq := stageQubit_lt (⟨x.val % blockSize m q.length / m, hdivlt⟩ : Fin (q.length + 1)) ⟨x.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
      simp only [dummyReadWire, offDummyRead, Fin.val_mk] at hsq ⊢; omega
  have hTgtBound (x : Fin (LinearExitCircuit.width w)) (hx1 : ¬ x.val < w) (hx2 : x.val < w + w) :
      (m + 13 * N ≤ (gridRowsRouteFun q hm x).val ∧ (gridRowsRouteFun q hm x).val < m + 15 * N) ∨
      (m + 18 * N ≤ (gridRowsRouteFun q hm x).val ∧ (gridRowsRouteFun q hm x).val < m + 20 * N) := by
    dsimp only [w, N, D] at hx1 hx2 ⊢
    simp only [gridRowsRouteFun, hx1, hx2, dite_false, dite_true]
    by_cases hk : x.val - rowWidth m q.length < 2 * blockSize m q.length
    · rw [dite_eq_left hk]
      left
      have hc := hcoord (x.val - rowWidth m q.length) hk
      simp only [sourceWire, offSource, Fin.val_mk]
      dsimp only at hc
      rw [hc]
      omega
    · rw [dite_eq_right hk]
      right
      simp only [dummyTargetWire, offDummyTarget, Fin.val_mk]
      dsimp only [rowWidth] at hx1 hx2 hk ⊢
      omega
  have hWorkBound (x : Fin (LinearExitCircuit.width w)) (hx1 : ¬ x.val < w) (hx2 : ¬ x.val < w + w) :
      m + 20 * N ≤ (gridRowsRouteFun q hm x).val := by
    dsimp only [w, N, D] at hx1 hx2 ⊢
    simp only [gridRowsRouteFun, hx1, hx2, dite_false, parityWorkWire, offParityWork, Fin.val_mk]; omega
  by_cases ha1 : a.val < w <;> by_cases hb1 : b.val < w
  · have hka : a.val / N < 4 := (Nat.div_lt_iff_lt_mul hN).mpr (by dsimp only [w, rowWidth] at ha1; linarith)
    have hkb : b.val / N < 4 := (Nat.div_lt_iff_lt_mul hN).mpr (by dsimp only [w, rowWidth] at hb1; linarith)
    let ja : Fin (D + 1) := ⟨a.val % N / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt a.val hN)⟩
    let ra : Fin m := ⟨a.val % N % m, Nat.mod_lt _ hm⟩
    let jb : Fin (D + 1) := ⟨b.val % N / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt b.val hN)⟩
    let rb : Fin m := ⟨b.val % N % m, Nat.mod_lt _ hm⟩
    have hreconst (x : ℕ) (j : Fin (D + 1)) (r : Fin m)
        (hj : j.val = x % N / m) (hr : r.val = x % N % m) :
        x = (x / N) * N + (j.val * m + r.val) := by
      have h1 : j.val * m + r.val = x % N := by rw [hj, hr, Nat.mul_comm, Nat.div_add_mod]
      rw [h1, Nat.mul_comm, Nat.div_add_mod]
    have hab' : (if a.val / N = 0 then choiInWire m D ja ra
        else if a.val / N = 1 then entryWire q ja ra
        else if a.val / N = 2 then tInWire m D ja ra
        else if isTSiteBit q ja ra then choiOutWire m D ja ra
        else dummyReadWire m D ja ra) =
        (if b.val / N = 0 then choiInWire m D jb rb
        else if b.val / N = 1 then entryWire q jb rb
        else if b.val / N = 2 then tInWire m D jb rb
        else if isTSiteBit q jb rb then choiOutWire m D jb rb
        else dummyReadWire m D jb rb) := by
      have ha1' : a.val < rowWidth m q.length := ha1
      have hb1' : b.val < rowWidth m q.length := hb1
      simpa only [gridRowsRouteFun, ha1', hb1', dite_true] using hab
    have hja_lt := stageQubit_lt ja ra
    have hjb_lt := stageQubit_lt jb rb
    have hent_range (j : Fin (D + 1)) (r : Fin m) :
        ((entryWire q j r).val < m ∧ j.val = 0) ∨
        (m + 3 * N ≤ (entryWire q j r).val ∧ (entryWire q j r).val < m + 13 * N ∧ j.val ≠ 0) ∨
        (m + N ≤ (entryWire q j r).val ∧ (entryWire q j r).val < m + 2 * N ∧
          ∃ hj0 : j.val ≠ 0, (Seed.ofPhysical (q[j.val - 1]'(by have := j.isLt; omega))).rotation r ≠ .T) := by
      unfold entryWire
      by_cases h0 : j.val = 0
      · left; simp [h0, dataWire, r.isLt]
      · simp only [h0, dite_false]
        split_ifs with hT
        · right; left
          have h1 := stageGadget_lt (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (q.length + 1)) r 4 false
          dsimp only [N, D] at h1 ⊢
          simp only [gadgetWire, offGadget, Fin.val_mk] at h1 ⊢; omega
        · right; right
          have h1 := stageQubit_lt (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (q.length + 1)) r
          dsimp only [N, D] at h1 ⊢
          simp only [choiOutWire, offChoiOut, Fin.val_mk] at h1 ⊢; exact ⟨by omega, by omega, h0, hT⟩
    have hlt4 : ∀ k < 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by intro k hk; omega
    have ha_cases : a.val / N = 0 ∨ a.val / N = 1 ∨ a.val / N = 2 ∨ a.val / N = 3 := hlt4 _ hka
    have hb_cases : b.val / N = 0 ∨ b.val / N = 1 ∨ b.val / N = 2 ∨ b.val / N = 3 := hlt4 _ hkb
    rcases ha_cases with ha0 | ha0 | ha0 | ha0 <;> rcases hb_cases with hb0 | hb0 | hb0 | hb0
    all_goals simp only [ha0, hb0, ite_true, ite_false, show (1:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 0 by decide,
      show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide] at hab'
    · obtain ⟨hj, hr⟩ := choiInWire_inj hab'
      exact Fin.ext (by rw [hreconst a.val ja ra rfl rfl, hreconst b.val jb rb rfl rfl, ha0, hb0, hj, hr])
    · exfalso; have hv := congrArg Fin.val hab'; simp only [choiInWire, offChoiIn] at hv
      rcases hent_range jb rb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · exfalso; have hv := congrArg Fin.val hab'; simp only [choiInWire, tInWire, offChoiIn, offTIn] at hv; omega
    · exfalso; have hv := congrArg Fin.val hab'; split_ifs at hv <;>
        simp only [choiInWire, choiOutWire, dummyReadWire, offChoiIn, offChoiOut, offDummyRead] at hv <;> omega
    · exfalso; have hv := congrArg Fin.val hab'; simp only [choiInWire, offChoiIn] at hv
      rcases hent_range ja ra with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · have heq_jr : ja = jb ∧ ra = rb := by
        have hra := hent_range ja ra; have hrb := hent_range jb rb
        have hv := congrArg Fin.val hab'
        unfold entryWire at hab'
        by_cases ha0' : ja.val = 0 <;> by_cases hb0' : jb.val = 0
        · simp only [ha0', hb0', dite_true] at hab'
          exact ⟨Fin.ext (by omega), dataWire_inj hab'⟩
        · exfalso; rcases hra with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
            rcases hrb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        · exfalso; rcases hra with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
            rcases hrb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        · simp only [ha0', hb0', dite_false] at hab'
          split_ifs at hab' with hTa hTb hTb
          · obtain ⟨hj, hr, _, _⟩ := gadgetWire_inj hab'
            have hjp : ja.val - 1 = jb.val - 1 := congrArg Fin.val hj
            exact ⟨Fin.ext (by omega), hr⟩
          · exfalso
            have h1 := stageGadget_lt (⟨ja.val - 1, by have := ja.isLt; omega⟩ : Fin (q.length + 1)) ra 4 false
            have h2 := stageQubit_lt (⟨jb.val - 1, by have := jb.isLt; omega⟩ : Fin (q.length + 1)) rb
            have hv' := congrArg Fin.val hab'
            simp only [gadgetWire, choiOutWire, offGadget, offChoiOut, Fin.val_mk] at h1 h2 hv'; omega
          · exfalso
            have h1 := stageGadget_lt (⟨jb.val - 1, by have := jb.isLt; omega⟩ : Fin (q.length + 1)) rb 4 false
            have h2 := stageQubit_lt (⟨ja.val - 1, by have := ja.isLt; omega⟩ : Fin (q.length + 1)) ra
            have hv' := congrArg Fin.val hab'
            simp only [gadgetWire, choiOutWire, offGadget, offChoiOut, Fin.val_mk] at h1 h2 hv'; omega
          · obtain ⟨hj, hr⟩ := choiOutWire_inj hab'
            have hjp : ja.val - 1 = jb.val - 1 := congrArg Fin.val hj
            exact ⟨Fin.ext (by omega), hr⟩
      obtain ⟨hj, hr⟩ := heq_jr
      exact Fin.ext (by rw [hreconst a.val ja ra rfl rfl, hreconst b.val jb rb rfl rfl, ha0, hb0, hj, hr])
    · exfalso; have hv := congrArg Fin.val hab'; simp only [tInWire, offTIn] at hv
      rcases hent_range ja ra with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · exfalso
      have hv := congrArg Fin.val hab'
      split_ifs at hab' with hTb
      · obtain ⟨hblt, hbrT⟩ := (isTSiteBit_eq_true_iff q jb rb).mp hTb
        rcases hent_range ja ra with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, hja0, hnaT⟩
        · have hv' := congrArg Fin.val hab'; simp only [choiOutWire, offChoiOut] at hv'; omega
        · have hv' := congrArg Fin.val hab'; simp only [choiOutWire, offChoiOut] at hv'; omega
        · unfold entryWire at hab'
          simp only [hja0, dite_false, hnaT, ite_false] at hab'
          obtain ⟨hj, hr⟩ := choiOutWire_inj hab'
          have hjeq : ja.val - 1 = jb.val := congrArg Fin.val hj
          exact hnaT (by rw [hr]; simp only [hjeq]; exact hbrT)
      · have hv' := congrArg Fin.val hab'; simp only [dummyReadWire, offDummyRead] at hv'
        rcases hent_range ja ra with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · exfalso; have hv := congrArg Fin.val hab'; simp only [choiInWire, tInWire, offChoiIn, offTIn] at hv; omega
    · exfalso; have hv := congrArg Fin.val hab'; simp only [tInWire, offTIn] at hv
      rcases hent_range jb rb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · obtain ⟨hj, hr⟩ := tInWire_inj hab'
      exact Fin.ext (by rw [hreconst a.val ja ra rfl rfl, hreconst b.val jb rb rfl rfl, ha0, hb0, hj, hr])
    · exfalso; have hv := congrArg Fin.val hab'; split_ifs at hv <;>
        simp only [tInWire, choiOutWire, dummyReadWire, offTIn, offChoiOut, offDummyRead] at hv <;> omega
    · exfalso; have hv := congrArg Fin.val hab'; split_ifs at hv <;>
        simp only [choiInWire, choiOutWire, dummyReadWire, offChoiIn, offChoiOut, offDummyRead] at hv <;> omega
    · exfalso
      split_ifs at hab' with hTa
      · obtain ⟨halt, harT⟩ := (isTSiteBit_eq_true_iff q ja ra).mp hTa
        rcases hent_range jb rb with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, hjb0, hnbT⟩
        · have hv' := congrArg Fin.val hab'; simp only [choiOutWire, offChoiOut] at hv'; omega
        · have hv' := congrArg Fin.val hab'; simp only [choiOutWire, offChoiOut] at hv'; omega
        · unfold entryWire at hab'
          simp only [hjb0, dite_false, hnbT, ite_false] at hab'
          obtain ⟨hj, hr⟩ := choiOutWire_inj hab'
          have hjeq : ja.val = jb.val - 1 := congrArg Fin.val hj
          exact hnbT (by rw [← hr]; simp only [← hjeq]; exact harT)
      · have hv' := congrArg Fin.val hab'; simp only [dummyReadWire, offDummyRead] at hv'
        rcases hent_range jb rb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
    · exfalso; have hv := congrArg Fin.val hab'; split_ifs at hv <;>
        simp only [tInWire, choiOutWire, dummyReadWire, offTIn, offChoiOut, offDummyRead] at hv <;> omega
    · split_ifs at hab' with hTa hTb hTb
      · obtain ⟨hj, hr⟩ := choiOutWire_inj hab'
        exact Fin.ext (by rw [hreconst a.val ja ra rfl rfl, hreconst b.val jb rb rfl rfl, ha0, hb0, hj, hr])
      · exfalso; have hv' := congrArg Fin.val hab'
        simp only [choiOutWire, dummyReadWire, offChoiOut, offDummyRead] at hv'; omega
      · exfalso; have hv' := congrArg Fin.val hab'
        simp only [choiOutWire, dummyReadWire, offChoiOut, offDummyRead] at hv'; omega
      · obtain ⟨hj, hr⟩ := dummyReadWire_inj hab'
        exact Fin.ext (by rw [hreconst a.val ja ra rfl rfl, hreconst b.val jb rb rfl rfl, ha0, hb0, hj, hr])
  · exfalso
    have hRa := hReadBound a ha1
    by_cases hb2 : b.val < w + w
    · have hTb := hTgtBound b hb1 hb2; omega
    · have hWb := hWorkBound b hb1 hb2; omega
  · exfalso
    have hRb := hReadBound b hb1
    by_cases ha2 : a.val < w + w
    · have hTa := hTgtBound a ha1 ha2; omega
    · have hWa := hWorkBound a ha1 ha2; omega
  · by_cases ha2 : a.val < w + w <;> by_cases hb2 : b.val < w + w
    · have ha1' : ¬ a.val < rowWidth m q.length := ha1
      have hb1' : ¬ b.val < rowWidth m q.length := hb1
      have ha2' : a.val < rowWidth m q.length + rowWidth m q.length := ha2
      have hb2' : b.val < rowWidth m q.length + rowWidth m q.length := hb2
      dsimp only [gridRowsRouteFun] at hval
      simp only [ha1', hb1', ha2', hb2', dite_false, dite_true] at hval
      by_cases hka : a.val - rowWidth m q.length < 2 * blockSize m q.length <;>
        by_cases hkb : b.val - rowWidth m q.length < 2 * blockSize m q.length <;>
        simp only [hka, hkb, dite_true, dite_false] at hval
      · simp only [sourceWire, offSource, hcoord _ hka, hcoord _ hkb] at hval
        exact Fin.ext (by omega)
      · simp only [sourceWire, dummyTargetWire, offSource, offDummyTarget, hcoord _ hka] at hval; omega
      · simp only [sourceWire, dummyTargetWire, offSource, offDummyTarget, hcoord _ hkb] at hval; omega
      · simp only [dummyTargetWire, offDummyTarget] at hval
        exact Fin.ext (by omega)
    · exfalso; have := hTgtBound a ha1 ha2; have := hWorkBound b hb1 hb2; omega
    · exfalso; have := hWorkBound a ha1 ha2; have := hTgtBound b hb1 hb2; omega
    · have ha1' : ¬ a.val < rowWidth m q.length := ha1
      have hb1' : ¬ b.val < rowWidth m q.length := hb1
      have ha2' : ¬ a.val < rowWidth m q.length + rowWidth m q.length := ha2
      have hb2' : ¬ b.val < rowWidth m q.length + rowWidth m q.length := hb2
      dsimp only [gridRowsRouteFun] at hval
      simp only [ha1', hb1', ha2', hb2', dite_false, parityWorkWire, offParityWork] at hval
      exact Fin.ext (by omega)

/-- Embedding routing `LinearExitCircuit.write` onto `Fin (gridWidth m q.length)`. -/
def gridRowsRoute :
    Fin (LinearExitCircuit.width (rowWidth m q.length)) ↪ Fin (gridWidth m q.length) :=
  ⟨gridRowsRouteFun q hm, gridRowsRouteFun_injective q hm⟩

/-- Binary incidence matrix for all stages' native shift parities `s_{j+1} = M_{j+1} b^{conn}_j + b^T_j`. -/
def gridRowsIncidence (e : LinearExitCircuit.Incidence (rowWidth m q.length)) : Bool :=
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  let uv := (finProdFinEquiv : Fin w × Fin w ≃ LinearExitCircuit.Incidence w).symm e
  let u := uv.1
  let v := uv.2
  if hv : v.val < 2 * N then
    let j2 := v.val / (2 * m)
    let c2 := v.val % (2 * m)
    let q2 : Fin m := ⟨c2 / 2, by have := Nat.mod_lt v.val (show 0 < 2 * m by omega); omega⟩
    let ax2 : Seed.Axis := if c2 % 2 = 0 then .X else .Z
    let kind1 := u.val / N
    let rem1 := u.val % N
    let j1 := rem1 / m
    let q1 : Fin m := ⟨rem1 % m, Nat.mod_lt rem1 hm⟩
    if j1 = j2 then
      if kind1 = 0 then decide ((q1, .X) ∈ (ordinaryBlock q j2).transfer (q2, ax2))
      else if kind1 = 1 then decide ((q1, .Z) ∈ (ordinaryBlock q j2).transfer (q2, ax2))
      else if kind1 = 2 then
        decide (j2 < D ∧ (ordinaryBlock q j2).rotation q1 = .T ∧ q1 = q2 ∧ ax2 = .X)
      else
        decide (j2 < D ∧ (ordinaryBlock q j2).rotation q1 = .T ∧ q1 = q2 ∧ ax2 = .Z)
    else false
  else false

theorem gridRowsIncidence_pair (u v : Fin (rowWidth m q.length)) :
    gridRowsIncidence q hm (finProdFinEquiv (u, v)) =
      let D := q.length
      let N := blockSize m D
      if hv : v.val < 2 * N then
        let j2 := v.val / (2 * m)
        let c2 := v.val % (2 * m)
        let q2 : Fin m := ⟨c2 / 2, by have := Nat.mod_lt v.val (show 0 < 2 * m by omega); omega⟩
        let ax2 : Seed.Axis := if c2 % 2 = 0 then .X else .Z
        let kind1 := u.val / N
        let rem1 := u.val % N
        let j1 := rem1 / m
        let q1 : Fin m := ⟨rem1 % m, Nat.mod_lt rem1 hm⟩
        if j1 = j2 then
          if kind1 = 0 then decide ((q1, .X) ∈ (ordinaryBlock q j2).transfer (q2, ax2))
          else if kind1 = 1 then decide ((q1, .Z) ∈ (ordinaryBlock q j2).transfer (q2, ax2))
          else if kind1 = 2 then
            decide (j2 < D ∧ (ordinaryBlock q j2).rotation q1 = .T ∧ q1 = q2 ∧ ax2 = .X)
          else
            decide (j2 < D ∧ (ordinaryBlock q j2).rotation q1 = .T ∧ q1 = q2 ∧ ax2 = .Z)
        else false
      else false := by
  unfold gridRowsIncidence
  simp only [Equiv.symm_apply_apply]

/-- The 5-clock grid program computing all native shift parities with clean `parityWork`. -/
def gridRowsProg : Program (Fin (gridWidth m q.length)) :=
  (LinearExitCircuit.write (gridRowsIncidence q hm)).map (Layer.rename (gridRowsRoute q hm))

theorem gridRowsProg_depth : depth (gridRowsProg q hm) = 5 := by
  simp only [gridRowsProg, depth, List.length_map, LinearExitCircuit.write, LinearExitCircuit.load,
    LinearExitCircuit.gather, List.length_append, List.length_cons, List.length_nil]
  have h := ShorParityEmit.nativeProgram_depth (rowWidth m q.length) (rowWidth m q.length) (rowWidth m q.length)
  change (ShorParityEmit.nativeProgram _ _ _).length = 3 at h
  omega

end GridRows

end GridPrograms

/-! ## Master semantic bridge: the 5 grid stages match `Manuscript.Relay.exact (ofOrdinary q)` -/

section MasterBridge

variable {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)

/-- The core prepared ket `Φ₀` (before Bell connections): logical input `ψ`, Choi states
`choiState (S.cliff j)`, prepared `T`-gadgets, `|+⟩` label targets, and `|0⟩` sources. -/
def corePreparedKet (ψ : Ket (Fin m)) : Ket (CoreGlob (ofOrdinary q)) := fun x =>
  let S := ofOrdinary q
  ψ (fun r => x (.inr (.inl r))) *
    (∏ j : Fin (S.tDepth + 1),
      Seed.Native.choiState (S.cliff j) (fun a => x (coreChoiEmb q j a))) *
    (∏ g : S.TSite,
      run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false) (fun w => x (coreGadgetEmb q g w))) *
    (∏ _j : Fin (S.tDepth + 1), ∏ _i : Seed.Coord m, Slots.scale) *
    (if ∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m), x (.inl (.inl (j, i))) = false then 1 else 0)

/-- The unit-modulus global phase relating `Spread.prepare` and `directChoiProg`. -/
def prepGlobalPhase : ℂ :=
  ∏ j : Fin ((ofOrdinary q).tDepth + 1),
    (Seed.Native.Spread.prepare_exact ((ofOrdinary q).cliff j) ((ofOrdinary q).cliff_ok j)).choose

theorem prepGlobalPhase_norm : ‖prepGlobalPhase q‖ = 1 := by
  unfold prepGlobalPhase
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ =>
    (Seed.Native.Spread.prepare_exact ((ofOrdinary q).cliff j) ((ofOrdinary q).cliff_ok j)).choose_spec.1

theorem prepGlobalPhase_ne_zero : prepGlobalPhase q ≠ 0 := by
  intro h; have := prepGlobalPhase_norm q; rw [h, norm_zero] at this; norm_num at this

/-- Stage 0 on `Glob`: `liftGlob (corePreparedKet ψ) = (prepGlobalPhase q)⁻¹ • initGlob S ψ`. -/
theorem stage0_glob (ψ : Ket (Fin m)) :
    liftGlob q (corePreparedKet q ψ) = (prepGlobalPhase q)⁻¹ • Relay.initGlob (ofOrdinary q) ψ := by
  let S := ofOrdinary q
  funext x
  rw [Pi.smul_apply, smul_eq_mul, Relay.prep_amp S ψ x]
  have hchoi (j : Fin (S.tDepth + 1)) :
      run (Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j))
        (NativeBank.basis fun _ => false) (fun w => x (gChoi S j w)) =
        (Seed.Native.Spread.prepare_exact (S.cliff j) (S.cliff_ok j)).choose *
          (if ∀ w, x (gChoi S j (.inr w)) = false then
            Seed.Native.choiState (S.cliff j) (fun a => x (gChoi S j (.inl a)))
          else 0) := by
    have hsp := (Seed.Native.Spread.prepare_exact (S.cliff j) (S.cliff_ok j)).choose_spec.2
    have hx := congrFun hsp (fun w => x (gChoi S j w))
    simp only [Pi.smul_apply, smul_eq_mul, cleanInput, Function.comp_apply] at hx
    exact hx
  have hgad (g : S.TSite) :
      run (Relay.gadgetPrep (Relay.siteRotation S g)) (NativeBank.basis fun _ => false)
        (fun w => x (siteToGlob S (sGadget S g w))) =
        run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false)
          (fun w => x (coreToGlob q (coreGadgetEmb q g w))) := by
    rw [ofOrdinary_siteRotation q g]
    congr 1
    funext w
    rcases w with _ | ⟨k, J⟩
    · rfl
    · simp only [sGadget, sV, siteToGlob, coreToGlob, coreGadgetEmb, globSplitEquiv, auxSplitEquiv,
        Function.Embedding.coeFn_mk, Function.Embedding.trans_apply]
      split_ifs <;> rfl
  have hdrop : (∀ d : DroppedAux S, x ((globSplitEquiv S).symm (.inr d)) = false) ↔
      (∀ (j : Fin (S.tDepth + 1)) (w : Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)),
        x (gChoi S j (.inr w)) = false) ∧
      (∀ (j : Fin (S.tDepth + 1)) (e : RowPorts S j), x (gPort S j e) = false) := by
    constructor
    · intro h
      exact ⟨fun j w => h (.inl ⟨j, w⟩), fun j e => h (.inr ⟨j, e⟩)⟩
    · rintro ⟨h1, h2⟩ (⟨j, w⟩ | ⟨j, e⟩)
      · exact h1 j w
      · exact h2 j e
  simp only [liftGlob, relabel, cleanInput, corePreparedKet, Relay.pendingAmp, Fin.zero_le,
    ite_true, Fin.val_zero, Nat.zero_le, true_implies, Function.comp_apply]
  have hchoiProd :
      (∏ j : Fin (S.tDepth + 1),
        run (Seed.Native.Spread.prepare (S.cliff j) (S.cliff_ok j))
          (NativeBank.basis fun _ => false) (fun w => x (gChoi S j w))) =
      prepGlobalPhase q *
        (if ∀ (j : Fin (S.tDepth + 1)) (w : Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)),
            x (gChoi S j (.inr w)) = false then
          ∏ j : Fin (S.tDepth + 1),
            Seed.Native.choiState (S.cliff j) (fun a => x (gChoi S j (.inl a)))
        else 0) := by
    simp_rw [hchoi, Finset.prod_mul_distrib]
    congr 1
    by_cases hc : ∀ (j : Fin (S.tDepth + 1)) (w : Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)),
        x (gChoi S j (.inr w)) = false
    · rw [ite_eq_left hc]
      exact Finset.prod_congr rfl fun j _ => ite_eq_left (hc j)
    · rw [ite_eq_right hc]
      push Not at hc
      obtain ⟨j₀, w₀, hw₀⟩ := hc
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (fun h => hw₀ (h w₀)))
  rw [hchoiProd]
  simp_rw [hgad]
  have hInv : (prepGlobalPhase q)⁻¹ * prepGlobalPhase q = 1 := inv_mul_cancel₀ (prepGlobalPhase_ne_zero q)
  by_cases hD : ∀ d : DroppedAux S, x ((globSplitEquiv S).symm (.inr d)) = false
  · obtain ⟨hCW, hRP⟩ := hdrop.mp hD
    rw [ite_eq_left hD, ite_eq_left hCW]
    have hSrcIff : (∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m),
        x ((globSplitEquiv S).symm (.inl (.inl (.inl (j, i))))) = false) ↔
        (∀ j : Fin (S.tDepth + 1), (∀ i, x (gSource S j i) = false) ∧ (∀ e, x (gPort S j e) = false)) := by
      constructor
      · intro h j; exact ⟨h j, hRP j⟩
      · intro h j i; exact (h j).1 i
    have hSrcEq : (if ∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m),
          x ((globSplitEquiv S).symm (.inl (.inl (.inl (j, i))))) = false then (1 : ℂ) else 0) =
        (if ∀ j : Fin (S.tDepth + 1), (∀ i, x (gSource S j i) = false) ∧ (∀ e, x (gPort S j e) = false)
          then 1 else 0) := by
      by_cases hs : ∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m),
          x ((globSplitEquiv S).symm (.inl (.inl (.inl (j, i))))) = false
      · rw [ite_eq_left hs, ite_eq_left (hSrcIff.mp hs)]
      · rw [ite_eq_right hs, ite_eq_right (mt hSrcIff.mpr hs)]
    rw [hSrcEq]
    have hChoiArg : ∀ j a, x ((globSplitEquiv (ofOrdinary q)).symm (.inl (coreChoiEmb q j a))) = x (gChoi S j (.inl a)) :=
      fun _ _ => rfl
    have hGadArg : ∀ g w, x ((globSplitEquiv (ofOrdinary q)).symm (.inl (coreGadgetEmb q g w))) =
        x (coreToGlob q (coreGadgetEmb q g w)) := fun _ _ => rfl
    have hDataArg : (fun r => x ((globSplitEquiv (ofOrdinary q)).symm (.inl (.inr (.inl r))))) =
        (fun r => x (gData S r)) := rfl
    simp_rw [hChoiArg, hGadArg]
    rw [hDataArg]
    linear_combination (∏ j : Fin (S.tDepth + 1), Seed.Native.choiState (S.cliff j) (fun a => x (gChoi S j (.inl a)))) *
      (∏ g : S.TSite, run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false)
        (fun w => x (coreToGlob q (coreGadgetEmb q g w)))) *
      (∏ _j : Fin (S.tDepth + 1), ∏ _i : Seed.Coord m, Slots.scale) *
      (if ∀ j : Fin (S.tDepth + 1), (∀ i, x (gSource S j i) = false) ∧ (∀ e, x (gPort S j e) = false) then 1 else 0) *
      ψ (fun r => x (gData S r)) * hInv.symm
  · rw [ite_eq_right hD]
    have hneg : ¬ (∀ (j : Fin (S.tDepth + 1)) (w : Seed.Native.Spread.ChoiWork (S.cliff j) (S.cliff_ok j)),
        x (gChoi S j (.inr w)) = false) ∨
        ¬ (∀ (j : Fin (S.tDepth + 1)) (e : RowPorts S j), x (gPort S j e) = false) := by
      by_contra h; push Not at h; exact hD (hdrop.mpr h)
    rcases hneg with hCW | hRP
    · rw [ite_eq_right hCW]; ring
    · have hS : ¬ (∀ j : Fin (S.tDepth + 1), (∀ i, x (gSource S j i) = false) ∧ (∀ e, x (gPort S j e) = false)) := by
        intro h; exact hRP (fun j e => (h j).2 e)
      rw [ite_eq_right hS]; ring

/-- Running a single renamed program `p.map (Layer.rename e)` on a product ket that factors
as `|0⟩` on the range of `e` replaces that factor with `run p |0⟩`. -/
private theorem run_rename_factor {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (e : A ↪ B) (p : Program A) (F : Ket B)
    (hF : ∀ x y : B → Bool, (∀ w, w ∉ Set.range e → x w = y w) → F x = F y) :
    run (p.map (Layer.rename e)) (fun x => F x * NativeBank.basis (fun _ : A => false) (x ∘ e)) =
      fun x => F x * run p (NativeBank.basis fun _ : A => false) (x ∘ e) := by
  classical
  funext y
  rw [← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg_apply]
  have hglue (x : A → Bool) : F (Manuscript.Pair.glue e x y) = F y :=
    hF _ _ fun w hw => Manuscript.Pair.glue_out e x y w hw
  have hcomp (x : A → Bool) : (Manuscript.Pair.glue e x y) ∘ e = x := by
    funext a; exact Manuscript.Pair.glue_e e x y a
  have hfn : (fun x : A → Bool => F (Manuscript.Pair.glue e x y) *
      NativeBank.basis (fun _ : A => false) ((Manuscript.Pair.glue e x y) ∘ e)) =
      (F y) • NativeBank.basis (fun _ : A => false) := by
    funext x; simp only [hglue, hcomp, Pi.smul_apply, smul_eq_mul]
  rw [hfn, Manuscript.Relay.run_smul, Pi.smul_apply, smul_eq_mul]

/-- Folding a list of disjoint renamed programs on an initial zero-initialized ket multiplies in
their prepared factors one by one. -/
private theorem foldl_prepare_factors {I A B : Type} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B]
    (is : List I) (nd : is.Nodup) (place : I → A ↪ B)
    (hdisj : ∀ i j, i ≠ j → ∀ a b, place i a ≠ place j b)
    (p : I → Program A) (R : Ket B)
    (hR : ∀ i ∈ is, ∀ x y : B → Bool, (∀ w, w ∉ Set.range (place i) → x w = y w) → R x = R y) :
    is.foldl (fun φ i => run ((p i).map (Layer.rename (place i))) φ)
      (fun x => R x * (is.map fun i => NativeBank.basis (fun _ : A => false) (x ∘ place i)).prod) =
      fun x => R x * (is.map fun i => run (p i) (NativeBank.basis fun _ : A => false) (x ∘ place i)).prod := by
  induction is generalizing R with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    let R₁ : Ket B := fun x => R x * (is.map fun j => NativeBank.basis (fun _ : A => false) (x ∘ place j)).prod
    have hR₁ : ∀ x y : B → Bool, (∀ w, w ∉ Set.range (place i) → x w = y w) → R₁ x = R₁ y := by
      intro x y hxy
      dsimp only [R₁]
      rw [hR i List.mem_cons_self x y hxy]
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      congr 1
      funext a
      exact hxy (place j a) fun ⟨b, hb⟩ => hdisj i j (fun eq => nd.1 (eq ▸ hj)) b a hb
    have hstep1 : (fun x => R x * (NativeBank.basis (fun _ => false) (x ∘ place i) *
        (is.map fun j => NativeBank.basis (fun _ => false) (x ∘ place j)).prod)) =
        (fun x => R₁ x * NativeBank.basis (fun _ => false) (x ∘ place i)) := by
      funext x; dsimp only [R₁]; ring
    rw [hstep1, run_rename_factor (place i) (p i) R₁ hR₁]
    let R₂ : Ket B := fun x => R x * run (p i) (NativeBank.basis fun _ => false) (x ∘ place i)
    have hR₂ : ∀ j ∈ is, ∀ x y : B → Bool, (∀ w, w ∉ Set.range (place j) → x w = y w) → R₂ x = R₂ y := by
      intro j hj x y hxy
      dsimp only [R₂]
      rw [hR j (List.mem_cons_of_mem _ hj) x y hxy]
      congr 1
      congr 1
      funext a
      exact hxy (place i a) fun ⟨b, hb⟩ => hdisj j i (fun eq => nd.1 (eq.symm ▸ hj)) b a hb
    have hstep2 : (fun x => R₁ x * run (p i) (NativeBank.basis fun _ => false) (x ∘ place i)) =
        (fun x => R₂ x * (is.map fun j => NativeBank.basis (fun _ => false) (x ∘ place j)).prod) := by
      funext x; dsimp only [R₁, R₂]; ring
    rw [hstep2, ih nd.2 R₂ hR₂]
    funext x; dsimp only [R₂]; ring

/-- Stage 0 on `CoreGlob`: `corePrepProg` prepares `corePreparedKet q ψ` from `ψ ⊗ |0⟩`. -/
theorem stage0_core (ψ : Ket (Fin m)) :
    let init : Ket (CoreGlob (ofOrdinary q)) := fun x =>
      ψ (fun r => x (.inr (.inl r))) *
        (if (∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (a : Seed.Native.Register m), x (coreChoiEmb q j a) = false) ∧
            (∀ (g : (ofOrdinary q).TSite) (w : Relay.GW), x (coreGadgetEmb q g w) = false) ∧
            (∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inr (.inl (j, i)))) = false) ∧
            (∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inl (j, i))) = false)
          then 1 else 0)
    run (corePrepProg q) init = corePreparedKet q ψ := by
  intro init
  let S := ofOrdinary q
  let indSrc (x : CoreGlob S → Bool) : ℂ :=
    if ∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m), x (.inl (.inl (j, i))) = false then 1 else 0
  let pChoi0 (x : CoreGlob S → Bool) : ℂ :=
    ((List.finRange (S.tDepth + 1)).map fun j =>
      NativeBank.basis (fun _ : Seed.Native.Register m => false) (x ∘ coreChoiEmb q j)).prod
  let pGad0 (x : CoreGlob S → Bool) : ℂ :=
    ((Finset.univ.toList : List S.TSite).map fun g =>
      NativeBank.basis (fun _ : Relay.GW => false) (x ∘ coreGadgetEmb q g)).prod
  let pWrt0 (x : CoreGlob S → Bool) : ℂ :=
    ((Finset.univ.toList : List (Fin (S.tDepth + 1) × Seed.Coord m)).map fun ji =>
      NativeBank.basis (fun _ : Unit => false) (x ∘ coreWriteEmb q ji)).prod
  have hprod_basis {I A : Type} [DecidableEq I] [Fintype I] [Fintype A]
      (ls : List I) (hnd : ls.Nodup) (hall : ∀ i : I, i ∈ ls) (f : I → A → Bool) :
      (ls.map fun i => NativeBank.basis (fun _ : A => false) (f i)).prod =
        if ∀ i a, f i a = false then 1 else 0 := by
    by_cases h : ∀ i a, f i a = false
    · rw [ite_eq_left h]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      have hfi : f i = fun _ => false := funext (h i)
      simp [NativeBank.basis, hfi]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, a, hia⟩ := h
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨i, hall i, ?_⟩
      have hne : f i ≠ fun _ => false := fun eq => by simp [eq] at hia
      simp [NativeBank.basis, hne]
  have hinit : init = fun x =>
      (ψ (fun r => x (.inr (.inl r))) * pGad0 x * pWrt0 x * indSrc x) * pChoi0 x := by
    funext x
    have hC := hprod_basis (List.finRange (S.tDepth + 1)) (List.nodup_finRange _) List.mem_finRange
      (fun j (a : Seed.Native.Register m) => x (coreChoiEmb q j a))
    have hG := hprod_basis (Finset.univ.toList : List S.TSite) (Finset.nodup_toList _)
      (fun g => Finset.mem_toList.mpr (Finset.mem_univ g)) (fun g (w : Relay.GW) => x (coreGadgetEmb q g w))
    have hW := hprod_basis (Finset.univ.toList : List (Fin (S.tDepth + 1) × Seed.Coord m))
      (Finset.nodup_toList _) (fun ji => Finset.mem_toList.mpr (Finset.mem_univ ji))
      (fun ji (u : Unit) => x (coreWriteEmb q ji u))
    have hW' : pWrt0 x = if ∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m),
        x (.inl (.inr (.inl (j, i)))) = false then 1 else 0 := by
      have hW0 : pWrt0 x = if ∀ (ji : Fin (S.tDepth + 1) × Seed.Coord m) (u : Unit),
          x (coreWriteEmb q ji u) = false then 1 else 0 := hW
      rw [hW0]
      have hiff : (∀ (ji : Fin (S.tDepth + 1) × Seed.Coord m) (u : Unit), x (coreWriteEmb q ji u) = false) ↔
          (∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inr (.inl (j, i)))) = false) :=
        ⟨fun h j i => h (j, i) (), fun h ⟨j, i⟩ _ => h j i⟩
      by_cases hp : ∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inr (.inl (j, i)))) = false
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
    change init x = (ψ (fun r => x (.inr (.inl r))) * pGad0 x * pWrt0 x * indSrc x) * pChoi0 x
    rw [show pChoi0 x = _ from hC, show pGad0 x = _ from hG, hW']
    dsimp only [init, indSrc, S]
    by_cases c1 : ∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (a : Seed.Native.Register m), x (coreChoiEmb q j a) = false <;>
    by_cases c2 : ∀ (g : (ofOrdinary q).TSite) (w : Relay.GW), x (coreGadgetEmb q g w) = false <;>
    by_cases c3 : ∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inr (.inl (j, i)))) = false <;>
    by_cases c4 : ∀ (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m), x (.inl (.inl (j, i))) = false <;>
    simp only [c1, c2, c3, c4, implies_true, ite_true, ite_false, true_and, false_and, and_true, and_false, mul_one, mul_zero, zero_mul]
  have h1 : run (coreChoiPrepProg q) init = fun x =>
      (ψ (fun r => x (.inr (.inl r))) *
        ((List.finRange (S.tDepth + 1)).map fun j =>
          Seed.Native.choiState (S.cliff j) (x ∘ coreChoiEmb q j)).prod *
        pWrt0 x * indSrc x) * pGad0 x := by
    rw [hinit, coreChoiPrepProg,
      run_familyLayers (List.finRange ((ofOrdinary q).tDepth + 1)) (List.nodup_finRange _)
        (coreChoiEmb q) (coreChoiEmb_disj q) 3
        (fun j : Fin ((ofOrdinary q).tDepth + 1) =>
          directChoiProg (stageCliffordLayer q (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q)))))
        (fun _ _ => directChoiProg_length _)]
    rw [foldl_prepare_factors _ (List.nodup_finRange _) (coreChoiEmb q) (coreChoiEmb_disj q) _ _
      (fun j _ x y hxy => by
        have hdata : (fun r => x (.inr (.inl r))) = (fun r => y (.inr (.inl r))) :=
          funext fun r => hxy _ fun ⟨_, h⟩ => by cases h
        have hgad : pGad0 x = pGad0 y := by
          apply congrArg List.prod; apply List.map_congr_left; intro g _; congr 1; funext w
          exact hxy _ fun ⟨_, h⟩ => by rcases w with _ | ⟨k, J⟩ <;> simp [coreGadgetEmb, coreChoiEmb] at h; split_ifs at h <;> cases h
        have hwrt : pWrt0 x = pWrt0 y := by
          apply congrArg List.prod; apply List.map_congr_left; intro ji _; congr 1; funext _
          exact hxy _ fun ⟨_, h⟩ => by cases h
        have hsrc : indSrc x = indSrc y := by
          dsimp only [indSrc]; congr 1; apply propext
          exact forall_congr' fun k => forall_congr' fun i => by rw [hxy _ fun ⟨_, h⟩ => by cases h]
        rw [hdata, hgad, hwrt, hsrc])]
    funext x
    have hch : ∀ j : Fin (S.tDepth + 1),
        run (directChoiProg (stageCliffordLayer q (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q)))))
          (NativeBank.basis fun _ => false) (x ∘ coreChoiEmb q j) =
        Seed.Native.choiState (S.cliff j) (x ∘ coreChoiEmb q j) := fun j =>
      congrFun (directChoiProg_prepare q j) _
    simp_rw [hch]
    ring
  have hGadLen : (Relay.gadgetPrep .T).length = 31 := by
    have hq : Relay.q0Prog.length = 24 := by
      simp [Relay.q0Prog, List.length_flatMap]; rfl
    simp [Relay.gadgetPrep, Relay.tChoiProg, Relay.b2Prog, serial, TGadget.sDagger, RailSwap.hLayer, hq]
  have h2 : run (coreGadgetPrepProg q) (run (coreChoiPrepProg q) init) = fun x =>
      (ψ (fun r => x (.inr (.inl r))) *
        ((List.finRange (S.tDepth + 1)).map fun j =>
          Seed.Native.choiState (S.cliff j) (x ∘ coreChoiEmb q j)).prod *
        ((Finset.univ.toList : List S.TSite).map fun g =>
          run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false) (x ∘ coreGadgetEmb q g)).prod *
        indSrc x) * pWrt0 x := by
    rw [h1, coreGadgetPrepProg,
      run_familyLayers (Finset.univ.toList : List (ofOrdinary q).TSite) (Finset.nodup_toList _)
        (coreGadgetEmb q) (coreGadgetEmb_disj q) 31 (fun _ => Relay.gadgetPrep .T)
        (fun _ _ => hGadLen)]
    rw [foldl_prepare_factors _ (Finset.nodup_toList _) (coreGadgetEmb q) (coreGadgetEmb_disj q) _ _
      (fun g _ x y hxy => by
        have hdata : (fun r => x (.inr (.inl r))) = (fun r => y (.inr (.inl r))) :=
          funext fun r => hxy _ fun ⟨w, h⟩ => by rcases w with _ | ⟨k, J⟩ <;> simp [coreGadgetEmb] at h; split_ifs at h <;> cases h
        have hchoi : ∀ j, x ∘ coreChoiEmb q j = y ∘ coreChoiEmb q j := fun j =>
          funext fun a => hxy _ fun ⟨w, h⟩ => by rcases w with _ | ⟨k, J⟩ <;> simp [coreGadgetEmb, coreChoiEmb] at h; split_ifs at h <;> cases h
        have hwrt : pWrt0 x = pWrt0 y := by
          apply congrArg List.prod; apply List.map_congr_left; intro ji _; congr 1; funext _
          exact hxy _ fun ⟨w, h⟩ => by rcases w with _ | ⟨k, J⟩ <;> simp [coreGadgetEmb, coreWriteEmb] at h; split_ifs at h <;> cases h
        have hsrc : indSrc x = indSrc y := by
          dsimp only [indSrc]; congr 1; apply propext
          exact forall_congr' fun k => forall_congr' fun i => by
            rw [hxy _ fun ⟨w, h⟩ => by rcases w with _ | ⟨k', J⟩ <;> simp [coreGadgetEmb] at h; split_ifs at h <;> cases h]
        simp_rw [hdata, hchoi, hwrt, hsrc])]
    funext x; ring
  rw [corePrepProg, run_append, run_append, h2, coreWriteHProg,
    run_familyLayers (Finset.univ.toList : List (Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m))
      (Finset.nodup_toList _) (coreWriteEmb q) (coreWriteEmb_disj q) 1
      (fun _ => [⟨[Gate.H ()], by simp⟩]) (fun _ _ => rfl)]
  rw [foldl_prepare_factors _ (Finset.nodup_toList _) (coreWriteEmb q) (coreWriteEmb_disj q) _ _
    (fun ji _ x y hxy => by
      have hdata : (fun r => x (.inr (.inl r))) = (fun r => y (.inr (.inl r))) :=
        funext fun r => hxy _ fun ⟨_, h⟩ => by cases h
      have hchoi : ∀ j, x ∘ coreChoiEmb q j = y ∘ coreChoiEmb q j := fun j =>
        funext fun a => hxy _ fun ⟨_, h⟩ => by cases h
      have hgad : ∀ g, x ∘ coreGadgetEmb q g = y ∘ coreGadgetEmb q g := fun g =>
        funext fun w => hxy _ fun ⟨_, h⟩ => by rcases w with _ | ⟨k, J⟩ <;> simp [coreGadgetEmb, coreWriteEmb] at h; split_ifs at h <;> cases h
      have hsrc : indSrc x = indSrc y := by
        dsimp only [indSrc]; congr 1; apply propext
        exact forall_congr' fun k => forall_congr' fun i => by rw [hxy _ fun ⟨_, h⟩ => by cases h]
      simp_rw [hdata, hchoi, hgad, hsrc])]
  funext x
  have hP1 : ((List.finRange (S.tDepth + 1)).map fun j =>
      Seed.Native.choiState (S.cliff j) (x ∘ coreChoiEmb q j)).prod =
      ∏ j : Fin (S.tDepth + 1), Seed.Native.choiState (S.cliff j) (fun a => x (coreChoiEmb q j a)) := by
    rw [← Fin.prod_univ_def]; rfl
  have hP2 : ((Finset.univ.toList : List S.TSite).map fun g =>
      run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false) (x ∘ coreGadgetEmb q g)).prod =
      ∏ g : S.TSite, run (Relay.gadgetPrep .T) (NativeBank.basis fun _ => false) (fun w => x (coreGadgetEmb q g w)) := by
    rw [Finset.prod_map_toList]; rfl
  have hP3 : ((Finset.univ.toList : List (Fin (S.tDepth + 1) × Seed.Coord m)).map fun ji =>
      run [⟨[Gate.H ()], by simp⟩] (NativeBank.basis fun _ => false) (x ∘ coreWriteEmb q ji)).prod =
      ∏ _j : Fin (S.tDepth + 1), ∏ _i : Seed.Coord m, Slots.scale := by
    rw [Finset.prod_map_toList, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => Relay.run_H_unit _
  rw [hP1, hP2, hP3]
  unfold corePreparedKet indSrc
  ring

/-- Stage 0 on `Fin (gridWidth m q.length)`: `gridPrepProg` prepares `liftGrid (corePreparedKet ψ)`. -/
theorem stage0_grid (ψ : Ket (Fin m)) :
    run (gridPrepProg q) (cleanPrefix (data_le_gridWidth m q.length) ψ) =
      liftGrid q (corePreparedKet q ψ) := by
  let S := ofOrdinary q
  let init : Ket (CoreGlob S) := fun x =>
    ψ (fun r => x (.inr (.inl r))) *
      (if (∀ (j : Fin (S.tDepth + 1)) (a : Seed.Native.Register m), x (coreChoiEmb q j a) = false) ∧
          (∀ (g : S.TSite) (w : Relay.GW), x (coreGadgetEmb q g w) = false) ∧
          (∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m), x (.inl (.inr (.inl (j, i)))) = false) ∧
          (∀ (j : Fin (S.tDepth + 1)) (i : Seed.Coord m), x (.inl (.inl (j, i))) = false)
        then 1 else 0)
  have hcover (c : CoreGlob S) :
      (∃ r, c = .inr (.inl r)) ∨ (∃ j a, c = coreChoiEmb q j a) ∨
      (∃ g w, c = coreGadgetEmb q g w) ∨ (∃ j i, c = .inl (.inr (.inl (j, i)))) ∨
      (∃ j i, c = .inl (.inl (j, i))) := by
    rcases c with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, col, rail⟩) | r | (⟨j, a⟩ | g | ⟨g, rail⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl⟩)))
    · refine Or.inr (Or.inr (Or.inl ⟨g, some (col.castSucc, if rail then .B else .A), ?_⟩))
      cases rail <;> simp [coreGadgetEmb, railBit, col.isLt]
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr (Or.inl ⟨j, a, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, none, rfl⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨g, some (4, if rail then .B else .A), ?_⟩))
      cases rail <;> simp [coreGadgetEmb, railBit]
  have hclean : cleanPrefix (data_le_gridWidth m q.length) ψ = liftGrid q init := by
    funext x
    simp only [cleanPrefix, liftGrid, relabel, cleanInput, init, Function.comp_apply]
    have hiff : (∀ j : Fin (gridWidth m q.length), m ≤ j.val → x j = false) ↔
        ((∀ u : UnusedGrid q, x (gridDecomp q (.inr u)) = false) ∧
         (∀ j a, x (coreToGrid q (coreChoiEmb q j a)) = false) ∧
         (∀ g w, x (coreToGrid q (coreGadgetEmb q g w)) = false) ∧
         (∀ j i, x (coreToGrid q (.inl (.inr (.inl (j, i))))) = false) ∧
         (∀ j i, x (coreToGrid q (.inl (.inl (j, i)))) = false)) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro u; apply h
          by_contra hlt; push Not at hlt
          exact u.property (.inr (.inl ⟨u.val.val, hlt⟩)) (Fin.ext rfl)
        · intro j a; apply h
          rcases a with r | r <;> simp [coreToGrid, coreToGridFun, coreChoiEmb, choiInWire,
            choiOutWire, offChoiIn, offChoiOut] <;> omega
        · intro g w; apply h
          rcases w with _ | ⟨k, J⟩
          · simp [coreToGrid, coreToGridFun, coreGadgetEmb, tInWire, offTIn]; omega
          · simp only [coreGadgetEmb, Function.Embedding.coeFn_mk]
            split_ifs <;> simp [coreToGrid, coreToGridFun, chainWireToGrid, gadgetWire, offGadget] <;> omega
        · intro j i; apply h
          simp [coreToGrid, coreToGridFun, chainWireToGrid, writeWire, offWrite]; omega
        · intro j i; apply h
          simp [coreToGrid, coreToGridFun, chainWireToGrid, sourceWire, offSource]; omega
      · rintro ⟨hU, hC, hG, hW, hS⟩ j hj
        obtain ⟨c | u, rfl⟩ := (gridDecomp q).surjective j
        · rcases hcover c with ⟨r, rfl⟩ | ⟨k, a, rfl⟩ | ⟨g, w, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩
          · exfalso; have := r.isLt; simp [gridDecomp, coreToGrid, coreToGridFun, dataWire] at hj; omega
          · exact hC k a
          · exact hG g w
          · exact hW k i
          · exact hS k i
        · exact hU u
    by_cases hAll : ∀ a : Fin (gridWidth m q.length - m),
        x (writePrefixLayout m (gridWidth m q.length) (data_le_gridWidth m q.length) (.inr a)) = false
    · have hAll' := (TerminalMergeReceiver.writePrefixClean_iff
          (data_le_gridWidth m q.length) x).mp hAll
      obtain ⟨hU, hC, hG, hW, hS⟩ := hiff.mp hAll'
      rw [ite_eq_left hAll, ite_eq_left hU, ite_eq_left ⟨hC, hG, hW, hS⟩, mul_one]
      congr 1
    · rw [ite_eq_right hAll]
      have hNotAll : ¬ ∀ j : Fin (gridWidth m q.length), m ≤ j.val → x j = false :=
        fun h => hAll ((TerminalMergeReceiver.writePrefixClean_iff
          (data_le_gridWidth m q.length) x).mpr h)
      by_cases hU : ∀ u : UnusedGrid q, x (gridDecomp q (.inr u)) = false
      · rw [ite_eq_left hU]
        simp only [gridDecomp_inl]
        have hneg : ¬ ((∀ j a, x (coreToGrid q (coreChoiEmb q j a)) = false) ∧
            (∀ g w, x (coreToGrid q (coreGadgetEmb q g w)) = false) ∧
            (∀ j i, x (coreToGrid q (.inl (.inr (.inl (j, i))))) = false) ∧
            (∀ j i, x (coreToGrid q (.inl (.inl (j, i)))) = false)) := fun h => hNotAll (hiff.mpr ⟨hU, h⟩)
        rw [ite_eq_right hneg, mul_zero]
      · rw [ite_eq_right hU]
  rw [hclean, gridPrepProg, liftGrid_run, stage0_core]

private theorem spatial_placed_eq_rename {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : Program A) :
    Seed.Native.Spatial.placed e p = p.map (Layer.rename e) := by
  classical
  unfold Seed.Native.Spatial.placed
  rw [Manuscript.Pair.parallel_nil_eq, Manuscript.Pair.map_rename_rename]
  congr 1

/-- Stage 1 on `Glob`: `Relay.bellAll` matches `coreBellProg` via `liftGlob`. -/
theorem stage1_glob (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (Relay.bellAll (ofOrdinary q)) (liftGlob q Φ) = liftGlob q (run (coreBellProg q) Φ) := by
  let S := ofOrdinary q
  rw [← liftGlob_run, Relay.bellAll,
    Relay.family_perm _ _ _ _ _ (Finset.univ.toList : List (BellJob S)) (List.Perm.refl _)]
  have h1 : ((coreBellProg q).map (Layer.rename (coreToGlob q))) =
      (List.finRange 2).map fun c =>
        familyLayer (Finset.univ.toList : List (BellJob S)) (Finset.nodup_toList _)
          (fun p => (coreBellEmb q p).trans (coreToGlob q))
          (fun p₁ p₂ hne b₁ b₂ h => by
            have := (coreToGlob q).injective h
            have h' : (⟨p₁.1, Relay.pairBit (ofOrdinary q) p₁.2 b₁⟩ :
                Σ j : Fin ((ofOrdinary q).tDepth + 1), StageBit (ofOrdinary q) j) =
                ⟨p₂.1, Relay.pairBit (ofOrdinary q) p₂.2 b₂⟩ :=
              coreBitWire_injective q this
            obtain ⟨hj, hpb⟩ := Sigma.mk.inj_iff.mp h'
            rcases p₁ with ⟨j₁, r₁⟩; rcases p₂ with ⟨j₂, r₂⟩
            dsimp only at hj hpb; subst hj
            have h'' := Relay.pairBit_injective (ofOrdinary q) (a₁ := (r₁, b₁)) (a₂ := (r₂, b₂))
              (eq_of_heq hpb)
            exact hne (by rw [(Prod.mk.inj h'').1]))
          (fun _ => Relay.bellProg.getD c.val idle) := by
    simp only [coreBellProg, List.map_map]
    apply List.map_congr_left; intro c _
    apply layer_eq_of_gates
    simp only [Layer.rename, familyLayer, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro p _
    apply List.map_congr_left; intro g _
    exact Manuscript.Pair.gate_rename_rename (coreBellEmb q p) (coreToGlob q) g
  have h2 : run ((coreBellProg q).map (Layer.rename (coreToGlob q))) (liftGlob q Φ) =
      (Finset.univ.toList : List (BellJob S)).foldl
        (fun φ p => run (Relay.bellProg.map (Layer.rename ((coreBellEmb q p).trans (coreToGlob q)))) φ)
        (liftGlob q Φ) := by
    rw [h1, run_familyLayers _ _ _ _ 2 (fun _ => Relay.bellProg) (fun _ _ => rfl)]
  rw [h2]
  have hemb (p : BellJob (ofOrdinary q)) : Relay.member (fun _ : BellJob (ofOrdinary q) => Bool) (Relay.bellPlace (ofOrdinary q)) p =
      (coreBellEmb q p).trans (coreToGlob q) := by
    ext b; exact (coreToGlob_coreBitWire q p.1 (Relay.pairBit (ofOrdinary q) p.2 b)).symm
  dsimp only [S]
  congr 1; funext φ p
  rw [hemb p, spatial_placed_eq_rename]

/-- Stage 4 on `Glob`: `Relay.afterGlob` matches `coreAfterProg` via `liftGlob`. -/
theorem stage4_glob (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (Relay.afterGlob (ofOrdinary q)) (liftGlob q Φ) = liftGlob q (run (coreAfterProg q) Φ) := by
  let S := ofOrdinary q
  rw [← liftGlob_run, Relay.afterGlob,
    Relay.family_perm _ _ _ _ _ (List.finRange m)
      ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).mpr (fun _ => by simp))]
  have h1 : ((coreAfterProg q).map (Layer.rename (coreToGlob q))) =
      (List.finRange 7).map fun c =>
        familyLayer (List.finRange m) (List.nodup_finRange m)
          (fun r => (coreAfterEmb q r).trans (coreToGlob q))
          (fun r₁ r₂ hne a b h => by
            have := (coreToGlob q).injective h
            fin_cases a <;> fin_cases b <;> simp [coreAfterEmb] at this <;> exact hne this)
          (fun _ => Relay.afterMember.getD c.val idle) := by
    simp only [coreAfterProg, List.map_map]
    apply List.map_congr_left; intro c _
    apply layer_eq_of_gates
    simp only [Layer.rename, familyLayer, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro r _
    apply List.map_congr_left; intro g _
    exact Manuscript.Pair.gate_rename_rename (coreAfterEmb q r) (coreToGlob q) g
  have h2 : run ((coreAfterProg q).map (Layer.rename (coreToGlob q))) (liftGlob q Φ) =
      (List.finRange m).foldl
        (fun φ r => run (Relay.afterMember.map (Layer.rename ((coreAfterEmb q r).trans (coreToGlob q)))) φ)
        (liftGlob q Φ) := by
    rw [h1, run_familyLayers _ _ _ _ 7 (fun _ => Relay.afterMember) (fun _ _ => rfl)]
  rw [h2]
  congr 1

/-- Classical shift-parity map on `CoreGlob (ofOrdinary q)` matching `Relay.rowsAll`. -/
def coreRowsWord (x : CoreGlob (ofOrdinary q) → Bool) : CoreGlob (ofOrdinary q) → Bool
  | .inl (.inl (j, i)) =>
      xor (x (.inl (.inl (j, i))))
        (LinearWriteFast.rowValues (Relay.stageRows (ofOrdinary q) j)
          (fun b => x (coreBitWire q j b)) i)
  | w => x w

/-- Stage 2 on `Glob`: `Relay.rowsAll` acts as `coreRowsWord` on `liftGlob`. -/
theorem stage2_glob (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (Relay.rowsAll (ofOrdinary q)) (liftGlob q Φ) = liftGlob q (Φ ∘ coreRowsWord q) := by
  let S := ofOrdinary q
  have hrelayGlueOut {A B : Type} [DecidableEq A] [DecidableEq B]
      (e : A ↪ B) (y : B → Bool) (a : A → Bool) (b : B) (hb : b ∉ Set.range e) :
      Relay.glue e y a b = y b := by
    classical
    obtain ⟨u | o, rfl⟩ := (Seed.Native.Spatial.complete e).surjective b
    · exact absurd ⟨u, by simp [Seed.Native.Spatial.complete]⟩ hb
    · simp [Relay.glue, Seed.Native.Spatial.complete]
  rw [Relay.rowsAll_seq]
  have hstep (k : ℕ) (hk : k ≤ S.tDepth + 1) :
      ((List.finRange (S.tDepth + 1)).take k).foldl (fun φ j => run (Relay.rowsStage S j) φ) (liftGlob q Φ) =
        liftGlob q (fun x => Φ fun w => match w with
          | .inl (.inl (j, i)) =>
              if j.val < k then
                xor (x (.inl (.inl (j, i))))
                  (LinearWriteFast.rowValues (Relay.stageRows S j) (fun b => x (coreBitWire q j b)) i)
              else x (.inl (.inl (j, i)))
          | w => x w) := by
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.not_lt_zero, ite_false]
      congr 1; funext x; congr 1; funext w
      rcases w with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, c, b⟩) | r | ca <;> rfl
    | succ k ih =>
      have hk' : k < S.tDepth + 1 := by omega
      let j₀ : Fin (S.tDepth + 1) := ⟨k, hk'⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk']), List.getElem_finRange,
        Fin.cast_mk, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      let Ψ : Ket (CoreGlob S) := fun x => Φ fun w => match w with
        | .inl (.inl (j, i)) =>
            if j.val < k then
              xor (x (.inl (.inl (j, i))))
                (LinearWriteFast.rowValues (Relay.stageRows S j) (fun b => x (coreBitWire q j b)) i)
            else x (.inl (.inl (j, i)))
        | w => x w
      funext y
      change run (Relay.rowsStage S j₀) (liftGlob q Ψ) y = _
      rw [Relay.rowsStage_apply S j₀ (liftGlob q Ψ) (fun z ⟨e, he⟩ => by
        simp only [liftGlob, relabel, cleanInput, Function.comp_def]
        have hne : ¬ ∀ d : DroppedAux S, z ((globSplitEquiv S).symm (.inr d)) = false := fun h => by
          have := h (.inr ⟨j₀, e⟩); simp [gPort, sPort, siteToGlob, globSplitEquiv, auxSplitEquiv] at he this
          rw [this] at he; cases he
        rw [ite_eq_right hne])]
      simp only [liftGlob, relabel, cleanInput, Function.comp_def]
      let newSrc : Seed.Coord m → Bool := fun i =>
        xor (y (gSource S j₀ i))
          (LinearWriteFast.rowValues (Relay.stageRows S j₀) (fun b => y (bitWire S j₀ b)) i)
      have hglueDrop (d : DroppedAux S) :
          Relay.glue (Relay.srcEmb S j₀) y newSrc ((globSplitEquiv S).symm (.inr d)) =
            y ((globSplitEquiv S).symm (.inr d)) := by
        apply hrelayGlueOut
        rintro ⟨i, hi⟩
        rcases d with ⟨j', w⟩ | ⟨j', e⟩ <;> simp [Relay.srcEmb, gSource, sSource, siteToGlob, globSplitEquiv, auxSplitEquiv] at hi
      by_cases hD : ∀ d : DroppedAux S, y ((globSplitEquiv S).symm (.inr d)) = false
      · have hP : ∀ e, y (gPort S j₀ e) = false := fun e => hD (.inr ⟨j₀, e⟩)
        rw [ite_eq_left hP, ite_eq_left hD, ite_eq_left (fun d => by rw [hglueDrop d]; exact hD d)]
        dsimp only [Ψ]
        congr 1; funext w
        have hglueBit (j : Fin (S.tDepth + 1)) (b : StageBit S j) :
            Relay.glue (Relay.srcEmb S j₀) y newSrc
              ((globSplitEquiv S).symm (.inl (coreBitWire q j b))) =
            y ((globSplitEquiv S).symm (.inl (coreBitWire q j b))) := by
          apply hrelayGlueOut
          rintro ⟨i, hi⟩
          have hb := coreToGlob_coreBitWire q j b
          change (globSplitEquiv S).symm (.inl (coreBitWire q j b)) = bitWire S j b at hb
          rw [hb] at hi
          exact Relay.bitWire_ne_source S j b j₀ i hi.symm
        have hglueOther (w' : CoreGlob S) (hne : ∀ i, w' ≠ .inl (.inl (j₀, i))) :
            Relay.glue (Relay.srcEmb S j₀) y newSrc
              ((globSplitEquiv S).symm (.inl w')) = y ((globSplitEquiv S).symm (.inl w')) := by
          apply hrelayGlueOut
          rintro ⟨i, hi⟩
          have hsrc : Relay.srcEmb S j₀ i = (globSplitEquiv S).symm (.inl (.inl (.inl (j₀, i)))) := rfl
          rw [hsrc] at hi
          exact hne i (Sum.inl.inj ((globSplitEquiv S).symm.injective hi.symm))
        rcases w with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, c, b⟩) | r | ca
        · dsimp only
          by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            have hne : j ≠ j₀ := fun eq => by
              have hval := congrArg Fin.val eq; dsimp only [j₀] at hval; omega
            rw [ite_eq_left hlt, ite_eq_left hlt',
              hglueOther (.inl (.inl (j, i))) (fun _ eq => hne (by cases eq; rfl))]
            congr 1; congr 1; funext b; exact hglueBit j b
          · by_cases heq : j.val = k
            · have hjeq : j = j₀ := Fin.ext heq
              subst hjeq
              rw [ite_eq_right hlt, ite_eq_left (by dsimp only [j₀]; omega : j₀.val < k + 1)]
              have hsrc : (globSplitEquiv S).symm (.inl (.inl (.inl (j₀, i)))) = Relay.srcEmb S j₀ i := rfl
              rw [hsrc, Relay.glue_apply]
              congr 1; congr 1; funext b
              exact congrArg y (coreToGlob_coreBitWire q j₀ b).symm
            · have hnot' : ¬ j.val < k + 1 := by omega
              have hne : j ≠ j₀ := fun eq => by
                have hval := congrArg Fin.val eq; dsimp only [j₀] at hval; omega
              rw [ite_eq_right hlt, ite_eq_right hnot',
                hglueOther (.inl (.inl (j, i))) (fun _ eq => hne (by cases eq; rfl))]
        · exact hglueOther _ (fun _ h => by cases h)
        · exact hglueOther _ (fun _ h => by cases h)
        · exact hglueOther _ (fun _ h => by cases h)
        · exact hglueOther _ (fun _ h => by cases h)
      · rw [ite_eq_right hD]
        by_cases hP : ∀ e, y (gPort S j₀ e) = false
        · rw [ite_eq_left hP, ite_eq_right (fun h => hD fun d => by rw [← hglueDrop d]; exact h d)]
        · rw [ite_eq_right hP]
  have hfull := hstep (S.tDepth + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull]
  congr 1; funext x; congr 1; funext w
  rcases w with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, c, b⟩) | r | ca
  · have hle : j.val < S.tDepth + 1 := j.isLt
    simp only [coreRowsWord, ite_eq_left hle]; rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem parity_nodup_eq_bodd {A : Type} [DecidableEq A] [Fintype A]
    (L : List A) (hnd : L.Nodup) (f : A → Bool) :
    Junction.parity (L.map f) = Nat.bodd (∑ a : A, (decide (a ∈ L) && f a).toNat) := by
  induction L with
  | nil => simp [Junction.parity]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Junction.parity, List.foldr_cons]
    change xor (f a) (Junction.parity (L.map f)) = _
    rw [ih hnd.2]
    have hsplit : (∑ x : A, (decide (x ∈ a :: L) && f x).toNat) =
        (f a).toNat + ∑ x : A, (decide (x ∈ L) && f x).toNat := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [List.mem_cons, true_or, decide_true, Bool.true_and, hnd.1, decide_false,
        Bool.false_and, Bool.toNat_false, zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [hsplit, Nat.bodd_add]
    cases f a <;> simp

private theorem stageRows_nodup (j : Fin ((ofOrdinary q).tDepth + 1)) (i : Seed.Coord m) :
    (Relay.stageRows (ofOrdinary q) j i).Nodup := by
  unfold Relay.stageRows
  rw [List.nodup_append]
  refine ⟨(Seed.Native.Spread.support ((ofOrdinary q).cliff j) i).nodup_toList.map Sum.inl_injective, ?_, ?_⟩
  · split_ifs <;> simp
  · intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; simp
    · simp at hb

/-- Stage 2 on `Fin (gridWidth m q.length)`: `gridRowsProg` acts as `coreRowsWord` on `liftGrid`. -/
theorem stage2_grid (Φ : Ket (CoreGlob (ofOrdinary q))) :
    run (gridRowsProg q hm) (liftGrid q Φ) = liftGrid q (Φ ∘ coreRowsWord q) := by
  let S := ofOrdinary q
  let D := q.length
  let N := blockSize m D
  let w := rowWidth m D
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos D) hm
  have h2m : 0 < 2 * m := by omega
  let eR : Fin (LinearExitCircuit.width w) ↪ Fin (gridWidth m D) := gridRowsRoute q hm
  let inc : LinearExitCircuit.Incidence w → Bool := gridRowsIncidence q hm
  have heR (idx : Fin (LinearExitCircuit.width w)) : eR idx = gridRowsRouteFun q hm idx := rfl
  have hCG (c : CoreGlob S) : coreToGrid q c = coreToGridFun q c := rfl
  have hCoreLt (c : CoreGlob S) : (coreToGrid q c).val < m + 17 * N := by
    rcases c with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, col, rail⟩) | r | (⟨j, r | r⟩ | g | ⟨g, rail⟩)
    · have := stageCoord_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun, chainWireToGrid,
        sourceWire, offSource, N, D]; omega
    · have := stageCoord_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) i
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun, chainWireToGrid,
        writeWire, offWrite, N, D]; omega
    · have := stageGadget_lt (stageOfSite q g.1) g.2.1 col.castSucc rail
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun, chainWireToGrid,
        gadgetWire, offGadget, N, D]; omega
    · have := r.isLt
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun, dataWire, N, D]; omega
    · have := stageQubit_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun,
        choiInWire, offChoiIn, N, D]; omega
    · have := stageQubit_lt (j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) r
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun,
        choiOutWire, offChoiOut, N, D]; omega
    · have := stageQubit_lt (stageOfSite q g.1) g.2.1
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun,
        tInWire, offTIn, N, D]; omega
    · have := stageGadget_lt (stageOfSite q g.1) g.2.1 4 rail
      dsimp only [coreToGrid, Function.Embedding.coeFn_mk, coreToGridFun,
        gadgetWire, offGadget, N, D]; omega
  have hWorkUnused (i : LinearExitCircuit.Incidence w) :
      ∀ c : CoreGlob S, coreToGrid q c ≠ eR (LinearExitCircuit.frame w (.inr i)) := by
    intro c hc
    have hval := congrArg Fin.val hc
    have hle : m + 20 * N ≤ (eR (LinearExitCircuit.frame w (.inr i))).val := by
      have hge : ¬ (LinearExitCircuit.frame w (.inr i)).val < rowWidth m q.length := by
        simp [LinearExitCircuit.frame, w, D]; omega
      have hge2 : ¬ (LinearExitCircuit.frame w (.inr i)).val < rowWidth m q.length + rowWidth m q.length := by
        simp [LinearExitCircuit.frame, w, D]
      rw [heR]; unfold gridRowsRouteFun; dsimp only
      rw [dite_eq_right hge, dite_eq_right hge2]
      simp only [parityWorkWire, offParityWork, N, D]; omega
    have hlt := hCoreLt c
    omega
  have hDummyTUnused (k : Fin w) (hk : ¬ k.val < 2 * N) :
      ∀ c : CoreGlob S, coreToGrid q c ≠ eR (LinearExitCircuit.frame w (.inl (.inr k))) := by
    intro c hc
    have hval := congrArg Fin.val hc
    have hge : ¬ (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length := by
      simp [LinearExitCircuit.frame, w, D]
    have hlt2 : (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length + rowWidth m q.length := by
      simp [LinearExitCircuit.frame, w, D]
    have hksub : (LinearExitCircuit.frame w (.inl (.inr k))).val - rowWidth m q.length = k.val := by
      simp [LinearExitCircuit.frame, w, D]
    have hk' : ¬ k.val < 2 * blockSize m q.length := hk
    have hle : m + 18 * N ≤ (eR (LinearExitCircuit.frame w (.inl (.inr k)))).val := by
      rw [heR]; unfold gridRowsRouteFun; dsimp only
      rw [dite_eq_right hge, dite_eq_left hlt2, dite_eq_right (by rw [hksub]; exact hk')]
      simp only [dummyTargetWire, offDummyTarget, N, D]; omega
    have hlt := hCoreLt c
    omega
  have hval_source (y : Fin (gridWidth m D) → Bool) (j : Fin (S.tDepth + 1)) (i : Seed.Coord m) :
      let j' : Fin (D + 1) := j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
      let v : Fin w := ⟨j'.val * (2 * m) + coordCode i, by
        have := stageCoord_lt j' i; dsimp only [w, rowWidth]; omega⟩
      LinearExitCircuit.value inc (fun u => y (eR (LinearExitCircuit.frame w (.inl (.inl u))))) v =
        LinearWriteFast.rowValues (Relay.stageRows S j) (fun b => y (coreToGrid q (coreBitWire q j b))) i := by
    intro j' v
    have hv_lt : v.val < 2 * N := stageCoord_lt j' i
    have hv_lt' : v.val < 2 * blockSize m q.length := hv_lt
    have hdiv_v : v.val / (2 * m) = j.val := by
      have hc := coordCode_lt i
      change (j.val * (2 * m) + coordCode i) / (2 * m) = j.val
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ h2m, Nat.div_eq_of_lt hc, Nat.zero_add]
    have hmod_v : v.val % (2 * m) = coordCode i := by
      have hc := coordCode_lt i
      change (j.val * (2 * m) + coordCode i) % (2 * m) = coordCode i
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hq2 : (⟨v.val % (2 * m) / 2, by have := Nat.mod_lt v.val h2m; omega⟩ : Fin m) = i.1 := by
      apply Fin.ext
      change v.val % (2 * m) / 2 = i.1.val
      rw [hmod_v]; rcases i with ⟨r, ax⟩; cases ax <;> simp [coordCode] <;> omega
    have hax2 : (if v.val % (2 * m) % 2 = 0 then Seed.Axis.X else Seed.Axis.Z) = i.2 := by
      rw [hmod_v]; rcases i with ⟨r, ax⟩; cases ax <;> simp [coordCode]
    let embBit : StageBit S j ↪ Fin w :=
      { toFun := fun b => match b with
          | .inl (r, .X) => ⟨0 * N + (j'.val * m + r.val), by have := stageQubit_lt j' r; dsimp only [w, rowWidth]; omega⟩
          | .inl (r, .Z) => ⟨1 * N + (j'.val * m + r.val), by have := stageQubit_lt j' r; dsimp only [w, rowWidth]; omega⟩
          | .inr (r, .X) => ⟨2 * N + (j'.val * m + r.1.val), by have := stageQubit_lt j' r.1; dsimp only [w, rowWidth]; omega⟩
          | .inr (r, .Z) => ⟨3 * N + (j'.val * m + r.1.val), by have := stageQubit_lt j' r.1; dsimp only [w, rowWidth]; omega⟩
        inj' := by
          rintro (⟨r1, ax1⟩ | ⟨r1, ax1⟩) (⟨r2, ax2⟩ | ⟨r2, ax2⟩) h
          · cases ax1 <;> cases ax2 <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;>
              have h1 := stageQubit_lt j' r1 <;> have h2 := stageQubit_lt j' r2
            · exact congrArg (Sum.inl ∘ fun r => (r, Seed.Axis.X)) (Fin.ext (by omega))
            · omega
            · omega
            · exact congrArg (Sum.inl ∘ fun r => (r, Seed.Axis.Z)) (Fin.ext (by omega))
          · cases ax1 <;> cases ax2 <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;>
              have h1 := stageQubit_lt j' r1 <;> have h2 := stageQubit_lt j' r2.1 <;> omega
          · cases ax1 <;> cases ax2 <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;>
              have h1 := stageQubit_lt j' r1.1 <;> have h2 := stageQubit_lt j' r2 <;> omega
          · cases ax1 <;> cases ax2 <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;>
              have h1 := stageQubit_lt j' r1.1 <;> have h2 := stageQubit_lt j' r2.1
            · exact congrArg (Sum.inr ∘ fun r => (r, Seed.Axis.X)) (Subtype.ext (Fin.ext (by omega)))
            · omega
            · omega
            · exact congrArg (Sum.inr ∘ fun r => (r, Seed.Axis.Z)) (Subtype.ext (Fin.ext (by omega))) }
    have htransfer_mem (c : Seed.Coord m) :
        c ∈ (ordinaryBlock q j.val).transfer i ↔ c ∈ Seed.Native.Spread.transfers (S.cliff j) i := by
      unfold Source.cliff ordinaryBlock
      have hd : S.tDepth = D := ofOrdinary_tDepth q
      by_cases hj : j.val < D
      · have hjS : j.val < S.tDepth := by omega
        have hst : S.stage ⟨j.val, hjS⟩ = ordinaryStage q[j.val] := by simp [S, Source.stage, ofOrdinary]
        dsimp only [D] at hj
        simp only [hj, hjS, dite_true, hst]
        exact (NativePhysicalTransferRows.nativeStage_transfer_perm q[j.val] i).mem_iff
      · have hjS : ¬ j.val < S.tDepth := by omega
        dsimp only [D] at hj
        simp only [hj, hjS, dite_false]
        let l0 : Layer (Fin m) := ⟨[], by simp⟩
        have hp := NativePhysicalTransferRows.nativeStage_transfer_perm l0 i
        have htr : Seed.Native.Spread.transfers (ordinaryStage l0).clifford i = Seed.Native.Spread.transfers [] i := by
          simp [Seed.Native.Spread.transfers, Seed.Native.Spread.support, ordinaryStage,
            FlagEncoding.selected, l0, Seed.Native.Spread.tableau]
        have hl0 : (Seed.ofPhysical l0).transfer i = [i] := by
          exact NativePhysicalTransferRows.transfer_of_untouched l0 i (fun g hg => by simp [l0] at hg)
        rw [htr, hl0] at hp
        simpa only [S, ofOrdinary] using hp.mem_iff
    have hemb_wire (b : StageBit S j) :
        eR (LinearExitCircuit.frame w (.inl (.inl (embBit b)))) = coreToGrid q (coreBitWire q j b) := by
      have hlt : (LinearExitCircuit.frame w (.inl (.inl (embBit b)))).val < rowWidth m q.length := by
        simp [LinearExitCircuit.frame, w, D]
      have hval_u : (LinearExitCircuit.frame w (.inl (.inl (embBit b)))).val = (embBit b).val := by
        simp [LinearExitCircuit.frame]
      rw [coreToGrid_coreBitWire q j b, heR]
      unfold gridRowsRouteFun; dsimp only
      rw [dite_eq_left hlt]
      rcases b with ⟨r, ax⟩ | ⟨r, ax⟩
      · cases ax
        · have hsq := stageQubit_lt j' r
          have hdiv : (0 * N + (j'.val * m + r.val)) / N = 0 := by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.div_eq_of_lt hsq
          have hmod : (0 * N + (j'.val * m + r.val)) % N = j'.val * m + r.val := by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mod_eq_of_lt hsq
          have hdm : (j'.val * m + r.val) / m = j'.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hmm : (j'.val * m + r.val) % m = r.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          have hdiv' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .X)))))).val) / blockSize m q.length = 0 := by
            rw [hval_u]; exact hdiv
          have hmod' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .X)))))).val) % blockSize m q.length = j'.val * m + r.val := by
            rw [hval_u]; exact hmod
          rw [ite_eq_left hdiv']
          have hj_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .X)))))).val % blockSize m q.length / m,
              (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos q.length) hm))⟩ : Fin (q.length + 1)) = j' :=
            Fin.ext (by dsimp only; rw [hmod', hdm])
          have hr_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .X)))))).val % blockSize m q.length % m,
              Nat.mod_lt _ hm⟩ : Fin m) = r :=
            Fin.ext (by dsimp only; rw [hmod', hmm])
          rw [hj_eq, hr_eq]
        · have hsq := stageQubit_lt j' r
          have hdiv : (1 * N + (j'.val * m + r.val)) / N = 1 := by
            rw [Nat.one_mul, Nat.add_comm, Nat.add_div_right _ hN, Nat.div_eq_of_lt hsq]
          have hmod : (1 * N + (j'.val * m + r.val)) % N = j'.val * m + r.val := by
            rw [Nat.one_mul, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.val) / m = j'.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          have hmm : (j'.val * m + r.val) % m = r.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          have hdiv' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .Z)))))).val) / blockSize m q.length = 1 := by
            rw [hval_u]; exact hdiv
          have hmod' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .Z)))))).val) % blockSize m q.length = j'.val * m + r.val := by
            rw [hval_u]; exact hmod
          rw [ite_eq_right (by rw [hdiv']; decide), ite_eq_left hdiv']
          have hj_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .Z)))))).val % blockSize m q.length / m,
              (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos q.length) hm))⟩ : Fin (q.length + 1)) = j' :=
            Fin.ext (by dsimp only; rw [hmod', hdm])
          have hr_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inl (r, .Z)))))).val % blockSize m q.length % m,
              Nat.mod_lt _ hm⟩ : Fin m) = r :=
            Fin.ext (by dsimp only; rw [hmod', hmm])
          rw [hj_eq, hr_eq]
      · cases ax
        · have hsq := stageQubit_lt j' r.1
          have hdiv : (2 * N + (j'.val * m + r.1.val)) / N = 2 := by
            rw [Nat.mul_comm 2 N, Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hsq, Nat.zero_add]
          have hmod : (2 * N + (j'.val * m + r.1.val)) % N = j'.val * m + r.1.val := by
            rw [Nat.mul_comm 2 N, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.1.val) / m = j'.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.1.isLt, Nat.zero_add]
          have hmm : (j'.val * m + r.1.val) % m = r.1.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.1.isLt]
          have hdiv' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .X)))))).val) / blockSize m q.length = 2 := by
            rw [hval_u]; exact hdiv
          have hmod' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .X)))))).val) % blockSize m q.length = j'.val * m + r.1.val := by
            rw [hval_u]; exact hmod
          rw [ite_eq_right (by rw [hdiv']; decide), ite_eq_right (by rw [hdiv']; decide),
            ite_eq_left hdiv']
          have hj_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .X)))))).val % blockSize m q.length / m,
              (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos q.length) hm))⟩ : Fin (q.length + 1)) = j' :=
            Fin.ext (by dsimp only; rw [hmod', hdm])
          have hr_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .X)))))).val % blockSize m q.length % m,
              Nat.mod_lt _ hm⟩ : Fin m) = r.1 :=
            Fin.ext (by dsimp only; rw [hmod', hmm])
          rw [hj_eq, hr_eq]
        · have hsq := stageQubit_lt j' r.1
          have hdiv : (3 * N + (j'.val * m + r.1.val)) / N = 3 := by
            rw [Nat.mul_comm 3 N, Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hsq, Nat.zero_add]
          have hmod : (3 * N + (j'.val * m + r.1.val)) % N = j'.val * m + r.1.val := by
            rw [Nat.mul_comm 3 N, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.1.val) / m = j'.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.1.isLt, Nat.zero_add]
          have hmm : (j'.val * m + r.1.val) % m = r.1.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.1.isLt]
          obtain ⟨hTlt, hTrot⟩ := (ofOrdinary_rot_ne_identity_iff q j.val r.1).mp r.2
          have hdiv' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .Z)))))).val) / blockSize m q.length = 3 := by
            rw [hval_u]; exact hdiv
          have hmod' : ((LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .Z)))))).val) % blockSize m q.length = j'.val * m + r.1.val := by
            rw [hval_u]; exact hmod
          rw [ite_eq_right (by rw [hdiv']; decide), ite_eq_right (by rw [hdiv']; decide),
            ite_eq_right (by rw [hdiv']; decide)]
          have hj_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .Z)))))).val % blockSize m q.length / m,
              (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos q.length) hm))⟩ : Fin (q.length + 1)) = j' :=
            Fin.ext (by dsimp only; rw [hmod', hdm])
          have hr_eq : (⟨(LinearExitCircuit.frame w (.inl (.inl (embBit (.inr (r, .Z)))))).val % blockSize m q.length % m,
              Nat.mod_lt _ hm⟩ : Fin m) = r.1 :=
            Fin.ext (by dsimp only; rw [hmod', hmm])
          have hTcond : isTSiteBit q j' r.1 = true :=
            (isTSiteBit_eq_true_iff q j' r.1).mpr ⟨hTlt, hTrot⟩
          rw [hj_eq, hr_eq, hTcond]
          rfl
    have hemb_inc (b : StageBit S j) :
        inc (finProdFinEquiv (embBit b, v)) = decide (b ∈ Relay.stageRows S j i) := by
      have hj' : j'.val = j.val := rfl
      dsimp only [inc]
      rw [gridRowsIncidence_pair]; dsimp only
      rw [dite_eq_left hv_lt']
      simp only [hdiv_v, hq2, hax2]
      rcases b with ⟨r, ax⟩ | ⟨r, ax⟩
      · cases ax
        · have hsq := stageQubit_lt j' r
          have hdiv : (0 * N + (j'.val * m + r.val)) / blockSize m q.length = 0 := by
            rw [Nat.zero_mul, Nat.zero_add]; exact Nat.div_eq_of_lt hsq
          have hmod : (0 * N + (j'.val * m + r.val)) % blockSize m q.length = j'.val * m + r.val := by
            rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mod_eq_of_lt hsq
          have hdm : (j'.val * m + r.val) / m = j.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add, hj']
          have hmm : (j'.val * m + r.val) % m = r.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          have hr_eq : (⟨(j'.val * m + r.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hmm
          simp only [embBit, Function.Embedding.coeFn_mk, hdiv, hmod, hdm, ite_true, hr_eq]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Relay.stageRows, List.mem_append, List.mem_map, Sum.inl.injEq,
            exists_eq_right, htransfer_mem]
          split_ifs <;> simp
        · have hsq := stageQubit_lt j' r
          have hdiv : (1 * N + (j'.val * m + r.val)) / blockSize m q.length = 1 := by
            dsimp only [N, D]; rw [Nat.one_mul, Nat.add_comm, Nat.add_div_right _ hN, Nat.div_eq_of_lt hsq]
          have hmod : (1 * N + (j'.val * m + r.val)) % blockSize m q.length = j'.val * m + r.val := by
            dsimp only [N, D]; rw [Nat.one_mul, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.val) / m = j.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add, hj']
          have hmm : (j'.val * m + r.val) % m = r.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          have hr_eq : (⟨(j'.val * m + r.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hmm
          simp only [embBit, Function.Embedding.coeFn_mk, hdiv, hmod, hdm,
            show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, hr_eq]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Relay.stageRows, List.mem_append, List.mem_map, Sum.inl.injEq,
            exists_eq_right, htransfer_mem]
          split_ifs <;> simp
      · obtain ⟨hTlt, hTrot⟩ := (ofOrdinary_rot_ne_identity_iff q j.val r.1).mp r.2
        have hordRot : (ordinaryBlock q j.val).rotation r.1 = .T := by
          simp [ordinaryBlock, hTlt, hTrot]
        cases ax
        · have hsq := stageQubit_lt j' r.1
          have hdiv : (2 * N + (j'.val * m + r.1.val)) / blockSize m q.length = 2 := by
            dsimp only [N, D]; rw [Nat.mul_comm 2, Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hsq, Nat.zero_add]
          have hmod : (2 * N + (j'.val * m + r.1.val)) % blockSize m q.length = j'.val * m + r.1.val := by
            dsimp only [N, D]; rw [Nat.mul_comm 2, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.1.val) / m = j.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.1.isLt, Nat.zero_add, hj']
          have hmm : (j'.val * m + r.1.val) % m = r.1.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.1.isLt]
          have hr_eq : (⟨(j'.val * m + r.1.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = r.1 := Fin.ext hmm
          simp only [embBit, Function.Embedding.coeFn_mk, hdiv, hmod, hdm,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, hr_eq,
            hTlt, hordRot, true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Relay.stageRows, List.mem_append, List.mem_map, reduceCtorEq,
            and_false, exists_false, false_or]
          split_ifs with hri
          · simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
          · simp only [List.not_mem_nil, iff_false]
            rintro ⟨hr1, _⟩; exact hri (hr1 ▸ r.2)
        · have hsq := stageQubit_lt j' r.1
          have hdiv : (3 * N + (j'.val * m + r.1.val)) / blockSize m q.length = 3 := by
            dsimp only [N, D]; rw [Nat.mul_comm 3, Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hsq, Nat.zero_add]
          have hmod : (3 * N + (j'.val * m + r.1.val)) % blockSize m q.length = j'.val * m + r.1.val := by
            dsimp only [N, D]; rw [Nat.mul_comm 3, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsq]
          have hdm : (j'.val * m + r.1.val) / m = j.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.1.isLt, Nat.zero_add, hj']
          have hmm : (j'.val * m + r.1.val) % m = r.1.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.1.isLt]
          have hr_eq : (⟨(j'.val * m + r.1.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = r.1 := Fin.ext hmm
          simp only [embBit, Function.Embedding.coeFn_mk, hdiv, hmod, hdm,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
            ite_false, ite_true, hr_eq, hTlt, hordRot, true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Relay.stageRows, List.mem_append, List.mem_map, reduceCtorEq,
            and_false, exists_false, false_or]
          split_ifs with hri
          · simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
          · simp only [List.not_mem_nil, iff_false]
            rintro ⟨hr1, _⟩; exact hri (hr1 ▸ r.2)
    have hoff_inc (u : Fin w) (hu : u ∉ Finset.univ.map embBit) :
        inc (finProdFinEquiv (u, v)) = false := by
      dsimp only [inc]
      rw [gridRowsIncidence_pair]; dsimp only
      rw [dite_eq_left hv_lt']
      simp only [hdiv_v, hq2, hax2]
      by_cases hj1 : u.val % blockSize m q.length / m = j.val
      · rw [ite_eq_left hj1]
        have hk4 : u.val / blockSize m q.length < 4 :=
          (Nat.div_lt_iff_lt_mul (show 0 < blockSize m q.length from hN)).mpr
            (by have := u.isLt; dsimp only [w, rowWidth, D] at this ⊢; linarith)
        let r : Fin m := ⟨u.val % blockSize m q.length % m, Nat.mod_lt _ hm⟩
        have hrec : u.val = (u.val / blockSize m q.length) * N + (j'.val * m + r.val) := by
          have h1 : j'.val * m + r.val = u.val % blockSize m q.length := by
            change j.val * m + u.val % blockSize m q.length % m = u.val % blockSize m q.length
            rw [← hj1, Nat.mul_comm, Nat.div_add_mod]
          rw [h1, Nat.mul_comm, Nat.div_add_mod]
        have hlt4 : ∀ k < 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by intro k hk; omega
        have hkcases := hlt4 _ hk4
        rcases hkcases with hk | hk | hk | hk
        · exfalso; apply hu; rw [Finset.mem_map]
          exact ⟨.inl (r, .X), Finset.mem_univ _, Fin.ext (by
            change 0 * N + (j'.val * m + r.val) = u.val; rw [hrec, hk])⟩
        · exfalso; apply hu; rw [Finset.mem_map]
          exact ⟨.inl (r, .Z), Finset.mem_univ _, Fin.ext (by
            change 1 * N + (j'.val * m + r.val) = u.val; rw [hrec, hk])⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk]
          simp only [decide_eq_false_iff_not]
          rintro ⟨hD, hrot, _, _⟩
          have hrT : (Seed.ofPhysical q[j.val]).rotation r = .T := by simpa [ordinaryBlock, hD] using hrot
          have hne : Relay.rot S j.val r ≠ .identity := (ofOrdinary_rot_ne_identity_iff q j.val r).mpr ⟨hD, hrT⟩
          apply hu; rw [Finset.mem_map]
          exact ⟨.inr (⟨r, hne⟩, .X), Finset.mem_univ _, Fin.ext (by
            change 2 * N + (j'.val * m + r.val) = u.val; rw [hrec, hk])⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [decide_eq_false_iff_not]
          rintro ⟨hD, hrot, _, _⟩
          have hrT : (Seed.ofPhysical q[j.val]).rotation r = .T := by simpa [ordinaryBlock, hD] using hrot
          have hne : Relay.rot S j.val r ≠ .identity := (ofOrdinary_rot_ne_identity_iff q j.val r).mpr ⟨hD, hrT⟩
          apply hu; rw [Finset.mem_map]
          exact ⟨.inr (⟨r, hne⟩, .Z), Finset.mem_univ _, Fin.ext (by
            change 3 * N + (j'.val * m + r.val) = u.val; rw [hrec, hk])⟩
      · rw [ite_eq_right hj1]
    unfold LinearExitCircuit.value LinearWriteFast.rowValues
    rw [parity_nodup_eq_bodd (Relay.stageRows S j i) (stageRows_nodup q j i)]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embBit)) (fun u _ hu => by
      simp [hoff_inc u hu])]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only
    rw [hemb_inc b, hemb_wire b]
    by_cases hb : b ∈ Relay.stageRows S j i <;> simp [hb]
  funext y
  rw [gridRowsProg, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg_apply]
  let padZero (d : LinearExitCircuit.Data w → Bool) : Fin (LinearExitCircuit.width w) → Bool :=
    fun idx => match (LinearExitCircuit.frame w).symm idx with
      | .inl a => d a
      | .inr _ => false
  let slice : Ket (LinearExitCircuit.Data w) := fun d =>
    liftGrid q Φ (Manuscript.Pair.glue eR (padZero d) y)
  have hslice_eq : (fun x : Fin (LinearExitCircuit.width w) → Bool =>
      liftGrid q Φ (Manuscript.Pair.glue eR x y)) =
      relabel (LinearExitCircuit.frame w) (cleanInput slice) := by
    funext x
    simp only [relabel, cleanInput, slice, Function.comp_def]
    by_cases hI : ∀ i : LinearExitCircuit.Incidence w, x (LinearExitCircuit.frame w (.inr i)) = false
    · rw [ite_eq_left hI]
      congr 1; funext z
      by_cases hz : z ∈ Set.range eR
      · obtain ⟨idx, rfl⟩ := hz
        rw [Manuscript.Pair.glue_e, Manuscript.Pair.glue_e]
        dsimp only [padZero]
        obtain ⟨d | i, rfl⟩ := (LinearExitCircuit.frame w).surjective idx
        · simp
        · simp [hI i]
      · rw [Manuscript.Pair.glue_out _ _ _ _ hz, Manuscript.Pair.glue_out _ _ _ _ hz]
    · rw [ite_eq_right hI]
      push Not at hI
      obtain ⟨i, hi⟩ := hI
      simp only [liftGrid, relabel, cleanInput, Function.comp_def]
      apply ite_eq_right
      intro hU
      let u : UnusedGrid q := ⟨eR (LinearExitCircuit.frame w (.inr i)), hWorkUnused i⟩
      have hu := hU u
      change Manuscript.Pair.glue eR x y (eR (LinearExitCircuit.frame w (.inr i))) = false at hu
      rw [Manuscript.Pair.glue_e] at hu
      exact hi hu
  rw [hslice_eq, LinearExitCircuit.write_clean inc slice]
  simp only [relabel, cleanInput, slice, liftGrid, Function.comp_def, gridDecomp_inr]
  have hUnusedSame : (∀ i : LinearExitCircuit.Incidence w, y (eR (LinearExitCircuit.frame w (.inr i))) = false) ∧
      (∀ u : UnusedGrid q, Manuscript.Pair.glue eR
        (padZero (LinearExitCircuit.writeMove inc (fun a => y (eR (LinearExitCircuit.frame w (.inl a)))))) y u.val = false) ↔
      (∀ u : UnusedGrid q, y u.val = false) := by
    have hSourceOfK (k : Fin w) (hk : k.val < 2 * N) :
        ∃ j : Fin (S.tDepth + 1), ∃ i : Seed.Coord m,
          coreToGrid q (.inl (.inl (j, i))) = eR (LinearExitCircuit.frame w (.inl (.inr k))) := by
      have hge : ¬ (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length := by
        simp [LinearExitCircuit.frame, w, D]
      have hlt2 : (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length + rowWidth m q.length := by
        simp [LinearExitCircuit.frame, w, D]
      have hksub : (LinearExitCircuit.frame w (.inl (.inr k))).val - rowWidth m q.length = k.val := by
        simp [LinearExitCircuit.frame, w, D]
      have hk' : k.val < 2 * blockSize m q.length := hk
      have hd : S.tDepth = D := ofOrdinary_tDepth q
      let j : Fin (S.tDepth + 1) := ⟨k.val / (2 * m), by
        have hk'' : k.val < (D + 1) * (2 * m) := by dsimp only [N, blockSize] at hk; linarith
        have := (Nat.div_lt_iff_lt_mul h2m).mpr hk''
        omega⟩
      let c := k.val % (2 * m)
      let r : Fin m := ⟨c / 2, by have := Nat.mod_lt k.val h2m; omega⟩
      let ax : Seed.Axis := if c % 2 = 0 then .X else .Z
      refine ⟨j, (r, ax), ?_⟩
      apply Fin.ext
      rw [hCG, heR]; unfold gridRowsRouteFun; dsimp only
      rw [dite_eq_right hge, dite_eq_left hlt2, dite_eq_left (by rw [hksub]; exact hk')]
      simp only [coreToGridFun, chainWireToGrid, sourceWire, offSource, Fin.val_cast, hksub]
      rfl
    have hValZero (k : Fin w) (hk : ¬ k.val < 2 * N) (f : Fin w → Bool) :
        LinearExitCircuit.value inc f k = false := by
      unfold LinearExitCircuit.value
      have hk' : ¬ k.val < 2 * blockSize m q.length := hk
      have hzero : ∀ a : Fin w, inc (finProdFinEquiv (a, k)) = false := fun a => by
        dsimp only [inc]
        rw [gridRowsIncidence_pair]; dsimp only
        rw [dite_eq_right hk']
      simp [hzero]
    constructor
    · rintro ⟨hW, hU⟩ u
      by_cases hu : u.val ∈ Set.range eR
      · obtain ⟨idx, hidx⟩ := hu
        obtain ⟨(d | k) | i, rfl⟩ := (LinearExitCircuit.frame w).surjective idx
        · have := hU u
          rw [← hidx, Manuscript.Pair.glue_e] at this
          simpa [padZero, LinearExitCircuit.writeMove, hidx] using this
        · have hk : ¬ k.val < 2 * N := fun hlt => by
            obtain ⟨j, i, hj⟩ := hSourceOfK k hlt
            exact u.property (.inl (.inl (j, i))) (hj.trans hidx)
          have hval0 := hValZero k hk (fun a => y (eR (LinearExitCircuit.frame w (.inl (.inl a)))))
          have := hU u
          rw [← hidx, Manuscript.Pair.glue_e] at this
          simpa [padZero, LinearExitCircuit.writeMove, hval0, hidx, Function.comp_def] using this
        · rw [← hidx]; exact hW i
      · have := hU u; rwa [Manuscript.Pair.glue_out _ _ _ _ hu] at this
    · intro hU
      refine ⟨fun i => hU ⟨eR (LinearExitCircuit.frame w (.inr i)), hWorkUnused i⟩, fun u => ?_⟩
      by_cases hu : u.val ∈ Set.range eR
      · obtain ⟨idx, hidx⟩ := hu
        rw [← hidx, Manuscript.Pair.glue_e]
        obtain ⟨(d | k) | i, rfl⟩ := (LinearExitCircuit.frame w).surjective idx
        · simp only [padZero, Equiv.symm_apply_apply, LinearExitCircuit.writeMove, Sum.elim_inl,
            Function.comp_apply, hidx]
          exact hU u
        · have hk : ¬ k.val < 2 * N := fun hlt => by
            obtain ⟨j, i, hj⟩ := hSourceOfK k hlt
            exact u.property (.inl (.inl (j, i))) (hj.trans hidx)
          have hval0 := hValZero k hk (fun a => y (eR (LinearExitCircuit.frame w (.inl (.inl a)))))
          simp only [padZero, Equiv.symm_apply_apply, LinearExitCircuit.writeMove, Sum.elim_inr,
            Function.comp_def, hval0, Bool.xor_false, hidx]
          exact hU u
        · simp [padZero]
      · rw [Manuscript.Pair.glue_out _ _ _ _ hu]; exact hU u
  have hNonSource (c : CoreGlob S) (hns : ∀ j i, c ≠ .inl (.inl (j, i))) :
      Manuscript.Pair.glue eR
        (padZero (LinearExitCircuit.writeMove inc (fun a => y (eR (LinearExitCircuit.frame w (.inl a)))))) y
        (coreToGrid q c) = y (coreToGrid q c) := by
    by_cases hc : coreToGrid q c ∈ Set.range eR
    · obtain ⟨idx, hidx⟩ := hc
      rw [← hidx, Manuscript.Pair.glue_e]
      obtain ⟨(d | k) | i, rfl⟩ := (LinearExitCircuit.frame w).surjective idx
      · simp only [padZero, Equiv.symm_apply_apply, LinearExitCircuit.writeMove, Sum.elim_inl,
          Function.comp_apply, hidx]
      · exfalso
        by_cases hk : k.val < 2 * N
        · have hge : ¬ (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length := by
            simp [LinearExitCircuit.frame, w, D]
          have hlt2 : (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length + rowWidth m q.length := by
            simp [LinearExitCircuit.frame, w, D]
          have hksub : (LinearExitCircuit.frame w (.inl (.inr k))).val - rowWidth m q.length = k.val := by
            simp [LinearExitCircuit.frame, w, D]
          have hk' : k.val < 2 * blockSize m q.length := hk
          have hd : S.tDepth = D := ofOrdinary_tDepth q
          let j : Fin (S.tDepth + 1) := ⟨k.val / (2 * m), by
            have hk'' : k.val < (D + 1) * (2 * m) := by dsimp only [N, blockSize] at hk; linarith
            have := (Nat.div_lt_iff_lt_mul h2m).mpr hk''
            omega⟩
          let cc := k.val % (2 * m)
          let r : Fin m := ⟨cc / 2, by have := Nat.mod_lt k.val h2m; omega⟩
          let ax : Seed.Axis := if cc % 2 = 0 then .X else .Z
          have hEq : coreToGrid q c = coreToGrid q (.inl (.inl (j, (r, ax)))) := by
            rw [← hidx]; apply Fin.ext
            rw [hCG, heR]; unfold gridRowsRouteFun; dsimp only
            rw [dite_eq_right hge, dite_eq_left hlt2, dite_eq_left (by rw [hksub]; exact hk')]
            simp only [coreToGridFun, chainWireToGrid, sourceWire, offSource, Fin.val_cast, hksub]
            rfl
          exact hns j (r, ax) ((coreToGrid q).injective hEq)
        · exact hDummyTUnused k hk c hidx.symm
      · exact (hWorkUnused i c hidx.symm).elim
    · rw [Manuscript.Pair.glue_out _ _ _ _ hc]
  change (if ∀ i : LinearExitCircuit.Incidence w, y (eR (LinearExitCircuit.frame w (.inr i))) = false then
      if ∀ u : UnusedGrid q, Manuscript.Pair.glue eR
        (padZero (LinearExitCircuit.writeMove inc (fun a => y (eR (LinearExitCircuit.frame w (.inl a)))))) y u.val = false then
        Φ (fun c => Manuscript.Pair.glue eR
          (padZero (LinearExitCircuit.writeMove inc (fun a => y (eR (LinearExitCircuit.frame w (.inl a)))))) y
          (gridDecomp q (.inl c)))
      else 0 else 0) =
    if ∀ u : UnusedGrid q, y u.val = false then
      Φ (coreRowsWord q (fun c => y (gridDecomp q (.inl c))))
    else 0
  by_cases hU : ∀ u : UnusedGrid q, y u.val = false
  · obtain ⟨hW, hUG⟩ := hUnusedSame.mpr hU
    rw [ite_eq_left hW, ite_eq_left hUG, ite_eq_left hU]
    congr 1; funext c
    rcases c with (⟨j, i⟩ | ⟨j, i⟩ | ⟨g, col, rail⟩) | r | ca
    · let j' : Fin (D + 1) := j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
      let k : Fin w := ⟨j'.val * (2 * m) + coordCode i, by
        have := stageCoord_lt j' i; dsimp only [w, rowWidth]; omega⟩
      have hsrc_eq : coreToGrid q (.inl (.inl (j, i))) = eR (LinearExitCircuit.frame w (.inl (.inr k))) := by
        have hge : ¬ (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length := by
          simp [LinearExitCircuit.frame, w, D]
        have hlt2 : (LinearExitCircuit.frame w (.inl (.inr k))).val < rowWidth m q.length + rowWidth m q.length := by
          simp [LinearExitCircuit.frame, w, D]
        have hksub : (LinearExitCircuit.frame w (.inl (.inr k))).val - rowWidth m q.length = k.val := by
          simp [LinearExitCircuit.frame, w, D]
        have hk_lt : k.val < 2 * blockSize m q.length := stageCoord_lt j' i
        have hc := coordCode_lt i
        have hdiv : k.val / (2 * m) = j'.val := by
          change (j'.val * (2 * m) + coordCode i) / (2 * m) = j'.val
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ h2m, Nat.div_eq_of_lt hc, Nat.zero_add]
        have hmod : k.val % (2 * m) = coordCode i := by
          change (j'.val * (2 * m) + coordCode i) % (2 * m) = coordCode i
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
        have hcoord_eq : coordCode ((⟨k.val % (2 * m) / 2, by have := Nat.mod_lt k.val h2m; omega⟩ : Fin m),
            if k.val % (2 * m) % 2 = 0 then Seed.Axis.X else Seed.Axis.Z) = coordCode i := by
          have h1 : (⟨k.val % (2 * m) / 2, by have := Nat.mod_lt k.val h2m; omega⟩ : Fin m).val = coordCode i / 2 := by
            change k.val % (2 * m) / 2 = _; rw [hmod]
          simp only [coordCode, hmod]
          rcases i with ⟨r, ax⟩; cases ax <;> simp <;> omega
        apply Fin.ext
        rw [hCG, heR]; unfold gridRowsRouteFun; dsimp only
        rw [dite_eq_right hge, dite_eq_left hlt2, dite_eq_left (by rw [hksub]; exact hk_lt)]
        simp only [coreToGridFun, chainWireToGrid, sourceWire, offSource, hksub, hdiv, hcoord_eq]
        rfl
      rw [gridDecomp_inl, hsrc_eq, Manuscript.Pair.glue_e]
      simp only [padZero, Equiv.symm_apply_apply, LinearExitCircuit.writeMove, Sum.elim_inr,
        Function.comp_def, coreRowsWord]
      rw [← hsrc_eq, hval_source y j i]
      simp only [gridDecomp_inl]
      rfl
    · simp only [gridDecomp_inl]; exact hNonSource _ (fun _ _ h => by cases h)
    · simp only [gridDecomp_inl]; exact hNonSource _ (fun _ _ h => by cases h)
    · simp only [gridDecomp_inl]; exact hNonSource _ (fun _ _ h => by cases h)
    · simp only [gridDecomp_inl]; exact hNonSource _ (fun _ _ h => by cases h)
  · rw [ite_eq_right hU]
    by_cases hW : ∀ i : LinearExitCircuit.Incidence w, y (eR (LinearExitCircuit.frame w (.inr i))) = false
    · rw [ite_eq_left hW]
      have hneg : ¬ ∀ u : UnusedGrid q, Manuscript.Pair.glue eR
          (padZero (LinearExitCircuit.writeMove inc (fun a => y (eR (LinearExitCircuit.frame w (.inl a)))))) y u.val = false :=
        fun h => hU (hUnusedSame.mp ⟨hW, h⟩)
      rw [ite_eq_right hneg]
    · rw [ite_eq_right hW]

private def equivSumCancelLeft {A B C : Type} (e : A ⊕ B ≃ A ⊕ C) (hL : ∀ a, e (.inl a) = .inl a) :
    B ≃ C := by
  have hR (b : B) : ∃ c, e (.inr b) = .inr c := by
    cases h : e (.inr b) with
    | inl a => exact (Sum.inl_ne_inr (e.injective ((hL a).trans h.symm))).elim
    | inr c => exact ⟨c, rfl⟩
  have hR' (c : C) : ∃ b, e.symm (.inr c) = .inr b := by
    cases h : e.symm (.inr c) with
    | inl a =>
      have := congrArg e h
      rw [Equiv.apply_symm_apply, hL] at this
      exact (Sum.inl_ne_inr this.symm).elim
    | inr b => exact ⟨b, rfl⟩
  exact
    { toFun := fun b => (hR b).choose
      invFun := fun c => (hR' c).choose
      left_inv := fun b => Sum.inr.inj <| by
        rw [← (hR' (hR b).choose).choose_spec, ← (hR b).choose_spec, Equiv.symm_apply_apply]
      right_inv := fun c => Sum.inr.inj <| by
        rw [← (hR (hR' c).choose).choose_spec, ← (hR' c).choose_spec, Equiv.apply_symm_apply] }

private theorem equivSumCancelLeft_apply {A B C : Type} (e : A ⊕ B ≃ A ⊕ C)
    (hL : ∀ a, e (.inl a) = .inl a) (b : B) :
    e (.inr b) = .inr (equivSumCancelLeft e hL b) := by
  dsimp only [equivSumCancelLeft]
  exact Classical.choose_spec (show ∃ c, e (.inr b) = .inr c from by
    cases h : e (.inr b) with
    | inl a => exact (Sum.inl_ne_inr (e.injective ((hL a).trans h.symm))).elim
    | inr c => exact ⟨c, rfl⟩)

/-- Master grid-level relay exactness theorem for arbitrary native `q : Program (Fin m)`
(including unbounded fanout, ZERO `Seed.ordinary` restriction). -/
theorem gridRelay_exact :
    let W := gridWidth m q.length
    let hW : m ≤ W := data_le_gridWidth m q.length
    ∃ η : Ket (Fin (W - m)), ∀ ψ : Ket (Fin m),
      run (gridAfterProg q)
        (relabel (gridEquiv q)
          (execute (nativeGridState q).steps
            (relabel (gridEquiv q).symm
              (run (gridRowsProg q hm)
                (run (gridBellProg q)
                  (run (gridPrepProg q)
                    (cleanPrefix hW ψ))))))) =
        relabel (writePrefixLayout m W hW) (tensor (run q ψ) η) := by
  let S := ofOrdinary q
  let W := gridWidth m q.length
  let hW : m ≤ W := data_le_gridWidth m q.length
  obtain ⟨η_relay, hrelay⟩ := Manuscript.Relay.exact S
  let coreRest := ChainWire S ⊕ CoreAux S
  let coreDataEquiv : Fin m ⊕ coreRest ≃ CoreGlob S :=
    (Equiv.sumAssoc _ _ _).symm.trans
      (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  have hDataEq (r : Fin m) : gridDecomp q (.inl (coreDataEquiv (.inl r))) = writePrefixLayout m W hW (.inl r) := by
    apply Fin.ext
    change (dataWire m q.length r).val = (writePrefixLayout m W hW (.inl r)).val
    simp [dataWire, writePrefixLayout_left_val]
  let eAll : Fin m ⊕ (coreRest ⊕ UnusedGrid q) ≃ Fin m ⊕ Fin (W - m) :=
    (Equiv.sumAssoc _ _ _).symm.trans
      (((coreDataEquiv.sumCongr (Equiv.refl _)).trans (gridDecomp q)).trans
        (writePrefixLayout m W hW).symm)
  have hLeft (r : Fin m) : eAll (.inl r) = .inl r := by
    change (writePrefixLayout m W hW).symm (gridDecomp q (.inl (coreDataEquiv (.inl r)))) = .inl r
    rw [hDataEq, Equiv.symm_apply_apply]
  let gridRestEquiv : coreRest ⊕ UnusedGrid q ≃ Fin (W - m) := equivSumCancelLeft eAll hLeft
  let sitePadZero (x : coreRest → Bool) : Site S → Bool := fun w =>
    match w with
    | .inl c => x (.inl c)
    | .inr a => match auxSplitEquiv S a with
      | .inl ca => x (.inr ca)
      | .inr _ => false
  let η_core : Ket coreRest := fun x =>
    (prepGlobalPhase q)⁻¹ * η_relay (sitePadZero x ∘ (siteEquiv S).symm)
  let η : Ket (Fin (W - m)) := relabel gridRestEquiv (cleanInput η_core)
  refine ⟨η, fun ψ => ?_⟩
  rw [stage0_grid q ψ, gridBellProg, liftGrid_run, stage2_grid q hm, grid_middle_eq,
    gridAfterProg, liftGrid_run]
  let Φ₄ : Ket (CoreGlob S) := run (coreAfterProg q)
    (coreChainOp q ((run (coreBellProg q) (corePreparedKet q ψ)) ∘ coreRowsWord q))
  have hGlobTrace : liftGlob q Φ₄ =
      (prepGlobalPhase q)⁻¹ • relabel (dataSite S)
        (tensor (run q ψ) (relabel (siteEquiv S).symm η_relay)) := by
    have hstep := hrelay ψ
    rw [ofOrdinary_run] at hstep
    have hInit : relabel (Relay.layout S) (tensor ψ (run (Relay.prep S) (NativeBank.basis fun _ => false))) =
        relabel (globEquiv S) (Relay.initGlob S ψ) :=
      Relay.init_eq S ψ
    have hMid : run (Relay.afterGlob S)
        (relabel (globEquiv S).symm
          ((activeOf (relayChain S) (Relay.spectators S)).op
            (relabel (globEquiv S)
              (run (Relay.rowsAll S) (run (Relay.bellAll S) (Relay.initGlob S ψ)))))) =
        relabel (dataSite S) (tensor (run q ψ) (relabel (siteEquiv S).symm η_relay)) := by
      rw [← run_append, ← Relay.beforeGlob]
      have h1 : relabel (globEquiv S) (run (Relay.beforeGlob S) (Relay.initGlob S ψ)) =
          run (Relay.before S) (relabel (globEquiv S) (Relay.initGlob S ψ)) := by
        rw [Relay.before, rename_run]
      rw [h1, ← hInit]
      have h2 := congrArg (relabel (globEquiv S).symm) hstep
      rw [Relay.after, ← rename_run (globEquiv S).symm] at h2
      have h3 : ((Relay.afterGlob S).map (Layer.rename (globEquiv S).toEmbedding)).map
          (Layer.rename (globEquiv S).symm.toEmbedding) = Relay.afterGlob S := by
        rw [Manuscript.Pair.map_rename_rename]
        have hemb : (globEquiv S).toEmbedding.trans (globEquiv S).symm.toEmbedding =
            Function.Embedding.refl _ := by
          ext x; simp
        rw [hemb]
        have hren : ∀ l : Layer (Glob S), l.rename (Function.Embedding.refl _) = l := fun ⟨gs, _⟩ => by
          simp only [Layer.rename]
          congr 1
          exact (List.map_congr_left fun g _ => gate_rename_refl g).trans (List.map_id _)
        exact (List.map_congr_left fun l _ => hren l).trans (List.map_id _)
      rw [h3] at h2
      rw [h2]
      funext x
      simp only [relabel, tensor, Function.comp_def]
      have hx := congrFun (Relay.layout_dataSite S)
      have hL : (fun r => x ((globEquiv S).symm (Relay.layout S (.inl r)))) =
          (fun r => x (dataSite S (.inl r))) := by
        funext r
        have := hx (.inl r); simp only [Function.comp_apply, Sum.map_inl, id_eq] at this
        have h' := congrArg (globEquiv S).symm this
        rw [Equiv.symm_apply_apply] at h'; exact congrArg x h'
      have hR : (fun w => x ((globEquiv S).symm (Relay.layout S (.inr (siteEquiv S w))))) =
          (fun w => x (dataSite S (.inr w))) := by
        funext w
        have := hx (.inr w); simp only [Function.comp_apply, Sum.map_inr] at this
        have h' := congrArg (globEquiv S).symm this
        rw [Equiv.symm_apply_apply] at h'; exact congrArg x h'
      rw [hL]
      congr 1; apply congrArg η_relay; funext u
      have := congrFun hR ((siteEquiv S).symm u)
      simpa only [Equiv.apply_symm_apply] using this
    have hsmul : liftGlob q Φ₄ =
        run (Relay.afterGlob S)
          (relabel (globEquiv S).symm
            ((activeOf (relayChain S) (Relay.spectators S)).op
              (relabel (globEquiv S)
                (run (Relay.rowsAll S) (run (Relay.bellAll S) (liftGlob q (corePreparedKet q ψ))))))) := by
      rw [stage1_glob, stage2_glob, glob_middle_eq, stage4_glob]
    rw [hsmul, stage0_glob, Manuscript.Relay.run_smul, Manuscript.Relay.run_smul]
    have hRelSmul {A B : Type} (e : A ≃ B) (c : ℂ) (χ : Ket A) :
        relabel e (c • χ) = c • relabel e χ := rfl
    have hOpSmul (c : ℂ) (χ : Ket (G S)) :
        (activeOf (relayChain S) (Relay.spectators S)).op (c • χ) =
          c • (activeOf (relayChain S) (Relay.spectators S)).op χ := by
      exact execute_smul_ket _ c χ
    rw [hRelSmul, hOpSmul, hRelSmul, Manuscript.Relay.run_smul, hMid]
  have hCoreFact : Φ₄ = relabel coreDataEquiv (tensor (run q ψ) η_core) := by
    funext x
    let y : Glob S → Bool := fun w => match globSplitEquiv S w with
      | .inl c => x c
      | .inr _ => false
    have hy := congrFun hGlobTrace y
    have hyClean : liftGlob q Φ₄ y = Φ₄ x := by
      simp only [liftGlob, relabel, cleanInput, Function.comp_def]
      have hD : ∀ d : DroppedAux S, y ((globSplitEquiv S).symm (.inr d)) = false := by
        intro d; dsimp only [y]; rw [Equiv.apply_symm_apply]
      rw [ite_eq_left hD]
      congr 1; funext c; dsimp only [y]; rw [Equiv.apply_symm_apply]
    rw [hyClean] at hy
    rw [hy]
    simp only [Pi.smul_apply, smul_eq_mul, relabel, tensor, η_core, Function.comp_def]
    have hData : (fun r => y (dataSite S (.inl r))) = (fun r => x (coreDataEquiv (.inl r))) := by
      funext r
      change (match globSplitEquiv S (.inr (.inl r)) with | .inl c => x c | .inr _ => false) =
        x (coreDataEquiv (.inl r))
      rfl
    have hSitePt (w : Site S) : y (dataSite S (.inr w)) = sitePadZero (fun z => x (coreDataEquiv (.inr z))) w := by
      rcases w with c | a
      · change (match globSplitEquiv S (.inl c) with | .inl c => x c | .inr _ => false) =
          x (coreDataEquiv (.inr (.inl c)))
        rfl
      · change (match globSplitEquiv S (.inr (.inr a)) with | .inl c => x c | .inr _ => false) =
          (match auxSplitEquiv S a with | .inl ca => x (coreDataEquiv (.inr (.inr ca))) | .inr _ => false)
        dsimp only [globSplitEquiv, Equiv.coe_fn_mk]
        cases ha : auxSplitEquiv S a with
        | inl ca => rfl
        | inr da => rfl
    rw [hData]; simp_rw [hSitePt]; ring
  change liftGrid q Φ₄ = relabel (writePrefixLayout m W hW) (tensor (run q ψ) η)
  rw [hCoreFact]
  funext x
  simp only [liftGrid, relabel, cleanInput, tensor, η, Function.comp_def]
  have hUnEq (u : UnusedGrid q) :
      x (writePrefixLayout m W hW (.inr (gridRestEquiv (.inr u)))) = x (gridDecomp q (.inr u)) := by
    have h1 := congrArg (writePrefixLayout m W hW) (equivSumCancelLeft_apply eAll hLeft (.inr u))
    rw [show eAll (.inr (.inr u)) = (writePrefixLayout m W hW).symm (gridDecomp q (.inr u)) from rfl,
      Equiv.apply_symm_apply] at h1
    exact congrArg x h1.symm
  have hCoreEq (c : coreRest) :
      x (writePrefixLayout m W hW (.inr (gridRestEquiv (.inl c)))) =
        x (gridDecomp q (.inl (coreDataEquiv (.inr c)))) := by
    have h1 := congrArg (writePrefixLayout m W hW) (equivSumCancelLeft_apply eAll hLeft (.inl c))
    rw [show eAll (.inr (.inl c)) = (writePrefixLayout m W hW).symm (gridDecomp q (.inl (coreDataEquiv (.inr c)))) from rfl,
      Equiv.apply_symm_apply] at h1
    exact congrArg x h1.symm
  have hDataEq' (r : Fin m) :
      x (writePrefixLayout m W hW (.inl r)) = x (gridDecomp q (.inl (coreDataEquiv (.inl r)))) :=
    congrArg x (hDataEq r).symm
  simp_rw [hUnEq, hCoreEq, hDataEq']
  by_cases hU : ∀ u : UnusedGrid q, x (gridDecomp q (.inr u)) = false
  · rw [ite_eq_left hU, ite_eq_left hU]
  · rw [ite_eq_right hU, ite_eq_right hU, mul_zero]

end MasterBridge

end

end DepthReduction.Uniform.NativeSeedUniform
