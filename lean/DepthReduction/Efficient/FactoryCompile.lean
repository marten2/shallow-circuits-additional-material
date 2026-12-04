module

public import DepthReduction.ResourceEncoding
public import DepthReduction.PhaseLayer

/-! # Native preparation from a phased binary encoding

The code specifies polynomial writes for the physical word, a read of its
binary coordinates, and linear erasure of the seed. The phase is applied
before loading the physical word. Both directions use the same scratch.
-/

@[expose] public section

namespace DepthReduction.Circuit.PhaseLayer
open Bank CoherentWrite NativeBank

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

/-- Apply a power of the diagonal phase using one computation of its bits. -/
noncomputable def compilePower (ps : B → Poly A) (n : ℕ) : Program (A ⊕ Work ps) :=
  let write := CoherentWrite.compile ps
  (write ++ parallel (List.replicate n (layer (fun _ => .T))) [] ++ write).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

omit [Fintype A] in
private theorem repeat_phase (n : ℕ) (ψ : Ket (A ⊕ B)) (x : Bits (A ⊕ B)) :
    run (List.replicate n (layer (fun _ => .T))) ψ x =
      factor (fun _ => .T) (x ∘ Sum.inr) ^ n * ψ x := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, run_cons, ih, layer_action, pow_succ, mul_assoc]

theorem power_exact (ps : B → Poly A) (n : ℕ) (ψ : Ket A) :
    run (compilePower ps n) (cleanInput ψ) =
      cleanInput (fun x => factor (fun _ => .T) (values ps x) ^ n * ψ x) := by
  rw [compilePower, ← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls)) ψ,
    rename_run, run_append, run_append, write_exact, logical_action, write_exact,
    ← nested_input (A := B) (B := NativeBank.Work (polynomial ps controls))
      (fun x => factor (fun _ => .T) (values ps x) ^ n * ψ x)]
  apply congrArg (relabel _)
  apply congrArg (cleanInput (A := NativeBank.Work (polynomial ps controls)))
  funext x
  let M := move (values ps) controls
  have ctrl (y : Bits (A ⊕ B)) : M y ∘ Sum.inl = y ∘ Sum.inl := rfl
  have targets (y : Bits (A ⊕ B)) (j : B) : M y (.inr j) =
      xor (y (.inr j)) (values ps (y ∘ Sum.inl) j) := by simp [M, move, controls]
  have twice : M (M x) = x := by
    funext i
    cases i with
    | inl a => rfl
    | inr b => simp [targets, ctrl]
  change run (List.replicate n (layer (fun _ => .T))) (fun y => cleanInput ψ (M y)) (M x) = _
  rw [repeat_phase, twice]
  by_cases h : ∀ j, x (.inr j) = false
  · have e : M x ∘ Sum.inr = values ps (x ∘ Sum.inl) := by funext j; simp [targets, h, Function.comp_apply]
    simp [e, cleanInput, h]
  · simp [cleanInput, h]

omit [DecidableEq B] in
theorem t_factor_eighth (v : B → Bool) : factor (fun _ => .T) v ^ 8 = 1 := by
  rw [factor, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases v i <;> simp [Kind.factor, Kind.root, root_eight]

theorem power_depth (ps : B → Poly A) (n : ℕ) :
    depth (compilePower ps n) = 2 * depth (CoherentWrite.compile ps) + n := by
  have pad := parallel_depth (List.replicate n (layer (A := A) (B := B) (fun _ => .T)))
    ([] : Program (NativeBank.Work (polynomial ps controls)))
  simp only [depth, List.length_replicate, List.length_nil, Nat.max_zero] at pad
  simp only [compilePower, depth, List.length_append, List.length_map, pad]
  omega

end DepthReduction.Circuit.PhaseLayer

namespace DepthReduction.Efficient.Factory
open Circuit Bank CoherentWrite NativeBank ResourceEncoding

variable {A B C P : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
    [DecidableEq C] [Fintype C] [DecidableEq P] [Fintype P]

variable (forward : B → Poly A) (read : C → Poly B) (erase : A → Poly C) (phases : P → Poly A)

noncomputable def phaseWeight (x : Bits A) : ℂ := PhaseLayer.factor (fun _ => .T) (values phases x)

abbrev FactoryWork := PhaseLayer.Work phases ⊕ Compressed.Work forward read erase

noncomputable def liftedPhase (n : ℕ) : Program ((A ⊕ B) ⊕ PhaseLayer.Work phases) :=
  Compressed.lift (Equiv.refl (A ⊕ B)) (PhaseLayer.compilePower phases n)

omit [Fintype B] in
private theorem lifted_phase_depth (n : ℕ) :
    depth (liftedPhase (B := B) phases n) = 2 * depth (CoherentWrite.compile phases) + n := by
  simp only [liftedPhase, Compressed.lift, depth, List.length_map]
  change depth (parallel (PhaseLayer.compilePower phases n) ([] : Program B)) = _
  rw [parallel_depth, PhaseLayer.power_depth]
  simp [depth]

private theorem lifted_phase (n : ℕ) (ψ : Ket (A ⊕ B)) :
    run (liftedPhase phases n) (cleanInput ψ) =
      cleanInput (fun z => phaseWeight phases (z ∘ Sum.inl) ^ n * ψ z) := by
  let E : ((A ⊕ PhaseLayer.Work phases) ⊕ B) ≃ ((A ⊕ B) ⊕ PhaseLayer.Work phases) :=
    Compressed.liftLayout (Equiv.refl (A ⊕ B))
  let φ := relabel E.symm (cleanInput (A := PhaseLayer.Work phases) ψ)
  have recover : relabel E φ = cleanInput (A := PhaseLayer.Work phases) ψ := by
    funext y
    simp [φ, relabel, Function.comp_def]
  rw [liftedPhase, Compressed.lift, ← recover, rename_run]
  funext y
  let z := y ∘ E
  have split := congrFun (Spectator.parallel_slice (PhaseLayer.compilePower phases n) φ (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have merge : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext j
    cases j <;> rfl
  change run _ φ (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) = _ at split
  rw [merge] at split
  change run _ φ z = _
  rw [split]
  have slice (χ : Ket (A ⊕ B)) :
      Spectator.slice (relabel E.symm (cleanInput (A := PhaseLayer.Work phases) χ)) (z ∘ Sum.inr) =
        cleanInput (fun a => χ (Sum.elim a (z ∘ Sum.inr))) := by
    funext t
    change cleanInput χ (Sum.elim t (z ∘ Sum.inr) ∘ E.symm) = _
    have work (w : PhaseLayer.Work phases) : E.symm (.inr w) = .inl (.inr w) := rfl
    have data : (Sum.elim t (z ∘ Sum.inr) ∘ E.symm) ∘ Sum.inl =
        Sum.elim (t ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    simp only [cleanInput,Function.comp_apply,work,data,Sum.elim_inl]
  rw [show Spectator.slice φ (z ∘ Sum.inr) = _ from slice ψ, PhaseLayer.power_exact]
  have out := congrFun (slice (fun y => phaseWeight phases (y ∘ Sum.inl)^n * ψ y)) (z ∘ Sum.inl)
  have rhs : relabel E.symm (cleanInput (A := PhaseLayer.Work phases)
      (fun y => phaseWeight phases (y ∘ Sum.inl)^n * ψ y)) z =
      cleanInput (A := PhaseLayer.Work phases)
        (fun a => phaseWeight phases a ^ n * ψ (Sum.elim a (z ∘ Sum.inr))) (z ∘ Sum.inl) := by
    rw [← merge]
    exact out
  have undoNames : z ∘ E.symm = y := by
    funext j
    simp [z, Function.comp_def]
  unfold relabel at rhs
  rw [undoNames] at rhs
  exact rhs.symm

private theorem lifted_phase_cancel (ψ : Ket (A ⊕ B)) :
    run (liftedPhase phases 7) (run (liftedPhase phases 1) (cleanInput ψ)) = cleanInput ψ := by
  rw [lifted_phase, lifted_phase]
  apply congrArg cleanInput
  funext z
  rw [← mul_assoc, ← pow_add]
  exact (congrArg (· * ψ z) (PhaseLayer.t_factor_eighth (values phases (z ∘ Sum.inl)))).trans (one_mul _)

noncomputable def phasedEncoding : Program ((A ⊕ B) ⊕ FactoryWork forward read erase phases) :=
  onSharedData (liftedPhase phases 1) (Compressed.compile forward read erase)

noncomputable def unphasedEncoding : Program ((A ⊕ B) ⊕ FactoryWork forward read erase phases) :=
  onSharedDataReverse (liftedPhase phases 7) (Compressed.uncompile forward read erase)

private theorem inverse_transform (ψ : Ket (A ⊕ B)) :
    run (Compressed.uncompile forward read erase)
      (run (Compressed.compile forward read erase) (cleanInput ψ)) = cleanInput ψ := by
  rw [Compressed.exact_action, Compressed.uncompile_exact]
  congr 1
  funext z
  simp [Function.comp_def]

theorem encoding_cancel (ψ : Ket (A ⊕ B)) :
    run (unphasedEncoding forward read erase phases)
      (run (phasedEncoding forward read erase phases) (cleanInput ψ)) = cleanInput ψ :=
  onSharedDataReverse_cancel _ _ _ _ _ (lifted_phase phases 1)
    (lifted_phase_cancel phases) (inverse_transform forward read erase) ψ

/-- Put all binary seed bits in a uniform superposition, apply the phases,
and load the physical word. -/
noncomputable def prepareCode : Program ((A ⊕ B) ⊕ FactoryWork forward read erase phases) :=
  parallel (parallel [SignedCube.uniformLayer] ([] : Program B)) [] ++
    phasedEncoding forward read erase phases

noncomputable def unprepareCode : Program ((A ⊕ B) ⊕ FactoryWork forward read erase phases) :=
  unphasedEncoding forward read erase phases ++
    parallel (parallel [Inverse.reversed SignedCube.uniformLayer] ([] : Program B)) []

private theorem uniform_cancel (ψ : Ket A) :
    run [Inverse.reversed SignedCube.uniformLayer] (run [SignedCube.uniformLayer] ψ) = ψ := by
  have empty (b : Bool) :
      (Inverse.correctionLayer (Inverse.reversed (SignedCube.uniformLayer (A := A))) b).gates = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro g hg
    have hm := List.mem_reverse.mp hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    rfl
  simpa only [Inverse.layer, run_cons, run_nil, empty, sweep_nil] using
    Inverse.cancel_layer SignedCube.uniformLayer ψ

theorem unprepareCode_exact (ψ : Ket (A ⊕ B)) :
    run (unprepareCode forward read erase phases)
      (run (prepareCode forward read erase phases) (cleanInput ψ)) = cleanInput ψ := by
  rw [unprepareCode, prepareCode, run_append, run_append, logical_action, encoding_cancel, logical_action]
  apply congrArg cleanInput
  funext z
  have h : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext j; cases j <;> rfl
  conv_lhs => rw [← h]
  conv_rhs => rw [← h]
  change Spectator.slice
    (run (parallel [Inverse.reversed SignedCube.uniformLayer] ([] : Program B))
      (run (parallel [SignedCube.uniformLayer] ([] : Program B)) ψ))
    (z ∘ Sum.inr) (z ∘ Sum.inl) = Spectator.slice ψ (z ∘ Sum.inr) (z ∘ Sum.inl)
  rw [Spectator.parallel_slice, Spectator.parallel_slice, uniform_cancel]

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] [DecidableEq C] [Fintype C] in
private theorem loaded (hd : Function.LeftInverse (values erase ∘ values read) (values forward)) (x : Bits A) :
    Compressed.mapCode forward read erase (inputWord x) = outputWord (values forward x) := by
  change rightMove (values erase ∘ values read) (leftMove (values forward) (inputWord x)) = _
  have h : leftMove (values forward) (inputWord x) = Sum.elim x (values forward x) := by
    funext i
    cases i <;> simp [leftMove, inputWord, Function.comp_def]
  rw [h]
  funext i
  cases i with
  | inl a =>
    change xor (x a) (values erase (values read (values forward x)) a) = false
    rw [show values erase (values read (values forward x)) = x from hd x]
    simp
  | inr b => rfl

/-- The prepared amplitude on each encoded word is its prescribed phase
times the uniform seed normalization, with the seed and scratch cleared. -/
theorem prepareCode_exact (hd : Function.LeftInverse (values erase ∘ values read) (values forward)) :
    run (prepareCode forward read erase phases)
      (cleanInput (cleanInput (A := B) (basis fun _ : A => false))) =
      cleanInput (∑ x : Bits A, (Slots.scale^Fintype.card A * phaseWeight phases x) •
        basis (outputWord (A := A) (values forward x))) := by
  rw [prepareCode, run_append, logical_action, logical_action, phasedEncoding,
    onSharedData_exact _ _ _ _ (lifted_phase phases 1) (Compressed.exact_action forward read erase)]
  apply congrArg cleanInput
  have before : (fun z : Bits (A ⊕ B) => phaseWeight phases (z ∘ Sum.inl)^1 *
      cleanInput (A := B) (run [SignedCube.uniformLayer] (basis fun _ : A => false)) z) =
      ∑ x : Bits A, (Slots.scale^Fintype.card A * phaseWeight phases x) • basis (inputWord (B := B) x) := by
    classical
    funext z
    have eq (x : Bits A) : z = inputWord (B := B) x ↔
        z ∘ Sum.inl = x ∧ ∀ b, z (.inr b) = false := by
      constructor
      · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨h₁,h₂⟩; funext j; cases j with
        | inl a => exact congrFun h₁ a
        | inr b => exact h₂ b
    by_cases hz : ∀ b, z (.inr b) = false <;>
      simp [cleanInput, SignedCube.uniform_action, Finset.sum_apply, basis, eq, hz, mul_ite, mul_comm]
  rw [before]
  classical
  funext z
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← loaded forward read erase hd x]
  simp [basis, Equiv.symm_apply_eq]

private theorem encoding_depth (n : ℕ) :
    depth (liftedPhase (B := B) phases n) + depth (Compressed.compile forward read erase) =
      2 * depth (CoherentWrite.compile phases) + n + depth (CoherentWrite.compile forward) +
        2 * depth (CoherentWrite.compile read) + depth (CoherentWrite.compile erase) := by
  rw [lifted_phase_depth, Compressed.compile, onSharedData_depth, Compressed.decoder_depth]
  omega

/-- This schedule uses the verified native balanced monomial compiler.
The bounds require the word, the linear decoder and the phase polynomials
of the coded resource. -/
theorem codeDepthFor (f p : ℕ) (hf : ∀ j, degreeLE (forward j) f) (hr : ∀ j, degreeLE (read j) 1)
    (he : ∀ j, degreeLE (erase j) 1) (hp : ∀ j, degreeLE (phases j) p) :
    depth (prepareCode forward read erase phases) ≤
        23 + 2 * (20 * (Nat.clog 2 (p+1) - 1) + 7) + (20 * (Nat.clog 2 (f+1) - 1) + 7) ∧
      depth (unprepareCode forward read erase phases) ≤
        29 + 2 * (20 * (Nat.clog 2 (p+1) - 1) + 7) + (20 * (Nat.clog 2 (f+1) - 1) + 7) := by
  have ld := CoherentWrite.depth_tree forward f hf
  have pd := CoherentWrite.depth_tree phases p hp
  have rd := CoherentWrite.depth_linear read hr
  have ed := CoherentWrite.depth_linear erase he
  have start (U : Layer A) :
      depth (parallel (parallel [U] ([] : Program B))
        ([] : Program (FactoryWork forward read erase phases))) = 1 := rfl
  have forwardDep := encoding_depth forward read erase phases 1
  have undoDep := encoding_depth forward read erase phases 7
  rw [Compressed.compile, onSharedData_depth] at undoDep
  constructor
  · rw [prepareCode, phasedEncoding, show ∀ (p q : Program ((A ⊕ B) ⊕
      FactoryWork forward read erase phases)), depth (p++q) = depth p + depth q
        from fun _ _ => List.length_append, start, onSharedData_depth]
    omega
  · rw [unprepareCode, unphasedEncoding, show ∀ (p q : Program ((A ⊕ B) ⊕
      FactoryWork forward read erase phases)), depth (p++q) = depth p + depth q
        from fun _ _ => List.length_append, start, onSharedDataReverse_depth,
      Compressed.uncompile, onSharedDataReverse_depth]
    omega

theorem codeDepth (hf : ∀ j, degreeLE (forward j) 10) (hr : ∀ j, degreeLE (read j) 1)
    (he : ∀ j, degreeLE (erase j) 1) (hp : ∀ j, degreeLE (phases j) 28) :
    depth (prepareCode forward read erase phases) ≤ 264 ∧
      depth (unprepareCode forward read erase phases) ≤ 270 := by
  have h := codeDepthFor forward read erase phases 10 28 hf hr he hp
  exact ⟨h.1.trans (by decide), h.2.trans (by decide)⟩

end DepthReduction.Efficient.Factory
