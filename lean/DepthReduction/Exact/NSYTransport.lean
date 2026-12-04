module

public import DepthReduction.Exact.NSYError

/-! # Transport of full-register NSY clock operators -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYTransport

open Circuit GuardedNative ObliviousAA MixedSelectorClock CleanClockBatch NSYError
open Circuit.FamilyPreparation (Bundle)

noncomputable section

/-- View the amplitude-level linear map in the Euclidean register model. -/
def registerOp {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Ket A →ₗ[ℂ] Ket B) : RegisterKet A →L[ℂ] RegisterKet B :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (P x.ofLp)
    map_add' := by intro x y; exact congrArg (WithLp.toLp 2) (map_add P x.ofLp y.ofLp)
    map_smul' := by intro c x; exact congrArg (WithLp.toLp 2) (map_smul P c x.ofLp) }

theorem registerOp_pairMap {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B) :
    registerOp (pairMap P Q) = Manuscript.tensorOp (registerOp P) (registerOp Q) := by
  apply Manuscript.ext_tensor
  intro x y
  rw [Manuscript.tensorOp_tensor]
  exact congrArg (WithLp.toLp 2) (pairMap_tensor P Q x.ofLp y.ofLp)

theorem registerOp_batchMap {I : Type} {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i)) (is : List I) :
    registerOp (batchMap P is) = batchOperator (fun i => registerOp (P i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change registerOp (pairMap (P i) (batchMap P is)) = _
    rw [registerOp_pairMap, ih]
    rfl

/-- The active operator acts on each fixed selector slice. The
inactive map may be an embedding into a larger retained register. -/
def selectorOp {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : RegisterKet A →L[ℂ] RegisterKet B) :
    RegisterKet (A ⊕ Bit) →L[ℂ] RegisterKet (B ⊕ Bit) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ψ => WithLp.toLp 2 (fun x =>
      (if x (.inr 0) then V else U) (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))
        (x ∘ Sum.inl))
    map_add' := by
      intro x y
      ext w
      let a : RegisterKet A := WithLp.toLp 2 (Spectator.slice x.ofLp (w ∘ Sum.inr))
      let b : RegisterKet A := WithLp.toLp 2 (Spectator.slice y.ofLp (w ∘ Sum.inr))
      exact congrFun (congrArg (fun z : RegisterKet B => z.ofLp)
        (map_add (if w (.inr 0) then V else U) a b)) (w ∘ Sum.inl)
    map_smul' := by
      intro c x
      ext w
      let a : RegisterKet A := WithLp.toLp 2 (Spectator.slice x.ofLp (w ∘ Sum.inr))
      exact congrFun (congrArg (fun z : RegisterKet B => z.ofLp)
        (map_smul (if w (.inr 0) then V else U) c a)) (w ∘ Sum.inl) }

theorem registerOp_controlled {A : Type} [Fintype A] [DecidableEq A]
    (P : Ket A →ₗ[ℂ] Ket A) :
    registerOp (ControlledPauliBlock.controlledMap P) =
      selectorOp (ContinuousLinearMap.id ℂ _) (registerOp P) := by
  ext ψ x
  have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext j
    cases j <;> rfl
  cases h : x (.inr 0)
  · change (if x (.inr 0) then _ else ψ x) =
      ((if x (.inr 0) then registerOp P else ContinuousLinearMap.id ℂ _)
        (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))) (x ∘ Sum.inl)
    simp only [h, Bool.false_eq_true, ite_false, ContinuousLinearMap.id_apply]
    exact (congrArg ψ.ofLp cfg).symm
  · change (if x (.inr 0) then _ else ψ x) =
      ((if x (.inr 0) then registerOp P else ContinuousLinearMap.id ℂ _)
        (WithLp.toLp 2 (Spectator.slice ψ.ofLp (x ∘ Sum.inr)))) (x ∘ Sum.inl)
    simp only [h, ite_true]
    rfl

theorem selectorOp_comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (J K : RegisterKet A →L[ℂ] RegisterKet B)
    (U V : RegisterKet B →L[ℂ] RegisterKet C) :
    (selectorOp U V).comp (selectorOp J K) = selectorOp (U.comp J) (V.comp K) := by
  ext ψ x
  let c := x ∘ Sum.inr
  have slice : (WithLp.toLp 2 (Spectator.slice (selectorOp J K ψ).ofLp c) : RegisterKet B) =
      (if c 0 then K else J) (WithLp.toLp 2 (Spectator.slice ψ.ofLp c)) := by
    ext y
    rfl
  change ((if c 0 then V else U) (WithLp.toLp 2 (Spectator.slice
    (selectorOp J K ψ).ofLp c))) (x ∘ Sum.inl) = _
  rw [slice]
  change _ = (if c 0 then V.comp K else U.comp J)
    (WithLp.toLp 2 (Spectator.slice ψ.ofLp c)) (x ∘ Sum.inl)
  cases c 0 <;> simp only [Bool.false_eq_true, ite_true, ite_false, ContinuousLinearMap.comp_apply]

theorem batchOperator_comp {I : Type} {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]
    (a : (i : I) → RegisterKet (A i) →L[ℂ] RegisterKet (B i))
    (b : (i : I) → RegisterKet (B i) →L[ℂ] RegisterKet (C i)) (is : List I) :
    (batchOperator b is).comp (batchOperator a is) =
      batchOperator (fun i => (b i).comp (a i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (Manuscript.tensorOp (b i) (batchOperator b is)).comp
      (Manuscript.tensorOp (a i) (batchOperator a is)) = _
    rw [Manuscript.tensorOp_comp, ih]
    rfl

/-- The subspace with the exterior selector set to false. -/
def SelectorInactive {L : Type} [Fintype L] [DecidableEq L]
    (ψ : RegisterKet (L ⊕ Bit)) : Prop :=
  ∀ x, x (.inr 0) = true → ψ x = 0

/-- On the inactive subspace the active operator never contributes,
even if the inactive map embeds into a larger retained register. -/
theorem selectorOp_inactive {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (J P T : RegisterKet A →L[ℂ] RegisterKet B)
    (ψ : RegisterKet (A ⊕ Bit)) (h : SelectorInactive ψ) :
    selectorOp J P ψ = selectorOp J T ψ := by
  ext x
  let c := x ∘ Sum.inr
  change ((if c 0 then P else J) (WithLp.toLp 2 (Spectator.slice ψ.ofLp c))) (x ∘ Sum.inl) =
    ((if c 0 then T else J) (WithLp.toLp 2 (Spectator.slice ψ.ofLp c))) (x ∘ Sum.inl)
  cases hc : c 0
  · simp only [Bool.false_eq_true,ite_false]
  · have zero : (WithLp.toLp 2 (Spectator.slice ψ.ofLp c) : RegisterKet A) = 0 := by
      ext y
      exact h (Sum.elim y c) hc
    simp only [ite_true,zero,map_zero]

/-- The shared selector adds no factor to the absolute error. -/
theorem selectorOp_error {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (J P T : RegisterKet A →L[ℂ] RegisterKet B) {ε : ℝ} (close : ‖P-T‖ ≤ ε) :
    ‖selectorOp J P - selectorOp J T‖ ≤ ε := by
  let swapA := Manuscript.wireIsometry (Equiv.sumComm A Bit)
  let swapB := Manuscript.wireIsometry (Equiv.sumComm B Bit)
  have nonneg : 0 ≤ ε := (norm_nonneg _).trans close
  apply ContinuousLinearMap.opNorm_le_bound _ nonneg
  intro ψ
  let out := (selectorOp J P - selectorOp J T) ψ
  change ‖out‖ ≤ ε * ‖ψ‖
  have slice (s : Bit → Bool) : Manuscript.rightSlice (swapB out) s =
      if s 0 then (P-T) (Manuscript.rightSlice (swapA ψ) s) else 0 := by
    ext x
    have input : (WithLp.toLp 2 (Spectator.slice ψ.ofLp s) : RegisterKet A) =
        Manuscript.rightSlice (swapA ψ) s := by
      ext y
      apply congrArg ψ.ofLp
      funext j
      cases j <;> rfl
    change ((if s 0 then P else J) (WithLp.toLp 2 (Spectator.slice ψ.ofLp s))) x -
      ((if s 0 then T else J) (WithLp.toLp 2 (Spectator.slice ψ.ofLp s))) x = _
    rw [input]
    cases s 0 <;> simp
  rw [← swapA.norm_map ψ, ← swapB.norm_map out]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).mp
  rw [Manuscript.norm_sq_slices, mul_pow, Manuscript.norm_sq_slices (swapA ψ), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [slice, ← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).mpr
  cases h : s 0
  · simpa only [h, Bool.false_eq_true, ite_false, norm_zero] using
      (mul_nonneg nonneg (norm_nonneg (Manuscript.rightSlice (swapA ψ) s)))
  · simp only [ite_true]
    exact ((P-T).le_opNorm _).trans (mul_le_mul_of_nonneg_right close (norm_nonneg _))

/-- The physical broadcast, parallel middle, and unbroadcast clock
realizes the tensor of the very same certified site maps on the
active slice, with every copy and private flag returned to zero. -/
theorem native_batch_operator {I : Type} {A F : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program ((A i ⊕ Bit) ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ)) (is : List I) :
    let L := Bundle A is ⊕ Bit
    let W := Bundle (fun _ : I => Bit) is ⊕ Bundle F is
    ∃ r : Program (L ⊕ W), depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      (Manuscript.nativeIsometry r).toContinuousLinearMap.comp (cleanEmbedding L W).toContinuousLinearMap =
        (cleanEmbedding L W).toContinuousLinearMap.comp
          (selectorOp (ContinuousLinearMap.id ℂ _) (batchOperator (fun i => registerOp (P i)) is)) := by
  dsimp only
  obtain ⟨r,d,h⟩ := native_clean_batch p P hp is
  refine ⟨r,d,?_⟩
  rw [← registerOp_batchMap, ← registerOp_controlled]
  ext ψ x
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Manuscript.nativeIsometry_apply]
  have inp : (cleanEmbedding (Bundle A is ⊕ Bit) (Bundle (fun _ : I => Bit) is ⊕ Bundle F is) ψ).ofLp = cleanInput ψ.ofLp := by
    funext y
    exact cleanEmbedding_apply _ y
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [inp,h,cleanEmbedding_apply]
  rfl

/-- Per-site full-workspace certificates imply a physical shared-selector
clock error. Each input embedding initializes that site's retained
reference separately. The output includes all potentially leaked work. -/
theorem native_batch_absolute_error {I : Type} {L A F : I → Type}
    [∀ i, Fintype (L i)] [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program ((A i ⊕ Bit) ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ))
    (J T : (i : I) → RegisterKet (L i) →L[ℂ] RegisterKet (A i))
    (ε : I → ℝ) (p₁ : ∀ i, ‖(registerOp (P i)).comp (J i)‖ ≤ 1) (t₁ : ∀ i, ‖T i‖ ≤ 1)
    (close : ∀ i, ‖(registerOp (P i)).comp (J i) - T i‖ ≤ ε i) (is : List I) :
    let V := Bundle A is ⊕ Bit
    let W := Bundle (fun _ : I => Bit) is ⊕ Bundle F is
    let embed := (cleanEmbedding V W).toContinuousLinearMap
    let B := batchOperator J is
    ∃ r : Program (V ⊕ W), depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp B B)) -
        embed.comp (selectorOp B (batchOperator T is))‖ ≤ (is.map ε).sum := by
  dsimp only
  obtain ⟨r,d,h⟩ := native_batch_operator p P hp is
  refine ⟨r,d,?_⟩
  let V := Bundle A is ⊕ Bit
  let W := Bundle (fun _ : I => Bit) is ⊕ Bundle F is
  let embed := (cleanEmbedding V W).toContinuousLinearMap
  let B := batchOperator J is
  let E := batchOperator (fun i => (registerOp (P i)).comp (J i)) is
  have act : (Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp B B)) =
      embed.comp (selectorOp B E) := by
    rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc,
      selectorOp_comp, ContinuousLinearMap.id_comp, batchOperator_comp]
  change ‖(Manuscript.nativeIsometry r).toContinuousLinearMap.comp (embed.comp (selectorOp B B)) -
    embed.comp (selectorOp B (batchOperator T is))‖ ≤ _
  rw [act, ← ContinuousLinearMap.comp_sub]
  have err := selectorOp_error B E (batchOperator T is)
    (batch_absolute_error _ _ ε p₁ t₁ close is)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (Manuscript.isometry_opNorm_le_one _) err (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)


/-- The placed clock implements the transported active tensor on the
same ambient layout and acts trivially on every spectator wire. -/
theorem native_batch_placed_operator {I V M D E : Type} {A F : I → Type}
    [Fintype V] [Fintype M] [Fintype D] [Fintype E]
    [DecidableEq V] [DecidableEq M] [DecidableEq D] [DecidableEq E]
    [∀ i, Fintype (A i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (F i)]
    (p : (i : I) → Program ((A i ⊕ Bit) ⊕ F i))
    (P : (i : I) → Ket (A i) →ₗ[ℂ] Ket (A i))
    (hp : ∀ i ψ, run (p i) (cleanInput ψ) =
      cleanInput (ControlledPauliBlock.controlledMap (P i) ψ)) (is : List I)
    (data : (Bundle A is ⊕ Bit) ⊕ D ≃ V)
    (work : (Bundle (fun _ : I => Bit) is ⊕ Bundle F is) ⊕ E ≃ M) :
    let embed := (cleanEmbedding V M).toContinuousLinearMap
    let T := Manuscript.tensorOp
      (selectorOp (ContinuousLinearMap.id ℂ _) (batchOperator (fun i => registerOp (P i)) is))
      (ContinuousLinearMap.id ℂ (RegisterKet D))
    ∃ r : Program (V ⊕ M), depth r = (is.map fun i => depth (p i)).foldr max 0 + 2 ∧
      (Manuscript.nativeIsometry r).toContinuousLinearMap.comp embed =
        embed.comp ((Manuscript.wireIsometry data).toContinuousLinearMap.comp
          (T.comp (Manuscript.wireIsometry data.symm).toContinuousLinearMap)) := by
  dsimp only
  obtain ⟨mid,dm,hm⟩ := native_clean_batch p P hp is
  obtain ⟨r,dr,hr⟩ := NSYClock.place_clean_clock data work mid _ hm
  refine ⟨r,dr.trans dm,?_⟩
  have pair := registerOp_pairMap (ControlledPauliBlock.controlledMap (batchMap P is))
    (LinearMap.id : Ket D →ₗ[ℂ] Ket D)
  change _ = Manuscript.tensorOp _ (ContinuousLinearMap.id ℂ (RegisterKet D)) at pair
  rw [← registerOp_batchMap, ← registerOp_controlled, ← pair]
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Manuscript.nativeIsometry_apply]
  have inp : (cleanEmbedding V M ψ).ofLp = cleanInput ψ.ofLp := by
    funext y
    exact cleanEmbedding_apply _ y
  rw [inp,hr,cleanEmbedding_apply]
  rfl

/-- The active phase-site map has the same absolute error after
initializing its private retained reference, in the precise form used
by `native_batch_absolute_error`. -/
theorem guarded_active_tensor_input {W : Type} [Fintype W] [DecidableEq W]
    (v : Program (Bit ⊕ W)) (θ ε : ℝ) (hε : 0 ≤ ε)
    (close : Manuscript.CleanApprox v (CleanMixedClock.phaseBasis θ).toLinearIsometry.toContinuousLinearMap ε) :
    let χ := cleanEmbedding Bit W (LocalSynthesis.ket false)
    let J := branchVectors (S := Bit) (fun _ => χ)
    let T := branchVectors (fun s : Bit → Bool =>
      (if s 0 then Complex.exp ((θ : ℂ)*Complex.I) else 1) • χ)
    ‖(registerOp (WorkspacePhasePair.guardedReference (WorkspacePhasePair.pairMap v))).comp J - T‖ ≤ 2*ε := by
  dsimp only
  let χ := cleanEmbedding Bit W (LocalSynthesis.ket false)
  let χ' : RegisterKet (Bit ⊕ W) :=
    WithLp.toLp 2 (WorkspacePhasePair.pairMap v χ.ofLp)
  let w (s : Bit → Bool) := if s 0 then χ' else χ
  have act : (registerOp (WorkspacePhasePair.guardedReference (WorkspacePhasePair.pairMap v))).comp
      (branchVectors (S := Bit) (fun _ => χ)) = branchVectors w := by
    ext ψ x
    let s := x ∘ Sum.inl
    let y := x ∘ Sum.inr
    let inp := (branchVectors (S := Bit) (fun _ => χ) ψ).ofLp
    have si : Spectator.rightSlice inp s = ψ s • χ.ofLp := by
      funext t
      rfl
    change (if s 0 then WorkspacePhasePair.pairMap v (Spectator.rightSlice inp s) y
      else ψ s * χ y) = ψ s * w s y
    rw [si,map_smul]
    cases h : s 0 <;> simp only [w,h,Bool.false_eq_true,ite_true,ite_false]
    rfl
  change ‖(registerOp (WorkspacePhasePair.guardedReference (WorkspacePhasePair.pairMap v))).comp
    (branchVectors (S := Bit) (fun _ => χ)) - _‖ ≤ _
  rw [act]
  apply branchVectors_error _ _ _ (by positivity)
  intro s
  cases h : s 0
  · simp only [w,h,Bool.false_eq_true,ite_false,one_smul]
    change ‖χ-χ‖ ≤ 2*ε
    rw [sub_self,norm_zero]
    positivity
  · have eq : χ.ofLp = cleanInput (LocalSynthesis.ket false).ofLp := by
      funext x
      exact cleanEmbedding_apply _ x
    simp only [w,h,ite_true]
    change ‖χ' - Complex.exp ((θ : ℂ)*Complex.I) • χ‖ ≤ _
    simpa only [χ',eq] using WorkspacePhasePair.bounded_angle_error v θ ε close

/-- Reassembling the exact ideal sites recovers the source clock in
its original order, including clocks with no gates. -/
theorem recover_ideal_clock {W : Type} [DecidableEq W] (l : CLayer W)
    (ok : ∀ g ∈ l.gates, g.NativePhase) :
    ∃ (localGate : (i : NSYClock.Site l) → CGate (NSYClock.Wires l i)),
      (∀ i, (localGate i).NativePhase) ∧
      List.ofFn (fun i => (localGate i).rename (Function.Embedding.subtype _)) = l.gates := by
  classical
  have restrict (i : NSYClock.Site l) :
      ∃ g : CGate (NSYClock.Wires l i),
        g.NativePhase ∧ g.rename (Function.Embedding.subtype _) = l.gates.get i :=
    NSYClock.restrict_gate _ (ok _ (List.get_mem _ _))
  choose g h using restrict
  refine ⟨g,fun i => (h i).1,?_⟩
  exact (congrArg List.ofFn (funext fun i => (h i).2)).trans (List.ofFn_get _)

/-- Sequentially compose the checked ideal clock operators, in
source order, on the full retained register. -/
theorem ideal_fold_eq {W : Type} [Fintype W] [DecidableEq W] (p : CProgram W) (ψ : RegisterKet W) :
    (p.foldl (fun x l => registerOp (csweepLinear l.gates) x) ψ).ofLp = crun p ψ.ofLp := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih =>
    rw [List.foldl_cons, ih]
    change crun p (csweepLinear l.gates ψ.ofLp) = crun p (csweep l.gates ψ.ofLp)
    rw [csweepLinear_apply]

/-- The ideal fold for the normalized phase-one source is exact.
Instantiate `U` separately with the unitary in each target embedding. -/
theorem normalize_nsy_ideal_fold (nsy : NSYControlled) :
    ∃ C E : ℕ, ∀ (m : ℕ) (U : LocalUnitary m),
      ∃ (R : Paper.Composition.Register) (q : CProgram ((Fin m ⊕ Unit) ⊕ R.Wire)),
        NativePhase q ∧ cdepth q ≤ 8 * (GeneralizedParallel.generalizedDepth * nsy.depthCap) ∧
        (∀ ψ : RegisterKet (Fin m ⊕ Unit),
          q.foldl (fun x l => registerOp (csweepLinear l.gates) x) (cleanEmbedding _ R.Wire ψ) =
            cleanEmbedding _ R.Wire (WithLp.toLp 2 (controlled U ψ.ofLp))) ∧
        let n := nsy.widthConstant * (2^m+2)^nsy.widthExponent
        Fintype.card ((Fin m ⊕ Unit) ⊕ R.Wire) ≤ 2 * (n+n*(C*(n+4)^E)) := by
  obtain ⟨C,E,h⟩ := NSYClock.normalize_nsy_absolute nsy
  refine ⟨C,E,fun m U => ?_⟩
  obtain ⟨R,q,ok,d,act,w⟩ := h m U
  refine ⟨R,q,ok,d,?_,w⟩
  intro ψ
  apply WithLp.ofLp_injective
  rw [ideal_fold_eq]
  have inp (φ : RegisterKet (Fin m ⊕ Unit)) :
      (cleanEmbedding (Fin m ⊕ Unit) R.Wire φ).ofLp = cleanInput φ.ofLp := by
    funext x
    exact cleanEmbedding_apply _ x
  rw [inp,act,inp]


end

end DepthReduction.Exact.SmallRegister.NSYTransport
