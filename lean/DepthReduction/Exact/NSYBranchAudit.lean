module

public import DepthReduction.Exact.NSYRouting
public import DepthReduction.Exact.BranchAudit
public import DepthReduction.Exact.CleanCompression
public import DepthReduction.Exact.AbsoluteCollapse
public import DepthReduction.HadamardFree

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.NSYBranchAudit

open Circuit GuardedNative ObliviousAA NSYRouting NSYBranches NSYTransport BranchAudit
open AbsoluteCollapse (PolynomialWidth)
open scoped InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 1024

/-- The adjoint of the coordinate injection reads its selected coordinates. -/
private theorem coordinateCompression {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ↪ J) (v : EuclideanSpace ℂ J) (i : I) :
    (ContinuousLinearMap.adjoint (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).toContinuousLinearMap) v i =
      v (e i) := by
  let E := LinearIsometry.piLpExtendByZero 2 ℂ ℂ e
  have h := ContinuousLinearMap.adjoint_inner_right E.toContinuousLinearMap
    (EuclideanSpace.single i 1) v
  change ⟪EuclideanSpace.single i 1, (ContinuousLinearMap.adjoint E.toContinuousLinearMap) v⟫_ℂ =
    ⟪E (EuclideanSpace.single i 1), v⟫_ℂ at h
  dsimp only [E, EuclideanSpace.single] at h
  rw [LinearIsometry.piLpExtendByZero_apply_single] at h
  change ⟪EuclideanSpace.single i 1, (ContinuousLinearMap.adjoint E.toContinuousLinearMap) v⟫_ℂ =
    ⟪EuclideanSpace.single (e i) 1, v⟫_ℂ at h
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h

/-- Isometric compression cannot increase operator-norm error. -/
private theorem compression_error {I J : Type} [Fintype I] [Fintype J]
    (E : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (A T : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J) (ε : ℝ)
    (err : ‖A - T‖ ≤ ε) :
    let J₀ := E.toContinuousLinearMap
    let P := ContinuousLinearMap.adjoint J₀
    ‖P.comp (A.comp J₀) - P.comp (T.comp J₀)‖ ≤ ε := by
  dsimp only
  let J₀ := E.toContinuousLinearMap
  let P := ContinuousLinearMap.adjoint J₀
  have j : ‖J₀‖ ≤ 1 := E.norm_toContinuousLinearMap_le
  have p : ‖P‖ ≤ 1 := by simpa [P, ContinuousLinearMap.adjoint.norm_map] using j
  have eq : P.comp (A.comp J₀) - P.comp (T.comp J₀) = P.comp ((A-T).comp J₀) := by
    ext x
    simp
  change ‖P.comp (A.comp J₀) - P.comp (T.comp J₀)‖ ≤ ε
  rw [eq]
  calc
    _ ≤ ‖P‖ * ‖(A-T).comp J₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(A-T).comp J₀‖ := mul_le_of_le_one_left (norm_nonneg _) p
    _ ≤ ‖A-T‖ * ‖J₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A-T‖ := mul_le_of_le_one_right (norm_nonneg _) j
    _ ≤ ε := err

/-- A full-workspace estimate against a logical operator bounds the ordinary
native zero-block error, even with leakage into private work. -/
theorem nativeBlockOperator_of_isometry_error {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R))
    (T : RegisterKet L →L[ℂ] RegisterKet L) (ε : ℝ)
    (err : let J := (cleanEmbedding L R).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap.comp J - J.comp T‖ ≤ ε) :
    ‖nativeBlockOperator p - T‖ ≤ ε := by
  apply nativeBlockOperator_error p T ε ((norm_nonneg _).trans err)
  intro ψ
  exact ((ContinuousLinearMap.le_opNorm _ ψ).trans
    (mul_le_mul_of_nonneg_right err (norm_nonneg _)))

/-- Insert both active selector bits. -/
def activeCoords (L : Type) : (L → Bool) ↪ (((L ⊕ Unit) ⊕ Bit) → Bool) where
  toFun x := Sum.elim (Sum.elim x (fun _ => true)) (fun _ => true)
  inj' _ _ h := funext fun i => congrFun h (.inl (.inl i))

private theorem activeEmbedding_apply {L : Type} [Fintype L] [DecidableEq L]
    (ψ : RegisterKet L) (x : ((L ⊕ Unit) ⊕ Bit) → Bool) :
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ (activeCoords L) ψ x =
      if x (.inl (.inr ())) = true ∧ x (.inr 0) = true then ψ (x ∘ Sum.inl ∘ Sum.inl) else 0 := by
  classical
  have cfg : x ∈ Set.range (activeCoords L) ↔ x (.inl (.inr ())) = true ∧ x (.inr 0) = true := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩
      refine ⟨x ∘ Sum.inl ∘ Sum.inl,?_⟩
      funext j
      rcases j with ((j|j)|j)
      · rfl
      · cases j
        exact a.symm
      · have : j = 0 := Subsingleton.elim _ _
        subst j
        exact b.symm
  by_cases h : x ∈ Set.range (activeCoords L)
  · obtain ⟨y,rfl⟩ := h
    change Function.extend (activeCoords L) ψ.ofLp 0 ((activeCoords L) y) = _
    rw [Function.Injective.extend_apply (activeCoords L).injective]
    rfl
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero h]
    exact (ite_eq_right (fun hc => h (cfg.mpr hc))).symm

/-- Relate the zero block on raw kets to the operator used by the audit. -/
theorem nativeBlockOperator_apply {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R))
    (ψ : RegisterKet L) (x : L → Bool) :
    nativeBlockOperator p ψ x = FreshBlocks.block (run p) ψ.ofLp x := by
  change (ContinuousLinearMap.adjoint (cleanEmbedding L R).toContinuousLinearMap)
    (Manuscript.nativeIsometry p (cleanEmbedding L R ψ)) x = _
  rw [cleanCompression_apply,Manuscript.nativeIsometry_apply]
  have h : (cleanEmbedding L R ψ).ofLp = cleanInput ψ.ofLp :=
    funext (cleanEmbedding_apply ψ)
  rw [h]
  rfl

/-- Compress the actual and ideal selected operators to both active selector
words. This preserves the full-workspace error budget. -/
theorem extracted_block_error {m : ℕ} {R S : Type} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (p : Program (((Fin m ⊕ Unit) ⊕ Bit) ⊕ R)) (r : Program (Fin m ⊕ S))
    (U : LocalUnitary m) (ε : ℝ)
    (selected : ∀ ψ, FreshBlocks.block (run p) ψ =
      ControlledPauliBlock.controlledMap (activeBlock p) ψ)
    (extract : ∀ ψ, FreshBlocks.block (run r) ψ = pinnedMap (activeBlock p) ψ)
    (err : let J := (cleanEmbedding ((Fin m ⊕ Unit) ⊕ Bit) R).toContinuousLinearMap
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap.comp J -
        J.comp (selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (innerControlled U)))‖ ≤ ε) :
    ‖nativeBlockOperator r - U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ε := by
  let e := activeCoords (Fin m)
  let E := LinearIsometry.piLpExtendByZero 2 ℂ ℂ e
  let J := E.toContinuousLinearMap
  let P := ContinuousLinearMap.adjoint J
  let T := selectorOp (ContinuousLinearMap.id ℂ _) (registerOp (innerControlled U))
  have actual : P.comp ((nativeBlockOperator p).comp J) = nativeBlockOperator r := by
    ext1 ψ
    apply WithLp.ofLp_injective
    funext x
    change P (nativeBlockOperator p (E ψ)) x = nativeBlockOperator r ψ x
    rw [coordinateCompression, nativeBlockOperator_apply, nativeBlockOperator_apply,
      selected, extract]
    change activeBlock p (Spectator.slice (E ψ).ofLp (fun _ => true))
      (Sum.elim x (fun _ => true)) = pinnedMap (activeBlock p) ψ.ofLp x
    have sl : Spectator.slice (E ψ).ofLp (fun _ => true) =
        fun z => if z (.inr ()) then ψ (z ∘ Sum.inl) else 0 := by
      funext z
      change E ψ (Sum.elim z (fun _ => true)) = _
      rw [activeEmbedding_apply]
      simp only [Sum.elim_inl,Sum.elim_inr, and_true]
      rfl
    rw [sl]
    rfl
  have ideal : P.comp (T.comp J) = U.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 ψ
    apply WithLp.ofLp_injective
    funext x
    change P (T (E ψ)) x = U ψ x
    rw [coordinateCompression]
    change innerControlled U (Spectator.slice (E ψ).ofLp (fun _ => true))
      (Sum.elim x (fun _ => true)) = U ψ x
    change U (WithLp.toLp 2 (fun y => E ψ (e y))) x = _
    apply congrArg (fun v : RegisterKet (Fin m) => U v x)
    apply WithLp.ofLp_injective
    funext y
    change E ψ (e y) = ψ y
    rw [activeEmbedding_apply]
    rfl
  have h := compression_error E (nativeBlockOperator p) T ε
    (nativeBlockOperator_of_isometry_error p T ε err)
  change ‖P.comp ((nativeBlockOperator p).comp J) - P.comp (T.comp J)‖ ≤ ε at h
  rwa [actual,ideal] at h

private theorem zeroMatrix_basis {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program (L ⊕ R)) (i j : L → Bool) :
    complexEmbedding (nativeZeroMatrix p i j) =
      FreshBlocks.block (run p) (NativeBank.basis j) i := by
  rw [← nativeBlockOperator_column, nativeBlockOperator_apply]
  congr 2
  funext x
  simp [EuclideanSpace.single, NativeBank.basis, eq_comm]

private theorem selected_basis_slice {L : Type} [DecidableEq L]
    (j : L ⊕ Bit → Bool) (c : Bit → Bool) :
    Spectator.slice (NativeBank.basis j) c =
      if c 0 = j (.inr 0) then NativeBank.basis (j ∘ Sum.inl) else 0 := by
  classical
  funext y
  have cfg : Sum.elim y c = j ↔ y = j ∘ Sum.inl ∧ c 0 = j (.inr 0) := by
    constructor
    · intro h
      exact ⟨funext (fun z => congrFun h (.inl z)),congrFun h (.inr 0)⟩
    · rintro ⟨h,k⟩
      funext a
      rcases a with a|a
      · exact congrFun h a
      · have : a = 0 := Subsingleton.elim _ _
        subst a
        exact k
  by_cases h : c 0 = j (.inr 0) <;> simp [Spectator.slice,NativeBank.basis,cfg,h]

private theorem active_basis {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype R]
    (p : Program ((L ⊕ Bit) ⊕ R)) (i j : L ⊕ Bit → Bool)
    (hi : i (.inr 0) = true) (hj : j (.inr 0) = true) :
    activeBlock p (NativeBank.basis (j ∘ Sum.inl)) (i ∘ Sum.inl) =
      FreshBlocks.block (run p) (NativeBank.basis j) i := by
  classical
  have cfg (x : L ⊕ Bit → Bool) :
      Sum.elim (x ∘ Sum.inl) (fun _ : Bit => true) = x ↔ x (.inr 0) = true := by
    constructor
    · intro h
      exact (congrFun h (.inr 0)).symm
    · intro h
      funext a
      rcases a with a|a
      · rfl
      · have : a = 0 := Subsingleton.elim _ _
        subst a
        exact h.symm
  have input : activeKet (NativeBank.basis (j ∘ Sum.inl)) = NativeBank.basis j := by
    have slice := selected_basis_slice j (fun _ => true)
    simp only [hj,ite_true] at slice
    rw [← slice]
    funext x
    change (if x (.inr 0) then NativeBank.basis j
      (Sum.elim (x ∘ Sum.inl) (fun _ => true)) else 0) = _
    by_cases h : x (.inr 0) = true
    · rw [ite_eq_left h, (cfg x).mpr h]
    · have ne : x ≠ j := by intro eq; exact h (eq ▸ hj)
      simp [h,NativeBank.basis,ne]
  change linearRun p (cleanInput (activeKet (NativeBank.basis (j ∘ Sum.inl))))
    (Sum.elim (Sum.elim (i ∘ Sum.inl) (fun _ => true)) (fun _ => false)) = _
  rw [linearRun_apply,input,(cfg i).mpr hi]
  rfl

/-- Sign transfer preserves the whole inactive identity sector and the
zero cross-terms, so the signed program can be routed by the same selector
compiler. The exact claim is about the initialized zero block. -/
theorem signed_selected {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (p : Program ((L ⊕ Bit) ⊕ R))
    (selected : ∀ ψ, FreshBlocks.block (run p) ψ =
      ControlledPauliBlock.controlledMap (activeBlock p) ψ) :
    ∃ q : Program ((L ⊕ Bit) ⊕ (R ⊕ Fin 1)), depth q ≤ 3*depth p+16 ∧
      (∀ i j, sigma (nativeZeroMatrix q i j) = nativeZeroMatrix p i j) ∧
      (∀ ψ, FreshBlocks.block (run q) ψ =
        ControlledPauliBlock.controlledMap (activeBlock q) ψ) := by
  classical
  obtain ⟨q,dq,signed⟩ := SigmaNative.native_branch_second_embedding_work p
  refine ⟨q,dq,signed,?_⟩
  have scalar (i j : L ⊕ Bit → Bool) (v : K8) (hv : sigma v = v)
      (hp : FreshBlocks.block (run p) (NativeBank.basis j) i = complexEmbedding v) :
      FreshBlocks.block (run q) (NativeBank.basis j) i = complexEmbedding v := by
    rw [← zeroMatrix_basis] at hp ⊢
    have eq := complexEmbedding.injective hp
    rw [← signed i j] at eq
    have qv := congrArg sigma eq
    rw [sigma_involutive,hv] at qv
    rw [qv]
  have basis_eq (j i : L ⊕ Bit → Bool) :
      FreshBlocks.block (run q) (NativeBank.basis j) i =
        ControlledPauliBlock.controlledMap (activeBlock q) (NativeBank.basis j) i := by
    by_cases hi : i (.inr 0) = true
    · by_cases hj : j (.inr 0) = true
      · change FreshBlocks.block (run q) (NativeBank.basis j) i = if i (.inr 0) = true then
          activeBlock q (Spectator.slice (NativeBank.basis j) (i ∘ Sum.inr)) (i ∘ Sum.inl)
          else NativeBank.basis j i
        rw [ite_eq_left hi,selected_basis_slice]
        simp only [Function.comp_apply,hi,hj,ite_true]
        exact (active_basis q i j hi hj).symm
      · have z : FreshBlocks.block (run q) (NativeBank.basis j) i = complexEmbedding 0 := by
          apply scalar i j 0 (map_zero _)
          rw [selected]
          simp [ControlledPauliBlock.controlledMap,hi,hj,selected_basis_slice]
        simpa [ControlledPauliBlock.controlledMap,hi,hj,selected_basis_slice] using z
    · by_cases eq : i = j
      · subst j
        have z : FreshBlocks.block (run q) (NativeBank.basis i) i = complexEmbedding 1 := by
          apply scalar i i 1 (map_one _)
          rw [selected]
          simp [ControlledPauliBlock.controlledMap,hi,NativeBank.basis]
        simpa [ControlledPauliBlock.controlledMap,hi,NativeBank.basis] using z
      · have z : FreshBlocks.block (run q) (NativeBank.basis j) i = complexEmbedding 0 := by
          apply scalar i j 0 (map_zero _)
          rw [selected]
          simp [ControlledPauliBlock.controlledMap,hi,NativeBank.basis,eq]
        simpa [ControlledPauliBlock.controlledMap,hi,NativeBank.basis,eq] using z
  have op : nativeBlockOperator q =
      registerOp (ControlledPauliBlock.controlledMap (activeBlock q)) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun ((L ⊕ Bit) → Bool) ℂ).toBasis.ext
    intro j
    change nativeBlockOperator q (EuclideanSpace.basisFun _ ℂ j) =
      registerOp (ControlledPauliBlock.controlledMap (activeBlock q)) (EuclideanSpace.basisFun _ ℂ j)
    rw [EuclideanSpace.basisFun_apply]
    apply WithLp.ofLp_injective
    funext i
    rw [nativeBlockOperator_apply]
    have eq : (EuclideanSpace.single j (1 : ℂ)).ofLp = NativeBank.basis j := by
      funext x
      simp [EuclideanSpace.single, NativeBank.basis, eq_comm]
    change FreshBlocks.block (run q) (EuclideanSpace.single j (1 : ℂ)).ofLp i =
      ControlledPauliBlock.controlledMap (activeBlock q) (EuclideanSpace.single j (1 : ℂ)).ofLp i
    rw [eq,basis_eq]
  intro ψ
  funext i
  have h := congrFun (congrArg (fun f : RegisterKet (L ⊕ Bit) →L[ℂ] RegisterKet (L ⊕ Bit) =>
    (f (WithLp.toLp 2 ψ)).ofLp) op) i
  rw [nativeBlockOperator_apply] at h
  exact h

/-- The standalone extracted block reads exactly the active submatrix of
the original physical selected source. -/
theorem extracted_zeroMatrix {L R S : Type}
    [Fintype L] [Fintype R] [Fintype S] [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (p : Program (((L ⊕ Unit) ⊕ Bit) ⊕ R)) (r : Program (L ⊕ S))
    (extract : ∀ ψ, FreshBlocks.block (run r) ψ = pinnedMap (activeBlock p) ψ)
    (i j : L → Bool) :
    nativeZeroMatrix r i j = nativeZeroMatrix p (activeCoords L i) (activeCoords L j) := by
  apply complexEmbedding.injective
  change complexEmbedding (nativeZeroMatrix r i j) =
    complexEmbedding (nativeZeroMatrix p (activeCoords L i) (activeCoords L j))
  rw [zeroMatrix_basis,zeroMatrix_basis,extract]
  have ip : activeCoords L i (.inr 0) = true := rfl
  have jp : activeCoords L j (.inr 0) = true := rfl
  rw [← active_basis p _ _ ip jp]
  change activeBlock p (fun z => if z (.inr ()) then NativeBank.basis j (z ∘ Sum.inl) else 0)
    (Sum.elim i (fun _ => true)) =
      activeBlock p (NativeBank.basis (Sum.elim j (fun _ => true))) (Sum.elim i (fun _ => true))
  apply congrArg (fun ψ => activeBlock p ψ (Sum.elim i (fun _ => true)))
  funext z
  have cfg : z = Sum.elim j (fun _ : Unit => true) ↔ z ∘ Sum.inl = j ∧ z (.inr ()) = true := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,k⟩
      funext a
      rcases a with a|a
      · exact congrFun h a
      · cases a
        exact k
  by_cases h : z (.inr ()) = true <;> simp [h,NativeBank.basis,cfg]

/-- The averaged ket block and the audited matrix have the same ordinary
embedding, with the original absolute phase of both branches. -/
theorem hth_register_average {L R S : Type}
    [Fintype L] [Fintype R] [Fintype S] [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (n : ℕ) (p : Program (L ⊕ R)) (q : Program (L ⊕ S))
    (A B : Ket L →ₗ[ℂ] Ket L)
    (hp : ∀ ψ, FreshBlocks.block (run p) ψ = A ψ)
    (hq : ∀ ψ, FreshBlocks.block (run q) ψ = B ψ) :
    registerOp (majorityWeight n (realZeroBias : ℂ) • A +
        (1-majorityWeight n (realZeroBias : ℂ)) • B) =
      HTHProjection.entryOperator complexEmbedding (fun i j =>
        HTHProjection.selectorEntry n (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)) := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (L → Bool) ℂ).toBasis.ext
  intro j
  let c := majorityWeight n (realZeroBias : ℂ)
  let C : Matrix (L → Bool) (L → Bool) K8 := fun i j =>
    HTHProjection.selectorEntry n (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)
  change registerOp (c • A + (1-c) • B) (EuclideanSpace.basisFun _ ℂ j) =
    HTHProjection.entryOperator complexEmbedding C (EuclideanSpace.basisFun _ ℂ j)
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective
  funext i
  have eq : (EuclideanSpace.single j (1 : ℂ)).ofLp = NativeBank.basis j := by
    funext x
    simp [EuclideanSpace.single, NativeBank.basis, eq_comm]
  change ((c • A + (1-c) • B) (EuclideanSpace.single j (1 : ℂ)).ofLp) i =
    ((Matrix.toEuclideanLin (C.map complexEmbedding))
      (EuclideanSpace.single j 1)).ofLp i
  rw [eq,Matrix.ofLp_toLpLin]
  change c * A (NativeBank.basis j) i + (1-c)*B (NativeBank.basis j) i =
    ((C.map complexEmbedding).mulVec (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one,← hp,← hq,← zeroMatrix_basis,← zeroMatrix_basis]
  exact (HTHProjection.selectorEntry_embedding n _ _).symm

/-- Compose two actual selected NSY schedules into the HTH middle, with
the second branch physically transported through the sign embedding. The
audit is for the same two extracted blocks that the middle dispatches. -/
theorem signed_middle_audit_width (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled)
    : ∃ W₀ : ℕ → ℕ, PolynomialWidth W₀ ∧ Monotone W₀ ∧
    ∀ (m : ℕ) (U₀ U₁ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8),
    HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap →
    HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U =
      U₁.toContinuousLinearEquiv.toContinuousLinearMap →
    let L := Fin m
    let W := Fin (2*(2*m+7)+1)
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ (R S : Paper.Composition.Register) (p : Program (L ⊕ R.Wire)) (q : Program (L ⊕ S.Wire))
      (A B : Ket L →ₗ[ℂ] Ket L)
      (mid : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ (R.Wire ⊕ S.Wire))),
      depth mid ≤ 4*(D*(D'+2))+16+4*(toffoliDepth+30) ∧
      Fintype.card R.Wire ≤ W₀ (2^m) ∧ Fintype.card S.Wire ≤ W₀ (2^m) ∧
      depth p ≤ 3*(D*(D'+2))+40 ∧ depth q ≤ 3*(D*(D'+2))+40 ∧
      (∀ ψ, FreshBlocks.block (run p) ψ = A ψ) ∧
      (∀ ψ, FreshBlocks.block (run q) ψ = B ψ) ∧
      (∀ ψ, FreshBlocks.block (run mid) ψ =
        HTHProjection.flagDispatch (fun b => if b then HTHProjection.approximationDispatch A
          else HTHProjection.approximationDispatch B) ψ) ∧
      let C : Matrix (L → Bool) (L → Bool) K8 := fun i j =>
        HTHProjection.selectorEntry (2*(2*m+7)+1) (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)
      ‖HTHProjection.entryOperator complexEmbedding C-HTHProjection.entryOperator complexEmbedding U‖ ≤
        1/(32*((2 : ℝ)^m)^2) ∧
      ‖HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) C -
          HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤
        1/(32*((2 : ℝ)^m)^2) := by
  obtain ⟨B,Q,K,C,compile⟩ := budgeted_nsy_branch_uniform vas nsy
  let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
  let k := 2*(7+B+1)+2
  let Qw (n : ℕ) := Q*(n+2)^K
  let site (n : ℕ) := Manuscript.Assembly.widthConstant*((vas.ancillaryConstant+2)*
    (vas.depthConstant+1)*k^2)^8 *
      (n+2)^(16+(Manuscript.Assembly.ordinaryExponent*((vas.depthConstant+1)^2*9))*k)
  let M (n : ℕ) := D*Qw n*(Qw n*C+2+(1+site n))
  let cap (n : ℕ) := 3+Qw n+M n
  let v := PolynomialWidth.identity
  have two : PolynomialWidth (fun n => n+2) := v.add (PolynomialWidth.constant 2)
  have w : PolynomialWidth Qw := (PolynomialWidth.constant Q).mul (two.pow K)
  have ts : PolynomialWidth site := (PolynomialWidth.constant _).mul (two.pow _)
  have tm : PolynomialWidth M := ((PolynomialWidth.constant D).mul w).mul
    (((w.mul (PolynomialWidth.constant C)).add (PolynomialWidth.constant 2)).add
      ((PolynomialWidth.constant 1).add ts))
  refine ⟨cap,((PolynomialWidth.constant 3).add w).add tm,?_,?_⟩
  · intro x y h
    dsimp [cap,M,Qw,site]
    gcongr
  intro m U₀ U₁ U u₀ u₁
  dsimp only
  obtain ⟨R₀,M₀,p₀,d₀,w₀,z₀,e₀,i₀⟩ := compile m U₀
  obtain ⟨R₁,M₁,p₁,d₁,w₁,z₁,e₁,i₁⟩ := compile m U₁
  have h₀ := zero_block_of_inactive p₀ i₀
  have h₁ := zero_block_of_inactive p₁ i₁
  obtain ⟨s,ds,sigma_eq,hs⟩ := signed_selected p₁ h₁
  obtain ⟨p,dp,hp⟩ := native_pinned_active p₀ _ h₀
  obtain ⟨q₁,_,hq₁⟩ := native_pinned_active p₁ _ h₁
  obtain ⟨q,dq,hq⟩ := native_pinned_active s _ hs
  obtain ⟨r₀,d₀',hr₀⟩ := native_hth_arm_of_selected (W := Fin (2*(2*m+7)+1)) p₀ _ h₀ true
  obtain ⟨r₁,d₁',hr₁⟩ := native_hth_arm_of_selected (W := Fin (2*(2*m+7)+1)) s _ hs false
  let A := pinnedMap (activeBlock p₀)
  let B := pinnedMap (activeBlock s)
  have hr₁' ψ : FreshBlocks.block (run r₁) ψ =
      HTHProjection.flagDispatch (fun b => if b then LinearMap.id else HTHProjection.approximationDispatch B) ψ := by
    rw [hr₁]
    congr 1
    funext b
    cases b <;> rfl
  obtain ⟨mid,dmid,hm⟩ := native_hth_flag_dispatch r₀ r₁ A B hr₀ hr₁'
  let R : Paper.Composition.Register := ⟨(Unit ⊕ Bit) ⊕ (R₀.Wire ⊕ M₀.Wire),inferInstance,inferInstance⟩
  let S : Paper.Composition.Register :=
    ⟨(Unit ⊕ Bit) ⊕ ((R₁.Wire ⊕ M₁.Wire) ⊕ Fin 1),inferInstance,inferInstance⟩
  refine ⟨R,S,p,q,A,B,mid,?_,?_,?_,?_,?_,hp,hq,?_,?_⟩
  · rw [dmid]
    omega
  · change Fintype.card ((Unit ⊕ Bit) ⊕ (R₀.Wire ⊕ M₀.Wire)) ≤ _
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    change Fintype.card R₀.Wire ≤ Qw (2^m) at w₀
    change Fintype.card M₀.Wire ≤ M (2^m) at z₀
    dsimp [cap]
    omega
  · change Fintype.card ((Unit ⊕ Bit) ⊕ ((R₁.Wire ⊕ M₁.Wire) ⊕ Fin 1)) ≤ _
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    change Fintype.card R₁.Wire ≤ Qw (2^m) at w₁
    change Fintype.card M₁.Wire ≤ M (2^m) at z₁
    dsimp [cap]
    omega
  · omega
  · omega
  · intro ψ
    rw [hm]
    congr 1
    funext b
    cases b <;> rfl
  have ep := extracted_block_error p₀ p U₀ _ h₀ hp e₀
  have eq := extracted_block_error p₁ q₁ U₁ _ h₁ hq₁ e₁
  have transfer : HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom)
      (nativeZeroMatrix q) = nativeBlockOperator q₁ := by
    rw [← entryOperator_native]
    have matrix : (nativeZeroMatrix q).map (complexEmbedding.comp sigma.toAlgHom) =
        (nativeZeroMatrix q₁).map complexEmbedding := by
      ext i j
      change complexEmbedding (sigma (nativeZeroMatrix q i j)) = complexEmbedding (nativeZeroMatrix q₁ i j)
      rw [extracted_zeroMatrix s q hq,extracted_zeroMatrix p₁ q₁ hq₁,sigma_eq]
    simp only [HTHProjection.entryOperator,matrix]
  apply HTHProjection.hth_candidate_two_embedding_error m (nativeZeroMatrix p) (nativeZeroMatrix q) U
  · rw [entryOperator_native,u₀]
    exact ep
  · rw [transfer,u₁]
    exact eq
  · exact (native_branch_contractions q).1
  · exact (native_branch_contractions p).2
  · rw [u₀]
    exact U₀.toLinearIsometry.norm_toContinuousLinearMap_le
  · rw [u₁]
    exact U₁.toLinearIsometry.norm_toContinuousLinearMap_le

theorem signed_middle_audit (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled)
    (m : ℕ) (U₀ U₁ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (u₀ : HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap)
    (u₁ : HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U =
      U₁.toContinuousLinearEquiv.toContinuousLinearMap) :
    let L := Fin m
    let W := Fin (2*(2*m+7)+1)
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    ∃ (R S : Paper.Composition.Register) (p : Program (L ⊕ R.Wire)) (q : Program (L ⊕ S.Wire))
      (A B : Ket L →ₗ[ℂ] Ket L)
      (mid : Program ((((L ⊕ Bit) ⊕ W) ⊕ Unit) ⊕ (R.Wire ⊕ S.Wire))),
      depth mid ≤ 4*(D*(D'+2))+16+4*(toffoliDepth+30) ∧
      (∀ ψ, FreshBlocks.block (run p) ψ = A ψ) ∧
      (∀ ψ, FreshBlocks.block (run q) ψ = B ψ) ∧
      (∀ ψ, FreshBlocks.block (run mid) ψ =
        HTHProjection.flagDispatch (fun b => if b then HTHProjection.approximationDispatch A
          else HTHProjection.approximationDispatch B) ψ) ∧
      let C : Matrix (L → Bool) (L → Bool) K8 := fun i j =>
        HTHProjection.selectorEntry (2*(2*m+7)+1) (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)
      ‖HTHProjection.entryOperator complexEmbedding C-HTHProjection.entryOperator complexEmbedding U‖ ≤
        1/(32*((2 : ℝ)^m)^2) ∧
      ‖HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) C -
          HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤
        1/(32*((2 : ℝ)^m)^2) := by
  obtain ⟨_,_,_,compile⟩ := signed_middle_audit_width vas nsy
  obtain ⟨R,S,p,q,A,B,mid,d,_,_,_,_,hp,hq,hm,audit⟩ := compile m U₀ U₁ U u₀ u₁
  exact ⟨R,S,p,q,A,B,mid,d,hp,hq,hm,audit⟩

/-- The selected HTH candidate has a common dyadic denominator. The
coin polynomial costs two denominator bits per trial. -/
theorem hth_candidate_denominator {L R S : Type}
    [Fintype L] [Fintype R] [Fintype S] [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (n : ℕ) (p : Program (L ⊕ R)) (q : Program (L ⊕ S)) (i j : L → Bool) :
    HasDenominator (2*n + max (p.flatMap Layer.gates).length (q.flatMap Layer.gates).length)
      (HTHProjection.selectorEntry n (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)) := by
  have one : HasDenominator 0 (1 : K8) := HasDenominator.integral eighthIntegers.one_mem
  have bias : HasDenominator 2 zeroBias := by
    unfold HasDenominator zeroBias
    rw [show (2 : K8)^2 * ((2+(ζ+ζ⁻¹))/4) = 2+(ζ+ζ⁻¹) by ring]
    have two : (2 : K8) ∈ eighthIntegers := by
      simpa only [one_add_one_eq_two] using eighthIntegers.add_mem eighthIntegers.one_mem eighthIntegers.one_mem
    exact eighthIntegers.add_mem two (eighthIntegers.add_mem zeta_integral inv_zeta_integral)
  have weight (w : Fin n → Bool) (s : Finset (Fin n)) :
      HasDenominator (2*s.card) (∏ i ∈ s, if w i = false then zeroBias else 1-zeroBias) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
        have da : HasDenominator 2 (if w a = false then zeroBias else 1-zeroBias) := by
          split
          · exact bias
          · exact (one.mono (by decide)).sub bias
        simpa [Nat.mul_add,Nat.add_comm] using da.mul ih
  have maj : HasDenominator (2*n) (majorityWeight n zeroBias) := by
    apply HasDenominator.sum
    intro w _
    split
    · simpa [coinWeight] using weight w Finset.univ
    · exact (HasDenominator.integral eighthIntegers.zero_mem).mono (Nat.zero_le _)
  let g := max (p.flatMap Layer.gates).length (q.flatMap Layer.gates).length
  have dp : HasDenominator g (nativeZeroMatrix p i j) :=
    (fieldRun_basis_denom p _ _).mono (le_max_left _ _)
  have dq : HasDenominator g (nativeZeroMatrix q i j) :=
    (fieldRun_basis_denom q _ _).mono (le_max_right _ _)
  exact (maj.mul dp).add (((one.mono (Nat.zero_le _)).sub maj).mul dq)

/-- The normalized Pauli trace in either embedding is bounded by the
operator error in that embedding. -/
theorem residual_coefficient_norm {m : ℕ} (e : K8 →ₐ[ℚ] ℂ)
    (U C : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (δ : ℝ) (err : ‖HTHProjection.entryOperator e C - HTHProjection.entryOperator e U‖ ≤ δ)
    (a z : Fin m → Bool) :
    ‖e (ResidualPauli.coefficient (U-C) a z)‖ ≤ δ := by
  classical
  have column (M : Matrix (Fin m → Bool) (Fin m → Bool) K8) (i j : Fin m → Bool) :
      HTHProjection.entryOperator e M (EuclideanSpace.single j 1) i = e (M i j) := by
    change ((Matrix.toEuclideanLin (M.map e)) (EuclideanSpace.single j 1)).ofLp i = _
    rw [Matrix.ofLp_toLpLin]
    change ((M.map e).mulVec (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  let T := HTHProjection.entryOperator e U - HTHProjection.entryOperator e C
  have terr : ‖T‖ ≤ δ := (norm_sub_rev _ _).le.trans err
  have entry (i j : Fin m → Bool) : ‖e ((U-C) i j)‖ ≤ δ := by
    have eq : T (EuclideanSpace.single j 1) i = e ((U-C) i j) := by
      change HTHProjection.entryOperator e U (EuclideanSpace.single j 1) i -
        HTHProjection.entryOperator e C (EuclideanSpace.single j 1) i = _
      rw [column,column,Matrix.sub_apply,map_sub]
    rw [← eq]
    apply (PiLp.norm_apply_le _ _).trans
    have h := T.le_opNorm (EuclideanSpace.single j 1)
    have single : ‖(EuclideanSpace.single j 1 : RegisterKet (Fin m))‖ = 1 := by
      rw [EuclideanSpace.single,PiLp.norm_single,norm_one]
    rw [single,mul_one] at h
    exact h.trans terr
  have character (y : Fin m → Bool) : ‖e (ResidualPauli.character z y)‖ = 1 := by
    unfold ResidualPauli.character
    rw [map_prod,norm_prod]
    apply Finset.prod_eq_one
    intro i _
    cases z i && y i <;> simp [ResidualPauli.sign]
  rw [ResidualPauli.coefficient,ResidualPauli.trace_formula,map_div₀,map_pow,map_ofNat,
    norm_div,norm_pow,show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _y : Fin m → Bool, δ := by
      apply Finset.sum_le_sum
      intro y _
      rw [map_mul,norm_mul,character,one_mul]
      exact entry _ _
    _ = _ := by simp [Fintype.card_bool,nsmul_eq_mul,mul_comm]

/-- Every residual Pauli coefficient yields four signed dyadic coordinates
with a shared scaling exponent and the same absolute-error budget. -/
theorem audited_residual_coordinates (m b g : ℕ)
    (U C : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (u : ∀ i j, HasDenominator b (U i j)) (c : ∀ i j, HasDenominator g (C i j))
    (δ : ℝ)
    (err₀ : ‖HTHProjection.entryOperator complexEmbedding C -
      HTHProjection.entryOperator complexEmbedding U‖ ≤ δ)
    (err₁ : ‖HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) C -
      HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤ δ)
    (a z : Fin m → Bool) :
    let n := max b g + m
    let x := ResidualPauli.coefficient (U-C) a z
    let rePart := complexEmbedding ((x+sigma x)/2)
    let imPart := complexEmbedding (ζ⁻¹*((x-sigma x)/2))
    (∃ i j k l : ℤ, (2 : ℝ)^n*rePart.re = i ∧ (2 : ℝ)^n*rePart.im = j ∧
      (2 : ℝ)^n*imPart.re = k ∧ (2 : ℝ)^n*imPart.im = l) ∧
      |rePart.re| ≤ δ ∧ |rePart.im| ≤ δ ∧ |imPart.re| ≤ δ ∧ |imPart.im| ≤ δ := by
  dsimp only
  constructor
  · exact physical_split_denominator
      (residual_trace_denominator m b g _ U C (ResidualPauli.matrix_integral a z) u c)
  · exact split_coefficient_norm _ δ
      (residual_coefficient_norm complexEmbedding U C δ err₀ a z)
      (residual_coefficient_norm (complexEmbedding.comp sigma.toAlgHom) U C δ err₁ a z)

private theorem sum_flatMap_map {I A G : Type} [AddCommMonoid G] (l : List I)
    (f : I → List A) (v : A → G) :
    ((l.flatMap f).map v).sum = (l.map fun i => ((f i).map v).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.sum_append,ih]

/-- Assemble the exact tagged Pauli residual from the two-embedding audit
and common dyadic denominators. The list has four entries per Pauli. -/
theorem audited_tagged_residual (m b g : ℕ)
    (U C : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (u : ∀ i j, HasDenominator b (U i j)) (c : ∀ i j, HasDenominator g (C i j))
    (err₀ : ‖HTHProjection.entryOperator complexEmbedding C -
      HTHProjection.entryOperator complexEmbedding U‖ ≤ 1/(32*((2 : ℝ)^m)^2))
    (err₁ : ‖HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) C -
      HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U‖ ≤
        1/(32*((2 : ℝ)^m)^2)) :
    let n := max b g + m
    ∃ entries : List (ℤ × PhaseTags.TaggedPauli (Fin m)),
      entries.length = 4*((2 : ℕ)^m)^2 ∧ IntervalSelect.signedMass entries ≤ 2^n ∧
      registerOp (((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum) =
        HTHProjection.entryOperator complexEmbedding U - HTHProjection.entryOperator complexEmbedding C := by
  classical
  dsimp only
  let n := max b g + m
  let δ : ℝ := 1/(32*((2 : ℝ)^m)^2)
  let W := Fin m → Bool
  let I := W × W
  let coefficient (t : I) := ResidualPauli.coefficient (U-C) t.1 t.2
  let a (t : I) := complexEmbedding ((coefficient t+sigma (coefficient t))/2)
  let d (t : I) := complexEmbedding (ζ⁻¹*((coefficient t-sigma (coefficient t))/2))
  have coords (t : I) := audited_residual_coordinates m b g U C u c δ err₀ err₁ t.1 t.2
  choose i j k l hi hj hk hl using fun t : I => (coords t).1
  let group (t : I) : List (ℤ × PhaseTags.TaggedPauli (Fin m)) :=
    let P := ResidualPauli.realPauli t.1 t.2
    [(i t,(P,fun _ => false)),(j t,(P,fun b => !b)),(k t,(P,id)),(l t,(P,fun _ => true))]
  let entries := (Finset.univ : Finset I).toList.flatMap group
  have count : Fintype.card I = ((2 : ℕ)^m)^2 := by
    simp [I,W,pow_two]
  have length : entries.length = 4 * Fintype.card I := by
    change ((Finset.univ : Finset I).toList.flatMap group).length = _
    rw [List.length_flatMap,Finset.sum_map_toList]
    simp [group,Nat.mul_comm]
  refine ⟨entries,length.trans (congrArg (4 * ·) count),?_,?_⟩
  · have abscoord (z : ℤ) (x : ℝ) (hz : (2 : ℝ)^n*x = z) (hx : |x| ≤ δ) :
        (z.natAbs : ℝ) ≤ (2 : ℝ)^n*δ := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,← hz,abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have mass (t : I) : (IntervalSelect.signedMass (group t) : ℝ) ≤ 4*((2 : ℝ)^n*δ) := by
      obtain ⟨ha,hb,hc,hd⟩ := (coords t).2
      have ia := abscoord (i t) _ (hi t) ha
      have ja := abscoord (j t) _ (hj t) hb
      have ka := abscoord (k t) _ (hk t) hc
      have la := abscoord (l t) _ (hl t) hd
      simp only [IntervalSelect.signedMass,group,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,Nat.cast_add]
      linarith
    have massSum : IntervalSelect.signedMass entries = ∑ t : I, IntervalSelect.signedMass (group t) := by
      change (((Finset.univ : Finset I).toList.flatMap group).map (fun e => e.1.natAbs)).sum = _
      rw [sum_flatMap_map,Finset.sum_map_toList]
      rfl
    have total : (IntervalSelect.signedMass entries : ℝ) ≤ (2 : ℝ)^n := by
      rw [massSum,Nat.cast_sum]
      calc
        _ ≤ ∑ _t : I, 4*((2 : ℝ)^n*δ) := Finset.sum_le_sum (fun t _ => mass t)
        _ = (2 : ℝ)^n / 8 := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,
            Nat.cast_pow,Nat.cast_ofNat]
          dsimp [δ]
          field_simp
          ring
        _ ≤ _ := by linarith [show (0 : ℝ) ≤ 2^n by positivity]
    exact_mod_cast total
  · let scale := ((2 : ℂ)^n)⁻¹
    have block (t : I) : scale • ((group t).map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
        complexEmbedding (coefficient t) • OrdinarySelect.pauliMap (ResidualPauli.realPauli t.1 t.2) := by
      simpa only [group,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using
        PhaseTags.four_tag_coefficient (ResidualPauli.realPauli t.1 t.2) (coefficient t) n
          (i t) (j t) (k t) (l t) (hi t) (hj t) (hk t) (hl t)
    have operatorSum :
        scale • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
        ∑ t : I, complexEmbedding (coefficient t) • OrdinarySelect.pauliMap (ResidualPauli.realPauli t.1 t.2) := by
      change scale • (((Finset.univ : Finset I).toList.flatMap group).map
        (fun e => e.1 • PhaseTags.taggedMap e.2)).sum = _
      rw [sum_flatMap_map,Finset.sum_map_toList,Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => block t
    rw [operatorSum]
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun W ℂ).toBasis.ext
    intro y
    change registerOp _ (EuclideanSpace.basisFun W ℂ y) =
      (HTHProjection.entryOperator complexEmbedding U - HTHProjection.entryOperator complexEmbedding C)
        (EuclideanSpace.basisFun W ℂ y)
    rw [EuclideanSpace.basisFun_apply]
    apply WithLp.ofLp_injective
    funext x
    have basis : (EuclideanSpace.single y (1 : ℂ)).ofLp = NativeBank.basis y := by
      funext t
      simp [EuclideanSpace.single, NativeBank.basis, eq_comm]
    have column (M : Matrix W W K8) :
        HTHProjection.entryOperator complexEmbedding M (EuclideanSpace.single y 1) x = complexEmbedding (M x y) := by
      change ((Matrix.toEuclideanLin (M.map complexEmbedding)) (EuclideanSpace.single y 1)).ofLp x = _
      rw [Matrix.ofLp_toLpLin]
      change ((M.map complexEmbedding).mulVec (Pi.single y 1)) x = _
      rw [Matrix.mulVec_single_one]
      rfl
    change (∑ t : I, complexEmbedding (coefficient t) • OrdinarySelect.pauliMap
        (ResidualPauli.realPauli t.1 t.2)) (EuclideanSpace.single y (1 : ℂ)).ofLp x =
      HTHProjection.entryOperator complexEmbedding U (EuclideanSpace.single y 1) x -
        HTHProjection.entryOperator complexEmbedding C (EuclideanSpace.single y 1) x
    rw [basis,column,column,← map_sub,← Matrix.sub_apply]
    simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
      smul_eq_mul,ResidualPauli.physical_matrix,← map_mul,← map_sum]
    congr 1
    change (∑ t ∈ (Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W),
      coefficient t * ResidualPauli.matrix t.1 t.2 x y) = (U-C) x y
    rw [Finset.sum_product]
    exact ResidualPauli.reconstruct_entry (U-C) x y

/-- Unitarity in the ordinary embedding implies unitarity in the
signed embedding, since the field involution commutes with conjugation. -/
theorem signed_embedding_unitary {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I K8) (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (h : HTHProjection.entryOperator complexEmbedding M = U.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I,
      HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) M =
        V.toContinuousLinearEquiv.toContinuousLinearMap := by
  let e := complexEmbedding.comp sigma.toAlgHom
  let b := (EuclideanSpace.basisFun I ℂ).toBasis
  let F : Matrix I I K8 := (M.map conjugation).transpose
  have adj₀ : F.map complexEmbedding = (M.map complexEmbedding).conjTranspose := by
    ext i j
    exact complexEmbedding_conjugation (M j i)
  have adj₁ : F.map e = (M.map e).conjTranspose := by
    ext i j
    change complexEmbedding (sigma (conjugation (M j i))) = star (complexEmbedding (sigma (M j i)))
    rw [sigma_conjugation,complexEmbedding_conjugation]
  have source : (M.map complexEmbedding).toEuclideanLin = U.toLinearIsometry.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap h
  have matrix_product (A B : Matrix I I ℂ) :
      (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
    change Matrix.toLin b b (A*B) = (Matrix.toLin b b A).comp (Matrix.toLin b b B)
    exact Matrix.toLin_mul b b b A B
  have matrix_one : (1 : Matrix I I ℂ).toEuclideanLin = LinearMap.id :=
    Matrix.toLin_one b
  have unitary₀ : (M.map complexEmbedding).conjTranspose * M.map complexEmbedding = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [matrix_product,matrix_one,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,source]
    exact U.toLinearIsometry.adjoint_comp_self'
  have lift : F*M = 1 := by
    have eq : (F*M).map complexEmbedding = (1 : Matrix I I K8).map complexEmbedding := by
      rw [Matrix.map_mul (f := complexEmbedding),adj₀,unitary₀,Matrix.map_one] <;> simp
    ext i j
    exact complexEmbedding.injective (congrFun (congrFun eq i) j)
  have unitary₁ : (M.map e).conjTranspose * M.map e = 1 := by
    rw [← adj₁,← Matrix.map_mul (f := e),lift,Matrix.map_one] <;> simp
  let T := HTHProjection.entryOperator e M
  have adjoint : T.toLinearMap.adjoint.comp T.toLinearMap = LinearMap.id := by
    change (M.map e).toEuclideanLin.adjoint.comp (M.map e).toEuclideanLin = LinearMap.id
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,← matrix_product,unitary₁,matrix_one]
  have isom : Isometry T := by
    apply (T.isometry_iff_adjoint_comp_self).mpr
    apply ContinuousLinearMap.coe_injective
    change T.adjoint.toLinearMap.comp T.toLinearMap = LinearMap.id
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    exact adjoint
  let V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ I :=
    ⟨T.toLinearMap, isom.norm_map_of_map_zero T.map_zero⟩
  have surj : Function.Surjective V := by
    exact (LinearMap.injective_iff_surjective (f := V.toLinearMap)).mp V.injective
  exact ⟨LinearIsometryEquiv.ofSurjective V surj,rfl⟩

private theorem signed_hth_inputs_width (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled)
    : ∃ bank address : ℕ → ℕ, PolynomialWidth bank ∧ PolynomialWidth address ∧
    ∀ (m b : ℕ) (U₀ U₁ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8),
    HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap →
    HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U =
      U₁.toContinuousLinearEquiv.toContinuousLinearMap →
    (∀ i j, HasDenominator b (U i j)) →
    let k := 2*m+7
    let L := Fin m
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    let midDepth := 4*(D*(D'+2))+16+4*(toffoliDepth+30)
    ∃ (n : ℕ) (R : Paper.Composition.Register)
      (mid : Program ((((L ⊕ Bit) ⊕ Fin (2*k+1)) ⊕ Unit) ⊕ R.Wire))
      (A B : Ket L →ₗ[ℂ] Ket L) (entries : List (ℤ × PhaseTags.TaggedPauli L)),
      depth mid ≤ midDepth ∧ Fintype.card R.Wire ≤ bank (2^m+b) ∧ n ≤ address (2^m+b) ∧
      (∀ ψ, FreshBlocks.block (run mid) ψ =
        HTHProjection.flagDispatch (fun b => if b then HTHProjection.approximationDispatch A
          else HTHProjection.approximationDispatch B) ψ) ∧
      entries.length = 4*((2 : ℕ)^m)^2 ∧ IntervalSelect.signedMass entries ≤ 2^n ∧
      let c := majorityWeight (2*k+1) (realZeroBias : ℂ)
      ((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
        IntervalSelect.unitaryKetMap U₀ - (c • A + (1-c) • B) := by
  obtain ⟨W₀,w,mono,compile⟩ := signed_middle_audit_width vas nsy
  let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
  let D' := max (5*Manuscript.depthBound+22)
    (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
  let branchDepth := 3*(D*(D'+2))+40
  let bank (x : ℕ) := W₀ x+W₀ x
  let address (x : ℕ) := x+(2*(4*x+15)+branchDepth*(x+W₀ x))+x
  let v := PolynomialWidth.identity
  let c := PolynomialWidth.constant
  have ap : PolynomialWidth address :=
    (v.add (((c 2).mul (((c 4).mul v).add (c 15))).add ((c branchDepth).mul (v.add w)))).add v
  refine ⟨bank,address,w.add w,ap,?_⟩
  intro m b U₀ U₁ U u₀ u₁ target
  dsimp only
  obtain ⟨R,S,p,q,A,B,mid,depthMid,wr,ws,dp,dq,hp,hq,hm,audit₀,audit₁⟩ :=
    compile m U₀ U₁ U u₀ u₁
  let k := 2*m+7
  let C : Matrix (Fin m → Bool) (Fin m → Bool) K8 := fun i j =>
    HTHProjection.selectorEntry (2*k+1) (nativeZeroMatrix p i j) (nativeZeroMatrix q i j)
  have denom (i j : Fin m → Bool) := hth_candidate_denominator (2*k+1) p q i j
  let n := max b (2*(2*k+1) + max (p.flatMap Layer.gates).length (q.flatMap Layer.gates).length) + m
  obtain ⟨entries,entryCount,mass,eq⟩ := audited_tagged_residual m b _ U C target denom audit₀ audit₁
  let c := majorityWeight (2*k+1) (realZeroBias : ℂ)
  let T := c • A + (1-c) • B
  have candidate : registerOp T = HTHProjection.entryOperator complexEmbedding C :=
    hth_register_average (2*k+1) p q A B hp hq
  rw [← candidate,u₀] at eq
  have residualKet : ((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
      IntervalSelect.unitaryKetMap U₀ - T := by
    apply LinearMap.ext
    intro ψ
    funext x
    have h := congrFun (congrArg (fun f : RegisterKet (Fin m) →L[ℂ] RegisterKet (Fin m) =>
      (f (WithLp.toLp 2 ψ)).ofLp) eq) x
    exact h
  let x : ℕ := 2^m+b
  have nx : 2^m ≤ x := Nat.le_add_right _ _
  have mx : m ≤ x := (Nat.lt_two_pow_self (n := m)).le.trans nx
  have wr' := wr.trans (mono nx)
  have ws' := ws.trans (mono nx)
  have countp : (p.flatMap Layer.gates).length ≤ branchDepth*(x+W₀ x) := by
    refine (HadamardFree.gate_count p).trans (Nat.mul_le_mul dp ?_)
    simpa only [Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add mx wr'
  have countq : (q.flatMap Layer.gates).length ≤ branchDepth*(x+W₀ x) := by
    refine (HadamardFree.gate_count q).trans (Nat.mul_le_mul dq ?_)
    simpa only [Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add mx ws'
  refine ⟨n,R.sum S,mid,A,B,entries,depthMid,?_,?_,hm,entryCount,mass,residualKet⟩
  · change Fintype.card (R.Wire ⊕ S.Wire) ≤ bank x
    rw [Fintype.card_sum]
    exact Nat.add_le_add wr' ws'
  · change n ≤ address x
    have gates := max_le countp countq
    have bx : b ≤ x := Nat.le_add_left _ _
    have trials : 2*k+1 ≤ 4*x+15 := by dsimp [k]; omega
    let tail := 2*(4*x+15)+branchDepth*(x+W₀ x)
    have h₀ : b ≤ x+tail := bx.trans (Nat.le_add_right _ _)
    have h₁ : 2*(2*k+1)+max (p.flatMap Layer.gates).length (q.flatMap Layer.gates).length ≤ x+tail :=
      (Nat.add_le_add (Nat.mul_le_mul_left 2 trials) gates).trans (Nat.le_add_left _ _)
    change n ≤ (x+tail)+x
    exact Nat.add_le_add (max_le h₀ h₁) mx

private theorem signed_hth_inputs (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled)
    (m : ℕ) (U₀ U₁ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (u₀ : HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap)
    (u₁ : HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U =
      U₁.toContinuousLinearEquiv.toContinuousLinearMap)
    (b : ℕ) (target : ∀ i j, HasDenominator b (U i j)) :
    let k := 2*m+7
    let L := Fin m
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    let midDepth := 4*(D*(D'+2))+16+4*(toffoliDepth+30)
    ∃ (n : ℕ) (R : Paper.Composition.Register)
      (mid : Program ((((L ⊕ Bit) ⊕ Fin (2*k+1)) ⊕ Unit) ⊕ R.Wire))
      (A B : Ket L →ₗ[ℂ] Ket L) (entries : List (ℤ × PhaseTags.TaggedPauli L)),
      depth mid ≤ midDepth ∧
      (∀ ψ, FreshBlocks.block (run mid) ψ =
        HTHProjection.flagDispatch (fun b => if b then HTHProjection.approximationDispatch A
          else HTHProjection.approximationDispatch B) ψ) ∧
      entries.length = 4*((2 : ℕ)^m)^2 ∧ IntervalSelect.signedMass entries ≤ 2^n ∧
      let c := majorityWeight (2*k+1) (realZeroBias : ℂ)
      ((2 : ℂ)^n)⁻¹ • (entries.map (fun e => e.1 • PhaseTags.taggedMap e.2)).sum =
        IntervalSelect.unitaryKetMap U₀ - (c • A + (1-c) • B) := by
  obtain ⟨_,_,_,_,compile⟩ := signed_hth_inputs_width vas nsy
  obtain ⟨n,R,mid,A,B,es,d,_,_,hm,len,mass,residual⟩ := compile m b U₀ U₁ U u₀ u₁ target
  exact ⟨n,R,mid,A,B,es,d,hm,len,mass,residual⟩

/-- Clean synthesis up to a common phase of a dyadic target whose two embeddings are unitary.
The physical signed HTH and tagged residual are constructed from the two
explicit synthesis certificates. -/
theorem signed_hth_amplify (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled)
    (m : ℕ) (U₀ U₁ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (u₀ : HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap)
    (u₁ : HTHProjection.entryOperator (complexEmbedding.comp sigma.toAlgHom) U =
      U₁.toContinuousLinearEquiv.toContinuousLinearMap)
    (b : ℕ) (target : ∀ i j, HasDenominator b (U i j)) :
    let k := 2*m+7
    let L := Fin m
    let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
    let D' := max (5*Manuscript.depthBound+22)
      (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
    let midDepth := 4*(D*(D'+2))+16+4*(toffoliDepth+30)
    ∃ (n : ℕ) (X R S : Paper.Composition.Register)
      (out : CProgram (L ⊕ ((Bit ⊕ ((Fin (2*k+1) ⊕ X.Wire) ⊕ (Fin (n+1) ⊕ R.Wire))) ⊕ S.Wire))),
      SeparatedClocks out ∧ CClean out (fun ψ => (U₀ (WithLp.toLp 2 ψ)).ofLp) ∧
      cdepth out ≤ 6*(5*Manuscript.depthBound+midDepth+15+
        (1260*Manuscript.depthBound+4426)+2)+2*(70*Manuscript.depthBound+256) := by
  dsimp only
  let k := 2*m+7
  obtain ⟨n,R,mid,A,B,entries,depthMid,hm,_,mass,residualKet⟩ :=
    signed_hth_inputs vas nsy m U₀ U₁ U u₀ u₁ b target
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,compile⟩ := HTHProjection.amplify_hth_with_tagged_residual
  obtain ⟨X,P,Q,out,sep,clean,d,_,_,_⟩ := compile k n mid A B hm entries mass U₀ residualKet
  refine ⟨n,X,P,Q,out,sep,clean,d.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 6
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left depthMid _) _) _) _)) _

/-- The signed HTH and dyadic residual compile through a native-only OAA.
The extra zero reflection also removes the OAA output sign. -/
theorem signed_hth_amplify_native_width (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled) :
    ∃ (bound : ℕ) (width : ℕ → ℕ), PolynomialWidth width ∧ ∀ (m b : ℕ) (U₀ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8),
      HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap →
      (∀ i j, HasDenominator b (U i j)) →
      ∃ (R : Paper.Composition.Register) (out : Program (Fin m ⊕ R.Wire)),
        depth out ≤ bound ∧ Fintype.card (Fin m ⊕ R.Wire) ≤ width (2^m+b) ∧
        ∀ ψ, run out (cleanInput ψ) = cleanInput (U₀ (WithLp.toLp 2 ψ)).ofLp := by
  let D := 8*(GeneralizedParallel.generalizedDepth*nsy.depthCap)
  let D' := max (5*Manuscript.depthBound+22)
    (max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)))
  let midDepth := 4*(D*(D'+2))+16+4*(toffoliDepth+30)
  obtain ⟨bank,address,bpoly,apoly,inputs⟩ := signed_hth_inputs_width vas nsy
  obtain ⟨Hc,He,hth⟩ := HTHProjection.native_hth_approximation_arm
  obtain ⟨K,C,E,M,F,G,J,V,tags⟩ := PhaseTags.native_controlled_tagged_padded_block
  obtain ⟨Oc,Oe,amplify⟩ := amplify_native_exact
  let trials (x : ℕ) := 4*x+15
  let hwork (x : ℕ) := 1+2*(Hc*(trials x+4)^He)+bank x
  let size (x : ℕ) := 4*x^2+3
  let rwork (x : ℕ) := (K*(address x+2) + size x +
      size x*(2*(address x+3))*(C*(address x+8)^E) + size x*(1+2*x)*M) +
    (2 + F*(address x+2) + size x +
      size x*(2*(address x+3))*(G*(address x+8)^J) + size x*5*V)
  let work (x : ℕ) := 1+((trials x+hwork x)+(address x+1+rwork x))
  let total (x : ℕ) := x+work x+Oc*(work x+5)^Oe
  let v := PolynomialWidth.identity
  let c := PolynomialWidth.constant
  have tp : PolynomialWidth trials := ((c 4).mul v).add (c 15)
  have hp : PolynomialWidth hwork :=
    ((c 1).add ((c 2).mul ((c Hc).mul ((tp.add (c 4)).pow He)))).add bpoly
  have sp : PolynomialWidth size := ((c 4).mul (v.pow 2)).add (c 3)
  have rp : PolynomialWidth rwork := by
    let s2 := apoly.add (c 2)
    let s3 := (c 2).mul (apoly.add (c 3))
    let s8 := apoly.add (c 8)
    let selectors := sp.mul s3
    let first := (((((c K).mul s2).add sp).add (selectors.mul ((c C).mul (s8.pow E)))).add
      ((sp.mul ((c 1).add ((c 2).mul v))).mul (c M)))
    let second := (((((c 2).add ((c F).mul s2)).add sp).add
      (selectors.mul ((c G).mul (s8.pow J)))).add ((sp.mul (c 5)).mul (c V)))
    exact first.add second
  have wp : PolynomialWidth work := (c 1).add ((tp.add hp).add ((apoly.add (c 1)).add rp))
  have poly : PolynomialWidth total := (v.add wp).add ((c Oc).mul ((wp.add (c 5)).pow Oe))
  refine ⟨6*(5*Manuscript.depthBound+midDepth+15+
    (1260*Manuscript.depthBound+4426)+2)+3*(70*Manuscript.depthBound+256),total,poly,?_⟩
  intro m b U₀ U u₀ target
  obtain ⟨U₁,u₁⟩ := signed_embedding_unitary U U₀ u₀
  obtain ⟨n,R,mid,A,B,entries,depthMid,bankBound,addressBound,hm,listLength,mass,residualKet⟩ :=
    inputs m b U₀ U₁ U u₀ u₁ target
  let k := 2*m+7
  let c := majorityWeight (2*k+1) (realZeroBias : ℂ)
  let T := c • A + (1-c) • B
  obtain ⟨X,p,dp,wx,hp⟩ := hth k mid A B hm
  obtain ⟨Y,q,dq,wy,hq⟩ := tags n entries mass
  obtain ⟨r,dr,hr⟩ := OrdinarySelect.native_projected_pair p q
  have dispatch (ψ : Ket (Fin m ⊕ Bit)) : FreshBlocks.block (run r) ψ =
      IntervalSelect.dispatch (fun w => if w 0 then IntervalSelect.unitaryKetMap U₀ - T else T) ψ := by
    rw [hr,hq,residualKet,hp]
    funext x
    let w := x ∘ Sum.inr
    have slice : Spectator.slice (HTHProjection.approximationDispatch T ψ) w =
        (if w 0 then LinearMap.id else T) (Spectator.slice ψ w) := by
      funext y
      rfl
    change (if w 0 then (IntervalSelect.unitaryKetMap U₀ - T)
        (Spectator.slice (HTHProjection.approximationDispatch T ψ) w) (x ∘ Sum.inl)
        else HTHProjection.approximationDispatch T ψ x) = _
    change _ = (if w 0 then IntervalSelect.unitaryKetMap U₀ - T else T)
      (Spectator.slice ψ w) (x ∘ Sum.inl)
    rw [slice]
    cases h : x (.inr 0) <;> simp [h,HTHProjection.approximationDispatch,IntervalSelect.dispatch,w]
  let half := IntervalSelect.projectedProgram r
  have halfBlock (ψ : RegisterKet (Fin m)) : FreshBlocks.block (run half) ψ.ofLp =
      (2⁻¹ : ℂ) • (U₀ ψ).ofLp :=
    IntervalSelect.binary_residual_projected_half_block r T (IntervalSelect.unitaryKetMap U₀ - T)
      (IntervalSelect.unitaryKetMap U₀) rfl dispatch ψ.ofLp
  obtain ⟨Z,out,clean,dout,wout⟩ := amplify half U₀ halfBlock
  let Work : Paper.Composition.Register :=
    ⟨(Bit ⊕ ((Fin (2*k+1) ⊕ X.Wire) ⊕ (Fin (n+1) ⊕ Y.Wire))) ⊕ Z.Wire,
      inferInstance,inferInstance⟩
  refine ⟨Work,out,?_,?_,clean⟩
  · have halfDepth : depth half ≤ 5*Manuscript.depthBound+midDepth+15 +
        (1260*Manuscript.depthBound+4426)+2 := by
      rw [show depth half = depth r+2 from IntervalSelect.projectedProgram_depth r,dr]
      exact Nat.add_le_add_right (Nat.add_le_add
        (dp.trans (Nat.add_le_add_right (Nat.add_le_add_left depthMid _) _)) dq) _
    exact dout.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 halfDepth) _)
  · let x : ℕ := 2^m+b
    have nx : 2^m ≤ x := Nat.le_add_right _ _
    have mx : m ≤ x := (Nat.lt_two_pow_self (n := m)).le.trans nx
    have tr : 2*k+1 ≤ trials x := by dsimp [k,trials]; omega
    have xs : Fintype.card X.Wire ≤ hwork x := wx.trans (by
      dsimp [hwork]
      have h : 2*k+5 ≤ trials x+4 := by omega
      gcongr)
    have es : entries.length+3 ≤ size x := by
      rw [listLength]
      dsimp [size]
      gcongr
    have ys : Fintype.card Y.Wire ≤ rwork x := wy.trans (by
      dsimp [rwork]
      simp only [Fintype.card_fin]
      gcongr)
    let Awork := Bit ⊕ ((Fin (2*k+1) ⊕ X.Wire) ⊕ (Fin (n+1) ⊕ Y.Wire))
    have aw : Fintype.card Awork ≤ work x := by
      simp only [Awork,work,Fintype.card_sum,Fintype.card_fin]
      gcongr
    change Fintype.card (Fin m ⊕ (Awork ⊕ Z.Wire)) ≤ total x
    refine wout.trans ?_
    simp only [Awork,Fintype.card_sum,Fintype.card_fin] at aw
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add (Nat.add_le_add mx aw)
      (Nat.mul_le_mul_left Oc (Nat.pow_le_pow_left (Nat.add_le_add_right aw 5) Oe))

theorem signed_hth_amplify_native (vas : Manuscript.VasconcelosBounded) (nsy : NSYControlled) :
    ∃ bound : ℕ, ∀ (m b : ℕ) (U₀ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8),
      HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap →
      (∀ i j, HasDenominator b (U i j)) →
      ∃ (R : Paper.Composition.Register) (out : Program (Fin m ⊕ R.Wire)),
        depth out ≤ bound ∧
        ∀ ψ, run out (cleanInput ψ) = cleanInput (U₀ (WithLp.toLp 2 ψ)).ofLp := by
  obtain ⟨bound,_,_,compile⟩ := signed_hth_amplify_native_width vas nsy
  refine ⟨bound,?_⟩
  intro m b U₀ U ordinary target
  obtain ⟨R,out,d,_,clean⟩ := compile m b U₀ U ordinary target
  exact ⟨R,out,d,clean⟩

/-- Theorem 3.2 with a uniform polynomial width and depth `h_*`,
using the compressor's common-phase clean convention. -/
theorem signed_hth_amplify_depthBound_width (vas : Manuscript.VasconcelosBounded)
    (nsy : NSYControlled) :
    ∃ C E : ℕ, ∀ (m b : ℕ) (U₀ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8),
      HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap →
      (∀ i j, HasDenominator b (U i j)) →
      ∃ (R : Paper.Composition.Register) (out : Program (Fin m ⊕ R.Wire)),
        Clean out (fun ψ => (U₀ (WithLp.toLp 2 ψ)).ofLp) ∧ depth out ≤ Manuscript.depthBound ∧
        Fintype.card (Fin m ⊕ R.Wire) ≤ C*(2^m+b+2)^E := by
  obtain ⟨B,w,poly,compile⟩ := signed_hth_amplify_native_width vas nsy
  obtain ⟨C,E,h⟩ := (AbsoluteCollapse.nativeWidth_polynomial B).comp poly
  refine ⟨C*2^E,E,?_⟩
  intro m b U₀ U ordinary target
  obtain ⟨S,raw,draw,wraw,clean⟩ := compile m b U₀ U ordinary target
  obtain ⟨R,out,action,depthOut,wout⟩ := CleanCompression.compress_native S raw
    (fun ψ => (U₀ (WithLp.toLp 2 ψ)).ofLp) (w (2^m+b)) B wraw draw clean
  refine ⟨R,out,action,depthOut,wout.trans ((h (2^m+b)).trans ?_)⟩
  have base (x : ℕ) : x+4 ≤ 2*(x+2) := by omega
  have powBound := Nat.pow_le_pow_left (base (2^m+b)) E
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ powBound

theorem signed_hth_amplify_depthBound (vas : Manuscript.VasconcelosBounded)
    (nsy : NSYControlled) (m b : ℕ) (U₀ : LocalUnitary m) (U : Matrix (Fin m → Bool) (Fin m → Bool) K8)
    (ordinary : HTHProjection.entryOperator complexEmbedding U = U₀.toContinuousLinearEquiv.toContinuousLinearMap)
    (target : ∀ i j, HasDenominator b (U i j)) :
    ∃ (R : Paper.Composition.Register) (out : Program (Fin m ⊕ R.Wire)),
      Clean out (fun ψ => (U₀ (WithLp.toLp 2 ψ)).ofLp) ∧ depth out ≤ Manuscript.depthBound := by
  obtain ⟨_,_,compile⟩ := signed_hth_amplify_depthBound_width vas nsy
  obtain ⟨R,out,action,d,_⟩ := compile m b U₀ U ordinary target
  exact ⟨R,out,action,d⟩

/-- The ordinary embedding of a native word is its actual operator. -/
theorem native_word_entryOperator {W : Type} [Fintype W] [DecidableEq W] (p : Program W) :
    HTHProjection.entryOperator complexEmbedding (SigmaNative.nativeMatrix p) =
      (Manuscript.nativeIsometry p).toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (W → Bool) ℂ).toBasis.ext
  intro j
  change HTHProjection.entryOperator complexEmbedding (SigmaNative.nativeMatrix p)
    (EuclideanSpace.basisFun _ ℂ j) = Manuscript.nativeIsometry p (EuclideanSpace.basisFun _ ℂ j)
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective
  funext i
  have eq : (EuclideanSpace.single j (1 : ℂ)).ofLp = NativeBank.basis j := by
    funext x
    simp [EuclideanSpace.single, NativeBank.basis, eq_comm]
  change ((Matrix.toEuclideanLin ((SigmaNative.nativeMatrix p).map complexEmbedding))
    (EuclideanSpace.single j 1)).ofLp i = Manuscript.nativeIsometry p (EuclideanSpace.single j 1) i
  rw [Matrix.ofLp_toLpLin,Manuscript.nativeIsometry_apply]
  change (((SigmaNative.nativeMatrix p).map complexEmbedding).mulVec (Pi.single j 1)) i =
    run p (EuclideanSpace.single j (1 : ℂ)).ofLp i
  rw [Matrix.mulVec_single_one,eq]
  change complexEmbedding (SigmaNative.nativeMatrix p i j) = _
  unfold SigmaNative.nativeMatrix
  have act := congrFun (fieldRun_embedding p
    (fun x => if x = j then 1 else 0)) i
  have basis : (fun x => if x = j then (1 : ℂ) else 0) = NativeBank.basis j := by
    funext x
    by_cases h : x = j <;> simp [NativeBank.basis,h]
  simpa [Function.comp_def,apply_ite,basis] using act

/-- The one-qubit approximation certificate supplies the entire error.
The replacement cleans its work and has the fixed native compression depth. -/
theorem one_qubit_clean_approx_width (vas : Manuscript.VasconcelosBounded)
    (nsy : NSYControlled) (sk : SolovayKitaevOne)
    : ∃ C E : ℕ, ∀ (U : LocalUnitary 1) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (p : Program (Fin 1)) (z : ℂ) (R : Paper.Composition.Register)
      (out : Program (Fin 1 ⊕ R.Wire)),
      ‖z‖ = 1 ∧ FanoutExpansion.OrdinaryProgram p ∧
      (p.map fun l => l.gates.length).sum ≤ sk.scale*(Manuscript.synthesisPrecision ε+1)^sk.exponent ∧
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap -
        z • U.toLinearIsometry.toContinuousLinearMap‖ ≤ ε ∧
      Clean out (run p) ∧ depth out ≤ Manuscript.depthBound ∧
      Fintype.card R.Wire ≤ C*(Manuscript.synthesisPrecision ε+1)^E ∧
      Manuscript.CleanApprox out U.toLinearIsometry.toContinuousLinearMap ε := by
  obtain ⟨C,E,compile⟩ := signed_hth_amplify_depthBound_width vas nsy
  refine ⟨C*(sk.scale+4)^E,sk.exponent*E,?_⟩
  intro U ε pos small
  obtain ⟨p,z,hz,ordinary,pcount,approx⟩ := sk.approximate U ε pos small
  let V := WorkspacePhasePair.asUnitary p
  let M := SigmaNative.nativeMatrix p
  have hm : HTHProjection.entryOperator complexEmbedding M = V.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [native_word_entryOperator]
    ext1 ψ
    apply WithLp.ofLp_injective
    funext x
    change Manuscript.nativeIsometry p ψ x = WorkspacePhasePair.asUnitary p ψ x
    rw [Manuscript.nativeIsometry_apply]
    exact (congrFun (WorkspacePhasePair.asUnitary_apply p ψ) x).symm
  obtain ⟨R,out,action',depthOut,w⟩ := compile 1
    (p.flatMap Layer.gates).length V M hm (fun i j => fieldRun_basis_denom p j i)
  have exactWord : (fun ψ : Ket (Fin 1) => (V (WithLp.toLp 2 ψ)).ofLp) = run p := by
    funext ψ
    exact WorkspacePhasePair.asUnitary_apply p (WithLp.toLp 2 ψ)
  have action : Clean out (run p) := exactWord ▸ action'
  refine ⟨p,z,R,out,hz,ordinary,pcount,approx,action,depthOut,?_,?_⟩
  · have card : Fintype.card R.Wire ≤ Fintype.card (Fin 1 ⊕ R.Wire) :=
      Fintype.card_le_of_injective Sum.inr Sum.inr_injective
    refine card.trans (w.trans ?_)
    let t := (Manuscript.synthesisPrecision ε+1)^sk.exponent
    have one : 1 ≤ t := Nat.succ_le_of_lt (by dsimp [t]; positivity)
    have gate : (p.flatMap Layer.gates).length ≤ sk.scale*t := by
      simpa only [List.length_flatMap] using pcount
    have base : 2^1+(p.flatMap Layer.gates).length+2 ≤ (sk.scale+4)*t := by
      rw [Nat.add_mul]
      have h := Nat.mul_le_mul_left 4 one
      omega
    rw [pow_mul,Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base E)
  · obtain ⟨a,ha,physical⟩ := action
    let J := cleanEmbedding (Fin 1) R.Wire
    apply Manuscript.cleanApprox_of_pointwise pos.le (a*z) (by simp [ha,hz])
    intro ψ
    have act : Manuscript.nativeIsometry out (J ψ) = a • J (Manuscript.nativeIsometry p ψ) := by
      apply WithLp.ofLp_injective
      funext x
      have embed (v : RegisterKet (Fin 1)) : (J v).ofLp = cleanInput v.ofLp :=
        funext (cleanEmbedding_apply v)
      have word : (Manuscript.nativeIsometry p ψ).ofLp = run p ψ.ofLp :=
        funext (Manuscript.nativeIsometry_apply p ψ)
      simpa only [Manuscript.nativeIsometry_apply,embed,word,PiLp.smul_apply,Pi.smul_apply] using
        congrFun (physical ψ.ofLp) x
    rw [act]
    change ‖a • J (Manuscript.nativeIsometry p ψ) - (a*z) • J (U ψ)‖ ≤ _
    rw [← smul_smul,← smul_sub,norm_smul,ha,one_mul,← map_smul,← map_sub,J.norm_map]
    exact ((ContinuousLinearMap.le_opNorm _ ψ).trans
      (mul_le_mul_of_nonneg_right approx (norm_nonneg _)))

theorem one_qubit_clean_approx (vas : Manuscript.VasconcelosBounded)
    (nsy : NSYControlled) (sk : SolovayKitaevOne)
    (U : LocalUnitary 1) (ε : ℝ) (pos : 0 < ε) (small : ε < 1) :
    ∃ (p : Program (Fin 1)) (z : ℂ) (R : Paper.Composition.Register)
      (out : Program (Fin 1 ⊕ R.Wire)),
      ‖z‖ = 1 ∧ FanoutExpansion.OrdinaryProgram p ∧
      (p.map fun l => l.gates.length).sum ≤ sk.scale*(Manuscript.synthesisPrecision ε+1)^sk.exponent ∧
      ‖(Manuscript.nativeIsometry p).toContinuousLinearMap -
        z • U.toLinearIsometry.toContinuousLinearMap‖ ≤ ε ∧
      Clean out (run p) ∧ depth out ≤ Manuscript.depthBound ∧
      Manuscript.CleanApprox out U.toLinearIsometry.toContinuousLinearMap ε := by
  obtain ⟨_,_,compile⟩ := one_qubit_clean_approx_width vas nsy sk
  obtain ⟨p,z,R,out,hz,ordinary,pcount,approx,action,d,_,cleanApprox⟩ := compile U ε pos small
  exact ⟨p,z,R,out,hz,ordinary,pcount,approx,action,d,cleanApprox⟩

end
end DepthReduction.Exact.SmallRegister.NSYBranchAudit
