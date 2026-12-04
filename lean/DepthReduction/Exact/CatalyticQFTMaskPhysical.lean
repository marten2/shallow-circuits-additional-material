module

public import DepthReduction.Exact.CatalyticQFTMaskBatchPrep
public import DepthReduction.Manuscript.PairProgramsAux

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation
open scoped InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 4096

/-- A computational-basis test on a spectator register extracts an exact
slice of the full output, even when that register has become entangled. -/
theorem mask_basis_slice_overlap {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ψ : Ket I) (y : J → Bool) (out : Ket (I ⊕ J)) :
    ⟪(WithLp.toLp 2 (tensor ψ (NativeBank.basis y)) : ObliviousAA.RegisterKet (I ⊕ J)),
      (WithLp.toLp 2 out : ObliviousAA.RegisterKet (I ⊕ J))⟫_ℂ =
    ⟪(WithLp.toLp 2 ψ : ObliviousAA.RegisterKet I),
      (WithLp.toLp 2 (fun x => out (Sum.elim x y)) : ObliviousAA.RegisterKet I)⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply,
    ← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ j : J → Bool, ⟪ψ x * NativeBank.basis y j, out (Sum.elim x j)⟫_ℂ) =
    ⟪ψ x, out (Sum.elim x y)⟫_ℂ
  rw [Finset.sum_eq_single y]
  · simp [NativeBank.basis]
  · intro j _ hj
    simp [NativeBank.basis, hj]
  · simp

/-- The placed middle retains an arbitrary spectator ket and its
full-space overlap picks up precisely the spectator inner product. -/
theorem mask_parallel_overlap {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : Program I)
    (u v : Ket I) (α β : Ket J) :
    ⟪(WithLp.toLp 2 (tensor u α) : ObliviousAA.RegisterKet (I ⊕ J)),
      Manuscript.nativeIsometry (parallel p []) (WithLp.toLp 2 (tensor v β))⟫_ℂ =
    ⟪(WithLp.toLp 2 u : ObliviousAA.RegisterKet I),
      Manuscript.nativeIsometry p (WithLp.toLp 2 v)⟫_ℂ *
    ⟪(WithLp.toLp 2 α : ObliviousAA.RegisterKet J), WithLp.toLp 2 β⟫_ℂ := by
  classical
  have act : Manuscript.nativeIsometry (parallel p []) (WithLp.toLp 2 (tensor v β)) =
      WithLp.toLp 2 (tensor (run p v) β) := by
    ext x
    rw [Manuscript.nativeIsometry_apply]
    change run (parallel p []) (tensor v β) x = _
    rw [parallel_run,run_nil]
  rw [act,PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,
    ← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp,Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪u i * α j, run p v i * β j⟫_ℂ =
    ⟪u i, Manuscript.nativeIsometry p (WithLp.toLp 2 v) i⟫_ℂ * ⟪α j, β j⟫_ℂ
  rw [Manuscript.nativeIsometry_apply]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- Distinct retained computational masks are orthogonal even when
their associated Fourier characters and work states depend on the mask. -/
theorem mask_retained_labels_orthogonal {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a b : J → Bool) (different : a ≠ b)
    (u v : Ket I) :
    ⟪(WithLp.toLp 2 (tensor u (NativeBank.basis a)) : ObliviousAA.RegisterKet (I ⊕ J)),
      WithLp.toLp 2 (tensor v (NativeBank.basis b))⟫_ℂ = 0 := by
  rw [mask_basis_slice_overlap]
  have zero : (fun x => tensor v (NativeBank.basis b) (Sum.elim x a)) = 0 := by
    funext x
    have right : Sum.elim x a ∘ Sum.inr = a := rfl
    simp [tensor, right, NativeBank.basis, different]
  rw [zero]
  exact inner_zero_right _

/-- Place both native sample clocks on disjoint banks and group the
transcripts together for the estimator. Placement charges the maximum
of the two preparation depths. -/
theorem mask_place_pair {I J A B : Type} [DecidableEq I] [DecidableEq J]
    [DecidableEq A] [DecidableEq B] (p : Program (I ⊕ A)) (q : Program (J ⊕ B)) :
    ∃ r : Program ((I ⊕ J) ⊕ (A ⊕ B)), depth r = max (depth p) (depth q) ∧
      ∀ (u u' : Ket I) (v v' : Ket J) (α : Ket A) (β : Ket B),
        run p (tensor u α) = tensor u' α →
        run q (tensor v β) = tensor v' β →
        run r (tensor (tensor u v) (tensor α β)) = tensor (tensor u' v') (tensor α β) := by
  let e := Equiv.sumSumSumComm I A J B
  refine ⟨(parallel p q).map (Layer.rename e.toEmbedding),?_,?_⟩
  · simpa only [depth,List.length_map] using parallel_depth p q
  intro u u' v v' α β hp hq
  have place (x : Ket I) (y : Ket J) :
      relabel e (tensor (tensor x α) (tensor y β)) =
      tensor (tensor x y) (tensor α β) := by
    funext w
    change
      (x (fun i => w (.inl (.inl i))) * α (fun i => w (.inr (.inl i)))) *
        (y (fun i => w (.inl (.inr i))) * β (fun i => w (.inr (.inr i)))) =
      (x (fun i => w (.inl (.inl i))) * y (fun i => w (.inl (.inr i)))) *
        (α (fun i => w (.inr (.inl i))) * β (fun i => w (.inr (.inr i))))
    ring
  rw [← place u v,rename_run,parallel_run,hp,hq,place]

/-- Insert idle wires on the logical side of a prepared bank. Their
arbitrary ket is retained, so the two boundary tests may differ there. -/
theorem mask_place_idle {I A E : Type} [DecidableEq I] [DecidableEq A] [DecidableEq E]
    (p : Program (I ⊕ A)) :
    ∃ r : Program ((I ⊕ E) ⊕ A), depth r = depth p ∧
      ∀ (u v : Ket I) (α : Ket A) (η : Ket E),
        run p (tensor u α) = tensor v α →
        run r (tensor (tensor u η) α) = tensor (tensor v η) α := by
  let e := (Equiv.sumAssoc I A E).trans
    ((Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm A E)).trans (Equiv.sumAssoc I E A).symm)
  refine ⟨(parallel p ([] : Program E)).map (Layer.rename e.toEmbedding),?_,?_⟩
  · simpa only [depth,List.length_map,List.length_nil,Nat.max_zero] using parallel_depth p ([] : Program E)
  intro u v α η h
  have place (x : Ket I) :
      relabel e (tensor (tensor x α) η) = tensor (tensor x η) α := by
    funext w
    change
      (x (fun i => w (.inl (.inl i))) * α (fun i => w (.inr i))) *
        η (fun i => w (.inl (.inr i))) =
      (x (fun i => w (.inl (.inl i))) * η (fun i => w (.inl (.inr i)))) *
        α (fun i => w (.inr i))
    ring
  rw [← place u,rename_run,parallel_run,h,run_nil,place]

private theorem mask_tensor_basis {I J : Type} [DecidableEq I] [DecidableEq J]
    (x : I ⊕ J → Bool) :
    NativeBank.basis x = tensor (NativeBank.basis (x ∘ Sum.inl))
      (NativeBank.basis (x ∘ Sum.inr)) := by
  classical
  funext y
  have eq : y = x ↔ y ∘ Sum.inl = x ∘ Sum.inl ∧ y ∘ Sum.inr = x ∘ Sum.inr := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hl,hr⟩
      funext a
      cases a with
      | inl a => exact congrFun hl a
      | inr a => exact congrFun hr a
  simp only [NativeBank.basis,tensor,eq]
  split <;> split <;> simp_all

private theorem mask_sector_of_basis {I J : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] (p : Program (I ⊕ J)) (η : Ket J)
    (h : ∀ x, ∃ v, run p (tensor (NativeBank.basis x) η) = tensor v η) :
    ∀ u, (∃ v, run p (tensor u η) = tensor v η) ∧
      (∃ v, run (Inverse.compact p) (tensor u η) = tensor v η) := by
  classical
  let T : Ket I →ₗ[ℂ] Ket (I ⊕ J) := {
    toFun := fun u => tensor u η
    map_add' := by intros; ext x; simp [tensor,add_mul]
    map_smul' := by intros; ext x; simp [tensor,mul_assoc] }
  have applyT (u : Ket I) : T u = tensor u η := rfl
  have mem (u : Ket I) : linearRun p (T u) ∈ LinearMap.range T := by
    have expand : u = ∑ x : I → Bool, u x • NativeBank.basis x := by
      funext x
      simp [NativeBank.basis,Finset.sum_apply,mul_ite]
    conv in T u => rw [expand]
    simp only [map_sum,map_smul]
    apply Submodule.sum_mem
    intro x _
    apply Submodule.smul_mem
    obtain ⟨v,hv⟩ := h x
    exact ⟨v, by rw [linearRun_apply]; exact hv.symm⟩
  let F : LinearMap.range T →ₗ[ℂ] LinearMap.range T :=
    ((linearRun p).comp (LinearMap.range T).subtype).codRestrict _ (by
      rintro ⟨_,u,rfl⟩
      exact mem u)
  have onto : Function.Surjective F := LinearMap.surjective_of_injective (by
    intro x y heq
    apply Subtype.ext
    have eq : run p x.val = run p y.val := by simpa only [F, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply, linearRun_apply] using congrArg Subtype.val heq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) eq)
  intro u
  obtain ⟨⟨_,v,rfl⟩,hv⟩ := onto ⟨T u,⟨u,rfl⟩⟩
  have eq : run p (tensor v η) = tensor u η := by simpa only [F, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply, linearRun_apply, applyT] using congrArg Subtype.val hv
  obtain ⟨w,hw⟩ := mem u
  exact ⟨⟨w, by simpa only [linearRun_apply,applyT] using hw.symm⟩,⟨v,by rw [← eq,Inverse.compact_cancel]⟩⟩

/-- Insert the decoder words, decoder work, quotient target and quotient
work into the sample preparations, with the exact native middle layout. -/
theorem mask_place_estimator_preparation_sector {A R U V : Type} [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (n s : ℕ) (p : Program (Transcript n s ⊕ U)) (q : Program (Transcript n s ⊕ V)) :
    ∃ prep : Program ((((MaskEstimatorWire n s A ⊕ MaskEstimatorWire n s A) ⊕
      QuotientOutput n) ⊕ R) ⊕ (U ⊕ V)), depth prep = max (depth p) (depth q) ∧
      (∀ (u v : Ket (Transcript n s)) (i j : ℕ) (α : Ket U) (β : Ket V)
        (out : QuotientOutput n → Bool),
        run p (tensor u α) = tensor (sampleInput n s i) α →
        run q (tensor v β) = tensor (sampleInput n s j) β →
        run prep (tensor (cleanInput (A := R) (tensor
          (tensor (cleanInput (A := A) (tensor u (NativeBank.basis (fun _ : Fin n => false))))
            (cleanInput (A := A) (tensor v (NativeBank.basis (fun _ : Fin n => false)))))
          (NativeBank.basis out))) (tensor α β)) =
        tensor (cleanInput (A := R) (tensor
          (tensor (maskEstimatorInit n s i A) (maskEstimatorInit n s j A))
          (NativeBank.basis out))) (tensor α β) ) ∧
      ∀ (α : Ket U) (β : Ket V),
        (∀ u, ∃ u', run p (tensor u α) = tensor u' α) →
        (∀ v, ∃ v', run q (tensor v β) = tensor v' β) →
        ∀ ξ, (∃ ξ', run prep (tensor ξ (tensor α β)) = tensor ξ' (tensor α β)) ∧
          (∃ ξ', run (Inverse.compact prep) (tensor ξ (tensor α β)) = tensor ξ' (tensor α β)) := by
  obtain ⟨p₁,dp₁,hp₁⟩ := mask_place_idle (E := Fin n) p
  obtain ⟨p₂,dp₂,hp₂⟩ := mask_place_idle (E := A) p₁
  obtain ⟨q₁,dq₁,hq₁⟩ := mask_place_idle (E := Fin n) q
  obtain ⟨q₂,dq₂,hq₂⟩ := mask_place_idle (E := A) q₁
  obtain ⟨r,dr,hr⟩ := mask_place_pair p₂ q₂
  obtain ⟨r₁,dr₁,hr₁⟩ := mask_place_idle (E := QuotientOutput n) r
  obtain ⟨r₂,dr₂,hr₂⟩ := mask_place_idle (E := R) r₁
  refine ⟨r₂, by rw [dr₂,dr₁,dr,dp₂,dp₁,dq₂,dq₁],?_,?_⟩
  · intro u v i j α β out hp hq
    simp only [maskEstimatorInit, Manuscript.Pair.cleanInput_eq_tensor]
    exact hr₂ _ _ _ _ (hr₁ _ _ _ _ (hr _ _ _ _ _ _
      (hp₂ _ _ _ _ (hp₁ _ _ _ _ hp)) (hq₂ _ _ _ _ (hq₁ _ _ _ _ hq))))
  · intro α β hα hβ
    apply mask_sector_of_basis
    intro x
    simp only [mask_tensor_basis]
    obtain ⟨a,ha⟩ := hα (NativeBank.basis _)
    obtain ⟨b,hb⟩ := hβ (NativeBank.basis _)
    exact ⟨_, hr₂ _ _ _ _ (hr₁ _ _ _ _ (hr _ _ _ _ _ _
      (hp₂ _ _ _ _ (hp₁ _ _ _ _ ha)) (hq₂ _ _ _ _ (hq₁ _ _ _ _ hb))))⟩

theorem mask_place_estimator_preparation {A R U V : Type} [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (n s : ℕ) (p : Program (Transcript n s ⊕ U)) (q : Program (Transcript n s ⊕ V)) :
    ∃ prep : Program ((((MaskEstimatorWire n s A ⊕ MaskEstimatorWire n s A) ⊕
      QuotientOutput n) ⊕ R) ⊕ (U ⊕ V)), depth prep = max (depth p) (depth q) ∧
      ∀ (u v : Ket (Transcript n s)) (i j : ℕ) (α : Ket U) (β : Ket V)
        (out : QuotientOutput n → Bool),
        run p (tensor u α) = tensor (sampleInput n s i) α →
        run q (tensor v β) = tensor (sampleInput n s j) β →
        run prep (tensor (cleanInput (A := R) (tensor
          (tensor (cleanInput (A := A) (tensor u (NativeBank.basis (fun _ : Fin n => false))))
            (cleanInput (A := A) (tensor v (NativeBank.basis (fun _ : Fin n => false)))))
          (NativeBank.basis out))) (tensor α β)) =
        tensor (cleanInput (A := R) (tensor
          (tensor (maskEstimatorInit n s i A) (maskEstimatorInit n s j A))
          (NativeBank.basis out))) (tensor α β) := by
  obtain ⟨prep,d,act,_⟩ := mask_place_estimator_preparation_sector (A := A) (R := R) n s p q
  exact ⟨prep,d,act⟩

/-- Pull both clean postselections in the estimator theorem into a
single full-space inner product. The quotient input is still the masked
word, while the output tests the zero word and the zero even flag. -/
theorem mask_estimator_full_overlap {W R : Type} [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] (n : ℕ)
    (q : Program ((W ⊕ QuotientOutput n) ⊕ R))
    (ψ : Ket W) (z : Fin n → Bool) :
    let input := cleanInput (A := R)
      (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
    let test := cleanInput (A := R)
      (tensor ψ (NativeBank.basis (fun _ : QuotientOutput n => false)))
    ⟪(WithLp.toLp 2 test : ObliviousAA.RegisterKet ((W ⊕ QuotientOutput n) ⊕ R)),
      Manuscript.nativeIsometry q (WithLp.toLp 2 input)⟫_ℂ =
    ⟪(WithLp.toLp 2 ψ : ObliviousAA.RegisterKet W),
      WithLp.toLp 2 (fun x =>
        run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R => false)))⟫_ℂ := by
  dsimp only
  have h (u : Ket ((W ⊕ QuotientOutput n) ⊕ R)) :
      Manuscript.nativeIsometry q (WithLp.toLp 2 u) = WithLp.toLp 2 (run q u) := by
    ext x
    exact Manuscript.nativeIsometry_apply q (WithLp.toLp 2 u) x
  rw [h]
  rw [Manuscript.Pair.cleanInput_eq_tensor, mask_basis_slice_overlap, mask_basis_slice_overlap]

/-- Factor the fixed-mask calculation into verified local actions. The
middle overlap can be supplied by the actual estimator sandwich, and
the input and output preparation equalities may be proved on a larger
shared layout. -/
theorem mask_fixed_overlap_of_actions {W : Type} [Fintype W] [DecidableEq W]
    (prepareIn prepareOut sandwich : Program W)
    (input output preparedIn preparedOut : ObliviousAA.RegisterKet W)
    (hin : Manuscript.nativeIsometry prepareIn input = preparedIn)
    (hout : Manuscript.nativeIsometry prepareOut output = preparedOut)
    (weight : ℂ)
    (hmid : ⟪preparedOut, Manuscript.nativeIsometry sandwich preparedIn⟫_ℂ = weight) :
    ⟪output, Manuscript.nativeIsometry (prepareIn ++ sandwich ++ Inverse.compact prepareOut)
        input⟫_ℂ = weight := by
  have action : Manuscript.nativeIsometry
      (prepareIn ++ sandwich ++ Inverse.compact prepareOut) input =
      Manuscript.nativeIsometry (Inverse.compact prepareOut)
        (Manuscript.nativeIsometry sandwich (Manuscript.nativeIsometry prepareIn input)) := by
    ext x
    simp only [Manuscript.nativeIsometry_apply]
    have a (p : Program W) (v : ObliviousAA.RegisterKet W) :
        (Manuscript.nativeIsometry p v).ofLp = run p v.ofLp :=
      funext (Manuscript.nativeIsometry_apply p v)
    rw [a, a, run_append, run_append]
  rw [action, mask_sample_sandwich_overlap _ _ _ _ _ _ _ hin hout, hmid]

/-- The placed sandwich reduces to the estimator overlap times the
overlap of the retained masks and resources. This applies to both
matching masks and orthogonal distinct masks. -/
theorem mask_placed_sandwich_overlap {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (prepare : Program (I ⊕ J)) (q : Program I)
    (u v u' v' : Ket I) (α β : Ket J)
    (hin : run prepare (tensor u α) = tensor u' α)
    (hout : run prepare (tensor v β) = tensor v' β) :
    ⟪(WithLp.toLp 2 (tensor v β) : ObliviousAA.RegisterKet (I ⊕ J)),
      Manuscript.nativeIsometry (prepare ++ parallel q [] ++ Inverse.compact prepare)
        (WithLp.toLp 2 (tensor u α))⟫_ℂ =
    ⟪(WithLp.toLp 2 v' : ObliviousAA.RegisterKet I),
      Manuscript.nativeIsometry q (WithLp.toLp 2 u')⟫_ℂ *
    ⟪(WithLp.toLp 2 β : ObliviousAA.RegisterKet J), WithLp.toLp 2 α⟫_ℂ := by
  apply mask_fixed_overlap_of_actions prepare prepare (parallel q [])
    (WithLp.toLp 2 (tensor u α)) (WithLp.toLp 2 (tensor v β))
    (WithLp.toLp 2 (tensor u' α)) (WithLp.toLp 2 (tensor v' β))
  · ext x
    exact (Manuscript.nativeIsometry_apply _ _ _).trans (congrFun hin x)
  · ext x
    exact (Manuscript.nativeIsometry_apply _ _ _).trans (congrFun hout x)
  · exact mask_parallel_overlap q v' u' β α

/-- The placed quotient sandwich has the exact fixed-mask weight in
the full-space overlap on its native layout. -/
theorem native_mask_estimator_full_weight :
    ∃ (C E D : ℕ) (work : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth work ∧
      ∀ k s, ∃ (A R : Paper.Composition.Register)
        (q : Program (((MaskEstimatorWire (k+2) s A.Wire ⊕ MaskEstimatorWire (k+2) s A.Wire) ⊕
          QuotientOutput (k+2)) ⊕ R.Wire)),
        depth q ≤ 5*(3+21*(35*Manuscript.depthBound+119))+D ∧
        Fintype.card A.Wire ≤ decoderIntermediate (k+2) s +
          (decoderIntermediate (k+2) s+(k+2))*(C*(2*(k+2+s)+9)^E) ∧
        Fintype.card R.Wire ≤ work (k+2) ∧
        ∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool),
          let n := k+2
          let r := maskModulusLayout k (wordResidue (wordValue z))
          let ψ := tensor (maskEstimatorInit n s (a : ZMod (4*2^k)).val A.Wire)
            (maskEstimatorInit n s ((a : ZMod (4*2^k))*r).val A.Wire)
          let input := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (Sum.elim z (fun _ : Unit => false))))
          let test := cleanInput (A := R.Wire)
            (tensor ψ (NativeBank.basis (fun _ : QuotientOutput n => false)))
          ⟪(WithLp.toLp 2 test : ObliviousAA.RegisterKet _),
            Manuscript.nativeIsometry q (WithLp.toLp 2 input)⟫_ℂ =
            ↑(∑ b : (ZMod (4*2^k))ˣ,
              fourierEstimatorWeight k s (a : ZMod (4*2^k)) (b : ZMod (4*2^k)) *
              fourierEstimatorWeight k s ((a : ZMod (4*2^k))*r) ((b : ZMod (4*2^k))*r)) := by
  obtain ⟨C,E,D,w,poly,h⟩ := native_mask_estimator_pair_weight
  refine ⟨C,E,D,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,q,d,ha,hr,act⟩ := h k s
  refine ⟨A,R,q,d,ha,hr,fun a z => ?_⟩
  dsimp only
  rw [mask_estimator_full_overlap]
  exact act a z

abbrev MaskSampleSupport (n : ℕ) (R S : Type) :=
  (Fin n ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))

def maskSampleSupportKet (n : ℕ) (R S : Type) [Fintype S] [DecidableEq R]
    (scale : ℂ) (z : ZMod (2^n)) (a : Fin n → Bool) : Ket (MaskSampleSupport n R S) :=
  tensor (cleanInput (A := Fin n) (NativeBank.basis a))
    (tensor (NativeBank.basis (fun _ : R => false))
      (cleanInput (A := S) (wordCharacter n scale z)))

theorem mask_tensor_inner {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (u v : Ket I) (α β : Ket J) :
    ⟪(WithLp.toLp 2 (tensor u α) : ObliviousAA.RegisterKet (I ⊕ J)),
      WithLp.toLp 2 (tensor v β)⟫_ℂ =
    ⟪(WithLp.toLp 2 u : ObliviousAA.RegisterKet I), WithLp.toLp 2 v⟫_ℂ *
    ⟪(WithLp.toLp 2 α : ObliviousAA.RegisterKet J), WithLp.toLp 2 β⟫_ℂ := by
  have empty {W : Type} [Fintype W] [DecidableEq W] (x : ObliviousAA.RegisterKet W) :
      Manuscript.nativeIsometry [] x = x := by
    ext i
    rw [Manuscript.nativeIsometry_apply, run_nil]
  have h := mask_parallel_overlap ([] : Program I) u v α β
  change ⟪(WithLp.toLp 2 (tensor u α) : ObliviousAA.RegisterKet (I ⊕ J)),
    Manuscript.nativeIsometry [] (WithLp.toLp 2 (tensor v β))⟫_ℂ = _ at h
  simpa only [empty] using h

theorem mask_basis_inner_self {I : Type} [Fintype I] [DecidableEq I] (x : I → Bool) :
    ⟪(WithLp.toLp 2 (NativeBank.basis x) : ObliviousAA.RegisterKet I),
      WithLp.toLp 2 (NativeBank.basis x)⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  classical
  rw [Finset.sum_eq_single x]
  · simp [NativeBank.basis]
  · intro j _ hj
    simp [NativeBank.basis, hj]
  · simp

theorem mask_word_character_inner_self (n : ℕ) (z : ZMod (2^n)) :
    ⟪(WithLp.toLp 2 (wordCharacter n (Slots.scale^n) z) : ObliviousAA.RegisterKet (Fin n)),
      WithLp.toLp 2 (wordCharacter n (Slots.scale^n) z)⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  have term (w : Fin n → Bool) :
      ⟪wordCharacter n (Slots.scale^n) z w, wordCharacter n (Slots.scale^n) z w⟫_ℂ =
        ((1 : ℝ)/2^n : ℝ) := by
    rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    congr 1
    rw [wordCharacter, maskedCharacter, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe,
      mul_one, mask_uniform_weight]
  change (∑ w : Fin n → Bool, ⟪wordCharacter n (Slots.scale^n) z w,
    wordCharacter n (Slots.scale^n) z w⟫_ℂ) = 1
  simp only [term, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp

theorem mask_sample_support_inner_self (n : ℕ) {R S : Type}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (z : ZMod (2^n)) (a : Fin n → Bool) :
    ⟪(WithLp.toLp 2 (maskSampleSupportKet n R S (Slots.scale^n) z a) : ObliviousAA.RegisterKet _),
      WithLp.toLp 2 (maskSampleSupportKet n R S (Slots.scale^n) z a)⟫_ℂ = 1 := by
  simp only [maskSampleSupportKet, Manuscript.Pair.cleanInput_eq_tensor, mask_tensor_inner,
    mask_basis_inner_self, mask_word_character_inner_self, mul_one]

/-- The arithmetic work and supplied Fourier states can depend on the
mask without changing orthogonality of distinct retained mask words. -/
theorem mask_sample_support_orthogonal (n : ℕ) {R S : Type}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (scale scale' : ℂ) (z z' : ZMod (2^n)) (a a' : Fin n → Bool) (different : a ≠ a') :
    ⟪(WithLp.toLp 2 (maskSampleSupportKet n R S scale z a) : ObliviousAA.RegisterKet _),
      WithLp.toLp 2 (maskSampleSupportKet n R S scale' z' a')⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro w _
  change ⟪maskSampleSupportKet n R S scale z a w, maskSampleSupportKet n R S scale' z' a' w⟫_ℂ = 0
  by_cases h : (w ∘ Sum.inl) ∘ Sum.inl = a
  · have h' : (w ∘ Sum.inl) ∘ Sum.inl ≠ a' := fun eq => different (h.symm.trans eq)
    simp [maskSampleSupportKet, tensor, cleanInput, NativeBank.basis, h']
  · simp [maskSampleSupportKet, tensor, cleanInput, NativeBank.basis, h]

abbrev MaskMiddleWire (n s : ℕ) (A R : Type) :=
  ((MaskEstimatorWire n s A ⊕ MaskEstimatorWire n s A) ⊕ QuotientOutput n) ⊕ R

def maskEstimatorBoundary (n s : ℕ) (A R : Type) [Fintype A] [Fintype R]
    (u v : Ket (Transcript n s)) (out : QuotientOutput n → Bool) :
    Ket (MaskMiddleWire n s A R) :=
  cleanInput (tensor
    (tensor (cleanInput (A := A) (tensor u (NativeBank.basis (fun _ : Fin n => false))))
      (cleanInput (A := A) (tensor v (NativeBank.basis (fun _ : Fin n => false)))))
    (NativeBank.basis out))

/-- The native sample preparations attach to an arbitrary estimator middle
with the concrete decoder and quotient layout. Both boundary tests use
the same prepared sample kets while the quotient target can change. -/
theorem native_mask_wire_estimator_sector (k s D work G H : ℕ)
    (h₁ : MaskBatchPrepAt (k+2) (s+s) D work G H false)
    (h₂ : MaskBatchPrepAt (k+2) (s+s) D work G H true)
    (A R : Paper.Composition.Register) (q : Program (MaskMiddleWire (k+2) s A.Wire R.Wire)) :
    ∃ (R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ 5*(1+4*(2*D+Arithmetic.addDepth))+depth q ∧
      Fintype.card R₁.Wire ≤ work ∧ Fintype.card R₂.Wire ≤ work ∧
      Fintype.card S₁.Wire ≤ Arithmetic.addWidth G H (k+2) ∧
      Fintype.card S₂.Wire ≤ Arithmetic.addWidth G H (k+2) ∧
      (∀ (scale : ℂ) (a z a' z' : Fin (k+2) → Bool) (out test : QuotientOutput (k+2) → Bool),
        let n := k+2
        let resources (a z : Fin n → Bool) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire scale (-1) a)
            (maskSampleSupportKet n R₂.Wire S₂.Wire scale (wordResidue (wordValue z)) a)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        let ready (a z : Fin n → Bool) :=
          let l := (maskModulusLayout k (wordResidue (wordValue a))).val
          let m := (maskModulusLayout k (wordResidue (wordValue a)*wordResidue (wordValue z))).val
          maskEstimatorBoundary n s A.Wire R.Wire (sampleInput n s l) (sampleInput n s m)
        ⟪(WithLp.toLp 2 (tensor (raw test) (resources a' z')) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry p (WithLp.toLp 2 (tensor (raw out) (resources a z)))⟫_ℂ =
        ⟪(WithLp.toLp 2 (ready a' z' test) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry q (WithLp.toLp 2 (ready a z out))⟫_ℂ *
        ⟪(WithLp.toLp 2 (resources a' z') : ObliviousAA.RegisterKet _),
          WithLp.toLp 2 (resources a z)⟫_ℂ) ∧
      ∀ (scale : ℂ) (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire scale (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire scale (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η) := by
  obtain ⟨R₁,S₁,p₁,d₁,_,w₁,b₁,act₁⟩ :=
    native_mask_batch_on_transcript_sector (k+2) s D work G H false h₁
  obtain ⟨R₂,S₂,p₂,d₂,_,w₂,b₂,act₂⟩ :=
    native_mask_batch_on_transcript_sector (k+2) s D work G H true h₂
  obtain ⟨prep,dp,act,sector⟩ :=
    mask_place_estimator_preparation_sector (A := A.Wire) (R := R.Wire) (k+2) s p₁ p₂
  have bound : depth prep ≤ 1+4*(2*D+Arithmetic.addDepth) := by
    rw [dp]
    exact max_le d₁ d₂
  refine ⟨R₁,S₁,R₂,S₂,prep ++ parallel q [] ++ Inverse.compact prep,?_,w₁,w₂,b₁,b₂,?_,?_⟩
  · have inv := Inverse.compact_depth_le prep
    have mid : depth (parallel q ([] : Program (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))) = depth q := by
      rw [parallel_depth]
      exact Nat.max_zero _
    simp only [depth,List.length_append] at *
    omega
  · intro scale a z a' z' out test
    dsimp only
    have val (x : ZMod (2^(k+2))) : (maskModulusLayout k x).val = x.val :=
      ZMod.ringEquivCongr_val _ _
    have step (mask label : Fin (k+2) → Bool) (target : QuotientOutput (k+2) → Bool) :=
      act _ _ _ _ _ _ target
        (by simpa only [Bool.false_eq_true, ite_false, neg_neg, one_mul] using
          (act₁ scale (-1) mask).1.1)
        (by simpa only [ite_true] using (act₂ scale (wordResidue (wordValue label)) mask).1.1)
    simp only [val, mul_comm (wordResidue (wordValue a)) (wordResidue (wordValue z)),
      mul_comm (wordResidue (wordValue a')) (wordResidue (wordValue z'))]
    exact mask_placed_sandwich_overlap prep q _ _ _ _ _ _ (step a z out) (step a' z' test)
  · intro scale a z
    dsimp only
    have prepSector := sector _ _ (fun u => ((act₁ scale (-1) a).2 u).1)
      (fun v => ((act₂ scale (wordResidue (wordValue z)) a).2 v).1)
    apply mask_sector_of_basis
    intro x
    obtain ⟨u,hu⟩ := (prepSector (NativeBank.basis x)).1
    obtain ⟨v,hv⟩ := (prepSector (run q u)).2
    exact ⟨v, by unfold maskSampleSupportKet; rw [run_append,run_append,hu,parallel_run,run_nil,hv]⟩

theorem native_mask_wire_estimator (k s D work G H : ℕ)
    (h₁ : MaskBatchPrepAt (k+2) (s+s) D work G H false)
    (h₂ : MaskBatchPrepAt (k+2) (s+s) D work G H true)
    (A R : Paper.Composition.Register) (q : Program (MaskMiddleWire (k+2) s A.Wire R.Wire)) :
    ∃ (R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ 5*(1+4*(2*D+Arithmetic.addDepth))+depth q ∧
      Fintype.card R₁.Wire ≤ work ∧ Fintype.card R₂.Wire ≤ work ∧
      Fintype.card S₁.Wire ≤ Arithmetic.addWidth G H (k+2) ∧
      Fintype.card S₂.Wire ≤ Arithmetic.addWidth G H (k+2) ∧
      ∀ (scale : ℂ) (a z a' z' : Fin (k+2) → Bool) (out test : QuotientOutput (k+2) → Bool),
        let n := k+2
        let resources (a z : Fin n → Bool) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire scale (-1) a)
            (maskSampleSupportKet n R₂.Wire S₂.Wire scale (wordResidue (wordValue z)) a)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        let ready (a z : Fin n → Bool) :=
          let l := (maskModulusLayout k (wordResidue (wordValue a))).val
          let m := (maskModulusLayout k (wordResidue (wordValue a)*wordResidue (wordValue z))).val
          maskEstimatorBoundary n s A.Wire R.Wire (sampleInput n s l) (sampleInput n s m)
        ⟪(WithLp.toLp 2 (tensor (raw test) (resources a' z')) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry p (WithLp.toLp 2 (tensor (raw out) (resources a z)))⟫_ℂ =
        ⟪(WithLp.toLp 2 (ready a' z' test) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry q (WithLp.toLp 2 (ready a z out))⟫_ℂ *
        ⟪(WithLp.toLp 2 (resources a' z') : ObliviousAA.RegisterKet _),
          WithLp.toLp 2 (resources a z)⟫_ℂ := by
  obtain ⟨R₁,S₁,R₂,S₂,p,d,w₁,w₂,b₁,b₂,h,_⟩ :=
    native_mask_wire_estimator_sector k s D work G H h₁ h₂ A R q
  exact ⟨R₁,S₁,R₂,S₂,p,d,w₁,w₂,b₁,b₂,h⟩

private theorem mask_decoder_intermediate_mono {n N s S : ℕ} (hn : n ≤ N) (hs : s ≤ S) :
    decoderIntermediate n s ≤ decoderIntermediate N S := by
  simp only [decoderIntermediate,SignedTrial,Comparison,QuarterFlag,Contributor,UnaryCount,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  gcongr

/-- The native wired estimator with both blank sample banks at the
boundaries gives precisely the fixed-mask acceptance weight. -/
theorem native_mask_wired_fixed_weight_sector_width :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      Fintype.card (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire)) ≤ w (k+s) ∧
      (∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        ⟪(WithLp.toLp 2 (tensor (raw (fun _ => false)) η) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry p
            (WithLp.toLp 2 (tensor (raw (Sum.elim z (fun _ : Unit => false))) η))⟫_ℂ =
        ↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r))) ∧
      ∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η) := by
  obtain ⟨D,C,E,A₀,B,P,U,V,W,X,Y,Z,G,H,prep⟩ := native_mask_batch_prep
  obtain ⟨Cq,Eq,Dq,work,⟨Cr,Er,hw⟩,middle⟩ := native_mask_estimator_full_weight
  let ae (n s : ℕ) := decoderIntermediate n s +
    (decoderIntermediate n s+n)*(Cq*(2*(n+s)+9)^Eq)
  let batch (n L : ℕ) :=
    2*n+(n*U+manySumWork C E A₀ B P L n)+maskProductWork V W X Y Z U n
  let w (t : ℕ) :=
    let n := t+2
    let a := ae n t
    let samples := 3*n+batch n (t+t)+Arithmetic.addWidth G H n
    2*(n*2*t+n+a)+n+1+Cr*(n+4)^Er+2*samples
  have poly : AbsoluteCollapse.PolynomialWidth w := by
    dsimp only [w,ae,batch]
    simp only [decoderIntermediate,SignedTrial,Comparison,QuarterFlag,Contributor,UnaryCount,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Arithmetic.addWidth,Arithmetic.writeWidth,maskProductWork,manySumWork]
    repeat' first
      | exact AbsoluteCollapse.PolynomialWidth.identity
      | apply AbsoluteCollapse.PolynomialWidth.constant
      | apply AbsoluteCollapse.PolynomialWidth.add
      | apply AbsoluteCollapse.PolynomialWidth.mul
      | apply AbsoluteCollapse.PolynomialWidth.pow
  refine ⟨5*(1+4*(2*D+Arithmetic.addDepth))+(5*(3+21*(35*Manuscript.depthBound+119))+Dq),
    w,poly,fun k s => ?_⟩
  obtain ⟨A,R,q,dq,wa,wr,act⟩ := middle k s
  obtain ⟨R₁,S₁,R₂,S₂,p,dp,w₁,w₂,v₁,v₂,placed,sector⟩ := native_mask_wire_estimator_sector k s D _ G H
    (prep (k+2) (s+s) false) (prep (k+2) (s+s) true) A R q
  refine ⟨A,R,R₁,S₁,R₂,S₂,p,dp.trans (Nat.add_le_add_left dq _),?_,(fun a z => ?_),
    sector (Slots.scale^(k+2))⟩
  · let t := k+s
    let n := k+2
    let N := t+2
    have hn : n ≤ N := by dsimp [n,N,t]; omega
    have hs : s ≤ t := Nat.le_add_left _ _
    have hl : s+s ≤ t+t := Nat.add_le_add hs hs
    have aBound : Fintype.card A.Wire ≤ ae N t := by
      apply wa.trans
      dsimp only [ae]
      gcongr
      all_goals exact mask_decoder_intermediate_mono hn hs
    have rBound : Fintype.card R.Wire ≤ Cr*(N+4)^Er :=
      wr.trans ((hw n).trans (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_left (Nat.add_le_add_right hn 4) Er)))
    have batchBound : batch n (s+s) ≤ batch N (t+t) := by
      dsimp only [batch,maskProductWork,manySumWork,Arithmetic.writeWidth]
      gcongr
    have addBound : Arithmetic.addWidth G H n ≤ Arithmetic.addWidth G H N := by
      dsimp only [Arithmetic.addWidth,Arithmetic.writeWidth]
      gcongr
    have p₁ : Fintype.card R₁.Wire ≤ batch N (t+t) := w₁.trans batchBound
    have p₂ : Fintype.card R₂.Wire ≤ batch N (t+t) := w₂.trans batchBound
    have s₁ : Fintype.card S₁.Wire ≤ Arithmetic.addWidth G H N := v₁.trans addBound
    have s₂ : Fintype.card S₂.Wire ≤ Arithmetic.addWidth G H N := v₂.trans addBound
    simp only [MaskMiddleWire,MaskEstimatorWire,MaskSampleSupport,Transcript,QuotientOutput,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_bool,Fintype.card_fin]
    have transcript : n*(2*s) ≤ N*2*t := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul hn (Nat.mul_le_mul_left 2 hs)
    change (k+2)*(2*s) ≤ N*2*t at transcript
    change _ ≤ 2*(N*2*t+N+ae N t)+N+1+Cr*(N+4)^Er+
      2*(3*N+batch N (t+t)+Arithmetic.addWidth G H N)
    omega
  · dsimp only
    let a₀ := wordEquiv (k+2) (BitVec.ofNat (k+2) ((maskModulusLayout k).symm a.val).val)
    have ha : maskModulusLayout k (wordResidue (wordValue a₀)) = a.val := by
      change maskModulusLayout k (wordResidue ((wordEquiv (k+2)).symm (wordEquiv (k+2) _))) = _
      rw [Equiv.symm_apply_apply]
      have hn : (BitVec.ofNat (k+2) ((maskModulusLayout k).symm a.val).val).toNat =
          ((maskModulusLayout k).symm a.val).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [wordResidue,hn,ZMod.natCast_zmod_val,RingEquiv.apply_symm_apply]
    have h := placed (Slots.scale^(k+2)) a₀ z a₀ z (Sum.elim z (fun _ : Unit => false))
      (fun _ => false)
    dsimp only at h
    simp only [map_mul,ha,mask_tensor_inner,mask_sample_support_inner_self,mul_one] at h
    rw [h]
    exact act a z

/-- The selected wired sandwich with its original coefficient and sector interface. -/
theorem native_mask_wired_fixed_weight_sector :
    ∃ D : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      (∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        ⟪(WithLp.toLp 2 (tensor (raw (fun _ => false)) η) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry p
            (WithLp.toLp 2 (tensor (raw (Sum.elim z (fun _ : Unit => false))) η))⟫_ℂ =
        ↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r))) ∧
      ∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η) := by
  obtain ⟨D,_,_,h⟩ := native_mask_wired_fixed_weight_sector_width
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,_,act,sector⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,p,d,act,sector⟩

theorem native_mask_wired_fixed_weight :
    ∃ D : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      ∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        ⟪(WithLp.toLp 2 (tensor (raw (fun _ => false)) η) : ObliviousAA.RegisterKet _),
          Manuscript.nativeIsometry p
            (WithLp.toLp 2 (tensor (raw (Sum.elim z (fun _ : Unit => false))) η))⟫_ℂ =
        ↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) := by
  obtain ⟨D,h⟩ := native_mask_wired_fixed_weight_sector
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,act,_⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,p,d,act⟩

/-- The blank estimator boundary is a single computational word. -/
theorem maskEstimatorBoundary_blank (n s : ℕ) (A R : Type)
    [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (out : QuotientOutput n → Bool) :
    let zero := NativeBank.basis (fun _ : Transcript n s => false)
    maskEstimatorBoundary n s A R zero zero out =
      NativeBank.basis (Sum.elim (Sum.elim (fun _ => false) out) (fun _ => false)) := by
  simp only [maskEstimatorBoundary,Manuscript.Pair.cleanInput_eq_tensor]
  rw [mask_tensor_basis,mask_tensor_basis]
  congr 2
  all_goals first | rfl | simp only [mask_tensor_basis]; rfl

/-- Turn the actual sandwich's fixed-mask overlap into every resource
coefficient at the clean estimator boundary. The Fourier and gradient
words are tested independently here. -/
theorem native_mask_wired_fixed_coefficient_width :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      Fintype.card (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire)) ≤ w (k+s) ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool) (v : _ → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        run p (tensor (raw (Sum.elim z (fun _ : Unit => false))) η)
          (Sum.elim (fun _ => false) v) =
        (↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η v := by
  obtain ⟨D,w,poly,h⟩ := native_mask_wired_fixed_weight_sector_width
  refine ⟨D,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,weight,sector⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,sector,fun a z v => ?_⟩
  dsimp only
  have hw := weight a z
  dsimp only at hw
  obtain ⟨u,hu⟩ := (sector _ z _).1
  have act (φ : Ket _) :
      Manuscript.nativeIsometry p (WithLp.toLp 2 φ) = WithLp.toLp 2 (run p φ) := by
    ext x
    exact Manuscript.nativeIsometry_apply p _ x
  rw [act,hu,mask_tensor_inner,mask_tensor_inner,mask_sample_support_inner_self,
    mask_sample_support_inner_self,mul_one,mul_one,maskEstimatorBoundary_blank] at hw
  rw [PiLp.inner_apply,Finset.sum_eq_single (fun _ => false)] at hw
  · have zero :
        Sum.elim (Sum.elim (fun _ => false) (fun _ => false)) (fun _ => false) =
          (fun _ : MaskMiddleWire (k+2) s A.Wire R.Wire => false) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    rw [zero] at hw
    simp [NativeBank.basis,RCLike.inner_apply] at hw
    rw [hu,tensor]
    change u (fun _ => false) * tensor _ _ v = _
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using congrArg (fun q => q * _) hw
  · intro j _ hj
    have zero :
        Sum.elim (Sum.elim (fun _ => false) (fun _ => false)) (fun _ => false) =
          (fun _ : MaskMiddleWire (k+2) s A.Wire R.Wire => false) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    simp [NativeBank.basis,zero,hj]
  · simp


theorem native_mask_wired_fixed_coefficient :
    ∃ D : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (a : (ZMod (4*2^k))ˣ) (z : Fin (k+2) → Bool) (v : _ → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        run p (tensor (raw (Sum.elim z (fun _ : Unit => false))) η)
          (Sum.elim (fun _ => false) v) =
        (↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η v := by
  obtain ⟨D,_,_,h⟩ := native_mask_wired_fixed_coefficient_width
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,p,d,sector,act⟩

/-- The additive-word slice still contains all odd masks. Run the
same native sandwich on their coherent sum before testing its work. -/
theorem native_mask_wired_superposition_coefficient_width :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      Fintype.card (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire)) ≤ w (k+s) ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (c : (ZMod (4*2^k))ˣ → ℂ) (z : Fin (k+2) → Bool) (v : _ → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ (a : (ZMod (4*2^k))ˣ) :=
          wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η (a : (ZMod (4*2^k))ˣ) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) (a₀ a))
            (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r (a₀ a))
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        run p (∑ a, c a • tensor (raw (Sum.elim z (fun _ : Unit => false))) (η a))
          (Sum.elim (fun _ => false) v) =
        ∑ a, c a * ((↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η a v) := by
  obtain ⟨D,w,poly,h⟩ := native_mask_wired_fixed_coefficient_width
  refine ⟨D,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,sector,act⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,sector,fun c z v => ?_⟩
  dsimp only
  rw [← linearRun_apply,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (c a * ·) (act a z v)

theorem native_mask_wired_superposition_coefficient :
    ∃ D : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (c : (ZMod (4*2^k))ˣ → ℂ) (z : Fin (k+2) → Bool) (v : _ → Bool),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ (a : (ZMod (4*2^k))ˣ) :=
          wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η (a : (ZMod (4*2^k))ˣ) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) (a₀ a))
            (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r (a₀ a))
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        run p (∑ a, c a • tensor (raw (Sum.elim z (fun _ : Unit => false))) (η a))
          (Sum.elim (fun _ => false) v) =
        ∑ a, c a * ((↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η a v) := by
  obtain ⟨D,_,_,h⟩ := native_mask_wired_superposition_coefficient_width
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,p,d,sector,act⟩

/-- Reading the first retained copy selects precisely one term of
the coherent mask sum; the second copy is still included in its amplitude. -/
theorem native_mask_wired_matching_coefficient_width :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      Fintype.card (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire)) ≤ w (k+s) ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (c : (ZMod (4*2^k))ˣ → ℂ) (z : Fin (k+2) → Bool) (v : _ → Bool) (m : (ZMod (4*2^k))ˣ),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ (a : (ZMod (4*2^k))ˣ) :=
          wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η (a : (ZMod (4*2^k))ˣ) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) (a₀ a))
            (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r (a₀ a))
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        (fun i => v (.inl (.inl (.inl i)))) = a₀ m →
        run p (∑ a, c a • tensor (raw (Sum.elim z (fun _ : Unit => false))) (η a))
          (Sum.elim (fun _ => false) v) =
        c m * ((↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s m.val b.val *
          fourierEstimatorWeight k s (m.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η m v) := by
  obtain ⟨D,w,poly,h⟩ := native_mask_wired_superposition_coefficient_width
  refine ⟨D,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,sector,act⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,p,d,width,sector,fun c z v m => ?_⟩
  dsimp only
  intro read
  rw [act]
  apply Finset.sum_eq_single m
  · intro j _ hj
    let enc (a : (ZMod (4*2^k))ˣ) :=
      wordEquiv (k+2) (BitVec.ofNat (k+2) ((maskModulusLayout k).symm a.val).val)
    have decode (a : (ZMod (4*2^k))ˣ) :
        maskModulusLayout k (wordResidue (wordValue (enc a))) = a.val := by
      change maskModulusLayout k (wordResidue ((wordEquiv (k+2)).symm (wordEquiv (k+2) _))) = _
      rw [Equiv.symm_apply_apply]
      have hv : (BitVec.ofNat (k+2) ((maskModulusLayout k).symm a.val).val).toNat =
          ((maskModulusLayout k).symm a.val).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [wordResidue,hv,ZMod.natCast_zmod_val,RingEquiv.apply_symm_apply]
    have different : (fun i => v (.inl (.inl (.inl i)))) ≠ enc j := by
      intro eq
      apply hj
      apply Units.ext
      rw [← decode j,← decode m,← eq,read]
    have no : cleanInput (A := Fin (k+2)) (NativeBank.basis (enc j))
        ((v ∘ Sum.inl) ∘ Sum.inl) = 0 := by
      unfold cleanInput
      split
      · exact if_neg different
      · rfl
    simp only [tensor,maskSampleSupportKet]
    rw [show cleanInput (NativeBank.basis _) _ = 0 from no]
    ring
  · simp

/-- Physical additive unmasking on the retained Fourier output word.
The gradient and the private work are preserved in this exact action. -/
theorem native_mask_additive_unmask_sector :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program ((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
        depth p ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        (∀ scale (z : (Fin n → Bool) → ZMod (2^n)) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          run p (embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))) =
          embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
            (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) ∧
        ∀ χ : Ket (Words n),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          (∃ ξ, run p (embed χ) = embed ξ) ∧
            (∃ ξ, run (Inverse.compact p) (embed χ) = embed ξ) := by
  obtain ⟨C,E,A,B,P,U,M⟩ := mask_product_clean
  obtain ⟨G,H,phase⟩ := native_mask_exponent_phase
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,_,di,wr,ws,act⟩ :=
    phase n maskProductDepth (maskProductWork C E A B P U n) (maskProduct n) (M n)
  refine ⟨R,S,Inverse.compact p,di,wr,ws,(fun scale z ψ => ?_),?_⟩
  · dsimp only
    have grad : gradient n =
        wordCharacter n (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) := funext (gradient_character n)
    rw [grad,(act _ (-1) (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))).2]
    congr 1
    funext x
    exact maskUnmask_character n scale (z (x ∘ Sum.inl)) ψ x
  · intro χ
    dsimp only
    let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
      (cleanInput (A := S.Wire) (gradient n))
    let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
    let phase := maskedExponentPhase n (maskProduct n)
    have grad : gradient n =
        wordCharacter n (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) := funext (gradient_character n)
    have step (φ : Ket (Words n)) :
        run (Inverse.compact p) (embed φ) = embed (phase (-1) φ) := by
      simpa only [phase,embed,resources,grad] using
        (act (Real.sqrt ((2 : ℝ)^n) : ℂ)⁻¹ (-1) φ).2
    refine ⟨⟨_,step χ⟩,⟨phase 1 χ,?_⟩⟩
    change run (Inverse.compact (Inverse.compact p)) (embed χ) = embed (phase 1 χ)
    have image := step (phase 1 χ)
    change run (Inverse.compact p) (embed (phase 1 χ)) =
      embed (maskedExponentPhase n (maskProduct n) (-1) (maskedExponentPhase n (maskProduct n) 1 χ)) at image
    rw [maskedExponentPhase_cancel] at image
    rw [← image,Inverse.compact_cancel]

theorem native_mask_additive_unmask_labels :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program ((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
        depth p ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ scale (z : (Fin n → Bool) → ZMod (2^n)) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          run p (embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))) =
          embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
            (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr)) := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_additive_unmask_sector
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,d,w,v,act,_⟩ := h n
  exact ⟨R,S,p,d,w,v,act⟩


theorem native_mask_additive_unmask :
    ∃ C E A B P U G H, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (p : Program ((Words n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
        depth p ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        ∀ scale (z : ZMod (2^n)) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (φ : Ket (Words n)) := tensor (cleanInput (A := Fin n) φ) resources
          run p (embed (tensor ψ (wordCharacter n scale z))) =
          embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
            (z-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr)) := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_additive_unmask_labels
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,d,wr,ws,act⟩ := h n
  exact ⟨R,S,p,d,wr,ws,fun scale z ψ => act scale (fun _ => z) ψ⟩

/-- Summing exact fixed-mask entries gives the masked forward entry.
All normalization factors here come from the two uniform masks. -/
theorem mask_forward_of_fixed_entries {N : ℕ} [NeZero N]
    (P : ZMod N → ZMod N → ℝ) (scale : ℂ) (v x : ZMod N)
    (entry : ZMod N → (ZMod N)ˣ → ℂ)
    (fixed : ∀ t a, entry t a =
      (↑(∑ b : (ZMod N)ˣ, P (a : ZMod N) (b : ZMod N) *
        P ((a : ZMod N)*(x+t)) ((b : ZMod N)*(x+t))) : ℂ) *
        (ZMod.stdAddChar (-(t*v)) * maskedCharacter scale (x+t) v)) :
    (∑ t, ∑ a, entry t a) /
      ((Fintype.card (ZMod N) : ℂ)*(Fintype.card (ZMod N)ˣ : ℂ)) =
    maskForward P scale v x := by
  simp only [fixed, maskForward, maskedWeight, Complex.ofReal_sum, Finset.sum_mul]

/-- Expand the physical overlap of uniform mask superpositions. The
off-diagonal hypothesis is the register-preservation obligation for the
placed physical circuit. -/
theorem mask_uniform_physical_overlap {W T A : Type} [Fintype W] [DecidableEq W]
    [Fintype T] [Fintype A]
    (p : Program W) (u v : T × A → ObliviousAA.RegisterKet W) (c : ℂ)
    (diag : ∀ i j, i ≠ j → ⟪v i, Manuscript.nativeIsometry p (u j)⟫_ℂ = 0) :
    ⟪c • ∑ i, v i, Manuscript.nativeIsometry p (c • ∑ j, u j)⟫_ℂ =
    (star c * c) * ∑ t : T, ∑ a : A,
      ⟪v (t,a), Manuscript.nativeIsometry p (u (t,a))⟫_ℂ := by
  classical
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  congr 1
  simp only [map_sum, sum_inner, inner_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_eq_single (t,a) (fun j _ hj => diag j (t,a) hj) (by simp)


theorem native_mask_wired_matching_coefficient :
    ∃ D : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (p : Program (MaskMiddleWire (k+2) s A.Wire R.Wire ⊕
        (MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire))),
      depth p ≤ D ∧
      (∀ (a z : Fin (k+2) → Bool),
        let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
          (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
            (wordResidue (wordValue z)) a)
        ∀ ξ, (∃ ξ', run p (tensor ξ η) = tensor ξ' η) ∧
          (∃ ξ', run (Inverse.compact p) (tensor ξ η) = tensor ξ' η)) ∧
      ∀ (c : (ZMod (4*2^k))ˣ → ℂ) (z : Fin (k+2) → Bool) (v : _ → Bool) (m : (ZMod (4*2^k))ˣ),
        let n := k+2
        let r := wordResidue (wordValue z)
        let a₀ (a : (ZMod (4*2^k))ˣ) :=
          wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
        let η (a : (ZMod (4*2^k))ˣ) :=
          tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) (a₀ a))
            (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r (a₀ a))
        let zero : Ket (Transcript n s) := NativeBank.basis (fun _ => false)
        let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
        (fun i => v (.inl (.inl (.inl i)))) = a₀ m →
        run p (∑ a, c a • tensor (raw (Sum.elim z (fun _ : Unit => false))) (η a))
          (Sum.elim (fun _ => false) v) =
        c m * ((↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s m.val b.val *
          fourierEstimatorWeight k s (m.val * maskModulusLayout k r)
            (b.val * maskModulusLayout k r)) : ℂ) * η m v) := by
  obtain ⟨D,_,_,h⟩ := native_mask_wired_matching_coefficient_width
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,p,d,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,p,d,sector,act⟩

/-- The mask sums identify a native overlap with the target forward
entry as soon as the placed circuit supplies the diagonal entries and
vanishing cross terms. -/
theorem mask_forward_of_native_overlap {W : Type} [Fintype W] [DecidableEq W]
    {N : ℕ} [NeZero N] (p : Program W) (P : ZMod N → ZMod N → ℝ)
    (scale : ℂ) (v x : ZMod N)
    (u w : ZMod N × (ZMod N)ˣ → ObliviousAA.RegisterKet W) (c : ℂ)
    (norm : star c * c = ((Fintype.card (ZMod N) : ℂ)*(Fintype.card (ZMod N)ˣ : ℂ))⁻¹)
    (cross : ∀ i j, i ≠ j → ⟪w i, Manuscript.nativeIsometry p (u j)⟫_ℂ = 0)
    (fixed : ∀ t a, ⟪w (t,a), Manuscript.nativeIsometry p (u (t,a))⟫_ℂ =
      (↑(∑ b : (ZMod N)ˣ, P (a : ZMod N) (b : ZMod N) *
        P ((a : ZMod N)*(x+t)) ((b : ZMod N)*(x+t))) : ℂ) *
        (ZMod.stdAddChar (-(t*v)) * maskedCharacter scale (x+t) v)) :
    ⟪c • ∑ i, w i, Manuscript.nativeIsometry p (c • ∑ j, u j)⟫_ℂ =
    maskForward P scale v x := by
  rw [mask_uniform_physical_overlap p u w c cross, norm, mul_comm, ← div_eq_mul_inv]
  exact mask_forward_of_fixed_entries P scale v x _ fixed

end

end DepthReduction.Exact.CatalyticQFT
