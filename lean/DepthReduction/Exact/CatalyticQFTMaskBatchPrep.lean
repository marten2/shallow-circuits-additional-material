module

public import DepthReduction.Exact.CatalyticQFTMaskFourierPrep
public import DepthReduction.Exact.CatalyticQFTMaskEstimatorPair

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation
open scoped InnerProductSpace

noncomputable section

/-- Each transcript bit selects one sample word, with reversed significance
within that word as required by the estimator's phase convention. -/
def maskBatchLayout (n s : ℕ) : Transcript n s ≃ Fin (s+s) × Fin n :=
  (Equiv.prodCongr (Fin.revPerm : Fin n ≃ Fin n)
    ((Equiv.boolProdEquivSum (Fin s)).trans finSumFinEquiv)).trans (Equiv.prodComm _ _)

theorem maskBatch_readout (n s : ℕ) (u : BitVec n)
    (x : Fin (s+s) × Fin n → Bool) :
    (∏ j : Fin (s+s), wordCharacter n (Slots.scale^n) (wordResidue u)
      (fun i => x (j,i))) =
      sampleInput n s u.toNat (x ∘ maskBatchLayout n s) := by
  let e := (Equiv.boolProdEquivSum (Fin s)).trans finSumFinEquiv
  unfold sampleInput
  rw [Fintype.prod_prod_type, ← e.prod_comp (fun j =>
    wordCharacter n (Slots.scale^n) (wordResidue u) (fun i => x (j,i)))]
  -- Reorder the word and bit indices in the two products.
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  simpa [e, maskBatchLayout, Function.comp_def] using
    maskWordCharacter_readout n u (fun i => x (e j, Fin.rev i))

/-- The state of a sample batch after initialization and kickback. The
first word is the retained mask and can be in an arbitrary superposition. -/
def maskBatchLift (n L : ℕ) (z : ZMod (2^n)) (ψ : Ket (Fin n)) :
    Ket (MaskSamples n L) := fun x =>
  ψ (x ∘ Sum.inl) * ∏ j : Fin L, wordCharacter n (Slots.scale^n)
    (z * wordResidue (wordValue (x ∘ Sum.inl))) (fun i => x (.inr (j,i)))

/-- The arithmetic layout and estimator layout agree on every basis
mask, including the phase of each input wire. -/
theorem maskBatch_basis (n s : ℕ) (z : ZMod (2^n)) (a : Fin n → Bool) :
    maskBatchLift n (s+s) z (NativeBank.basis a) =
      tensor (NativeBank.basis a)
        (relabel (maskBatchLayout n s)
          (sampleInput n s (z * wordResidue (wordValue a)).val)) := by
  let u := BitVec.ofNat n (z * wordResidue (wordValue a)).val
  have hu : u.toNat = (z * wordResidue (wordValue a)).val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  have hz : wordResidue u = z * wordResidue (wordValue a) := by
    change (u.toNat : ZMod (2^n)) = _
    rw [hu, ZMod.natCast_zmod_val]
  funext x
  by_cases h : x ∘ Sum.inl = a
  · simp only [maskBatchLift,tensor,h,relabel]
    conv_lhs => rw [← hz]
    exact congrArg (NativeBank.basis a a * ·) (by
      simpa only [hu, Function.comp_def] using maskBatch_readout n s u (fun j => x (.inr j)))
  · simp [maskBatchLift,tensor,NativeBank.basis,h]

theorem maskBatch_phase (n L : ℕ) (z : ZMod (2^n)) (ψ : Ket (Fin n)) :
    maskedExponentPhase n (sampleExponent n L) z
      (tensor ψ (fun _ : (Fin L × Fin n → Bool) => Slots.scale^(L*n))) =
      maskBatchLift n L z ψ := by
  funext x
  rw [mask_sample_phase_product]
  simp only [tensor,maskBatchLift,wordCharacter,maskedCharacter,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul, Nat.mul_comm n L]
  ring

/-- One clock initializes the sample bank, and the checked phase module
prepares its Fourier labels. The supplied character is preserved exactly
on this image, with the compact inverse restoring the sample bank to zero. -/
def MaskBatchPrepAt (n L D work G H : ℕ) (reverse : Bool) : Prop :=
    ∃ (R S : Paper.Composition.Register)
      (p : Program ((MaskSamples n L ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire)))),
      depth p ≤ 1+4*(2*D+Arithmetic.addDepth) ∧
      depth (Inverse.compact p) ≤ 4*(1+4*(2*D+Arithmetic.addDepth)) ∧
      Fintype.card R.Wire ≤ work ∧
      Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
      ∀ scale z (ψ : Ket (Fin n)),
        let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
          (cleanInput (A := S.Wire) (wordCharacter n scale z))
        let embed (φ : Ket (MaskSamples n L)) :=
          tensor (cleanInput (A := Fin n) φ) resources
        let input := embed (tensor ψ (NativeBank.basis (fun _ : Fin L × Fin n => false)))
        run p input = embed (maskBatchLift n L (if reverse then z else -z) ψ) ∧
        run (Inverse.compact p) (embed (maskBatchLift n L (if reverse then z else -z) ψ)) = input ∧
        (∀ φ : Ket (MaskSamples n L),
          (∃ χ, run p (embed φ) = embed χ) ∧
          (∃ χ, run (Inverse.compact p) (embed φ) = embed χ)) ∧
        ∀ a (σ : Ket (Fin L × Fin n)),
          let fixed := fun τ => embed (tensor (NativeBank.basis a) τ)
          (∃ τ, run p (fixed σ) = fixed τ) ∧
          (∃ τ, run (Inverse.compact p) (fixed σ) = fixed τ)

theorem native_mask_batch_prep_of_phase (n L D work G H : ℕ)
    (h : MaskSamplePhaseAt n L D work G H) (reverse : Bool) :
    MaskBatchPrepAt n L D work G H reverse := by
  obtain ⟨R,S,p,d,di,w,v,act⟩ := h
  let e : Fin (L*n) ≃ Fin L × Fin n := finProdFinEquiv.symm
  let hs : Program (Fin L × Fin n) := [Seed.Native.allH (L*n)].map (Layer.rename e.toEmbedding)
  let pre := parallel ([] : Program (Fin n)) hs
  let prep := parallel (parallel pre ([] : Program (Fin n)))
    ([] : Program (R.Wire ⊕ (Fin n ⊕ S.Wire)))
  let phase := if reverse then Inverse.compact p else p
  have dphase : depth phase ≤ 4*(2*D+Arithmetic.addDepth) := by
    cases reverse <;> simp only [phase, Bool.false_eq_true, ite_false, ite_true]
    · omega
    · exact di
  let out := prep ++ phase
  have dpre : depth prep = 1 := by
    rw [parallel_depth,parallel_depth,parallel_depth]
    rfl
  have dout : depth out ≤ 1+4*(2*D+Arithmetic.addDepth) := by
    rw [show depth out = depth prep+depth phase by simp [out,depth],dpre]
    omega
  refine ⟨R,S,out,dout,(Inverse.compact_depth_le out).trans (Nat.mul_le_mul_left 4 dout),
    w,v,fun scale z ψ => ?_⟩
  let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
    (cleanInput (A := S.Wire) (wordCharacter n scale z))
  let embed (φ : Ket (MaskSamples n L)) := tensor (cleanInput (A := Fin n) φ) resources
  let zero := NativeBank.basis (fun _ : Fin L × Fin n => false)
  let uniform : Ket (Fin L × Fin n) := fun _ => Slots.scale^(L*n)
  have he : relabel e (NativeBank.basis (fun _ : Fin (L*n) => false)) = zero := by
    funext x
    simp [relabel,NativeBank.basis,zero,show x ∘ e = (fun _ => false) ↔ x = (fun _ => false) by
      exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i),fun h => by simp [h]⟩]
  have Hword : run hs zero = uniform := by
    rw [← he,show hs = _ by rfl,rename_run]
    funext y
    rw [relabel,run_singleton,Seed.Native.hadamard_basis]
    simp [Seed.Native.character,Slots.phase,uniform]
  have hi : run prep (embed (tensor ψ zero)) = embed (tensor ψ uniform) := by
    dsimp only [embed,prep]
    rw [parallel_run,run_nil,logical_action]
    dsimp only [pre]
    rw [parallel_run,run_nil,Hword]
  have hf : run out (embed (tensor ψ zero)) = embed (maskBatchLift n L (if reverse then z else -z) ψ) := by
    rw [run_append,hi]
    have hp : run phase (embed (tensor ψ uniform)) =
        embed (maskedExponentPhase n (sampleExponent n L)
          (if reverse then z else -z) (tensor ψ uniform)) := by
      cases reverse
      · exact (act scale z (tensor ψ uniform)).1
      · exact (act scale z (tensor ψ uniform)).2
    exact hp.trans (congrArg embed (maskBatch_phase n L _ ψ))
  have hp (φ : Ket (MaskSamples n L)) :
      run out (embed φ) =
        embed (maskedExponentPhase n (sampleExponent n L)
          (if reverse then z else -z) (run pre φ)) := by
    have init : run prep (embed φ) = embed (run pre φ) := by
      dsimp only [embed,prep]
      rw [parallel_run,run_nil,logical_action]
    rw [run_append,init]
    cases reverse
    · exact (act scale z (run pre φ)).1
    · exact (act scale z (run pre φ)).2
  have surj : Function.Surjective (run pre) := by
    have eq : (⇑(linearRun pre)) = run pre := funext (linearRun_apply pre)
    rw [← eq]
    apply LinearMap.surjective_of_injective
    intro x y heq
    simp only [linearRun_apply] at heq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact pre)) heq
  change run out (embed (tensor ψ zero)) = embed (maskBatchLift n L _ ψ) ∧
    run (Inverse.compact out) (embed (maskBatchLift n L _ ψ)) = embed (tensor ψ zero) ∧
    (∀ φ, (∃ χ, run out (embed φ) = embed χ) ∧
      (∃ χ, run (Inverse.compact out) (embed φ) = embed χ)) ∧ _
  refine ⟨hf,by rw [← hf,Inverse.compact_cancel],?_,?_⟩
  swap
  · intro a σ
    dsimp only
    let label := if reverse then z else -z
    let f := fun y => sampleExponent n L (Sum.elim a y)
    have step (τ : Ket (Fin L × Fin n)) :
        run out (embed (tensor (NativeBank.basis a) τ)) =
          embed (tensor (NativeBank.basis a) (maskedExponentPhase n f label (run hs τ))) := by
      rw [hp,show pre = _ by rfl,parallel_run,run_nil]
      apply congrArg embed
      funext x
      by_cases hx : x ∘ Sum.inl = a
      · have he : Sum.elim a (x ∘ Sum.inr) = x := by
          funext i
          cases i with
          | inl v => exact (congrFun hx v).symm
          | inr v => rfl
        simp [maskedExponentPhase,tensor,NativeBank.basis,hx,f,he,label]
      · simp [maskedExponentPhase,tensor,NativeBank.basis,hx]
    refine ⟨⟨_, step σ⟩, ?_⟩
    have onto : Function.Surjective (linearRun hs) := by
      apply LinearMap.surjective_of_injective
      intro x y heq
      simp only [linearRun_apply] at heq
      simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact hs)) heq
    obtain ⟨τ,hτ⟩ := onto (maskedExponentPhase n f (-label) σ)
    rw [linearRun_apply] at hτ
    have cancel := maskedExponentPhase_cancel n f (-label) σ
    rw [neg_neg] at cancel
    have image := step τ
    rw [hτ,cancel] at image
    refine ⟨τ,?_⟩
    change run (Inverse.compact out) (embed (tensor _ σ)) = embed (tensor _ τ)
    rw [← image,Inverse.compact_cancel]
  intro φ
  refine ⟨⟨_,hp φ⟩,?_⟩
  let label := if reverse then z else -z
  obtain ⟨χ,hχ⟩ := surj (maskedExponentPhase n (sampleExponent n L) (-label) φ)
  have image : run out (embed χ) = embed φ := by
    rw [hp,hχ]
    change embed (maskedExponentPhase n (sampleExponent n L) label
      (maskedExponentPhase n (sampleExponent n L) (-label) φ)) = _
    have cancel := maskedExponentPhase_cancel n (sampleExponent n L) (-label) φ
    rw [neg_neg] at cancel
    rw [cancel]
  exact ⟨χ,by rw [← image,Inverse.compact_cancel]⟩

/-- Both sample preparations have uniform constant depth and the explicit
workspace bound of the unconditional modular exponent circuit. -/
theorem native_mask_batch_prep :
    ∃ D C E A B P U V W X Y Z G H : ℕ, ∀ n L reverse,
      MaskBatchPrepAt n L D
        (2*n+(n*U+manySumWork C E A B P L n)+maskProductWork V W X Y Z U n)
        G H reverse := by
  obtain ⟨D,C,E,A,B,P,U,V,W,X,Y,Z,G,H,h⟩ := native_mask_sample_batches_unconditional
  exact ⟨D,C,E,A,B,P,U,V,W,X,Y,Z,G,H,
    fun n L reverse => native_mask_batch_prep_of_phase n L D _ G H (h n L) reverse⟩

/-- Move the transcript wires to the front of the preparation layout.
All the retained mask, catalyst and arithmetic wires stay in the
spectator register for the estimator. -/
def maskBatchEstimatorLayout (n s : ℕ) (R S : Type) :
    ((MaskSamples n (s+s) ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) ≃
      Transcript n s ⊕ ((Fin n ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
  ((Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin (s+s) × Fin n)) (Equiv.refl (Fin n))).trans
        (Equiv.sumAssoc _ _ _)) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans
    (Equiv.sumCongr (maskBatchLayout n s).symm (Equiv.refl _))

/-- The mask basis state and supplied Fourier character factor out of
the transcript preparation exactly, in the estimator wire order. -/
theorem native_mask_batch_on_transcript_sector (n s D work G H : ℕ) (reverse : Bool)
    (h : MaskBatchPrepAt n (s+s) D work G H reverse) :
    ∃ (R S : Paper.Composition.Register)
      (p : Program (Transcript n s ⊕ ((Fin n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))))),
      depth p ≤ 1+4*(2*D+Arithmetic.addDepth) ∧
      depth (Inverse.compact p) ≤ 4*(1+4*(2*D+Arithmetic.addDepth)) ∧
      Fintype.card R.Wire ≤ work ∧
      Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
      ∀ scale z (a : Fin n → Bool),
        let η := tensor (cleanInput (A := Fin n) (NativeBank.basis a))
          (tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (wordCharacter n scale z)))
        let src := tensor (NativeBank.basis (fun _ : Transcript n s => false)) η
        let label := ((if reverse then z else -z) * wordResidue (wordValue a)).val
        let dst := tensor (sampleInput n s label) η
        (run p src = dst ∧ run (Inverse.compact p) dst = src) ∧
        ∀ σ : Ket (Transcript n s),
          (∃ τ, run p (tensor σ η) = tensor τ η) ∧
          (∃ τ, run (Inverse.compact p) (tensor σ η) = tensor τ η) := by
  obtain ⟨R,S,p,d,_,wr,ws,act⟩ := h
  let e := maskBatchEstimatorLayout n s R.Wire S.Wire
  let q := p.map (Layer.rename e.toEmbedding)
  have dq : depth q ≤ 1+4*(2*D+Arithmetic.addDepth) := by
    simpa [q, depth] using d
  refine ⟨R,S,q,dq,(Inverse.compact_depth_le q).trans (Nat.mul_le_mul_left 4 dq),wr,ws,?_⟩
  intro scale z a
  dsimp only
  let resource := tensor (NativeBank.basis (fun _ : R.Wire => false))
    (cleanInput (A := S.Wire) (wordCharacter n scale z))
  let η := tensor (cleanInput (A := Fin n) (NativeBank.basis a)) resource
  let embed (φ : Ket (MaskSamples n (s+s))) := tensor (cleanInput (A := Fin n) φ) resource
  have move (χ : Ket (Fin (s+s) × Fin n)) :
      relabel e (embed (tensor (NativeBank.basis a) χ)) =
        tensor (relabel (maskBatchLayout n s).symm χ) η := by
    funext x
    have hm (i : Fin n) : e (.inl (.inl (.inl i))) = .inr (.inl (.inl i)) := rfl
    have hs (i : Fin (s+s) × Fin n) :
        e (.inl (.inl (.inr i))) = .inl ((maskBatchLayout n s).symm i) := rfl
    have hx (i : Fin n) : e (.inl (.inr i)) = .inr (.inl (.inr i)) := rfl
    have hr (i : R.Wire ⊕ (Fin n ⊕ S.Wire)) : e (.inr i) = .inr (.inr i) := rfl
    simp only [embed, η, relabel, cleanInput, tensor, Function.comp_def, hm, hs, hx, hr]
    split
    · simp_all
      ring
    · simp_all
  have zero : relabel (maskBatchLayout n s).symm
      (NativeBank.basis (fun _ : Fin (s+s) × Fin n => false)) =
      NativeBank.basis (fun _ : Transcript n s => false) := by
    funext x
    simp [relabel, NativeBank.basis, show x ∘ (maskBatchLayout n s).symm = (fun _ => false) ↔
      x = (fun _ => false) from ⟨fun h => funext fun i => by
        simpa using congrFun h (maskBatchLayout n s i), fun h => by simp [h]⟩]
  have f := (act scale z (NativeBank.basis a)).1
  change run p (embed (tensor (NativeBank.basis a) (NativeBank.basis fun _ => false))) =
    embed (maskBatchLift n (s+s) (if reverse then z else -z) (NativeBank.basis a)) at f
  have eq := congrArg (relabel e) f
  rw [← rename_run, move, zero, maskBatch_basis, move] at eq
  have unrename (φ : Ket (Transcript n s)) :
      relabel (maskBatchLayout n s).symm (relabel (maskBatchLayout n s) φ) = φ := by
    funext x
    simp [relabel, Function.comp_def]
  rw [unrename] at eq
  change run q (tensor (NativeBank.basis fun _ => false) η) = _ at eq
  refine ⟨⟨eq, by rw [← eq, Inverse.compact_cancel]⟩,?_⟩
  intro σ
  obtain ⟨⟨τ,hτ⟩,⟨υ,hυ⟩⟩ := (act scale z (NativeBank.basis a)).2.2.2 a
    (relabel (maskBatchLayout n s) σ)
  have fwd := congrArg (relabel e) hτ
  change relabel e (run p (embed (tensor _ _))) = relabel e (embed (tensor _ _)) at fwd
  rw [← rename_run,move,move,unrename] at fwd
  refine ⟨⟨_,fwd⟩,⟨relabel (maskBatchLayout n s).symm υ,?_⟩⟩
  have onto : Function.Surjective (linearRun p) := by
    apply LinearMap.surjective_of_injective
    intro x y heq
    simp only [linearRun_apply] at heq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) heq
  change run (Inverse.compact p) (embed (tensor _ (relabel (maskBatchLayout n s) σ))) =
    embed (tensor _ υ) at hυ
  obtain ⟨input,hinput⟩ := onto (embed (tensor (NativeBank.basis a) (relabel (maskBatchLayout n s) σ)))
  rw [linearRun_apply] at hinput
  rw [← hinput,Inverse.compact_cancel] at hυ
  rw [hυ] at hinput
  have inv := congrArg (relabel e) hinput
  rw [← rename_run,move,move,unrename] at inv
  change run q _ = tensor σ η at inv
  change run (Inverse.compact q) (tensor σ η) = _
  rw [← inv,Inverse.compact_cancel]


theorem native_mask_batch_on_transcript (n s D work G H : ℕ) (reverse : Bool)
    (h : MaskBatchPrepAt n (s+s) D work G H reverse) :
    ∃ (R S : Paper.Composition.Register)
      (p : Program (Transcript n s ⊕ ((Fin n ⊕ Fin n) ⊕ (R.Wire ⊕ (Fin n ⊕ S.Wire))))),
      depth p ≤ 1+4*(2*D+Arithmetic.addDepth) ∧
      depth (Inverse.compact p) ≤ 4*(1+4*(2*D+Arithmetic.addDepth)) ∧
      Fintype.card R.Wire ≤ work ∧
      Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
      ∀ scale z (a : Fin n → Bool),
        let η := tensor (cleanInput (A := Fin n) (NativeBank.basis a))
          (tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (wordCharacter n scale z)))
        let src := tensor (NativeBank.basis (fun _ : Transcript n s => false)) η
        let label := ((if reverse then z else -z) * wordResidue (wordValue a)).val
        let dst := tensor (sampleInput n s label) η
        run p src = dst ∧ run (Inverse.compact p) dst = src := by
  obtain ⟨R,S,p,d,di,w,v,act⟩ := native_mask_batch_on_transcript_sector n s D work G H reverse h
  exact ⟨R,S,p,d,di,w,v,fun scale z a => (act scale z a).1⟩

/-- Moving sample unpreparation to the output test is valid even when
the quotient sandwich has leaked out of the prepared sample subspace. -/
theorem mask_sample_sandwich_overlap {W : Type} [Fintype W] [DecidableEq W]
    (prepareIn prepareOut sandwich : Program W)
    (input output preparedIn preparedOut : ObliviousAA.RegisterKet W)
    (hin : Manuscript.nativeIsometry prepareIn input = preparedIn)
    (hout : Manuscript.nativeIsometry prepareOut output = preparedOut) :
    ⟪output, Manuscript.nativeIsometry (Inverse.compact prepareOut)
        (Manuscript.nativeIsometry sandwich (Manuscript.nativeIsometry prepareIn input))⟫_ℂ =
      ⟪preparedOut, Manuscript.nativeIsometry sandwich preparedIn⟫_ℂ := by
  rw [mask_native_inverse_overlap, hin, hout]

end

end DepthReduction.Exact.CatalyticQFT
