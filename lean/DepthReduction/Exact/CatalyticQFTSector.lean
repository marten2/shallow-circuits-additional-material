module

public import DepthReduction.Exact.CatalyticQFTRouting
public import DepthReduction.Exact.CatalyticQFTCompletion
public import DepthReduction.Exact.NSYRouting
public import DepthReduction.Exact.CompilerCompression
public import DepthReduction.Exact.CompilerWidth

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit DyadicCatalysis SubtractionPreparation
open scoped InnerProductSpace

noncomputable section
set_option synthInstance.maxSize 4096

/-- Only the work word is read by this projection. The supplied
catalyst register sits beside the logical register. -/
def maskWorkProjection {L C W : Type} [Fintype W] :
    Ket ((L ⊕ C) ⊕ W) →ₗ[ℂ] Ket ((L ⊕ C) ⊕ W) where
  toFun χ := fun x => if ∀ w : W, x (.inr w) = false then χ x else 0
  map_add' χ ρ := by
    funext x
    dsimp
    split <;> simp
  map_smul' c χ := by
    funext x
    dsimp
    split <;> simp

/-- Append the supplied catalyst and the zero work word. -/
def maskCatalystInput {L C W : Type} [Fintype W] (γ : Ket C) :
    Ket L →ₗ[ℂ] Ket ((L ⊕ C) ⊕ W) where
  toFun ψ := cleanInput (tensor ψ γ)
  map_add' ψ ξ := by
    funext x
    simp only [cleanInput,tensor,Pi.add_apply]
    split <;> simp [add_mul]
  map_smul' c ψ := by
    funext x
    simp only [cleanInput,tensor,RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [mul_assoc]

theorem maskWorkProjection_preserves_input {L C W : Type} [Fintype W]
    (γ : Ket C) (ψ : Ket L) :
    maskWorkProjection (maskCatalystInput (W := W) γ ψ) =
      maskCatalystInput γ ψ := by
  funext x
  change (if ∀ w : W, x (.inr w) = false then cleanInput (tensor ψ γ) x else 0) = _
  unfold cleanInput
  split <;> simp_all [maskCatalystInput, cleanInput]

/-- A physical catalyst factor remains factored under the work-only
projection, which tests no catalyst bits. -/
theorem mask_catalyst_sector_project {L C V : Type} [Fintype V] [DecidableEq V]
    (ports : (L ⊕ C) ↪ V) (γ : Ket C) (φ : Ket V)
    (h : MaskCatalystSector (Function.Embedding.inr.trans ports) γ φ) :
    letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
    let e := Manuscript.Pair.placeEquiv ports
    ∃ ψ : Ket L, maskWorkProjection (relabel e.symm φ) = maskCatalystInput γ ψ := by
  classical
  dsimp only
  letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
  let e := Manuscript.Pair.placeEquiv ports
  let g : C ↪ V := Function.Embedding.inr.trans ports
  obtain ⟨ξ, rfl⟩ := h
  let ψ : Ket L := fun v =>
    ξ (fun j => Manuscript.Pair.glue ports (Sum.elim v (fun _ => false)) (fun _ => false) j.1)
  refine ⟨ψ,?_⟩
  funext w
  change (if ∀ i : Manuscript.Pair.PlaceOut ports, w (.inr i) = false then
    relabel e.symm (relabel (Manuscript.Pair.placeEquiv g) (tensor γ ξ)) w else 0) =
    cleanInput (tensor ψ γ) w
  by_cases hw : ∀ i : Manuscript.Pair.PlaceOut ports, w (.inr i) = false
  · rw [if_pos hw,cleanInput,if_pos hw]
    simp only [relabel,tensor]
    have test (u : L ⊕ C → Bool) : w ∘ e.symm =
        Manuscript.Pair.glue ports (w ∘ Sum.inl) (fun _ => false) := by
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      rcases i with i|i
      · change (w ∘ e.symm) (e (.inl i)) =
          Manuscript.Pair.glue ports (w ∘ Sum.inl) _ (ports i)
        rw [Function.comp_apply,Equiv.symm_apply_apply,Manuscript.Pair.glue_e]
        rfl
      · change (w ∘ e.symm) (e (.inr i)) =
          Manuscript.Pair.glue ports (w ∘ Sum.inl) _ i.1
        rw [Function.comp_apply,Equiv.symm_apply_apply,Manuscript.Pair.glue_out _ _ _ _ i.2,hw]
    rw [test (w ∘ Sum.inl)]
    have readG : Manuscript.Pair.glue ports (w ∘ Sum.inl) (fun _ => false) ∘
        Manuscript.Pair.placeEquiv g ∘ Sum.inl = (w ∘ Sum.inl) ∘ Sum.inr := by
      funext i
      simp only [Function.comp_apply,Manuscript.Pair.placeEquiv_inl,g,Function.Embedding.trans_apply,
        Function.Embedding.inr_apply,Manuscript.Pair.glue_e]
    have readRest : Manuscript.Pair.glue ports (w ∘ Sum.inl) (fun _ => false) ∘
        Manuscript.Pair.placeEquiv g ∘ Sum.inr =
        (fun j : Manuscript.Pair.PlaceOut g =>
          Manuscript.Pair.glue ports (Sum.elim ((w ∘ Sum.inl) ∘ Sum.inl) (fun _ => false))
            (fun _ => false) j.1) := by
      funext j
      simp only [Function.comp_apply,Manuscript.Pair.placeEquiv_inr]
      by_cases inside : j.1 ∈ Set.range ports
      · obtain ⟨i,hi⟩ := inside
        rcases i with i|i
        · rw [← hi,Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
          rfl
        · exact (j.2 ⟨i,hi⟩).elim
      · rw [Manuscript.Pair.glue_out _ _ _ _ inside,Manuscript.Pair.glue_out _ _ _ _ inside]
    rw [show (Manuscript.Pair.glue ports (w ∘ Sum.inl) (fun _ => false) ∘
          Manuscript.Pair.placeEquiv g) ∘ Sum.inl = _ from readG,
        show (Manuscript.Pair.glue ports (w ∘ Sum.inl) (fun _ => false) ∘
          Manuscript.Pair.placeEquiv g) ∘ Sum.inr = _ from readRest]
    exact mul_comm _ _
  · rw [if_neg hw,cleanInput,if_neg hw]

/-- For the physical compact inverse, the remaining catalyst-sector
obligation is the central inverse on the state produced by the actual
reverse output tail. The odd-mask and additive inverses then preserve
the catalyst regardless of the state of their work. -/
theorem mask_routed_inverse_sector_from_middle {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (add : Program (Words n ⊕ D)) (odd : Program (Words n))
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (ψ : Ket (Fin n)) :
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let addPorts := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D
    let ports := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
    let e := Manuscript.Pair.placeEquiv ports
    let g := Function.Embedding.inr.trans ports
    let input := relabel e (maskCatalystInput (gradient n) ψ)
    let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
    let central := parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)
    let p := maskRoutedProgram (Manuscript.Pair.placeProg addPorts add) odd prepare unmask middle
    MaskCatalystSector g (gradient n) (run (Inverse.compact central) (run reverseTail input)) →
    ∃ ξ, maskWorkProjection (relabel e.symm (run (Inverse.compact p) input)) =
      maskCatalystInput (gradient n) ξ := by
  dsimp only
  intro h
  apply mask_catalyst_sector_project
  rw [maskRoutedProgram_compact]
  have sector := (mask_routed_outer_inverse_sector add odd _ h).2
  simpa only [run_append] using sector

/-- A native circuit implements a catalyst-preserving zero-work block
if its basis coefficients agree at every catalyst test word. This
criterion extends to arbitrary logical inputs by linearity. -/
theorem mask_work_block_of_basis {L C W : Type}
    [Fintype L] [Fintype W] [DecidableEq L] [DecidableEq C] [DecidableEq W]
    (p : Program ((L ⊕ C) ⊕ W)) (γ : Ket C) (T : Ket L →ₗ[ℂ] Ket L)
    (basis : ∀ (x y : L → Bool) (η : C → Bool),
      run p (maskCatalystInput γ (NativeBank.basis x))
        (Sum.elim (Sum.elim y η) (fun _ => false)) = T (NativeBank.basis x) y * γ η) :
    ∀ ψ, maskWorkProjection (run p (maskCatalystInput γ ψ)) = maskCatalystInput γ (T ψ) := by
  classical
  have onBasis (x : L → Bool) :
      maskWorkProjection (linearRun p (maskCatalystInput γ (NativeBank.basis x))) =
        maskCatalystInput γ (T (NativeBank.basis x)) := by
    funext w
    rw [linearRun_apply]
    change (if ∀ i : W, w (.inr i) = false then
      run p (maskCatalystInput γ (NativeBank.basis x)) w else 0) =
      cleanInput (tensor (T (NativeBank.basis x)) γ) w
    by_cases zero : ∀ i : W, w (.inr i) = false
    · have word : Sum.elim (Sum.elim ((w ∘ Sum.inl) ∘ Sum.inl) ((w ∘ Sum.inl) ∘ Sum.inr))
          (fun _ => false) = w := by
        funext i
        rcases i with (i|i)|i
        · rfl
        · rfl
        · exact (zero i).symm
      rw [ite_eq_left zero,cleanInput,ite_eq_left zero]
      simpa only [word,tensor] using
        basis x ((w ∘ Sum.inl) ∘ Sum.inl) ((w ∘ Sum.inl) ∘ Sum.inr)
    · simp [cleanInput,zero]
  intro ψ
  have expansion : ψ = ∑ x : L → Bool, ψ x • NativeBank.basis x := by
    funext x
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  rw [← linearRun_apply]
  conv_lhs => rw [expansion]
  conv_rhs => rw [expansion]
  simp only [map_sum,map_smul,onBasis]

/-- The basis test is independent of the ambient ordering of the wires.
The output equality keeps the catalyst state in the full vector. -/
theorem mask_routed_work_block_of_basis {L C W V : Type}
    [Fintype L] [Fintype W] [DecidableEq L] [DecidableEq C] [DecidableEq W] [DecidableEq V]
    (e : ((L ⊕ C) ⊕ W) ≃ V) (p : Program V)
    (γ : Ket C) (T : Ket L →ₗ[ℂ] Ket L)
    (basis : ∀ (x y : L → Bool) (η : C → Bool),
      run p (relabel e (maskCatalystInput γ (NativeBank.basis x)))
        (Sum.elim (Sum.elim y η) (fun _ => false) ∘ e.symm) =
          T (NativeBank.basis x) y * γ η) :
    ∀ ψ, relabel e (maskWorkProjection
      (relabel e.symm (run p (relabel e (maskCatalystInput γ ψ))))) =
      relabel e (maskCatalystInput γ (T ψ)) := by
  let q := p.map (Layer.rename e.symm.toEmbedding)
  have transport (ψ : Ket ((L ⊕ C) ⊕ W)) :
      run q ψ = relabel e.symm (run p (relabel e ψ)) := by
    have inverse : relabel e.symm (relabel e ψ) = ψ := by
      funext x
      simp [relabel,Function.comp_def]
    conv_lhs => rw [← inverse]
    exact rename_run _ _ _
  have check (x y : L → Bool) (η : C → Bool) :
      run q (maskCatalystInput γ (NativeBank.basis x))
        (Sum.elim (Sum.elim y η) (fun _ => false)) = T (NativeBank.basis x) y * γ η := by
    rw [transport]
    exact basis x y η
  intro ψ
  rw [← transport, mask_work_block_of_basis q γ T check]

/-- Fourier transform in the little-endian word coordinates of the
routed physical circuit. -/
def maskWordFourier (n : ℕ) : Ket (Fin n) →ₗ[ℂ] Ket (Fin n) where
  toFun ψ := fun v => ∑ x : Fin n → Bool, ψ x *
    wordCharacter n (Slots.scale^n) (wordResidue (wordValue x)) v
  map_add' ψ ξ := by
    funext v
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext v
    simp [mul_assoc,Finset.mul_sum]

theorem mask_word_fourier_basis (n : ℕ) (x v : Fin n → Bool) :
    maskWordFourier n (NativeBank.basis x) v =
      wordCharacter n (Slots.scale^n) (wordResidue (wordValue x)) v := by
  classical
  change (∑ w, NativeBank.basis x w * _) = _
  rw [Finset.sum_eq_single x]
  · simp [NativeBank.basis]
  · intro j _ hj
    simp [NativeBank.basis,hj]
  · simp

/-- The inverse Fourier transform in the same little-endian coordinates. -/
def maskWordFourierInverse (n : ℕ) : Ket (Fin n) →ₗ[ℂ] Ket (Fin n) where
  toFun ψ := fun v => ∑ x : Fin n → Bool, ψ x *
    wordCharacter n (Slots.scale^n) (-wordResidue (wordValue x)) v
  map_add' ψ ξ := by
    funext v
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext v
    simp [mul_assoc,Finset.mul_sum]

private def maskWordResidueEquiv (n : ℕ) : (Fin n → Bool) ≃ ZMod (2^n) :=
  Equiv.ofBijective (fun w : Fin n → Bool => wordResidue (wordValue w)) (by
    constructor
    · intro a b h
      exact (wordEquiv n).symm.injective (mask_wordResidue_injective n h)
    · intro a
      refine ⟨wordEquiv n (BitVec.ofNat n a.val),?_⟩
      change wordResidue ((wordEquiv n).symm (wordEquiv n _)) = _
      rw [Equiv.symm_apply_apply]
      have hv : (BitVec.ofNat n a.val).toNat = a.val := Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [wordResidue,hv,ZMod.natCast_zmod_val])

/-- The normalized Fourier map has the exact inverse needed on the
logical register of the amplification step. -/
theorem mask_word_fourier_inverse_left (n : ℕ) (ψ : Ket (Fin n)) :
    maskWordFourierInverse n (maskWordFourier n ψ) = ψ := by
  classical
  let e := maskWordResidueEquiv n
  let c := Slots.scale^n
  have sums (a : ZMod (2^n)) : (∑ w, ZMod.stdAddChar (a * e w)) =
      if a = 0 then (2^n : ℂ) else 0 := by
    rw [e.sum_comp (fun j => ZMod.stdAddChar (a*j))]
    by_cases h : a = 0
    · simp [h,ZMod.card]
    · rw [if_neg h]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2^n) h)
  have scalar : c*c*(2^n : ℂ) = 1 := by
    dsimp [c]
    rw [← mul_pow,Slots.scale_sq,← mul_pow]
    norm_num
  funext v
  change (∑ t, (∑ x, ψ x * (c * ZMod.stdAddChar (e x * e t))) *
    (c * ZMod.stdAddChar (-(e t) * e v))) = ψ v
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ x, ψ x * (c*c*∑ t, ZMod.stdAddChar ((e x - e v) * e t))
  · apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show (e x - e v) * e t = e x * e t + (-(e t) * e v) by ring,AddChar.map_add_eq_mul]
    ring
  simp only [sums]
  rw [Finset.sum_eq_single v]
  · simp [scalar]
  · intro j _ hj
    have ne : e j - e v ≠ 0 := sub_ne_zero.mpr (fun h => hj (e.injective h))
    simp [ne]
  · simp

/-- Expand an arbitrary retained Fourier ket in the physical character
basis, with the normalization used by the sampled circuit. -/
theorem mask_word_character_expansion (n : ℕ) (χ : Ket (Fin n)) :
    ∃ c : Ket (Fin n),
      χ = ∑ z : Fin n → Bool, c z •
        wordCharacter n (Slots.scale^n) (wordResidue (wordValue z)) := by
  classical
  have onto : Function.Surjective (maskWordFourier n) :=
    LinearMap.surjective_of_injective (Function.LeftInverse.injective (mask_word_fourier_inverse_left n))
  obtain ⟨c,hc⟩ := onto χ
  refine ⟨c,?_⟩
  rw [← hc]
  funext v
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

/-- Run the compact inverse of the native sandwich on arbitrary
retained Fourier input with fixed matching masks. Each summand keeps
the same physical first resource ket, including the supplied gradient,
even when the estimator state in that summand has dirty work. -/
theorem mask_wired_inverse_character_expansion {n : ℕ} {I R₁ S₁ R₂ S₂ : Type}
    [Fintype I] [Fintype S₁] [Fintype S₂] [DecidableEq I]
    [DecidableEq R₁] [DecidableEq S₁] [DecidableEq R₂] [DecidableEq S₂]
    (p : Program (I ⊕ (MaskSampleSupport n R₁ S₁ ⊕ MaskSampleSupport n R₂ S₂)))
    (a : Fin n → Bool) (ξ : Ket I) (χ : Ket (Fin n)) :
    let first := maskSampleSupportKet n R₁ S₁ (Slots.scale^n) (-1) a
    let second (φ : Ket (Fin n)) : Ket (MaskSampleSupport n R₂ S₂) :=
      tensor (cleanInput (A := Fin n) (NativeBank.basis a))
        (tensor (NativeBank.basis (fun _ : R₂ => false)) (cleanInput (A := S₂) φ))
    let η (z : Fin n → Bool) :=
      tensor first (second (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z))))
    (∀ z, ∃ ξ', run (Inverse.compact p) (tensor ξ (η z)) = tensor ξ' (η z)) →
    ∃ out : (Fin n → Bool) → Ket I,
      run (Inverse.compact p) (tensor ξ (tensor first (second χ))) =
        ∑ z : Fin n → Bool, tensor (out z) (η z) := by
  classical
  dsimp only
  intro act
  let first := maskSampleSupportKet n R₁ S₁ (Slots.scale^n) (-1) a
  let second (φ : Ket (Fin n)) : Ket (MaskSampleSupport n R₂ S₂) :=
    tensor (cleanInput (A := Fin n) (NativeBank.basis a))
      (tensor (NativeBank.basis (fun _ : R₂ => false)) (cleanInput (A := S₂) φ))
  let pack : Ket (Fin n) →ₗ[ℂ] Ket (I ⊕ (MaskSampleSupport n R₁ S₁ ⊕ MaskSampleSupport n R₂ S₂)) := {
    toFun φ := tensor ξ (tensor first (second φ))
    map_add' φ ψ := by
      funext w
      simp only [second,tensor,cleanInput,Pi.add_apply,mul_add]
      split <;> simp_all [mul_add] <;> try (split <;> simp_all)
    map_smul' c φ := by
      funext w
      simp only [second,tensor,cleanInput,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      split <;> simp_all <;> ring }
  choose out h using act
  obtain ⟨c,hc⟩ := mask_word_character_expansion n χ
  refine ⟨fun z => c z • out z,?_⟩
  rw [← linearRun_apply]
  change linearRun (Inverse.compact p) (pack χ) = _
  rw [hc,map_sum,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [linearRun_apply]
  have unpack : pack (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z))) =
      tensor ξ (tensor first (second (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z))))) := rfl
  rw [unpack,h z]
  funext w
  simp [tensor,mul_assoc]

/-- The selected native sandwich's reverse-sector certificate extends
from individual characters to an arbitrary retained Fourier ket. -/
theorem mask_wired_retained_inverse_span (k s : ℕ) (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire))
    (h : MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle)
    (a : Fin (k+2) → Bool) (ξ : Ket (MaskMiddleWire (k+2) s A.Wire R.Wire)) (χ : Ket (Fin (k+2))) :
    let first := maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a
    let second (φ : Ket (Fin (k+2))) : Ket (MaskSampleSupport (k+2) R₂.Wire S₂.Wire) :=
      tensor (cleanInput (A := Fin (k+2)) (NativeBank.basis a))
        (tensor (NativeBank.basis (fun _ : R₂.Wire => false)) (cleanInput (A := S₂.Wire) φ))
    let η (z : Fin (k+2) → Bool) :=
      tensor first (second (wordCharacter (k+2) (Slots.scale^(k+2)) (wordResidue (wordValue z))))
    ∃ out : (Fin (k+2) → Bool) → Ket (MaskMiddleWire (k+2) s A.Wire R.Wire),
      run (Inverse.compact middle) (tensor ξ (tensor first (second χ))) =
        ∑ z : Fin (k+2) → Bool, tensor (out z) (η z) := by
  exact mask_wired_inverse_character_expansion middle a ξ χ (fun z => (h a z ξ).2)

private def maskCatalystSpace {C W : Type} (ports : C ↪ W) (γ : Ket C) :
    Submodule ℂ (Ket W) :=
  LinearMap.range ({
    toFun := fun ψ => relabel (Manuscript.Pair.placeEquiv ports) (tensor γ ψ)
    map_add' ψ ξ := by funext w; simp [relabel,tensor,mul_add]
    map_smul' c ψ := by funext w; simp [relabel,tensor,mul_left_comm]
  } : Ket (Manuscript.Pair.PlaceOut ports) →ₗ[ℂ] Ket W)

private theorem maskSector_iff_mem {C W : Type} (ports : C ↪ W) (γ : Ket C) (φ : Ket W) :
    MaskCatalystSector ports γ φ ↔ φ ∈ maskCatalystSpace ports γ := by
  change (∃ ψ, φ = relabel _ (tensor γ ψ)) ↔ ∃ ψ, relabel _ (tensor γ ψ) = φ
  exact exists_congr (fun _ => eq_comm)

set_option maxHeartbeats 1500000 in
/-- The three actual central inverse stages, on the state produced by
the reversed output tail, preserve the supplied gradient. The
intermediate estimator data may be in an arbitrary joint state. -/
theorem mask_central_inverse_sector (k s : ℕ)
    (A R R₁ S₁ R₂ S₂ P Q P' Q' D : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire))
    (hm : MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle)
    (odd : Program (Words (k+2)))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
    (ψ : Ket (Fin (k+2))) :
    let n := k+2
    let F := MaskPhasePrivate n P.Wire Q.Wire
    let U := MaskPhasePrivate n P'.Wire Q'.Wire
    ∀ (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U))),
    (∀ (ϕ : Ket (MaskPhaseWire n P.Wire Q.Wire ⊕ (Fin n ⊕ U))) (y : _ → Bool)
        (χ : Ket (Words n)),
        let e := maskFourierRoute n P.Wire Q.Wire U
        let embed (η : Ket (Words n)) := tensor (cleanInput (A := Fin n) η)
          (tensor (NativeBank.basis (fun _ : P.Wire => false)) (cleanInput (A := Q.Wire) (gradient n)))
        Spectator.slice ϕ y = embed χ →
        ∃ η, Spectator.slice (relabel e.symm (run (Inverse.compact prepare) (relabel e ϕ))) y = embed η) →
    (∀ (ϕ : Ket (MaskPhaseWire n P'.Wire Q'.Wire ⊕ (Fin n ⊕ F))) (y : _ → Bool)
        (scale : ℂ) (z : (Fin n → Bool) → ZMod (2^n)) (χ : Ket (Fin n)),
        let e := (maskFourierRoute n P'.Wire Q'.Wire F).trans (maskFourierSwap n U F)
        let embed (η : Ket (Words n)) := tensor (cleanInput (A := Fin n) η)
          (tensor (NativeBank.basis (fun _ : P'.Wire => false)) (cleanInput (A := Q'.Wire) (gradient n)))
        Spectator.slice ϕ y = embed (fun x => χ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
        Spectator.slice (relabel e.symm (run unmask (relabel e ϕ))) y =
          embed (fun x => χ (x ∘ Sum.inl) * wordCharacter n scale
            (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) →
    let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    let t := maskAdditiveWordPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    let o := maskOutputPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    let ports := maskRoutedCatalystPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
    let e := Manuscript.Pair.placeEquiv ports
    let g := Function.Embedding.inr.trans ports
    let input := relabel e (maskCatalystInput (gradient n) ψ)
    let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
    let central := parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D.Wire)
    MaskCatalystSector g (gradient n) (run (Inverse.compact central) (run reverseTail input)) := by
  classical
  dsimp only
  intro prepare unmask prepAct unmaskAct
  let n := k+2
  let F := MaskPhasePrivate n P.Wire Q.Wire
  let U := MaskPhasePrivate n P'.Wire Q'.Wire
  let Core := MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire
  let W := MaskRoutedWire n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U ⊕ D.Wire
  let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  let tPorts := maskAdditiveWordPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  let o := maskOutputPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  let ports := maskRoutedCatalystPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
  let e := Manuscript.Pair.placeEquiv ports
  let g := Function.Embedding.inr.trans ports
  let input := relabel e (maskCatalystInput (gradient n) ψ)
  let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
    Inverse.compact (Manuscript.Pair.placeProg tPorts [Seed.Native.allH n]) ++
    Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
  let central := parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D.Wire)
  let spine := maskEstimatorSpine n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U
  let un := Inverse.compact (parallel (Manuscript.Pair.placeProg spine unmask) ([] : Program D.Wire))
  let mid := Inverse.compact (parallel (parallel (parallel middle ([] : Program (Fin n)))
    ([] : Program (F ⊕ U))) ([] : Program D.Wire))
  let prep := Inverse.compact (parallel (Manuscript.Pair.placeProg spine prepare) ([] : Program D.Wire))
  let E := maskCatalystSpace g (gradient n)
  change MaskCatalystSector g (gradient n) (run (Inverse.compact central) (run reverseTail input))
  rw [maskSector_iff_mem]
  change _ ∈ E
  have split : Inverse.compact central = un ++ mid ++ prep := by
    dsimp only [central,maskEstimatorWithFourier,un,mid,prep,spine,n,F,U]
    simp only [Manuscript.Pair.parallel_nil_eq,List.map_append,Inverse.compact_append,List.append_assoc]
  have tail : run reverseTail input = Slots.scale^n •
      ∑ t : Fin n → Bool, ∑ b : Fin n → Bool,
        oddMaskKet (k+1) b • maskReverseBodyInput t b (tensor ψ (gradient n)) := by
    simp only [input,maskCatalystInput,LinearMap.coe_mk,AddHom.coe_mk,clean_tensor]
    exact mask_routed_reverse_tail_vector odd ho (tensor ψ (gradient n))
  rw [tail,← linearRun_apply,map_smul,map_sum]
  apply E.smul_mem
  apply Submodule.sum_mem
  intro t _
  rw [map_sum]
  apply Submodule.sum_mem
  intro b _
  rw [map_smul]
  apply E.smul_mem
  obtain ⟨cψ,hψ⟩ := mask_word_character_expansion n ψ
  let ch (z : Fin n → Bool) := wordCharacter n (Slots.scale^n) (wordResidue (wordValue z))
  let seed : Ket (Fin n) →ₗ[ℂ] Ket (Words n) :=
    { toFun := fun χ => tensor χ (gradient n)
      map_add' χ ρ := by funext w; simp [tensor,add_mul]
      map_smul' c χ := by funext w; simp [tensor,mul_assoc] }
  let pack : Ket (Fin n) →ₗ[ℂ] Ket W := (maskReverseBodyInput t b).comp seed
  change linearRun (Inverse.compact central) (pack ψ) ∈ E
  change ψ = ∑ z : Fin n → Bool, cψ z • ch z at hψ
  rw [hψ,map_sum,map_sum]
  apply Submodule.sum_mem
  intro z _
  rw [map_smul,map_smul]
  apply E.smul_mem
  rw [linearRun_apply,split,run_append,run_append]
  change run prep (run mid (run un (maskReverseBodyInput t b (tensor (ch z) (gradient n))))) ∈ E
  let label := wordResidue (wordValue z)
  let shift := wordResidue (wordValue t)
  let v := wordCharacter n (Slots.scale^n) (label+shift)
  have unAct : run un (maskReverseBodyInput t b (tensor (ch z) (gradient n))) =
      maskReverseBodyInput t b (tensor v (gradient n)) :=
    mask_reverse_body_unmask_character unmask t b (Slots.scale^n) label
      (fun ϕ y χ => unmaskAct ϕ y _ (fun _ => label+shift) χ)
  rw [unAct,mask_reverse_body_core_chart,mask_reverse_core_compact]
  let first := maskReverseSample (R := R₁.Wire) (S := S₁.Wire) b (gradient n)
  have firstEq : first = maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) b := by
    have grad : gradient n = wordCharacter n (Slots.scale^n) (-1) := by
      rw [PhaseGradientBlock.scale_pow_sqrt]
      exact funext (gradient_character n)
    simp only [first,maskReverseSample,maskSampleSupportKet,clean_tensor,grad]
  let second (χ : Ket (Fin n)) := maskReverseSample (R := R₂.Wire) (S := S₂.Wire) b χ
  obtain ⟨out,hout⟩ := mask_wired_retained_inverse_span k s A R R₁ S₁ R₂ S₂ middle hm b
    (NativeBank.basis (fun _ => false)) v
  have secondEq (χ : Ket (Fin n)) : second χ =
      tensor (cleanInput (A := Fin n) (NativeBank.basis b))
        (tensor (NativeBank.basis (fun _ : R₂.Wire => false)) (cleanInput (A := S₂.Wire) χ)) := by
    simp only [second,maskReverseSample,clean_tensor]
  dsimp only at hout
  change first = maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) b at firstEq
  simp only [← firstEq,← secondEq] at hout
  change run prep (maskReverseCorePack t (run (Inverse.compact middle)
    (tensor (NativeBank.basis (fun _ => false)) (tensor first (second v))))) ∈ E
  rw [hout,← linearRun_apply,map_sum,map_sum]
  apply Submodule.sum_mem
  intro z' _
  rw [linearRun_apply]
  apply (maskSector_iff_mem g (gradient n) _).mp
  have nonzero : gradient n (fun _ => false) ≠ 0 := by
    simp only [gradient]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < (2 : ℝ)^n)).ne'
  exact mask_reverse_prepare_sector prepare t b (out z') (ch z') (gradient n) nonzero prepAct

private theorem mask_gradient_inner (n : ℕ) :
    ⟪(WithLp.toLp 2 (gradient n) : ObliviousAA.RegisterKet (Fin n)),
      WithLp.toLp 2 (gradient n)⟫_ℂ = 1 := by
  have grad : gradient n = wordCharacter n (Slots.scale^n) (-1) := by
    rw [PhaseGradientBlock.scale_pow_sqrt]
    exact funext (gradient_character n)
  rw [grad,mask_word_character_inner_self]

private theorem mask_relabel_inner {I W : Type} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W] (e : I ≃ W) (u v : Ket I) :
    ⟪(WithLp.toLp 2 (relabel e u) : ObliviousAA.RegisterKet W),
      WithLp.toLp 2 (relabel e v)⟫_ℂ =
    ⟪(WithLp.toLp 2 u : ObliviousAA.RegisterKet I), WithLp.toLp 2 v⟫_ℂ := by
  simp only [PiLp.inner_apply]
  let bits : (W → Bool) ≃ (I → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  exact bits.sum_comp (fun a => ⟪u a,v a⟫_ℂ)

private theorem mask_place_projected_inner {L C W V : Type} [Fintype L] [Fintype C]
    [Fintype W] [Fintype V] [DecidableEq L] [DecidableEq C] [DecidableEq W] [DecidableEq V]
    (e : ((L ⊕ C) ⊕ W) ≃ V) (γ : Ket C) (ψ : Ket L) (φ : Ket V) :
    ⟪(WithLp.toLp 2 (relabel e (maskCatalystInput γ ψ)) : ObliviousAA.RegisterKet V),
      WithLp.toLp 2 (relabel e (maskWorkProjection (relabel e.symm φ)))⟫_ℂ =
    ⟪(WithLp.toLp 2 (relabel e (maskCatalystInput γ ψ)) : ObliviousAA.RegisterKet V),
      WithLp.toLp 2 φ⟫_ℂ := by
  have recover : relabel e (relabel e.symm φ) = φ := by
    funext w
    simp [relabel,Function.comp_def]
  conv_rhs => rw [← recover]
  rw [mask_relabel_inner,mask_relabel_inner,PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro w _
  change ⟪cleanInput (tensor ψ γ) w, maskWorkProjection (relabel e.symm φ) w⟫_ℂ =
    ⟪cleanInput (tensor ψ γ) w, relabel e.symm φ w⟫_ℂ
  by_cases h : ∀ i : W, w (.inr i) = false
  · change ⟪cleanInput (tensor ψ γ) w, (if (∀ i : W, w (.inr i) = false) then
      relabel e.symm φ w else (0 : ℂ))⟫_ℂ = _
    rw [if_pos h]
  · simp [cleanInput,h,RCLike.inner_apply]

private theorem mask_word_fourier_adjoint (n : ℕ) (u v : Ket (Fin n)) :
    ⟪(WithLp.toLp 2 (maskWordFourier n u) : ObliviousAA.RegisterKet (Fin n)), WithLp.toLp 2 v⟫_ℂ =
    ⟪(WithLp.toLp 2 u : ObliviousAA.RegisterKet (Fin n)), WithLp.toLp 2 (maskWordFourierInverse n v)⟫_ℂ := by
  classical
  have scale : star Slots.scale = Slots.scale := by simp [Slots.scale]
  have entry (a b : Fin n → Bool) :
      star (wordCharacter n (Slots.scale^n) (wordResidue (wordValue a)) b) =
        wordCharacter n (Slots.scale^n) (-wordResidue (wordValue b)) a := by
    let x := wordResidue (wordValue a)
    let y := wordResidue (wordValue b)
    have hR : 0 < ringChar (ZMod (2 ^ n)) := by
      rw [ZMod.ringChar_zmod_n]
      positivity
    have hc : star (ZMod.stdAddChar (x*y)) = ZMod.stdAddChar (-(x*y)) := by
      change starRingEnd ℂ (ZMod.stdAddChar (x*y)) = _
      rw [AddChar.starComp_apply hR]
      rfl
    change star (Slots.scale^n * ZMod.stdAddChar (x*y)) =
      Slots.scale^n * ZMod.stdAddChar (-y*x)
    rw [star_mul,star_pow,scale,hc,show -(x*y) = -y*x by ring,mul_comm]
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  change (∑ b, v b * star (∑ a, u a * wordCharacter n (Slots.scale^n) (wordResidue (wordValue a)) b)) =
    ∑ a, (∑ b, v b * wordCharacter n (Slots.scale^n) (-wordResidue (wordValue b)) a) * star (u a)
  simp only [star_sum,star_mul,entry,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Adjoint compression determines the full projected reverse vector
once the native inverse is known to return the catalyst sector. -/
theorem mask_routed_projected_inverse {n : ℕ} {W V : Type} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (e : (Words n ⊕ W) ≃ V)
    (p : Program V) (r : ℝ)
    (forward : ∀ ψ, relabel e (maskWorkProjection
      (relabel e.symm (run p (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourier n ψ)))
    (inverseSector : ∀ ψ, ∃ ξ, maskWorkProjection
      (relabel e.symm (run (Inverse.compact p) (relabel e (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) ξ)
    (ψ : Ket (Fin n)) :
    relabel e (maskWorkProjection
      (relabel e.symm (run (Inverse.compact p) (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourierInverse n ψ)) := by
  obtain ⟨ξ, hξ⟩ := inverseSector ψ
  rw [hξ]
  congr 2
  let J (u : Ket (Fin n)) : ObliviousAA.RegisterKet V :=
    WithLp.toLp 2 (relabel e (maskCatalystInput (gradient n) u))
  have iso (u v : Ket (Fin n)) : ⟪J u,J v⟫_ℂ =
      ⟪(WithLp.toLp 2 u : ObliviousAA.RegisterKet (Fin n)), WithLp.toLp 2 v⟫_ℂ := by
    simp only [J,mask_relabel_inner,maskCatalystInput,LinearMap.coe_mk,AddHom.coe_mk,
      clean_tensor,mask_tensor_inner,mask_gradient_inner,mask_basis_inner_self,mul_one]
  have impl : WithLp.toLp 2 ξ =
      (r : ℂ) • (WithLp.toLp 2 (maskWordFourierInverse n ψ) :
        ObliviousAA.RegisterKet (Fin n)) := by
    apply ext_inner_left ℂ
    intro z
    let u : Ket (Fin n) := z.ofLp
    have native (p' : Program V) (w : Ket (Fin n)) :
        Manuscript.nativeIsometry p' (J w) =
        WithLp.toLp 2 (run p' (relabel e (maskCatalystInput (gradient n) w))) := by
      exact congrArg (WithLp.toLp 2) (funext (Manuscript.nativeIsometry_apply p' (J w)))
    have undo : ⟪J u,J ξ⟫_ℂ = ⟪J u, Manuscript.nativeIsometry (Inverse.compact p) (J ψ)⟫_ℂ := by
      have hh := mask_place_projected_inner e (gradient n) u
        (run (Inverse.compact p) (relabel e (maskCatalystInput (gradient n) ψ)))
      rw [hξ] at hh
      rw [native]
      exact hh
    have fwd : ⟪J ψ,Manuscript.nativeIsometry p (J u)⟫_ℂ =
        ⟪J ψ,J ((r : ℂ) • maskWordFourier n u)⟫_ℂ := by
      have hh := mask_place_projected_inner e (gradient n) ψ
        (run p (relabel e (maskCatalystInput (gradient n) u)))
      rw [forward u] at hh
      rw [native]
      exact hh.symm
    calc
      ⟪z,WithLp.toLp 2 ξ⟫_ℂ = ⟪J u,J ξ⟫_ℂ := (iso _ _).symm
      _ = ⟪J u,Manuscript.nativeIsometry (Inverse.compact p) (J ψ)⟫_ℂ := undo
      _ = ⟪Manuscript.nativeIsometry p (J u),J ψ⟫_ℂ := mask_native_inverse_overlap _ _ _
      _ = ⟪J ((r : ℂ) • maskWordFourier n u),J ψ⟫_ℂ := by
        simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) fwd
      _ = ⟪z,(r : ℂ) • (WithLp.toLp 2 (maskWordFourierInverse n ψ) :
          ObliviousAA.RegisterKet (Fin n))⟫_ℂ := by
        rw [iso]
        change ⟪(r : ℂ) • (WithLp.toLp 2 (maskWordFourier n u) :
          ObliviousAA.RegisterKet (Fin n)), WithLp.toLp 2 ψ⟫_ℂ = _
        rw [inner_smul_left,Complex.conj_ofReal,mask_word_fourier_adjoint,inner_smul_right]
  exact congrArg WithLp.ofLp impl

private theorem mask_glue_zero_word {I V : Type} (ports : I ↪ V) (x : I → Bool) :
    Manuscript.Pair.glue ports x (fun _ => false) =
      Sum.elim x (fun _ => false) ∘ (Manuscript.Pair.placeEquiv ports).symm := by
  funext j
  simp [Manuscript.Pair.glue]

set_option maxHeartbeats 1500000 in
private theorem completion_arithmetic_width_poly (C E : ℕ) :
    AbsoluteCollapse.PolynomialWidth (Arithmetic.addWidth C E) := by
  unfold Arithmetic.addWidth Arithmetic.writeWidth
  repeat' first
    | exact AbsoluteCollapse.PolynomialWidth.identity
    | apply AbsoluteCollapse.PolynomialWidth.constant
    | apply AbsoluteCollapse.PolynomialWidth.add
    | apply AbsoluteCollapse.PolynomialWidth.mul
    | apply AbsoluteCollapse.PolynomialWidth.pow

private theorem completion_product_width_poly (C E A B P U : ℕ) :
    AbsoluteCollapse.PolynomialWidth (maskProductWork C E A B P U) := by
  unfold maskProductWork manySumWork Arithmetic.writeWidth
  dsimp only
  repeat' first
    | exact AbsoluteCollapse.PolynomialWidth.identity
    | apply AbsoluteCollapse.PolynomialWidth.constant
    | apply AbsoluteCollapse.PolynomialWidth.add
    | apply AbsoluteCollapse.PolynomialWidth.mul
    | apply AbsoluteCollapse.PolynomialWidth.pow

/-- The selected native circuit has the required Fourier blocks in
both directions with the supplied catalyst factored after testing work. -/
theorem native_mask_routed_forward_inverse_width :
    ∃ (B : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (V : Paper.Composition.Register)
      (ports : Words (k+2) ↪ V.Wire) (p : Program V.Wire),
      depth p ≤ B ∧ Fintype.card V.Wire ≤ w (k+s) ∧
      letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
      let e := Manuscript.Pair.placeEquiv ports
      let γ := gradient (k+2)
      let r := maskScalar (fourierEstimatorWeight k s)
      let block (q : Program V.Wire) (T : Ket (Fin (k+2)) →ₗ[ℂ] Ket (Fin (k+2))) :=
        ∀ ψ, relabel e (maskWorkProjection
          (relabel e.symm (run q (relabel e (maskCatalystInput γ ψ))))) =
          relabel e (maskCatalystInput γ (T ψ))
      block p ((r : ℂ) • maskWordFourier (k+2)) ∧
        block (Inverse.compact p) ((r : ℂ) • maskWordFourierInverse (k+2)) := by
  obtain ⟨B,core,corePoly,h⟩ := native_mask_routed_basis_coefficient_with_sector_width
  obtain ⟨Cd,Ed,add⟩ := native_mask_additive_superposition
  obtain ⟨C,E,A',B',P₀,U₀,G,H,C',E',A'',B'',P₁,U₁,G',H',stages⟩ :=
    native_mask_shared_fourier_stages_sector
  let w (t : ℕ) :=
    let n := t+2
    core t + n +
      (n+maskProductWork C E A' B' P₀ U₀ n+Arithmetic.addWidth G H n) +
      (n+maskProductWork C' E' A'' B'' P₁ U₁ n+Arithmetic.addWidth G' H' n) +
      Arithmetic.addWidth Cd Ed n
  have nPoly : AbsoluteCollapse.PolynomialWidth (fun t => t+2) :=
    AbsoluteCollapse.PolynomialWidth.identity.add (AbsoluteCollapse.PolynomialWidth.constant 2)
  have wPoly : AbsoluteCollapse.PolynomialWidth w := by
    have prepPoly :=
      (nPoly.add ((completion_product_width_poly C E A' B' P₀ U₀).comp nPoly)).add
        ((completion_arithmetic_width_poly G H).comp nPoly)
    have unmaskPoly :=
      (nPoly.add ((completion_product_width_poly C' E' A'' B'' P₁ U₁).comp nPoly)).add
        ((completion_arithmetic_width_poly G' H').comp nPoly)
    exact ((((corePoly.add nPoly).add prepPoly).add unmaskPoly).add
      ((completion_arithmetic_width_poly Cd Ed).comp nPoly))
  refine ⟨1+Arithmetic.addDepth + 5*5 + (1+2*maskProductDepth+Arithmetic.addDepth) +
    B + 4*(2*maskProductDepth+Arithmetic.addDepth)+4,w,wPoly,fun k s => ?_⟩
  let n := k+2
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,dm,wm,sector,coeff⟩ := h k s
  obtain ⟨D,p,dp,_,wd,hp⟩ := add n
  obtain ⟨odd,dodd,ho,_⟩ := native_mask_duplicate_odd (k+1)
  obtain ⟨P,Q,P',Q',prepare,unmask,dprep,dunmask,wp,wq,wp',wq',hprep,hunmask,hprepInv,_⟩ := stages n
  let F := MaskPhasePrivate n P.Wire Q.Wire
  let U := MaskPhasePrivate n P'.Wire Q'.Wire
  let W := MaskRoutedWire n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U ⊕ D.Wire
  let register : Paper.Composition.Register :=
    ⟨W,(by dsimp only [W]; infer_instance),(by dsimp only [W]; infer_instance)⟩
  let ports := maskRoutedCatalystPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  let addPorts := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
  let q := maskRoutedProgram (Manuscript.Pair.placeProg addPorts p) odd prepare unmask middle
  have blank : tensor (NativeBank.basis (fun _ : Fin n => false))
      (NativeBank.basis (fun _ : Fin n => false)) = NativeBank.basis (fun _ => false) := by
    funext y
    have zero : y = (fun _ => false) ↔
        y ∘ Sum.inl = (fun _ => false) ∧ y ∘ Sum.inr = (fun _ => false) := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨h₁,h₂⟩
        funext i
        rcases i with i|i
        · exact congrFun h₁ i
        · exact congrFun h₂ i
    simp only [tensor,NativeBank.basis,zero]
    by_cases hl : y ∘ Sum.inl = (fun _ => false) <;>
      by_cases hr : y ∘ Sum.inr = (fun _ => false) <;>
      simp only [hl,hr,true_and,false_and,and_false,ite_true,ite_false,one_mul,mul_zero,zero_mul]
  rw [blank] at ho
  letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
  let e := Manuscript.Pair.placeEquiv ports
  have forward : ∀ ψ, relabel e (maskWorkProjection
      (relabel e.symm (run q (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n)
          (((maskScalar (fourierEstimatorWeight k s)) : ℂ) • maskWordFourier n ψ)) := by
    refine mask_routed_work_block_of_basis e q (gradient n)
      (((maskScalar (fourierEstimatorWeight k s)) : ℂ) • maskWordFourier n) ?_
    intro x v g
    have h := coeff p odd prepare unmask x g v (fun ψ => (hp ψ).1) ho hprep hunmask
    dsimp only at h
    rw [mask_prefix_input_eq_clean,mask_glue_zero_word] at h
    simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mask_word_fourier_basis]
    exact h

  refine ⟨register,ports,q,?_,?_,forward,?_⟩
  · have d := maskRoutedProgram_depth (Manuscript.Pair.placeProg addPorts p) odd prepare unmask middle
    rw [Manuscript.Pair.placeProg_depth] at d
    dsimp only [q]
    omega
  · change Fintype.card W ≤ _
    rw [show Fintype.card W = Fintype.card (MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) +
      n + Fintype.card F + Fintype.card U + Fintype.card D.Wire from maskRoutedWire_width ..]
    let N := k+s+2
    have hn : n ≤ N := by dsimp [n,N]; omega
    have prod_le (C E A B P U : ℕ) : maskProductWork C E A B P U n ≤ maskProductWork C E A B P U N := by
      dsimp only [maskProductWork,manySumWork,Arithmetic.writeWidth]
      gcongr
    have add_le (C E : ℕ) : Arithmetic.addWidth C E n ≤ Arithmetic.addWidth C E N := by
      dsimp only [Arithmetic.addWidth,Arithmetic.writeWidth]
      gcongr
    have fBound : Fintype.card F ≤ N+maskProductWork C E A' B' P₀ U₀ N+Arithmetic.addWidth G H N := by
      change Fintype.card (Fin n ⊕ (P.Wire ⊕ Q.Wire)) ≤ _
      simp only [Fintype.card_sum,Fintype.card_fin]
      exact (Nat.add_le_add hn (Nat.add_le_add (wp.trans (prod_le ..)) (wq.trans (add_le ..)))).trans_eq
        (Nat.add_assoc ..).symm
    have uBound : Fintype.card U ≤ N+maskProductWork C' E' A'' B'' P₁ U₁ N+Arithmetic.addWidth G' H' N := by
      change Fintype.card (Fin n ⊕ (P'.Wire ⊕ Q'.Wire)) ≤ _
      simp only [Fintype.card_sum,Fintype.card_fin]
      exact (Nat.add_le_add hn (Nat.add_le_add (wp'.trans (prod_le ..)) (wq'.trans (add_le ..)))).trans_eq
        (Nat.add_assoc ..).symm
    have dBound : Fintype.card D.Wire ≤ Arithmetic.addWidth Cd Ed N :=
      (Nat.le_add_left _ _).trans ((Fintype.card_sum (α := Words n) (β := D.Wire)).symm.le.trans
        (wd.trans (add_le ..)))
    change _ ≤ core (k+s)+N+_+_+_
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wm hn) fBound) uBound) dBound
  · apply mask_routed_projected_inverse e q _ forward
    intro ψ
    apply mask_routed_inverse_sector_from_middle p odd prepare unmask middle ψ
    exact mask_central_inverse_sector k s A R R₁ S₁ R₂ S₂ P Q P' Q' D middle sector odd ho ψ
      prepare unmask hprepInv hunmask

/-- The selected native circuit with its original depth and block interface. -/
theorem native_mask_routed_forward_inverse :
    ∃ B : ℕ, ∀ k s, ∃ (V : Paper.Composition.Register)
      (ports : Words (k+2) ↪ V.Wire) (p : Program V.Wire),
      depth p ≤ B ∧
      letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
      let e := Manuscript.Pair.placeEquiv ports
      let γ := gradient (k+2)
      let r := maskScalar (fourierEstimatorWeight k s)
      let block (q : Program V.Wire) (T : Ket (Fin (k+2)) →ₗ[ℂ] Ket (Fin (k+2))) :=
        ∀ ψ, relabel e (maskWorkProjection
          (relabel e.symm (run q (relabel e (maskCatalystInput γ ψ))))) =
          relabel e (maskCatalystInput γ (T ψ))
      block p ((r : ℂ) • maskWordFourier (k+2)) ∧
        block (Inverse.compact p) ((r : ℂ) • maskWordFourierInverse (k+2)) := by
  obtain ⟨B,_,_,h⟩ := native_mask_routed_forward_inverse_width
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨V,ports,p,d,_,fwd,rev⟩ := h k s
  exact ⟨V,ports,p,d,fwd,rev⟩

/-- The selected native routed program implements the full forward
zero-work block with the supplied catalyst for arbitrary logical input. -/
theorem native_mask_routed_forward :
    ∃ B : ℕ, ∀ k s, ∃ (V : Paper.Composition.Register)
      (ports : Words (k+2) ↪ V.Wire) (p : Program V.Wire),
      depth p ≤ B ∧
      ∀ ψ : Ket (Fin (k+2)),
        letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
        let e := Manuscript.Pair.placeEquiv ports
        let γ := gradient (k+2)
        let T := (maskScalar (fourierEstimatorWeight k s) : ℂ) • maskWordFourier (k+2)
        relabel e (maskWorkProjection
          (relabel e.symm (run p (relabel e (maskCatalystInput γ ψ))))) =
          relabel e (maskCatalystInput γ (T ψ)) := by
  obtain ⟨B,h⟩ := native_mask_routed_forward_inverse
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨V,ports,p,d,fwd,_⟩ := h k s
  exact ⟨V,ports,p,d,fwd⟩

/-- Physical mask normalization discharges the scalar normalization
premise of the fixed-entry summation theorem for the concrete decoder. -/
theorem mask_native_fixed_entry_sum {W : Type} [Fintype W] [DecidableEq W]
    (k s : ℕ) (p : Program W) (v x : ZMod (4*2^k))
    (u w : ZMod (4*2^k) × (ZMod (4*2^k))ˣ → ObliviousAA.RegisterKet W)
    (cross : ∀ i j, i ≠ j → ⟪w i, Manuscript.nativeIsometry p (u j)⟫_ℂ = 0)
    (fixed : ∀ t a, ⟪w (t,a), Manuscript.nativeIsometry p (u (t,a))⟫_ℂ =
      (↑(∑ b : (ZMod (4*2^k))ˣ, fourierEstimatorWeight k s a.val b.val *
        fourierEstimatorWeight k s (a.val*(x+t)) (b.val*(x+t))) : ℂ) *
        (ZMod.stdAddChar (-(t*v)) * maskedCharacter (Slots.scale^(k+2)) (x+t) v)) :
    let c := Slots.scale^(k+2) * Slots.scale^(k+1)
    ⟪c • ∑ i, w i, Manuscript.nativeIsometry p (c • ∑ j, u j)⟫_ℂ =
      maskForward (fourierEstimatorWeight k s) (Slots.scale^(k+2)) v x := by
  exact mask_forward_of_native_overlap p (fourierEstimatorWeight k s) _ v x u w _
    (mask_native_uniform_normalization k) cross fixed

/-- Hadamard selection averages the two physical zero-work branches.
The branch equations are needed only on inputs with the supplied
catalyst. In particular, the resulting block is a full vector on the
logical and catalyst wires, with the work and selector contracted. -/
theorem mask_selected_half_of_catalytic_arms {L C W : Type}
    [Fintype L] [Fintype C] [Fintype W] [DecidableEq L] [DecidableEq C] [DecidableEq W]
    (p : Program (((L ⊕ C) ⊕ Fin 1) ⊕ W))
    (A E : Ket (L ⊕ C) →ₗ[ℂ] Ket (L ⊕ C))
    (γ : Ket C) (F : Ket L →ₗ[ℂ] Ket L)
    (dispatch : ∀ ψ, FreshBlocks.block (run p) ψ =
      SmallRegister.IntervalSelect.dispatch (fun w => if w 0 then E else A) ψ)
    (arms : ∀ ψ, A (tensor ψ γ) + E (tensor ψ γ) = tensor (F ψ) γ) :
    ∀ ψ, FreshBlocks.block (run (SmallRegister.IntervalSelect.projectedProgram p)) (tensor ψ γ) =
      tensor ((2⁻¹ : ℂ) • F ψ) γ := by
  have residual : E = A + E - A := by abel
  have block := SmallRegister.IntervalSelect.binary_residual_projected_half_block
    p A E (A+E) residual dispatch
  intro ψ
  rw [block,LinearMap.add_apply,arms]
  funext x
  simp [tensor,mul_assoc]


/-- Physical zero-work amplification with a separate supplied catalyst.
The half-block hypotheses are vector equalities after testing work
only. A third reflection corrects the global sign once work is zero. -/
theorem native_mask_amplify_work_only :
    ∃ C₀ E₀ : ℕ, ∀ {L C W : Type}
      [Fintype L] [Fintype C] [Fintype W] [DecidableEq L] [DecidableEq C] [DecidableEq W]
      (q : Program ((L ⊕ C) ⊕ W)) (γ : Ket C)
      (F G : Ket L →ₗ[ℂ] Ket L) (_left : ∀ ψ, G (F ψ) = ψ)
      (_forward : ∀ ψ, maskWorkProjection (run q (maskCatalystInput γ ψ)) =
        (2⁻¹ : ℂ) • maskCatalystInput γ (F ψ))
      (_backward : ∀ ψ, maskWorkProjection (run (Inverse.compact q) (maskCatalystInput γ ψ)) =
        (2⁻¹ : ℂ) • maskCatalystInput γ (G ψ)),
      ∃ (R : Paper.Composition.Register) (p : Program (((L ⊕ C) ⊕ W) ⊕ R.Wire)),
        depth p ≤ 6*depth q + 3*(70*Manuscript.depthBound+256) ∧
        Fintype.card (((L ⊕ C) ⊕ W) ⊕ R.Wire) ≤
          Fintype.card ((L ⊕ C) ⊕ W) + C₀*(Fintype.card W+5)^E₀ ∧
        ∀ ψ, run p (cleanInput (maskCatalystInput γ ψ)) =
          cleanInput (maskCatalystInput γ (F ψ)) := by
  obtain ⟨C₀,E₀,reflect⟩ := zeroReflection_native
  refine ⟨C₀,E₀,?_⟩
  intro L C W _ _ _ _ _ _ q γ F G left forward backward
  obtain ⟨R,r,dr,wr,act⟩ := reflect (L := L ⊕ C) (A := W)
  let Q := parallel q ([] : Program R.Wire)
  let I := parallel (Inverse.compact q) ([] : Program R.Wire)
  refine ⟨R,Q++r++I++r++Q++r,?_,wr,?_⟩
  · have dQ : depth Q = depth q := (parallel_depth _ _).trans (Nat.max_zero _)
    have dI : depth I = depth (Inverse.compact q) := (parallel_depth _ _).trans (Nat.max_zero _)
    have inv := Inverse.compact_depth_le q
    simp only [depth,List.length_append] at dQ dI dr inv ⊢
    omega
  intro ψ
  let J := maskCatalystInput (L := L) (W := W) γ
  have reflect_eq (v : Ket ((L ⊕ C) ⊕ W)) :
      zeroReflection v = v - (2 : ℂ) • maskWorkProjection v := by
    funext x
    change (if ∀ w : W, x (.inr w) = false then -v x else v x) =
      v x - 2 * (if ∀ w : W, x (.inr w) = false then v x else 0)
    split
    · simp_all
      ring
    · simp_all
  have double (v : Ket ((L ⊕ C) ⊕ W)) : (2 : ℂ) • ((2⁻¹ : ℂ) • v) = v := by
    rw [smul_smul,mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
  have subhalf (v : Ket ((L ⊕ C) ⊕ W)) : v - (2⁻¹ : ℂ) • v = (2⁻¹ : ℂ) • v := by
    calc
      _ = ((1 : ℂ)-2⁻¹) • v := by rw [sub_smul,one_smul]
      _ = _ := by norm_num
  have runsub (p : Program ((L ⊕ C) ⊕ W)) (u v : Ket ((L ⊕ C) ⊕ W)) :
      run p (u-v) = run p u-run p v := by simp only [← linearRun_apply,map_sub]
  have invRight (v : Ket ((L ⊕ C) ⊕ W)) : run q (run (Inverse.compact q) v) = v := by
    have surj : Function.Surjective (linearRun q) := by
      apply LinearMap.surjective_of_injective
      intro a b h
      rw [linearRun_apply,linearRun_apply] at h
      simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact q)) h
    obtain ⟨a,ha⟩ := surj v
    rw [linearRun_apply] at ha
    rw [← ha,Inverse.compact_cancel]
  have first : zeroReflection (run q (J ψ)) = run q (J ψ) - J (F ψ) := by
    rw [reflect_eq,forward,double]
  have middle : maskWorkProjection (J ψ-run (Inverse.compact q) (J (F ψ))) =
      (2⁻¹ : ℂ) • J ψ := by
    rw [map_sub,maskWorkProjection_preserves_input,backward,left]
    exact subhalf _
  have minus : run q (zeroReflection (run (Inverse.compact q)
      (zeroReflection (run q (J ψ))))) = -J (F ψ) := by
    rw [first,runsub,Inverse.compact_cancel,reflect_eq,middle,double,runsub,runsub,invRight]
    abel
  have correct : zeroReflection (-J (F ψ)) = J (F ψ) := by
    rw [reflect_eq,map_neg,maskWorkProjection_preserves_input,smul_neg]
    funext x
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [run_append,run_append,run_append,run_append,run_append]
  simp only [Q,I,logical_action,act]
  rw [show maskCatalystInput γ ψ = J ψ from rfl,minus,correct]


private theorem mask_projection_block {L C W : Type} [Fintype W]
    [DecidableEq L] [DecidableEq C] [DecidableEq W]
    (p : Program ((L ⊕ C) ⊕ W)) (γ : Ket C) (ψ : Ket L) :
    maskWorkProjection (run p (maskCatalystInput γ ψ)) =
      cleanInput (A := W) (FreshBlocks.block (run p) (tensor ψ γ)) := by
  funext x
  change (if ∀ w : W, x (.inr w) = false then
    run p (cleanInput (tensor ψ γ)) x else 0) = cleanInput _ x
  by_cases h : ∀ w : W, x (.inr w) = false
  · rw [if_pos h,cleanInput,if_pos h]
    have word : Sum.elim (x ∘ Sum.inl) (fun _ => false) = x := by
      funext i
      rcases i with i|i
      · rfl
      · exact (h i).symm
    exact congrArg (run p (cleanInput (tensor ψ γ))) word.symm
  · rw [if_neg h,cleanInput,if_neg h]

/-- Assemble and amplify two aligned native arms on a shared logical
and catalyst register. The arm hypotheses are full work-zero block
vectors in each direction. All private work, including selector and
reflection flags, is returned at the end. -/
theorem native_mask_select_amplify :
    ∃ C₁ C₂ E₂ : ℕ, ∀ {L C A B : Type} [Fintype L] [Fintype C] [Fintype A] [Fintype B]
      [DecidableEq L] [DecidableEq C] [DecidableEq A] [DecidableEq B]
      (p : Program ((L ⊕ C) ⊕ A)) (q : Program ((L ⊕ C) ⊕ B)) (γ : Ket C)
      (F G : Ket L →ₗ[ℂ] Ket L) (_left : ∀ ψ, G (F ψ) = ψ)
      (_forward : ∀ ψ, FreshBlocks.block (run p) (tensor ψ γ) +
        FreshBlocks.block (run q) (tensor ψ γ) = tensor (F ψ) γ)
      (_backward : ∀ ψ, FreshBlocks.block (run (Inverse.compact p)) (tensor ψ γ) +
        FreshBlocks.block (run (Inverse.compact q)) (tensor ψ γ) = tensor (G ψ) γ),
      let d := max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2
      let w := Fintype.card A + Fintype.card B + 1 +
        ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
          (Fintype.card ((L ⊕ C) ⊕ (A ⊕ B))*C₁+2)
      ∃ (R S : Paper.Composition.Register)
        (u : Program (((L ⊕ C) ⊕ ((A ⊕ B) ⊕ (Fin 1 ⊕ R.Wire))) ⊕ S.Wire)),
        depth u ≤ 6*((depth p + depth q)*d+14) + 3*(70*Manuscript.depthBound+256) ∧
        Fintype.card (((L ⊕ C) ⊕ ((A ⊕ B) ⊕ (Fin 1 ⊕ R.Wire))) ⊕ S.Wire) ≤
          Fintype.card L + Fintype.card C + w + C₂*(w+5)^E₂ ∧
        ∀ ψ, run u (cleanInput (maskCatalystInput γ ψ)) =
          cleanInput (maskCatalystInput γ (F ψ)) := by
  obtain ⟨C₁,select⟩ := SmallRegister.NSYRouting.native_binary_average_disjoint
  obtain ⟨C₂,E₂,amplify⟩ := native_mask_amplify_work_only
  refine ⟨C₁,C₂,E₂,?_⟩
  intro L C A B _ _ _ _ _ _ _ _ p q γ F G left forward backward
  dsimp only
  obtain ⟨R,r,dr,wr,act,rev⟩ := select p q
  let W := (A ⊕ B) ⊕ (Fin 1 ⊕ R.Wire)
  have fwd (ψ : Ket L) : maskWorkProjection (run r (maskCatalystInput γ ψ)) =
      (2⁻¹ : ℂ) • maskCatalystInput γ (F ψ) := by
    rw [mask_projection_block r γ ψ,act,forward]
    funext x
    change cleanInput (A := W) ((2⁻¹ : ℂ) • tensor (F ψ) γ) x =
      (2⁻¹ : ℂ) * cleanInput (A := W) (tensor (F ψ) γ) x
    simp [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite]
  have bwd (ψ : Ket L) : maskWorkProjection (run (Inverse.compact r) (maskCatalystInput γ ψ)) =
      (2⁻¹ : ℂ) • maskCatalystInput γ (G ψ) := by
    rw [mask_projection_block (Inverse.compact r) γ ψ,rev,backward]
    funext x
    change cleanInput (A := W) ((2⁻¹ : ℂ) • tensor (G ψ) γ) x =
      (2⁻¹ : ℂ) * cleanInput (A := W) (tensor (G ψ) γ) x
    simp [cleanInput,Pi.smul_apply,smul_eq_mul,mul_ite]
  obtain ⟨S,u,du,wu,exactly⟩ := amplify r γ F G left fwd bwd
  refine ⟨R,S,u,?_,?_,exactly⟩
  · exact du.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 dr) _)
  · let w := Fintype.card A + Fintype.card B + 1 +
      ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
        (Fintype.card ((L ⊕ C) ⊕ (A ⊕ B))*C₁+2)
    have work : Fintype.card W ≤ w := by
      have count : Fintype.card W = Fintype.card A + Fintype.card B + 1 + Fintype.card R.Wire := by
        simp [W,Fintype.card_sum,Nat.add_assoc]
      rw [count]
      exact Nat.add_le_add_left wr _
    have count : Fintype.card ((L ⊕ C) ⊕ W) =
        Fintype.card L + Fintype.card C + Fintype.card W := by
      rw [Fintype.card_sum,Fintype.card_sum]
    rw [count] at wu
    exact wu.trans (Nat.add_le_add (Nat.add_le_add_left work _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right work 5) _)))

/-- Reindex the verified masked circuit to the canonical shared data
layout consumed by native SELECT. This preserves its depth and both
supplied-catalyst block identities. -/
theorem native_mask_routed_canonical_width :
    ∃ (B : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (R : Paper.Composition.Register)
      (p : Program (Words (k+2) ⊕ R.Wire)),
      depth p ≤ B ∧ Fintype.card R.Wire ≤ w (k+s) ∧
      let n := k+2
      let c : ℂ := (maskScalar (fourierEstimatorWeight k s) : ℝ)
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run p) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourier n ψ) (gradient n)) ∧
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run (Inverse.compact p)) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourierInverse n ψ) (gradient n)) := by
  obtain ⟨B,w,poly,h⟩ := native_mask_routed_forward_inverse_width
  refine ⟨B,w,poly,fun k s => ?_⟩
  let n := k+2
  obtain ⟨V,ports,p,dp,wp,hp,hi⟩ := h k s
  let R : Paper.Composition.Register :=
    ⟨Manuscript.Pair.PlaceOut ports,Fintype.ofFinite _,inferInstance⟩
  let e := Manuscript.Pair.placeEquiv ports
  let q := p.map (Layer.rename e.symm.toEmbedding)
  let c : ℂ := (maskScalar (fourierEstimatorWeight k s) : ℝ)
  let γ := gradient n
  letI : Fintype R.Wire := R.finite
  have move (χ : Ket (Words n ⊕ R.Wire)) : relabel e.symm (relabel e χ) = χ := by
    funext w
    simp [relabel,Function.comp_def]
  have block (a : Program V.Wire) (b : Program (Words n ⊕ R.Wire))
      (T : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
      (act : ∀ ψ, run b (maskCatalystInput γ ψ) =
        relabel e.symm (run a (relabel e (maskCatalystInput γ ψ))))
      (forward : ∀ ψ, relabel e (maskWorkProjection
        (relabel e.symm (run a (relabel e (maskCatalystInput γ ψ))))) =
          relabel e (maskCatalystInput γ ((c : ℂ) • T ψ))) (ψ : Ket (Fin n)) :
      FreshBlocks.block (run b) (tensor ψ γ) = c • tensor (T ψ) γ := by
    have eq := congrArg (relabel e.symm) (forward ψ)
    rw [move,move] at eq
    rw [← act ψ,mask_projection_block b γ ψ] at eq
    funext x
    have atWord := congrFun eq (Sum.elim x (fun _ => false))
    simpa [maskCatalystInput,cleanInput,tensor,mul_assoc] using atWord
  have wr : Fintype.card R.Wire ≤ w (k+s) :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans wp
  refine ⟨R,q,by exact (List.length_map _).trans_le dp,wr,?_,?_⟩
  · exact block p q (maskWordFourier n)
      (fun ψ => by
        simpa only [move] using rename_run e.symm p (relabel e (maskCatalystInput γ ψ))) hp
  · exact block (Inverse.compact p) (Inverse.compact q) (maskWordFourierInverse n)
      (fun ψ => by
        simpa only [move] using SmallRegister.NSYRouting.compact_rename_run e.symm p
          (relabel e (maskCatalystInput γ ψ))) hi

/-- The canonical masked circuit with its original depth and block interface. -/
theorem native_mask_routed_canonical :
    ∃ B : ℕ, ∀ k s, ∃ (R : Paper.Composition.Register)
      (p : Program (Words (k+2) ⊕ R.Wire)),
      depth p ≤ B ∧
      let n := k+2
      let c : ℂ := (maskScalar (fourierEstimatorWeight k s) : ℝ)
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run p) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourier n ψ) (gradient n)) ∧
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run (Inverse.compact p)) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourierInverse n ψ) (gradient n)) := by
  obtain ⟨D,_,_,h⟩ := native_mask_routed_canonical_width
  refine ⟨D,fun k s => ?_⟩
  obtain ⟨R,q,d,_,hp,hi⟩ := h k s
  exact ⟨R,q,d,hp,hi⟩

abbrev MaskCompletionAux (n : ℕ) (R S : Type) := (Words n ⊕ (R ⊕ S)) ⊕ Fin n

/-- Arrange the old input word and the supplied gradient on the
canonical shared data wires. All remaining wires are private work. -/
def maskCompletionLayout (n : ℕ) (R S : Type) :
    (Words n ⊕ MaskCompletionAux n R S) ≃ (MaskPhaseWire n R S ⊕ Fin n) where
  toFun
    | .inl (.inl i) => .inl (.inl (.inl (.inl i)))
    | .inl (.inr i) => .inl (.inr (.inr (.inl i)))
    | .inr (.inl (.inl (.inl i))) => .inl (.inl (.inl (.inr i)))
    | .inr (.inl (.inl (.inr i))) => .inl (.inl (.inr i))
    | .inr (.inl (.inr (.inl i))) => .inl (.inr (.inl i))
    | .inr (.inl (.inr (.inr i))) => .inl (.inr (.inr (.inr i)))
    | .inr (.inr i) => .inr i
  invFun
    | .inl (.inl (.inl (.inl i))) => .inl (.inl i)
    | .inl (.inr (.inr (.inl i))) => .inl (.inr i)
    | .inl (.inl (.inl (.inr i))) => .inr (.inl (.inl (.inl i)))
    | .inl (.inl (.inr i)) => .inr (.inl (.inl (.inr i)))
    | .inl (.inr (.inl i)) => .inr (.inl (.inr (.inl i)))
    | .inl (.inr (.inr (.inr i))) => .inr (.inl (.inr (.inr i)))
    | .inr i => .inr (.inr i)
  left_inv := by rintro ((i|i)|(((i|i)|(i|i))|i)) <;> rfl
  right_inv := by rintro ((((i|i)|i)|(i|(i|i)))|i) <;> rfl

def maskCompletionEmbedding {n : ℕ} {R S : Type} [Fintype S]
    (χ : Ket (Words n)) (ω : Ket (Fin n)) : Ket (MaskPhaseWire n R S ⊕ Fin n) :=
  tensor (tensor (cleanInput (A := Fin n) χ)
    (tensor (NativeBank.basis (fun _ : R => false)) (cleanInput (A := S) (gradient n)))) ω

private theorem completion_layout_input {n : ℕ} {R S : Type} [Fintype R] [Fintype S]
    (ψ : Ket (Fin n)) :
    relabel (maskCompletionLayout n R S) (maskCatalystInput (gradient n) ψ) =
      maskCompletionEmbedding (R := R) (S := S)
        (tensor ψ (NativeBank.basis (fun _ => false))) (NativeBank.basis (fun _ => false)) := by
  classical
  funext w
  let e := maskCompletionLayout n R S
  let w' := w ∘ e
  have work : (∀ j : MaskCompletionAux n R S, w' (.inr j) = false) ↔
      (∀ j, w (.inl (.inl (.inl (.inr j)))) = false) ∧
      (∀ j, w (.inl (.inl (.inr j))) = false) ∧
      (∀ j, w (.inl (.inr (.inl j))) = false) ∧
      (∀ j, w (.inl (.inr (.inr (.inr j)))) = false) ∧
      (∀ j, w (.inr j) = false) := by
    constructor
    · intro h
      exact ⟨fun j => h (.inl (.inl (.inl j))),fun j => h (.inl (.inl (.inr j))),
        fun j => h (.inl (.inr (.inl j))),fun j => h (.inl (.inr (.inr j))),
        fun j => h (.inr j)⟩
    · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩ (((j|j)|(j|j))|j)
      all_goals first | exact h₁ j | exact h₂ j | exact h₃ j | exact h₄ j | exact h₅ j
  have test {T : Type} (x : T → Bool) : x = (fun _ => false) ↔ ∀ j, x j = false := funext_iff
  change cleanInput (tensor ψ (gradient n)) w' = _
  simp only [maskCompletionEmbedding,tensor,cleanInput,NativeBank.basis,test,Function.comp_apply,work]
  have readX : (w' ∘ Sum.inl) ∘ Sum.inl = (((w ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl := rfl
  have readG : (w' ∘ Sum.inl) ∘ Sum.inr = (((w ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl := rfl
  rw [readX,readG]
  by_cases h₁ : ∀ j, w (.inl (.inl (.inl (.inr j)))) = false
  · by_cases h₂ : ∀ j, w (.inl (.inl (.inr j))) = false
    · by_cases h₃ : ∀ j, w (.inl (.inr (.inl j))) = false
      · by_cases h₄ : ∀ j, w (.inl (.inr (.inr (.inr j)))) = false
        · by_cases h₅ : ∀ j, w (.inr j) = false
          · rw [if_pos (And.intro h₁ ⟨h₂,h₃,h₄,h₅⟩),if_pos h₂,if_pos h₁,if_pos h₃,if_pos h₄,if_pos h₅]
            ring
          · simp [h₅]
        · simp [h₄]
      · simp [h₃]
    · simp [h₂]
  · simp [h₁]

private theorem completion_layout_project {n : ℕ} {R S : Type} [Fintype R] [Fintype S]
    (χ : Ket (Words n)) (ω : Ket (Fin n)) :
    maskWorkProjection (relabel (maskCompletionLayout n R S).symm
      (maskCompletionEmbedding (R := R) (S := S) χ ω)) =
        maskCatalystInput (gradient n) (fun x => χ (Sum.elim x (fun _ => false)) * ω (fun _ => false)) := by
  funext z
  change (if ∀ j : MaskCompletionAux n R S, z (.inr j) = false then
    relabel (maskCompletionLayout n R S).symm (maskCompletionEmbedding χ ω) z else 0) =
    cleanInput _ z
  by_cases blank : ∀ j : MaskCompletionAux n R S, z (.inr j) = false
  · rw [if_pos blank,cleanInput,if_pos blank]
    let x := z ∘ Sum.inl ∘ Sum.inl
    let g := z ∘ Sum.inl ∘ Sum.inr
    have read : z ∘ (maskCompletionLayout n R S).symm =
      Sum.elim (Sum.elim (Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false))
        (Sum.elim (fun _ => false) (Sum.elim g (fun _ => false)))) (fun _ => false) := by
      funext j
      rcases j with ((((j|j)|j)|(j|(j|j)))|j)
      all_goals first | rfl | exact blank _
    change maskCompletionEmbedding χ ω (z ∘ (maskCompletionLayout n R S).symm) =
      (χ (Sum.elim x (fun _ => false)) * ω (fun _ => false)) * gradient n g
    rw [read]
    simp [maskCompletionEmbedding,cleanInput,tensor,NativeBank.basis,mul_right_comm]
  · rw [if_neg blank,cleanInput,if_neg blank]

set_option maxHeartbeats 1500000 in
/-- Put the completion core in the shared SELECT layout. The physical
swap moves the retained Fourier word back to the original input wires.
The forward and compact inverse both have exact supplied-catalyst blocks. -/
theorem native_completion_aligned :
    ∃ C E A B P U G H : ℕ, ∀ n,
      ∃ (R S : Paper.Composition.Register)
        (q : Program (Words n ⊕ MaskCompletionAux n R.Wire S.Wire)),
        depth q ≤ 5+2*maskProductDepth+Arithmetic.addDepth ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        (∀ ψ : Ket (Fin n), FreshBlocks.block (run q) (tensor ψ (gradient n)) =
          ((2 : ℂ)^n)⁻¹ • tensor (maskWordFourier n ψ) (gradient n)) ∧
        (∀ ψ : Ket (Fin n), FreshBlocks.block (run (Inverse.compact q)) (tensor ψ (gradient n)) =
          ((2 : ℂ)^n)⁻¹ • tensor (maskWordFourierInverse n ψ) (gradient n)) := by
  obtain ⟨C,E,A,B,P,U,G,H,h⟩ := native_mask_completion_branch_sector
  refine ⟨C,E,A,B,P,U,G,H,fun n => ?_⟩
  obtain ⟨R,S,p,dp,wr,ws,act,rev⟩ := h n
  let W := MaskCompletionAux n R.Wire S.Wire
  let e := maskCompletionLayout n R.Wire S.Wire
  let s := parallel (parallel (parallel (Reversible.swapRegisters (A := Fin n))
    ([] : Program (Fin n))) ([] : Program (R.Wire ⊕ (Fin n ⊕ S.Wire)))) ([] : Program (Fin n))
  let out := p ++ s
  let q := out.map (Layer.rename e.symm.toEmbedding)
  let embed := maskCompletionEmbedding (n := n) (R := R.Wire) (S := S.Wire)
  let blank := NativeBank.basis (fun _ : Fin n => false)
  let k : ℂ := ((2 : ℂ)^n)⁻¹
  have swapAct (χ : Ket (Words n)) (ω : Ket (Fin n)) :
      run s (embed χ ω) = embed (run Reversible.swapRegisters χ) ω := by
    dsimp only [s,embed,maskCompletionEmbedding]
    rw [parallel_run,run_nil,parallel_run,run_nil,logical_action]
  have invol (χ : Ket (Words n)) : run Reversible.swapRegisters
      (run Reversible.swapRegisters χ) = χ := by
    funext w
    rw [Reversible.swap_action,Reversible.swap_action]
    congr 1
    funext i
    cases i <;> rfl
  have swapInv (χ : Ket (Words n)) (ω : Ket (Fin n)) :
      run (Inverse.compact s) (embed χ ω) = embed (run Reversible.swapRegisters χ) ω := by
    have step := swapAct (run Reversible.swapRegisters χ) ω
    rw [invol] at step
    rw [← step,Inverse.compact_cancel]
  have transport (ψ : Ket (Fin n)) :
      run q (maskCatalystInput (gradient n) ψ) =
        relabel e.symm (run out (embed (tensor ψ blank) blank)) := by
    have move := rename_run e.symm out (embed (tensor ψ blank) blank)
    have restore : relabel e.symm (embed (tensor ψ blank) blank) = maskCatalystInput (gradient n) ψ := by
      have init := completion_layout_input (R := R.Wire) (S := S.Wire) ψ
      change relabel e (maskCatalystInput (gradient n) ψ) = embed (tensor ψ blank) blank at init
      rw [← init]
      funext w
      simp [relabel,Function.comp_def]
    rwa [restore] at move
  have transportInv (ψ : Ket (Fin n)) :
      run (Inverse.compact q) (maskCatalystInput (gradient n) ψ) =
        relabel e.symm (run (Inverse.compact out) (embed (tensor ψ blank) blank)) := by
    have move := SmallRegister.NSYRouting.compact_rename_run e.symm out (embed (tensor ψ blank) blank)
    have restore : relabel e.symm (embed (tensor ψ blank) blank) = maskCatalystInput (gradient n) ψ := by
      have init := completion_layout_input (R := R.Wire) (S := S.Wire) ψ
      change relabel e (maskCatalystInput (gradient n) ψ) = embed (tensor ψ blank) blank at init
      rw [← init]
      funext w
      simp [relabel,Function.comp_def]
    rwa [restore] at move
  have forward (ψ : Ket (Fin n)) :
      FreshBlocks.block (run q) (tensor ψ (gradient n)) =
        k • tensor (maskWordFourier n ψ) (gradient n) := by
    funext y
    change run q (maskCatalystInput (gradient n) ψ) (Sum.elim y (fun _ => false)) = _
    rw [transport,show out = p ++ s from rfl,run_append]
    let post := parallel [Seed.Native.allH n] ([] : Program (Fin n))
    let χ := run post (maskFourierLift n ψ)
    let ω := run [Seed.Native.allH n] blank
    have pAct : run p (embed (tensor ψ blank) blank) = embed χ ω := (act ψ).1
    rw [pAct,swapAct]
    let v := y ∘ Sum.inl
    let g := y ∘ Sum.inr
    let η := Sum.elim (fun _ : R.Wire => false) (Sum.elim g (fun _ : S.Wire => false))
    let test : MaskPhaseWire n R.Wire S.Wire ⊕ Fin n → Bool :=
      Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ => false) v) (fun _ => false)) η)
        (fun _ => false)
    have swapTest : relabel e.symm (embed (run Reversible.swapRegisters χ) ω)
        (Sum.elim y (fun _ => false)) = embed χ ω test := by
      have word : Sum.elim y (fun _ => false) ∘ e.symm =
          Sum.elim (Sum.elim (Sum.elim (Sum.elim v (fun _ => false)) (fun _ => false)) η)
            (fun _ => false) := by
        funext i
        rcases i with ((((i|i)|i)|(i|(i|i)))|i) <;> rfl
      change embed (run Reversible.swapRegisters χ) ω (Sum.elim y (fun _ => false) ∘ e.symm) = _
      rw [word]
      simp only [embed,maskCompletionEmbedding,tensor,cleanInput,Sum.elim_comp_inl,
        Sum.elim_comp_inr,Sum.elim_inr,Reversible.swap_action]
      have sw : Reversible.swapWord (Sum.elim v (fun _ => false)) = Sum.elim (fun _ => false) v :=
        funext (fun j => by cases j <;> rfl)
      rw [sw]
      simp only [test,Sum.elim_comp_inl,Sum.elim_comp_inr,Sum.elim_inr]
      rfl
    rw [swapTest,← pAct]
    have coeff := (act ψ).2 v η
    change run p (embed (tensor ψ blank) blank) test = _ at coeff
    rw [coeff]
    simp [η,k,v,g,maskFourierAction,maskWordFourier,tensor,NativeBank.basis,cleanInput,mul_assoc]
  have sector (ψ : Ket (Fin n)) : ∃ ξ, maskWorkProjection
      (run (Inverse.compact q) (maskCatalystInput (gradient n) ψ)) =
        maskCatalystInput (gradient n) ξ := by
    rw [transportInv,show out = p ++ s from rfl,Inverse.compact_append,run_append,swapInv]
    obtain ⟨χ,ω,hχ⟩ := rev (run Reversible.swapRegisters (tensor ψ blank)) blank
    change run (Inverse.compact p) (embed (run Reversible.swapRegisters (tensor ψ blank)) blank) =
      embed χ ω at hχ
    rw [hχ]
    exact ⟨_,completion_layout_project χ ω⟩
  refine ⟨R,S,q,?_,wr,ws,forward,?_⟩
  · have d : depth s = 3 := by
      dsimp only [s]
      rw [parallel_depth,parallel_depth,parallel_depth]
      rfl
    have size : depth q = depth p + depth s := by simp [q,out,depth,List.length_append]
    rw [size,d]
    exact (Nat.add_le_add_right dp 3).trans (by omega)
  · intro ψ
    let r : ℝ := ((2 : ℝ)^n)⁻¹
    have rk : (r : ℂ) = k := by simp [r,k]
    have f (φ : Ket (Fin n)) : maskWorkProjection
        (run q (maskCatalystInput (gradient n) φ)) =
          maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourier n φ) := by
      rw [rk,mask_projection_block q (gradient n) φ,forward]
      funext w
      simp [maskCatalystInput,cleanInput,tensor,mul_assoc]
    have inv := mask_routed_projected_inverse (Equiv.refl (Words n ⊕ W)) q r f sector ψ
    change maskWorkProjection (run (Inverse.compact q) (maskCatalystInput (gradient n) ψ)) =
      maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourierInverse n ψ) at inv
    rw [rk,mask_projection_block (Inverse.compact q) (gradient n) ψ] at inv
    funext w
    simpa [maskCatalystInput,cleanInput,tensor,mul_assoc,k] using congrFun inv (Sum.elim w (fun _ => false))


private theorem native_address_scalar :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ b m : ℕ, m ≤ 2^b → ∃ (R : Paper.Composition.Register) (q : Program R.Wire),
      depth q ≤ D ∧ Fintype.card R.Wire ≤ w b ∧
      (run q (NativeBank.basis (fun _ => false)) (fun _ => false) = (m : ℂ)/(2 : ℂ)^b) ∧
      (run (Inverse.compact q) (NativeBank.basis (fun _ => false)) (fun _ => false) = (m : ℂ)/(2 : ℂ)^b) := by
  obtain ⟨K,C,E,M,h⟩ := native_completion_address_block
  let w (b : ℕ) := b+1+(K*(b+1)+3+3*(2*(b+2))*(C*(b+7)^E)+3*M)
  have poly : AbsoluteCollapse.PolynomialWidth w := by
    dsimp only [w]
    repeat' first
      | exact AbsoluteCollapse.PolynomialWidth.identity
      | apply AbsoluteCollapse.PolynomialWidth.constant
      | apply AbsoluteCollapse.PolynomialWidth.add
      | apply AbsoluteCollapse.PolynomialWidth.mul
      | apply AbsoluteCollapse.PolynomialWidth.pow
  refine ⟨420*Manuscript.depthBound+1476,w,poly,fun b m bound => ?_⟩
  obtain ⟨T,p,d,width,act⟩ := h (L := Empty) b m bound
  let R : Paper.Composition.Register := ⟨Fin (b+1) ⊕ T.Wire,inferInstance,inferInstance⟩
  let e := Equiv.emptySum Empty R.Wire
  let q := p.map (Layer.rename e.toEmbedding)
  let zero := NativeBank.basis (fun _ : R.Wire => false)
  let init := cleanInput (A := R.Wire) (NativeBank.basis (fun _ : Empty => false))
  have eq : relabel e init = zero := by
    funext w
    have test : w = (fun _ => false) ↔ ∀ j, w j = false := funext_iff
    have emptyEq : (fun i : Empty => w (Equiv.emptySum Empty R.Wire (.inl i))) =
        (fun _ => false) := Subsingleton.elim _ _
    simp [relabel,e,init,cleanInput,NativeBank.basis,Function.comp_def,test,zero,emptyEq]
  have forward : run q zero (fun _ => false) = (m : ℂ)/(2 : ℂ)^b := by
    change run (p.map (Layer.rename e.toEmbedding)) zero (fun _ => false) = _
    rw [← eq,rename_run]
    have b := congrFun (act (NativeBank.basis (fun _ : Empty => false))) (fun _ => false)
    have packed : (fun _ : Empty ⊕ R.Wire => false) =
        Sum.elim (fun _ => false) (fun _ => false) := by funext j; cases j <;> rfl
    change run p init (fun _ : Empty ⊕ R.Wire => false) = _
    rw [packed]
    simpa [FreshBlocks.block,FreshBlocks.projectZero,NativeBank.basis] using b
  refine ⟨R,q,by exact (List.length_map _).trans_le d,?_,forward,?_⟩
  · change Fintype.card (Fin (b+1) ⊕ T.Wire) ≤ w b
    simpa [w,Fintype.card_sum] using Nat.add_le_add_left width (b+1)
  · rw [mask_native_inverse_basis_coefficient,forward]
    simp

private theorem completion_scalar_blocks {L A B : Type} [Fintype L] [Fintype A] [Fintype B]
    [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : Program (L ⊕ A)) (q : Program B) (ψ : Ket L) :
    let e := Equiv.sumAssoc L A B
    let r := (parallel p q).map (Layer.rename e.toEmbedding)
    FreshBlocks.block (run r) ψ =
      (run q (NativeBank.basis (fun _ => false)) (fun _ => false)) • FreshBlocks.block (run p) ψ ∧
    FreshBlocks.block (run (Inverse.compact r)) ψ =
      (run (Inverse.compact q) (NativeBank.basis (fun _ => false)) (fun _ => false)) •
        FreshBlocks.block (run (Inverse.compact p)) ψ := by
  let e := Equiv.sumAssoc L A B
  have init : relabel e (tensor (cleanInput (A := A) ψ) (NativeBank.basis (fun _ : B => false))) =
      cleanInput (A := A ⊕ B) ψ := by
    rw [← clean_tensor]
    exact SmallRegister.NSYRouting.nested_clean_assoc ψ
  have word (x : L → Bool) : Sum.elim x (fun _ => false) ∘ e =
      Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false) := by
    funext j
    rcases j with (j|j)|j <;> rfl
  dsimp only
  constructor
  · funext x
    change run ((parallel p q).map (Layer.rename e.toEmbedding)) (cleanInput ψ) _ =
      _ * run p (cleanInput ψ) (Sum.elim x (fun _ => false))
    rw [← init,rename_run,parallel_run]
    change tensor _ _ (Sum.elim x (fun _ => false) ∘ e) = _
    rw [word]
    exact mul_comm _ _
  · funext x
    change run (Inverse.compact ((parallel p q).map (Layer.rename e.toEmbedding))) (cleanInput ψ) _ =
      _ * run (Inverse.compact p) (cleanInput ψ) (Sum.elim x (fun _ => false))
    rw [← init,SmallRegister.NSYRouting.compact_rename_run,completion_compact_parallel]
    change tensor _ _ (Sum.elim x (fun _ => false) ∘ e) = _
    rw [word]
    exact mul_comm _ _

/-- Multiply the aligned completion coefficients by the exact dyadic
address amplitude on an independent work bank. The address return
amplitude is real, so the same factor occurs in the inverse block. -/
theorem native_completion_aligned_weighted_width :
    ∃ (D : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ n b m : ℕ, m ≤ 2^b → ∃ (W : Paper.Composition.Register)
      (p : Program (Words n ⊕ W.Wire)),
      depth p ≤ D ∧ Fintype.card W.Wire ≤ w (n+b) ∧
      let c : ℂ := ((m : ℂ)/(2 : ℂ)^b) * ((2 : ℂ)^n)⁻¹
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run p) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourier n ψ) (gradient n)) ∧
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run (Inverse.compact p)) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourierInverse n ψ) (gradient n)) := by
  obtain ⟨C,E,A',B,P,U,G,H,h⟩ := native_completion_aligned
  obtain ⟨D,addr,⟨CT,ET,hT⟩,a⟩ := native_address_scalar
  obtain ⟨CR,ER,hR⟩ := completion_product_width_poly C E A' B P U
  obtain ⟨CS,ES,hS⟩ := completion_arithmetic_width_poly G H
  let w (t : ℕ) := 3*t + CR*(t+4)^ER + CS*(t+4)^ES + CT*(t+4)^ET
  have poly : AbsoluteCollapse.PolynomialWidth w := by
    dsimp only [w]
    repeat' first
      | exact AbsoluteCollapse.PolynomialWidth.identity
      | apply AbsoluteCollapse.PolynomialWidth.constant
      | apply AbsoluteCollapse.PolynomialWidth.add
      | apply AbsoluteCollapse.PolynomialWidth.mul
      | apply AbsoluteCollapse.PolynomialWidth.pow
  refine ⟨max (5+2*maskProductDepth+Arithmetic.addDepth) D,w,poly,fun n b m bound => ?_⟩
  obtain ⟨R,S,p,d,wr,ws,hp,hi⟩ := h n
  obtain ⟨T,q,dq,wt,act,rev⟩ := a b m bound
  let A := MaskCompletionAux n R.Wire S.Wire
  let W : Paper.Composition.Register := ⟨A ⊕ T.Wire,inferInstance,inferInstance⟩
  let e := Equiv.sumAssoc (Words n) A T.Wire
  let out := (parallel p q).map (Layer.rename e.toEmbedding)
  refine ⟨W,out,?_,?_,?_,?_⟩
  · exact (List.length_map _).le.trans ((parallel_depth p q).le.trans (max_le_max d dq))
  · have card : Fintype.card W.Wire = (n+n+(Fintype.card R.Wire+Fintype.card S.Wire)+n)+Fintype.card T.Wire := by
      change Fintype.card (A ⊕ T.Wire) = _
      simp [A,MaskCompletionAux,Words,Fintype.card_sum]
    rw [card]
    have r := wr.trans ((hR n).trans
      (Nat.mul_le_mul_left CR (Nat.pow_le_pow_left (by omega : n+4 ≤ n+b+4) ER)))
    have s := ws.trans ((hS n).trans
      (Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (by omega : n+4 ≤ n+b+4) ES)))
    have t := wt.trans ((hT b).trans
      (Nat.mul_le_mul_left CT (Nat.pow_le_pow_left (by omega : b+4 ≤ n+b+4) ET)))
    dsimp only [w]
    omega
  · intro ψ
    have eq := (completion_scalar_blocks p q (tensor ψ (gradient n))).1
    change FreshBlocks.block (run out) (tensor ψ (gradient n)) = _ at eq
    rw [eq,act,hp,smul_smul]
  · intro ψ
    have eq := (completion_scalar_blocks p q (tensor ψ (gradient n))).2
    change FreshBlocks.block (run (Inverse.compact out)) (tensor ψ (gradient n)) = _ at eq
    rw [eq,rev,hi,smul_smul]

/-- The aligned weighted completion with its original depth and block interface. -/
theorem native_completion_aligned_weighted :
    ∃ D : ℕ, ∀ n b m : ℕ, m ≤ 2^b → ∃ (W : Paper.Composition.Register)
      (p : Program (Words n ⊕ W.Wire)),
      depth p ≤ D ∧
      let c : ℂ := ((m : ℂ)/(2 : ℂ)^b) * ((2 : ℂ)^n)⁻¹
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run p) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourier n ψ) (gradient n)) ∧
      (∀ ψ : Ket (Fin n), FreshBlocks.block (run (Inverse.compact p)) (tensor ψ (gradient n)) =
        c • tensor (maskWordFourierInverse n ψ) (gradient n)) := by
  obtain ⟨D,_,_,h⟩ := native_completion_aligned_weighted_width
  refine ⟨D,fun n b m bound => ?_⟩
  obtain ⟨W,p,d,_,hp,hi⟩ := h n b m bound
  exact ⟨W,p,d,hp,hi⟩

/-- The gate count of a native circuit is bounded by the product of its
physical width and depth because every gate in a clock has nonempty,
disjoint support. -/
theorem native_gate_count_le_depth_width {V : Type} [Fintype V] [DecidableEq V]
    (p : Program V) :
    (p.map fun l => l.gates.length).sum ≤ depth p * Fintype.card V := by
  induction p with
  | nil => simp [depth]
  | cons l p ih =>
    have h : l.gates.length ≤ Fintype.card V := by
      have count := SmallRegister.NSYClock.site_count (CLayer.ofNative l) (by
        intro g hg
        exact nativePhase_ofNative [l] (CLayer.ofNative l) (by simp [ofNative]) g hg)
      simpa only [CLayer.ofNative,List.length_map] using count
    simp only [List.map_cons,List.sum_cons,depth,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add h ih).trans_eq (Nat.add_comm _ _)

set_option maxHeartbeats 2000000 in
/-- The concrete masked and dyadic arms give an exact native QFT family
with a supplied catalyst on every register of at least two qubits. The
absolute depth bound is independent of the register width. -/
theorem native_catalytic_qft_exact_width :
    ∃ (D : ℕ) (width : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth width ∧
      ∀ k, ∃ (W : Paper.Composition.Register) (p : Program (Words (k+2) ⊕ W.Wire)),
      depth p ≤ D ∧ MagicNormalization.nativeTDepth (ofNative p) ≤ D ∧
      Fintype.card (Words (k+2) ⊕ W.Wire) ≤ width k ∧
      ∀ ψ : Ket (Fin (k+2)), run p (maskCatalystInput (gradient (k+2)) ψ) =
        maskCatalystInput (gradient (k+2)) (maskWordFourier (k+2) ψ) := by
  obtain ⟨P,_,⟨CA,EA,hA⟩,masked⟩ := native_mask_routed_canonical_width
  obtain ⟨Q,_,⟨CB,EB,hB⟩,completion⟩ := native_completion_aligned_weighted_width
  obtain ⟨C₁,C₂,E₂,assemble⟩ := native_mask_select_amplify
  let d := max 36 (max (2*toffoliDepth+1) (70*Manuscript.depthBound+246)) + 2
  let D := 6*((P+Q)*d+14) + 3*(70*Manuscript.depthBound+256)
  let word (k : ℕ) := k+2
  let samples (k : ℕ) := 32*(2*word k+5)
  let address (k : ℕ) := 4*(word k*(2*samples k))+2*word k
  let capA (k : ℕ) := CA*(k+samples k+4)^EA
  let capB (k : ℕ) := CB*(word k+address k+4)^EB
  let coreW (k : ℕ) := 2*word k+(capA k+capB k)
  let selectW (k : ℕ) := capA k+capB k+1+((P+Q)*coreW k)*(coreW k*C₁+2)
  let width (k : ℕ) := 2*word k+selectW k+C₂*(selectW k+5)^E₂
  have wordPoly : AbsoluteCollapse.PolynomialWidth word :=
    AbsoluteCollapse.PolynomialWidth.identity.add (AbsoluteCollapse.PolynomialWidth.constant 2)
  have samplesPoly : AbsoluteCollapse.PolynomialWidth samples :=
    (AbsoluteCollapse.PolynomialWidth.constant 32).mul
      (((AbsoluteCollapse.PolynomialWidth.constant 2).mul wordPoly).add
        (AbsoluteCollapse.PolynomialWidth.constant 5))
  have addressPoly : AbsoluteCollapse.PolynomialWidth address :=
    ((AbsoluteCollapse.PolynomialWidth.constant 4).mul
      (wordPoly.mul ((AbsoluteCollapse.PolynomialWidth.constant 2).mul samplesPoly))).add
        ((AbsoluteCollapse.PolynomialWidth.constant 2).mul wordPoly)
  have aPoly : AbsoluteCollapse.PolynomialWidth capA :=
    (AbsoluteCollapse.PolynomialWidth.constant CA).mul
      (((AbsoluteCollapse.PolynomialWidth.identity.add samplesPoly).add
        (AbsoluteCollapse.PolynomialWidth.constant 4)).pow EA)
  have bPoly : AbsoluteCollapse.PolynomialWidth capB :=
    (AbsoluteCollapse.PolynomialWidth.constant CB).mul
      (((wordPoly.add addressPoly).add (AbsoluteCollapse.PolynomialWidth.constant 4)).pow EB)
  have logicalPoly := (AbsoluteCollapse.PolynomialWidth.constant 2).mul wordPoly
  have corePoly : AbsoluteCollapse.PolynomialWidth coreW := logicalPoly.add (aPoly.add bPoly)
  have selectPoly : AbsoluteCollapse.PolynomialWidth selectW :=
    (((aPoly.add bPoly).add (AbsoluteCollapse.PolynomialWidth.constant 1)).add
      (((AbsoluteCollapse.PolynomialWidth.constant (P+Q)).mul corePoly).mul
        ((corePoly.mul (AbsoluteCollapse.PolynomialWidth.constant C₁)).add
          (AbsoluteCollapse.PolynomialWidth.constant 2))))
  have poly : AbsoluteCollapse.PolynomialWidth width :=
    (logicalPoly.add selectPoly).add ((AbsoluteCollapse.PolynomialWidth.constant C₂).mul
      ((selectPoly.add (AbsoluteCollapse.PolynomialWidth.constant 5)).pow E₂))
  refine ⟨D,width,poly,fun k => ?_⟩
  let n := k+2
  let s := samples k
  let b := address k-1
  let c : ℂ := (maskScalar (fourierEstimatorWeight k s) : ℝ)
  obtain ⟨m,hm,coefficient⟩ := mask_completion_address_matches k s le_rfl
  obtain ⟨A,p,dp,wa,hp,ip⟩ := masked k s
  change 4*m ≤ 2^b at hm
  obtain ⟨B,q,dq,wb,hq,iq⟩ := completion n b m ((show m ≤ 4*m by omega).trans hm)
  change (m : ℂ)/(2 : ℂ)^b * ((2 : ℂ)^n)⁻¹ = 1-c at coefficient
  have sumForward (ψ : Ket (Fin n)) :
      FreshBlocks.block (run p) (tensor ψ (gradient n)) +
        FreshBlocks.block (run q) (tensor ψ (gradient n)) =
      tensor (maskWordFourier n ψ) (gradient n) := by
    rw [hp,hq]
    change c • _ + ((m : ℂ)/(2 : ℂ)^b * ((2 : ℂ)^n)⁻¹) • _ = _
    rw [coefficient,← add_smul]
    simp [n,word]
  have sumInverse (ψ : Ket (Fin n)) :
      FreshBlocks.block (run (Inverse.compact p)) (tensor ψ (gradient n)) +
        FreshBlocks.block (run (Inverse.compact q)) (tensor ψ (gradient n)) =
      tensor (maskWordFourierInverse n ψ) (gradient n) := by
    rw [ip,iq]
    change c • _ + ((m : ℂ)/(2 : ℂ)^b * ((2 : ℂ)^n)⁻¹) • _ = _
    rw [coefficient,← add_smul]
    simp [n,word]
  obtain ⟨R,S,u,du,wu,action⟩ := assemble p q (gradient n) (maskWordFourier n)
    (maskWordFourierInverse n) (mask_word_fourier_inverse_left n) sumForward sumInverse
  let V := (A.Wire ⊕ B.Wire) ⊕ (Fin 1 ⊕ R.Wire)
  let W : Paper.Composition.Register := ⟨V ⊕ S.Wire,inferInstance,inferInstance⟩
  let e := Equiv.sumAssoc (Words n) V S.Wire
  let out := u.map (Layer.rename e.toEmbedding)
  have depthOut : depth out ≤ D :=
    (List.length_map _).le.trans (du.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6
        (Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.add_le_add dp dq)) 14)) _))
  have logicalCard : Fintype.card (Words n) = 2*word k := by
    simp [Words,n,word,Nat.two_mul]
  have aa : Fintype.card A.Wire ≤ capA k := wa.trans (hA (k+s))
  have bb : Fintype.card B.Wire ≤ capB k :=
    wb.trans ((hB (n+b)).trans
      (Nat.mul_le_mul_left CB (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le (address k) 1) n) 4) EB)))
  have cc : Fintype.card (Words n ⊕ (A.Wire ⊕ B.Wire)) ≤ coreW k := by
    rw [Fintype.card_sum (α := Words n) (β := A.Wire ⊕ B.Wire),
      Fintype.card_sum (α := A.Wire) (β := B.Wire),logicalCard]
    exact Nat.add_le_add_left (Nat.add_le_add aa bb) _
  have g₁ : (p.map fun l => l.gates.length).sum ≤ P*coreW k := by
    apply (native_gate_count_le_depth_width p).trans
    apply Nat.mul_le_mul dp
    rw [Fintype.card_sum,logicalCard]
    exact Nat.add_le_add_left (aa.trans (Nat.le_add_right _ _)) _
  have g₂ : (q.map fun l => l.gates.length).sum ≤ Q*coreW k := by
    apply (native_gate_count_le_depth_width q).trans
    apply Nat.mul_le_mul dq
    rw [Fintype.card_sum,logicalCard]
    exact Nat.add_le_add_left (bb.trans (Nat.le_add_left _ _)) _
  let work := Fintype.card A.Wire + Fintype.card B.Wire + 1 +
    ((p.map fun l => l.gates.length).sum + (q.map fun l => l.gates.length).sum) *
      (Fintype.card (Words n ⊕ (A.Wire ⊕ B.Wire))*C₁+2)
  have ws : work ≤ selectW k := by
    dsimp only [work,selectW]
    have g : _ ≤ (P+Q)*coreW k := (Nat.add_le_add g₁ g₂).trans_eq (Nat.add_mul ..).symm
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add aa bb) 1)
      (Nat.mul_le_mul g (Nat.add_le_add_right (Nat.mul_le_mul_right C₁ cc) 2))
  refine ⟨W,out,depthOut,(MagicNormalization.nativeTDepth_le _).trans ((cdepth_ofNative out).le.trans depthOut),?_,?_⟩
  · have widthU : Fintype.card (((Words n) ⊕ V) ⊕ S.Wire) ≤
        2*word k+work+C₂*(work+5)^E₂ := by
      have hh := wu
      change Fintype.card ((Words n ⊕ V) ⊕ S.Wire) ≤
        Fintype.card (Fin n)+Fintype.card (Fin n)+work+C₂*(work+5)^E₂ at hh
      simpa only [Fintype.card_fin,n,word,Nat.two_mul] using hh
    rw [← Fintype.card_congr e]
    exact widthU.trans (Nat.add_le_add (Nat.add_le_add_left ws _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ws 5) _)))
  · intro ψ
    have fromIn : relabel e (cleanInput (maskCatalystInput (gradient n) ψ)) =
        maskCatalystInput (gradient n) ψ := SmallRegister.NSYRouting.nested_clean_assoc _
    have fromOut : relabel e (cleanInput (maskCatalystInput (gradient n) (maskWordFourier n ψ))) =
        maskCatalystInput (gradient n) (maskWordFourier n ψ) :=
      SmallRegister.NSYRouting.nested_clean_assoc _
    have eq := rename_run e u (cleanInput (maskCatalystInput (gradient n) ψ))
    rw [fromIn,action,fromOut] at eq
    exact eq

/-- The exact catalytic QFT with only the native depth bound exposed. -/
theorem native_catalytic_qft_exact_depth :
    ∃ D : ℕ, ∀ k, ∃ (W : Paper.Composition.Register) (p : Program (Words (k+2) ⊕ W.Wire)),
      depth p ≤ D ∧
      ∀ ψ : Ket (Fin (k+2)), run p (maskCatalystInput (gradient (k+2)) ψ) =
        maskCatalystInput (gradient (k+2)) (maskWordFourier (k+2) ψ) := by
  obtain ⟨D,_,_,h⟩ := native_catalytic_qft_exact_width
  refine ⟨D,fun k => ?_⟩
  obtain ⟨W,p,d,_,_,act⟩ := h k
  exact ⟨W,p,d,act⟩


private theorem completionOrderTwo (x y : Fin 1 → Bool) :
    wordCharacter 1 Slots.scale (wordResidue (wordValue x)) y =
      Slots.scale * Slots.phase (x 0 && y 0) := by
  have one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [← Int.cast_one, ZMod.stdAddChar_coe]
    push_cast
    rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have read (z : Fin 1 → Bool) : wordResidue (wordValue z) = if z 0 then 1 else 0 := by
    cases h : z 0 with
    | false =>
      have hz : z = (fun _ => false) := by funext j; fin_cases j; exact h
      have val : wordValue z = 0 := by
        apply (wordEquiv 1).injective
        rw [show wordEquiv 1 (wordValue z) = z from (wordEquiv 1).apply_symm_apply z,hz]
        funext j
        fin_cases j
        rfl
      rw [val]
      decide
    | true =>
      have hz : z = (fun _ => true) := by funext j; fin_cases j; exact h
      have val : wordValue z = 1 := by
        apply (wordEquiv 1).injective
        rw [show wordEquiv 1 (wordValue z) = z from (wordEquiv 1).apply_symm_apply z,hz]
        funext j
        fin_cases j
        rfl
      rw [val]
      decide
  unfold wordCharacter maskedCharacter
  rw [read x,read y]
  cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy,Slots.phase,one]

theorem mask_word_fourier_one (ψ : Ket (Fin 1)) :
    maskWordFourier 1 ψ = run [Seed.Native.allH 1] ψ := by
  classical
  have basisAction (x : Fin 1 → Bool) :
      maskWordFourier 1 (NativeBank.basis x) = run [Seed.Native.allH 1] (NativeBank.basis x) := by
    funext y
    rw [mask_word_fourier_basis,pow_one,completionOrderTwo,
      run_singleton,Seed.Native.hadamard_basis]
    simp [Seed.Native.character]
  have expand : ψ = ∑ x : Fin 1 → Bool, ψ x • NativeBank.basis x := by
    funext x
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  rw [← linearRun_apply]
  calc
    _ = maskWordFourier 1 (∑ x : Fin 1 → Bool, ψ x • NativeBank.basis x) :=
      congrArg (maskWordFourier 1) expand
    _ = linearRun [Seed.Native.allH 1] (∑ x : Fin 1 → Bool, ψ x • NativeBank.basis x) := by
      simp only [map_sum,map_smul,linearRun_apply,basisAction]
    _ = _ := congrArg (linearRun [Seed.Native.allH 1]) expand.symm

theorem mask_word_fourier_zero (ψ : Ket (Fin 0)) : maskWordFourier 0 ψ = ψ := by
  classical
  funext y
  letI : Unique (Fin 0 → Bool) := ⟨⟨y⟩,fun x => Subsingleton.elim _ _⟩
  change (∑ x : Fin 0 → Bool, ψ x * wordCharacter 0 (Slots.scale^0) (wordResidue (wordValue x)) y) = ψ y
  have zz (x : Fin 0 → Bool) : wordResidue (wordValue x) = 0 := by
    change (↑(wordValue x).toNat : ZMod 1) = 0
    exact Subsingleton.elim _ _
  simp [wordCharacter,maskedCharacter,zz]
  exact congrArg ψ (Subsingleton.elim _ _)

/-- Exact supplied-catalyst Fourier transform over the native gate set,
with constant T-depth and polynomial total width for every word size. -/
theorem native_catalytic_qft_exact :
    ∃ D C E : ℕ, ∀ n, ∃ (W : Paper.Composition.Register) (p : Program (Words n ⊕ W.Wire)),
      depth p ≤ D ∧ MagicNormalization.nativeTDepth (ofNative p) ≤ D ∧
      Fintype.card (Words n ⊕ W.Wire) ≤ C*(n+4)^E ∧
      ∀ ψ : Ket (Fin n), run p (maskCatalystInput (gradient n) ψ) =
        maskCatalystInput (gradient n) (maskWordFourier n ψ) := by
  obtain ⟨D,_,⟨C,E,hW⟩,h⟩ := native_catalytic_qft_exact_width
  refine ⟨D+1,C+2,E,fun n => ?_⟩
  let W₀ : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
  cases n with
  | zero =>
    refine ⟨W₀,[],by simp [depth],?_,?_,?_⟩
    · exact (MagicNormalization.nativeTDepth_le _).trans (by simp [cdepth_ofNative,depth])
    · change Fintype.card (Words 0 ⊕ Empty) ≤ _
      simp [Words,Fintype.card_sum]
    · intro ψ
      rw [run_nil,mask_word_fourier_zero]
  | succ n =>
    cases n with
    | zero =>
      let p := parallel (parallel [Seed.Native.allH 1] ([] : Program (Fin 1))) ([] : Program Empty)
      have dp : depth p ≤ D+1 := by
        dsimp only [p]
        rw [parallel_depth,parallel_depth]
        simp [depth]
      refine ⟨W₀,p,dp,(MagicNormalization.nativeTDepth_le _).trans ((cdepth_ofNative p).le.trans dp),?_,?_⟩
      · change Fintype.card (Words 1 ⊕ Empty) ≤ _
        simp only [Words,Fintype.card_sum,Fintype.card_fin,Fintype.card_empty,Nat.add_zero]
        exact (Nat.le_add_left 2 C).trans
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (C+2) (Nat.succ_le_of_lt (by positivity : 0 < (5 : ℕ)^E)))
      · intro ψ
        change run p (cleanInput (tensor ψ (gradient 1))) =
          cleanInput (tensor (maskWordFourier 1 ψ) (gradient 1))
        rw [show p = _ from rfl,logical_action,parallel_run,run_nil,mask_word_fourier_one]
    | succ k =>
      obtain ⟨W,p,d,t,w,a⟩ := h k
      refine ⟨W,p,d.trans (Nat.le_succ _),t.trans (Nat.le_succ _),?_,a⟩
      exact w.trans ((hW k).trans (Nat.mul_le_mul (Nat.le_add_right C 2)
        (Nat.pow_le_pow_left (by omega) E)))

/-- Compress the verified phase-exact catalytic Fourier circuit at any
certified depth cap, with uniform polynomial width and one common phase. -/
theorem native_catalytic_qft_at_compiler_depth (C : Manuscript.DepthCompiler) :
    ∃ B E : ℕ, ∀ n, ∃ (W : Paper.Composition.Register) (p : Program (Words n ⊕ W.Wire)),
      depth p ≤ C.hStar ∧ MagicNormalization.nativeTDepth (ofNative p) ≤ C.hStar ∧
      Fintype.card (Words n ⊕ W.Wire) ≤ B*(n+4)^E ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (Fin n),
        run p (maskCatalystInput (gradient n) ψ) =
          z • maskCatalystInput (gradient n) (maskWordFourier n ψ) := by
  obtain ⟨D,B,E,H⟩ := native_catalytic_qft_exact
  let w (n : ℕ) := B*(n+4)^E
  have poly : AbsoluteCollapse.PolynomialWidth w := ⟨B,E,fun _ => le_rfl⟩
  obtain ⟨B',E',bound⟩ := (native_spread_width_polynomial C D).comp poly
  refine ⟨B',E',fun n => ?_⟩
  obtain ⟨W,p,dp,_,wp,act⟩ := H n
  let V := Words n ⊕ W.Wire
  let A : Paper.Composition.Register := ⟨Empty,inferInstance,inferInstance⟩
  let padded := parallel p ([] : Program Empty)
  have size : Fintype.card (V ⊕ A.Wire) ≤ w n := by
    change Fintype.card (V ⊕ Empty) ≤ w n
    rw [Fintype.card_sum (α := V) (β := Empty),Fintype.card_empty,Nat.add_zero]
    exact wp
  have depthPad : depth padded ≤ D := by
    rw [show padded = parallel p ([] : Program Empty) from rfl,parallel_depth]
    exact max_le dp (Nat.zero_le _)
  obtain ⟨R,q,⟨z,hz,hq⟩,dq,wq⟩ :=
    CompilerCompression.native C A padded (run p) (w n) D size depthPad (logical_action p)
  let e := Equiv.sumAssoc (Words n) W.Wire R.Wire
  let T : Paper.Composition.Register := ⟨W.Wire ⊕ R.Wire,inferInstance,inferInstance⟩
  let out := q.map (Layer.rename e.toEmbedding)
  have d : depth out ≤ C.hStar := (List.length_map _).le.trans dq
  refine ⟨T,out,d,(MagicNormalization.nativeTDepth_le _).trans ((cdepth_ofNative out).le.trans d),?_,z,hz,?_⟩
  · change Fintype.card (Words n ⊕ (W.Wire ⊕ R.Wire)) ≤ _
    rw [← Fintype.card_congr e]
    exact wq.trans (bound n)
  · intro ψ
    have move (χ : Ket (Fin n)) :
        relabel e (cleanInput (A := R.Wire) (maskCatalystInput (W := W.Wire) (gradient n) χ)) =
          maskCatalystInput (W := T.Wire) (gradient n) χ :=
      SmallRegister.NSYRouting.nested_clean_assoc _
    rw [← move ψ,show out = _ from rfl,rename_run e q,hq,act]
    change relabel e (z • cleanInput (A := R.Wire) (maskCatalystInput (gradient n) _)) = _
    rw [← move (maskWordFourier n ψ)]
    rfl

/-- The catalytic Fourier implementation at the original manuscript depth cap. -/
theorem native_catalytic_qft_depthBound :
    ∃ C E : ℕ, ∀ n, ∃ (W : Paper.Composition.Register) (p : Program (Words n ⊕ W.Wire)),
      depth p ≤ Manuscript.depthBound ∧
      MagicNormalization.nativeTDepth (ofNative p) ≤ Manuscript.depthBound ∧
      Fintype.card (Words n ⊕ W.Wire) ≤ C*(n+4)^E ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : Ket (Fin n),
        run p (maskCatalystInput (gradient n) ψ) =
          z • maskCatalystInput (gradient n) (maskWordFourier n ψ) :=
  native_catalytic_qft_at_compiler_depth Manuscript.DepthCompiler.manuscript

/-- Initialize the catalyst and work on each reference slice. -/
def maskCatalystReferenceInput {L C W R : Type} [Fintype W]
    (γ : Ket C) (ψ : Ket (L ⊕ R)) : Ket (((L ⊕ C) ⊕ W) ⊕ R) :=
  fun x => maskCatalystInput γ (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

/-- The supplied-catalyst action extends to arbitrary entangled
reference inputs with the very same common phase. -/
theorem mask_catalyst_reference_action {L C W R : Type} [Fintype W] [Fintype R]
    [DecidableEq L] [DecidableEq C] [DecidableEq W] [DecidableEq R]
    (p : Program ((L ⊕ C) ⊕ W)) (γ : Ket C) (z : ℂ)
    (F : Ket L →ₗ[ℂ] Ket L)
    (act : ∀ ψ, run p (maskCatalystInput γ ψ) = z • maskCatalystInput γ (F ψ))
    (ψ : Ket (L ⊕ R)) :
    run (parallel p ([] : Program R)) (maskCatalystReferenceInput γ ψ) =
      z • maskCatalystReferenceInput γ (fun x =>
        F (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)) := by
  funext x
  let r := x ∘ Sum.inr
  let y := x ∘ Sum.inl
  have word : Sum.elim y r = x := by funext j; cases j <;> rfl
  conv_lhs => rw [← word]
  change Spectator.slice (run (parallel p ([] : Program R)) (maskCatalystReferenceInput γ ψ)) r y =
    z * maskCatalystInput γ (F (Spectator.slice ψ r)) y
  rw [Spectator.parallel_slice]
  exact congrFun (act (Spectator.slice ψ r)) y

end

end DepthReduction.Exact.CatalyticQFT
