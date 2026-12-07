module

public import DepthReduction.Uniform.CatalyticQFTUniformMasked
public import DepthReduction.Uniform.CatalyticQFTUniformCompletion
public import DepthReduction.Uniform.CatalyticQFTUniformControl

/-! # Strict-Logspace Constant-Depth Uniform Catalytic QFT (Wave 4B)

Final headline module exporting BOTH strict-logspace (`O(log N)` workspace), constant-depth
(`≤ MainUniform.uniformDepthBound`), polynomial-width (`≤ C * (n + 4)^E`) uniform Catalytic QFT
theorems:

1. **Zero-advice masked Catalytic QFT** (exported from `CatalyticQFTUniformMasked`):
   - `catalyticQFTMaskedTransducer`, `catalyticQFTMaskedInvTransducer`
   - `catalyticQFT_masked_workspace`
   - `catalyticQFT_masked_uniform`
2. **Exact phase-1 Catalytic QFT given the `O(n^2)`-bit dyadic completion integer `m`**:
   - `exactQFTCompletionBits`, `exactQFTInput` (from `CatalyticQFTUniformCompletion`)
   - `catalyticQFTExactTransducer`
   - `catalyticQFT_exact_workspace`
   - `catalyticQFT_exact_uniform`
   - `catalyticQFT_exact_uniform_exists_advice` -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 1: Bridges between flat block encodings, `maskWorkProjection`, and work-only OAA -/

/-- `cleanPrefix` on `relabel (wordsEquiv n) (tensor ψ γ)` coincides with `relabel (wordsWorkOfFlat ...)`
on `maskCatalystInput γ ψ`. -/
theorem cleanPrefix_wordsEquiv_eq_maskCatalystInput {n W : ℕ} (fits : 2 * n ≤ W)
    (γ ψ : Ket (Fin n)) :
    cleanPrefix fits (relabel (wordsEquiv n) (tensor ψ γ)) =
      relabel (wordsWorkOfFlat n W fits) (maskCatalystInput γ ψ) := by
  funext x
  simp only [cleanPrefix, relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, writePrefixClean_iff]
  have hiff : (∀ q : Fin W, 2 * n ≤ q.val → x q = false) ↔
      (∀ w : Fin (W - 2 * n), x (wordsWorkOfFlat n W fits (.inr w)) = false) := by
    constructor
    · intro h w; exact h _ (by rw [wordsWorkOfFlat_inr_val]; omega)
    · intro h q hq
      have h1 := h ⟨q.val - 2 * n, by have := q.isLt; omega⟩
      rwa [show wordsWorkOfFlat n W fits (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) = q from
        Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
  by_cases hc : ∀ q : Fin W, 2 * n ≤ q.val → x q = false
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply congrArg ψ; funext j; apply congrArg x; apply Fin.ext
      rw [writePrefixLayout_left_val, wordsEquiv_inl_val, wordsWorkOfFlat_inl_inl_val]
    · apply congrArg γ; funext j; apply congrArg x; apply Fin.ext
      rw [writePrefixLayout_left_val, wordsEquiv_inr_val, wordsWorkOfFlat_inl_inr_val]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

/-- Forward direction: a `maskWorkProjection` block encoding on `(data, γ)` implies the corresponding
`flatBlock` action on `relabel (wordsEquiv n) (tensor ψ γ)`. -/
theorem flatBlock_of_maskWorkProjection {n W : ℕ} (fits : 2 * n ≤ W)
    (p : Program (Fin W)) (γ : Ket (Fin n)) (T : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hblk : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
        (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ (T ψ))
    (ψ : Ket (Fin n)) :
    flatBlock fits p (relabel (wordsEquiv n) (tensor ψ γ)) =
      relabel (wordsEquiv n) (tensor (T ψ) γ) := by
  funext y
  unfold flatBlock
  rw [cleanPrefix_wordsEquiv_eq_maskCatalystInput]
  let z : Words n ⊕ Fin (W - 2 * n) → Bool := Sum.elim (y ∘ wordsEquiv n) (fun _ => false)
  have h1 := congrFun (hblk ψ) z
  simp only [maskWorkProjection, relabel, maskCatalystInput, cleanInput, tensor,
    LinearMap.coe_mk, AddHom.coe_mk, z] at h1
  have hclean : ∀ w : Fin (W - 2 * n), (Sum.elim (y ∘ wordsEquiv n) (fun _ => false)) (.inr w) = false :=
    fun _ => rfl
  rw [ite_eq_left hclean, ite_eq_left hclean] at h1
  have harg : (Sum.elim (y ∘ wordsEquiv n) (fun _ : Fin (W - 2 * n) => false) ∘
      (wordsWorkOfFlat n W fits).symm) = fun i : Fin W => if h : i.val < 2 * n then y ⟨i.val, h⟩ else false := by
    funext i
    dsimp only [Function.comp_apply]
    by_cases hi : i.val < 2 * n
    · rw [dite_eq_left hi]
      have hsym : (wordsWorkOfFlat n W fits).symm i = .inl ((wordsEquiv n).symm ⟨i.val, hi⟩) := by
        apply (wordsWorkOfFlat n W fits).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rcases h : (wordsEquiv n).symm ⟨i.val, hi⟩ with j | j
        · rw [wordsWorkOfFlat_inl_inl_val]
          have := congrArg Fin.val ((wordsEquiv n).apply_symm_apply ⟨i.val, hi⟩)
          rw [h, wordsEquiv_inl_val] at this; exact this.symm
        · rw [wordsWorkOfFlat_inl_inr_val]
          have := congrArg Fin.val ((wordsEquiv n).apply_symm_apply ⟨i.val, hi⟩)
          rw [h, wordsEquiv_inr_val] at this; exact this.symm
      rw [hsym]; simp [Equiv.apply_symm_apply]
    · rw [dite_eq_right hi]
      have hsym : (wordsWorkOfFlat n W fits).symm i = .inr ⟨i.val - 2 * n, by have := i.isLt; omega⟩ := by
        apply (wordsWorkOfFlat n W fits).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; rw [wordsWorkOfFlat_inr_val]; dsimp; omega
      rw [hsym]; rfl
  rw [harg] at h1
  exact h1

/-- Converse direction: a `flatBlock` identity on `relabel (wordsEquiv n) (tensor ψ γ)` gives the
corresponding `maskWorkProjection` block encoding on `Words n ⊕ Fin (W - 2 * n)`. -/
theorem maskWorkProjection_of_flatBlock {n W : ℕ} (fits : 2 * n ≤ W)
    (p : Program (Fin W)) (γ : Ket (Fin n)) (T : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hfb : ∀ ψ : Ket (Fin n),
      flatBlock fits p (relabel (wordsEquiv n) (tensor ψ γ)) =
        relabel (wordsEquiv n) (tensor (T ψ) γ))
    (ψ : Ket (Fin n)) :
    maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
      (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput γ ψ)))) =
    maskCatalystInput γ (T ψ) := by
  funext z
  simp only [maskWorkProjection, relabel, maskCatalystInput, cleanInput, tensor,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hz : ∀ w : Fin (W - 2 * n), z (.inr w) = false
  · rw [ite_eq_left hz, ite_eq_left hz]
    let y : Fin (2 * n) → Bool := z ∘ Sum.inl ∘ (wordsEquiv n).symm
    have h1 := congrFun (hfb ψ) y
    unfold flatBlock at h1
    rw [cleanPrefix_wordsEquiv_eq_maskCatalystInput] at h1
    have harg : (fun i : Fin W => if h : i.val < 2 * n then y ⟨i.val, h⟩ else false) =
        z ∘ (wordsWorkOfFlat n W fits).symm := by
      funext i
      dsimp only [Function.comp_apply, y]
      by_cases hi : i.val < 2 * n
      · rw [dite_eq_left hi]
        have hsym : (wordsWorkOfFlat n W fits).symm i = .inl ((wordsEquiv n).symm ⟨i.val, hi⟩) := by
          apply (wordsWorkOfFlat n W fits).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rcases h : (wordsEquiv n).symm ⟨i.val, hi⟩ with j | j
          · rw [wordsWorkOfFlat_inl_inl_val]
            have := congrArg Fin.val ((wordsEquiv n).apply_symm_apply ⟨i.val, hi⟩)
            rw [h, wordsEquiv_inl_val] at this; exact this.symm
          · rw [wordsWorkOfFlat_inl_inr_val]
            have := congrArg Fin.val ((wordsEquiv n).apply_symm_apply ⟨i.val, hi⟩)
            rw [h, wordsEquiv_inr_val] at this; exact this.symm
        rw [hsym]
      · rw [dite_eq_right hi]
        have hsym : (wordsWorkOfFlat n W fits).symm i = .inr ⟨i.val - 2 * n, by have := i.isLt; omega⟩ := by
          apply (wordsWorkOfFlat n W fits).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext; rw [wordsWorkOfFlat_inr_val]; dsimp; omega
        rw [hsym, hz]
    rw [harg] at h1
    change run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput γ ψ)) (z ∘ (wordsWorkOfFlat n W fits).symm) = _
    rw [h1]
    simp only [relabel, tensor, y]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply congrArg (T ψ); funext j; simp [Equiv.symm_apply_apply]
    · apply congrArg γ; funext j; simp [Equiv.symm_apply_apply]
  · rw [ite_eq_right hz, ite_eq_right hz]

/-- Exact 1-round work-only Oblivious Amplitude Amplification on flat registers `Fin W_Q` embedded
into `Fin W_R`: if `pQ` implements `(2⁻¹) • F` and `Inverse.compact pQ` implements `(2⁻¹) • F⁻¹`
on `(data, γ)` with `F⁻¹ (F ψ) = ψ`, then `pQ ++ pR ++ pQInv ++ pR ++ pQ ++ pR` implements
**literal phase-1** `F` on `(data, γ)` with zero error and zero postselection! -/
theorem flat_work_only_oaa {n W_Q W_R : ℕ} (fitsQ : 2 * n ≤ W_Q) (fitsR : W_Q ≤ W_R)
    (pQ pQInv : Program (Fin W_Q)) (pR : Program (Fin W_R))
    (hQInv : ∀ φ : Ket (Fin W_Q), run pQInv φ = run (Inverse.compact pQ) φ)
    (hR_act : ∀ φ : Ket (Fin W_Q),
      run pR (cleanPrefix fitsR φ) =
        cleanPrefix fitsR (fun x => if ∀ j : Fin (W_Q - 2 * n), x ⟨2 * n + j.val, by omega⟩ = false then -φ x else φ x))
    (γ : Ket (Fin n)) (F Finv : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hleft : ∀ ψ, Finv (F ψ) = ψ)
    (hfwd : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W_Q fitsQ).symm
        (run pQ (relabel (wordsWorkOfFlat n W_Q fitsQ) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ ((2⁻¹ : ℂ) • F ψ))
    (hinv : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W_Q fitsQ).symm
        (run (Inverse.compact pQ) (relabel (wordsWorkOfFlat n W_Q fitsQ) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ ((2⁻¹ : ℂ) • Finv ψ)) :
    let eR : Fin W_Q ↪ Fin W_R := Fin.castLEEmb fitsR
    let pAmp : Program (Fin W_R) :=
      pQ.map (Layer.rename eR) ++ pR ++ pQInv.map (Layer.rename eR) ++ pR ++ pQ.map (Layer.rename eR) ++ pR
    ∀ ψ : Ket (Fin n),
      run pAmp (relabel (wordsWorkOfFlat n W_R (fitsQ.trans fitsR)) (maskCatalystInput γ ψ)) =
        relabel (wordsWorkOfFlat n W_R (fitsQ.trans fitsR)) (maskCatalystInput γ (F ψ)) := by
  intro eR pAmp ψ
  -- Transport `pQ` and `pR` to `Words n ⊕ Fin (W_Q - 2 * n)` and run the 6-step algebraic OAA identity
  let eQ := wordsWorkOfFlat n W_Q fitsQ
  let J : Ket (Fin n) → Ket (Fin W_Q) := fun χ => relabel eQ (maskCatalystInput γ χ)
  let P : Ket (Fin W_Q) →ₗ[ℂ] Ket (Fin W_Q) :=
    { toFun := fun v => relabel eQ (maskWorkProjection (relabel eQ.symm v))
      map_add' := fun u v => by funext x; simp [relabel, maskWorkProjection]; split_ifs <;> ring
      map_smul' := fun c u => by funext x; simp [relabel, maskWorkProjection] }
  let R0 : Ket (Fin W_Q) → Ket (Fin W_Q) := fun v x =>
    if ∀ j : Fin (W_Q - 2 * n), x ⟨2 * n + j.val, by omega⟩ = false then -v x else v x
  have hP_J (χ : Ket (Fin n)) : P (J χ) = J χ := by
    change relabel eQ (maskWorkProjection (relabel eQ.symm (relabel eQ (maskCatalystInput γ χ)))) = _
    have hcancel : relabel eQ.symm (relabel eQ (maskCatalystInput γ χ)) = maskCatalystInput γ χ := by
      funext z; simp [relabel, Function.comp_def]
    rw [hcancel, maskWorkProjection_preserves_input]
  have hR0_eq (v : Ket (Fin W_Q)) : R0 v = v - (2 : ℂ) • P v := by
    funext x
    simp only [R0, P, relabel, maskWorkProjection, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have hc : (x ∘ eQ) ∘ eQ.symm = x := funext fun r => congrArg x (Equiv.apply_symm_apply _ r)
    rw [hc]
    have hiff : (∀ j : Fin (W_Q - 2 * n), x ⟨2 * n + j.val, by omega⟩ = false) ↔
        (∀ j : Fin (W_Q - 2 * n), x (eQ (.inr j)) = false) := by
      refine forall_congr' fun j => ?_
      have heq : (⟨2 * n + j.val, by omega⟩ : Fin W_Q) = eQ (.inr j) :=
        Fin.ext (wordsWorkOfFlat_inr_val n W_Q fitsQ j).symm
      rw [heq]
    by_cases h0 : ∀ j : Fin (W_Q - 2 * n), x ⟨2 * n + j.val, by omega⟩ = false
    · rw [ite_eq_left h0, ite_eq_left (hiff.mp h0)]; ring
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hiff.mpr h))]; ring
  have hPfwd (χ : Ket (Fin n)) : P (run pQ (J χ)) = (2⁻¹ : ℂ) • J (F χ) := by
    change relabel eQ (maskWorkProjection (relabel eQ.symm (run pQ (relabel eQ (maskCatalystInput γ χ))))) = _
    rw [hfwd χ]
    funext x; simp [J, relabel, maskCatalystInput, cleanInput, tensor]
  have hPinv (χ : Ket (Fin n)) : P (run (Inverse.compact pQ) (J χ)) = (2⁻¹ : ℂ) • J (Finv χ) := by
    change relabel eQ (maskWorkProjection (relabel eQ.symm (run (Inverse.compact pQ) (relabel eQ (maskCatalystInput γ χ))))) = _
    rw [hinv χ]
    funext x; simp [J, relabel, maskCatalystInput, cleanInput, tensor]
  have hdouble (v : Ket (Fin W_Q)) : (2 : ℂ) • ((2⁻¹ : ℂ) • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hsubhalf (v : Ket (Fin W_Q)) : v - (2⁻¹ : ℂ) • v = (2⁻¹ : ℂ) • v := by
    calc v - (2⁻¹ : ℂ) • v = ((1 : ℂ) - 2⁻¹) • v := by rw [sub_smul, one_smul]
      _ = (2⁻¹ : ℂ) • v := by norm_num
  have hrunsub (p : Program (Fin W_Q)) (u v : Ket (Fin W_Q)) : run p (u - v) = run p u - run p v := by
    simp only [← linearRun_apply, map_sub]
  -- 6-step algebraic OAA on `Fin W_Q`
  have hstep1 : R0 (run pQ (J ψ)) = run pQ (J ψ) - J (F ψ) := by
    rw [hR0_eq, hPfwd, hdouble]
  have hstep2 : P (J ψ - run (Inverse.compact pQ) (J (F ψ))) = (2⁻¹ : ℂ) • J ψ := by
    rw [map_sub, hP_J, hPinv, hleft]; exact hsubhalf _
  have hstep3 : run pQ (R0 (run (Inverse.compact pQ) (R0 (run pQ (J ψ))))) = -J (F ψ) := by
    rw [hstep1, hrunsub, Inverse.compact_cancel, hR0_eq, hstep2, hdouble, hrunsub, hrunsub,
      compact_cancel_right]
    abel
  have hstep4 : R0 (-J (F ψ)) = J (F ψ) := by
    rw [hR0_eq, map_neg, hP_J, smul_neg]
    funext x; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Lift each of the 6 steps through `cleanPrefix fitsR`!
  have hpad (p : Program (Fin W_Q)) (φ : Ket (Fin W_Q)) :
      run (p.map (Layer.rename eR)) (cleanPrefix fitsR φ) = cleanPrefix fitsR (run p φ) := by
    have heR : eR = Function.Embedding.inl.trans (writePrefixLayout W_Q W_R fitsR).toEmbedding := by
      ext j; simp [eR, writePrefixLayout_left_val]
    have hcp (ξ : Ket (Fin W_Q)) :
        cleanPrefix fitsR ξ = relabel (writePrefixLayout W_Q W_R fitsR) (tensor ξ (basis (fun _ : Fin (W_R - W_Q) => false))) := by
      funext x; simp only [cleanPrefix, relabel, cleanInput, tensor, basis, Function.comp_apply]
      by_cases h0 : ∀ a : Fin (W_R - W_Q), x (writePrefixLayout W_Q W_R fitsR (.inr a)) = false
      · have hfn : ((x ∘ writePrefixLayout W_Q W_R fitsR) ∘ Sum.inr) = fun _ => false := funext h0
        rw [ite_eq_left h0, ite_eq_left hfn, mul_one]
      · have hfn : ((x ∘ writePrefixLayout W_Q W_R fitsR) ∘ Sum.inr) ≠ fun _ => false := fun h => h0 fun a => congrFun h a
        rw [ite_eq_right h0, ite_eq_right hfn, mul_zero]
    rw [hcp φ, hcp (run p φ), heR, rename_left_tensor_run]
  have hJ_lift (χ : Ket (Fin n)) :
      relabel (wordsWorkOfFlat n W_R (fitsQ.trans fitsR)) (maskCatalystInput γ χ) =
        cleanPrefix fitsR (J χ) := by
    dsimp only [J]
    rw [← cleanPrefix_wordsEquiv_eq_maskCatalystInput (fitsQ.trans fitsR),
      ← cleanPrefix_wordsEquiv_eq_maskCatalystInput fitsQ, cleanPrefix_trans fitsQ fitsR]
  rw [hJ_lift ψ, hJ_lift (F ψ)]
  dsimp only [pAmp]
  rw [run_append, run_append, run_append, run_append, run_append]
  rw [hpad pQ, hR_act, hpad pQInv, hQInv, hR_act, hpad pQ, hR_act]
  change cleanPrefix fitsR (R0 (run pQ (R0 (run (Inverse.compact pQ) (R0 (run pQ (J ψ))))))) = _
  rw [hstep3, hstep4]

private theorem cast_flatWorkZeroRefl {dataW work W_Q W_R : ℕ} (hsum : dataW + work = W_Q)
    (fitsR' : dataW + work ≤ W_R) (fitsR : W_Q ≤ W_R) (pR : Program (Fin W_R))
    (hR_act' : ∀ φ : Ket (Fin (dataW + work)),
      run pR (cleanPrefix fitsR' φ) = cleanPrefix fitsR' (flatWorkZeroRefl dataW work φ)) :
    ∀ φ : Ket (Fin W_Q),
      run pR (cleanPrefix fitsR φ) =
        cleanPrefix fitsR (fun x =>
          if ∀ j : Fin work, x ⟨dataW + j.val, by omega⟩ = false then -φ x else φ x) := by
  subst hsum
  intro φ
  exact hR_act' φ

/-! ## Section 2: Strict-logspace constant-depth Exact Phase-1 Catalytic QFT (`catalyticQFTExactTransducer`) -/

/-- Strict-logspace constant-depth (`≤ MainUniform.uniformDepthBound`) transducer emitting the
**literal phase-1 exact** Catalytic QFT circuit on input `exactQFTInput n m` for ALL `n : ℕ`. -/
noncomputable def catalyticQFTExactTransducer : Transducer :=
  let nQ := exactQFTWordSizeQ
  let bQ := exactQFTCompletionBitsQ nQ
  let dataWQ := mulQ (smallQuery 2) (constQ nQ)
  let m0 := emitMaskedCatalyticQFT nQ
  let m1 := emitCompletionBranch nQ bQ exactQFTBitQ
  let qM := emitBinaryAverage dataWQ m0 m1
  let qInvM := emitInverseCompact qM
  let W_Q := constQ (declaredCircuitWidth qM)
  let workQ := subQ W_Q dataWQ
  let rM := emitWorkZeroReflection dataWQ workQ
  let W_R := constQ (declaredCircuitWidth rM)
  let padQ := padCircuitWidth qM W_R
  let padQInv := padCircuitWidth qInvM W_R
  let raw := serialGen padQ (serialGen rM (serialGen padQInv (serialGen rM (serialGen padQ rM))))
  MainUniform.compileStep.comp raw

/-- Strict `O(log N)` workspace bound for `catalyticQFTExactTransducer`. -/
theorem catalyticQFT_exact_workspace :
    ∃ C_ws, ∀ N, catalyticQFTExactTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2) :=
  ⟨_, catalyticQFTExactTransducer.workspaceBits_le⟩

private theorem sigma_wordsWorkEquiv_eq_exact {n W work : ℕ} (hW : 2 * n + work = W)
    (eF : (Words n ⊕ Fin work) ≃ Fin W) (he : ∀ u, (eF u).val = (wordsWorkEquiv n work u).val)
    (pFlat : Program (Fin W)) :
    (⟨2 * n + work, (pFlat.map (Layer.rename eF.symm.toEmbedding)).map
      (Layer.rename (wordsWorkEquiv n work).toEmbedding)⟩ : Σ m, Program (Fin m)) = ⟨W, pFlat⟩ := by
  subst hW
  have heF : eF = wordsWorkEquiv n work := Equiv.ext fun u => Fin.ext (he u)
  subst heF
  congr 1
  simp only [Manuscript.Pair.map_rename_rename]
  have hid : (wordsWorkEquiv n work).symm.toEmbedding.trans (wordsWorkEquiv n work).toEmbedding =
      Function.Embedding.refl _ := by ext j; simp
  rw [hid]
  have hgate : ∀ a : Gate (Fin (2 * n + work)), a.rename (Function.Embedding.refl _) = a := by
    intro a; cases a <;> simp [Gate.rename]
  have hlayer : ∀ l : Layer (Fin (2 * n + work)), l.rename (Function.Embedding.refl _) = l := by
    intro l; cases l; simp [Layer.rename, show Gate.rename (Function.Embedding.refl _) = id from funext hgate]
  rw [show Layer.rename (Function.Embedding.refl _) = id from funext hlayer, List.map_id]

/-- **Deliverable 2 (Strict-Logspace Constant-Depth Exact Phase-1 Catalytic QFT given `m`)**:
Given any word size `n : ℕ` and dyadic completion integer `m < 2 ^ exactQFTCompletionBits n`
matching `(m : ℂ) / 2^(exactQFTCompletionBits n) * (2^n)⁻¹ = 1 - maskedQFTCoeff n`, the fixed
strict-logspace transducer `catalyticQFTExactTransducer` on `exactQFTInput n m` emits a native
circuit `q` on `Words n ⊕ Fin work` of constant depth `≤ MainUniform.uniformDepthBound` and
polynomial width `≤ C * (n + 4)^E` implementing **literal phase-1 exact** Catalytic QFT with
ZERO postselection and ZERO error. -/
theorem catalyticQFT_exact_uniform :
    ∃ (C E C_ws : ℕ),
      (∀ N, catalyticQFTExactTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
      ∀ (n m : ℕ),
        m < 2 ^ exactQFTCompletionBits n →
        (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹ =
          1 - (maskedQFTCoeff n : ℂ) →
        ∃ (work : ℕ) (q : Program (Words n ⊕ Fin work)),
          read (catalyticQFTExactTransducer.output (exactQFTInput n m)).toList =
            some ⟨2 * n + work, q.map (Layer.rename (wordsWorkEquiv n work).toEmbedding)⟩ ∧
          depth q ≤ MainUniform.uniformDepthBound ∧
          2 * n + work ≤ C * (n + 4) ^ E ∧
          ∀ ψ : Ket (Fin n),
            run q (maskCatalystInput (gradient n) ψ) =
              maskCatalystInput (gradient n) (maskWordFourier n ψ) := by
  obtain ⟨C_ws, hws⟩ := catalyticQFT_exact_workspace
  let D := catalyticQFTExactTransducer.lengthQuery.outputDegree
  refine ⟨1027 ^ D, 2 * D, C_ws, hws, fun n m hm_lt hm_match => ?_⟩
  let t := exactQFTInput n m
  let nQ := exactQFTWordSizeQ
  let bQ := exactQFTCompletionBitsQ nQ
  let dataWQ := mulQ (smallQuery 2) (constQ nQ)
  let m0 := emitMaskedCatalyticQFT nQ
  let m1 := emitCompletionBranch nQ bQ exactQFTBitQ
  let qM := emitBinaryAverage dataWQ m0 m1
  let qInvM := emitInverseCompact qM
  have hn : nQ.eval t 0 = n := exactQFTWordSizeQ_eval n m 0
  have hb : bQ.eval t 0 = exactQFTCompletionBits n := exactQFTCompletionBitsQ_eval nQ t hn 0
  have hd : dataWQ.eval t 0 = 2 * n := by simp only [dataWQ, mulQ_eval, constQ_eval, smallQuery_eval, hn]
  -- Branch 0: masked estimator block `p0`
  obtain ⟨W0, fits0, p0, h0_read, h0_dep, _, _, h0_fwd, h0_inv⟩ := emitMaskedCatalyticQFT_exact nQ t hn
  -- Branch 1: dyadic completion branch `p1`
  obtain ⟨W1, fits1, p1, h1_read, h1_dep, _, h1_fwd, h1_inv⟩ :=
    emitCompletionBranch_exact nQ bQ exactQFTBitQ t hn hb hm_lt (fun jQ i hj => exactQFTBitQ_eval jQ n m i hj)
  -- Binary average `Q` (`depth ≤ H₀`, forward `(1/2) • F`, inverse `(1/2) • F⁻¹`)
  obtain ⟨W_Q, fitsQ, pQ, hQ_read, hQ_dep, hQ_fwd_fb, hQ_inv_fb⟩ :=
    emitBinaryAverage_exact dataWQ m0 m1 t hd h0_read h0_dep fits0 h1_read h1_dep fits1
  obtain ⟨clQ, hbyQ, _⟩ := decodedWidthSource qM t pQ hQ_read
  have hWQ : (declaredCircuitWidth qM).eval t 0 = W_Q :=
    declaredCircuitWidth_coded _ t ⟨W_Q, clQ⟩ hbyQ 0
  -- Compact inverse `QInv` (`depth = 4 * depth pQ ≤ 4 * H₀`)
  obtain ⟨pQInv, hQInv_read, hQInv_dep, hQInv_act⟩ := emitInverseCompact_read qM t pQ hQ_read
  -- Work-zero reflection `R` (`depth ≤ H₀`, width `W_R ≥ W_Q`)
  let W_Q_Q := constQ (declaredCircuitWidth qM)
  let workQ := subQ W_Q_Q dataWQ
  have hwork : workQ.eval t 0 = W_Q - 2 * n := by
    simp only [workQ, W_Q_Q, subQ_eval, constQ_eval, hWQ, hd]
  let rM := emitWorkZeroReflection dataWQ workQ
  obtain ⟨W_R, fitsR', pR, hR_read, hR_dep, hR_act'⟩ := emitWorkZeroReflection_exact dataWQ workQ t hd hwork
  have hsum_eq : 2 * n + (W_Q - 2 * n) = W_Q := Nat.add_sub_of_le fitsQ
  have fitsR : W_Q ≤ W_R := hsum_eq ▸ fitsR'
  obtain ⟨clR, hbyR, _⟩ := decodedWidthSource rM t pR hR_read
  have hWR : (declaredCircuitWidth rM).eval t 0 = W_R :=
    declaredCircuitWidth_coded _ t ⟨W_R, clR⟩ hbyR 0
  let W_R_Q := constQ (declaredCircuitWidth rM)
  have hWR_eval : W_R_Q.eval t 0 = W_R := by rw [constQ_eval, hWR]
  -- Pad `pQ` and `pQInv` to `W_R` and assemble the 6-stage work-only OAA circuit `pRaw`
  let eR : Fin W_Q ↪ Fin W_R := Fin.castLEEmb fitsR
  have hPadQ_read : read ((padCircuitWidth qM W_R_Q).output t).toList =
      some ⟨W_R, pQ.map (Layer.rename eR)⟩ :=
    (padCircuitWidth_read_and_length qM W_R_Q t pQ fitsR hQ_read hWR_eval).1
  have hPadQInv_read : read ((padCircuitWidth qInvM W_R_Q).output t).toList =
      some ⟨W_R, pQInv.map (Layer.rename eR)⟩ :=
    (padCircuitWidth_read_and_length qInvM W_R_Q t pQInv fitsR hQInv_read hWR_eval).1
  let pRaw : Program (Fin W_R) :=
    pQ.map (Layer.rename eR) ++ (pR ++ (pQInv.map (Layer.rename eR) ++ (pR ++ (pQ.map (Layer.rename eR) ++ pR))))
  have hRaw_read : read ((serialGen (padCircuitWidth qM W_R_Q)
      (serialGen rM (serialGen (padCircuitWidth qInvM W_R_Q)
      (serialGen rM (serialGen (padCircuitWidth qM W_R_Q) rM))))).output t).toList = some ⟨W_R, pRaw⟩ :=
    serialGen_read _ _ t W_R _ _ hPadQ_read
      (serialGen_read _ _ t W_R _ _ hR_read
        (serialGen_read _ _ t W_R _ _ hPadQInv_read
          (serialGen_read _ _ t W_R _ _ hR_read
            (serialGen_read _ _ t W_R _ _ hPadQ_read hR_read))))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw ≤ 9 * H₀ := by
      simp only [pRaw, depth, List.length_append, List.length_map]
      have d1 : pQ.length ≤ H₀ := hQ_dep
      have d2 : pR.length ≤ H₀ := hR_dep
      have d3 : pQInv.length ≤ 4 * H₀ := by
        change depth pQInv ≤ 4 * H₀
        rw [hQInv_dep]
        exact Nat.mul_le_mul_left 4 hQ_dep
      clear * - d1 d2 d3
      generalize H₀ = H at d1 d2 d3 ⊢
      omega
    generalize hH : H₀ = H at h1
    apply le_stepDepthCap_of_linear (h := H) _ hH.symm
    clear * - h1
    omega
  obtain ⟨W, fitsFin, qFlat, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read (catalyticQFTExactTransducer.output t).toList = some ⟨W, qFlat⟩ := by
    rw [catalyticQFTExactTransducer, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  -- Verify `Q` implements `(2⁻¹ : ℂ) • maskWordFourier n` and `Inverse.compact Q` implements `(2⁻¹ : ℂ) • maskWordFourierInverse n`
  have hsum_coeff : (maskedQFTCoeff n : ℂ) + (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹ = 1 := by
    rw [hm_match]; ring
  have hQ_fwd_blk : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W_Q fitsQ).symm
        (run pQ (relabel (wordsWorkOfFlat n W_Q fitsQ) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n) ((2⁻¹ : ℂ) • maskWordFourier n ψ) := by
    refine maskWorkProjection_of_flatBlock fitsQ pQ (gradient n) ((2⁻¹ : ℂ) • maskWordFourier n) fun ψ => ?_
    rw [hQ_fwd_fb,
      flatBlock_of_maskWorkProjection fits0 p0 (gradient n) ((maskedQFTCoeff n : ℂ) • maskWordFourier n) h0_fwd ψ,
      flatBlock_of_maskWorkProjection fits1 p1 (gradient n)
        (((m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹) • maskWordFourier n) h1_fwd ψ]
    funext y
    simp only [relabel, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul, LinearMap.smul_apply]
    calc
      (2⁻¹ : ℂ) * ((maskedQFTCoeff n : ℂ) * maskWordFourier n ψ (y ∘ wordsEquiv n ∘ Sum.inl) *
          gradient n (y ∘ wordsEquiv n ∘ Sum.inr) +
          (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹ *
            maskWordFourier n ψ (y ∘ wordsEquiv n ∘ Sum.inl) * gradient n (y ∘ wordsEquiv n ∘ Sum.inr))
          = (2⁻¹ : ℂ) * (((maskedQFTCoeff n : ℂ) + (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹) *
              maskWordFourier n ψ (y ∘ wordsEquiv n ∘ Sum.inl) * gradient n (y ∘ wordsEquiv n ∘ Sum.inr)) := by ring
      _ = _ := by rw [hsum_coeff, one_mul]; ring_nf; rfl
  have hQ_inv_blk : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W_Q fitsQ).symm
        (run (Inverse.compact pQ) (relabel (wordsWorkOfFlat n W_Q fitsQ) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n) ((2⁻¹ : ℂ) • maskWordFourierInverse n ψ) := by
    refine maskWorkProjection_of_flatBlock fitsQ (Inverse.compact pQ) (gradient n)
      ((2⁻¹ : ℂ) • maskWordFourierInverse n) fun ψ => ?_
    rw [hQ_inv_fb,
      flatBlock_of_maskWorkProjection fits0 (Inverse.compact p0) (gradient n)
        ((maskedQFTCoeff n : ℂ) • maskWordFourierInverse n) h0_inv ψ,
      flatBlock_of_maskWorkProjection fits1 (Inverse.compact p1) (gradient n)
        (((m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹) • maskWordFourierInverse n) h1_inv ψ]
    funext y
    simp only [relabel, tensor, Pi.smul_apply, Pi.add_apply, smul_eq_mul, LinearMap.smul_apply]
    calc
      (2⁻¹ : ℂ) * ((maskedQFTCoeff n : ℂ) * maskWordFourierInverse n ψ (y ∘ wordsEquiv n ∘ Sum.inl) *
          gradient n (y ∘ wordsEquiv n ∘ Sum.inr) +
          (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹ *
            maskWordFourierInverse n ψ (y ∘ wordsEquiv n ∘ Sum.inl) * gradient n (y ∘ wordsEquiv n ∘ Sum.inr))
          = (2⁻¹ : ℂ) * (((maskedQFTCoeff n : ℂ) + (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits n * ((2 : ℂ) ^ n)⁻¹) *
              maskWordFourierInverse n ψ (y ∘ wordsEquiv n ∘ Sum.inl) * gradient n (y ∘ wordsEquiv n ∘ Sum.inr)) := by ring
      _ = _ := by rw [hsum_coeff, one_mul]; ring_nf; rfl
  -- Cast `hR_act'` across `hsum_eq : 2 * n + (W_Q - 2 * n) = W_Q` and invoke `flat_work_only_oaa`
  have hR_act := cast_flatWorkZeroRefl hsum_eq fitsR' fitsR pR hR_act'
  have hRaw_exact : ∀ ψ : Ket (Fin n),
      run pRaw (relabel (wordsWorkOfFlat n W_R (fitsQ.trans fitsR)) (maskCatalystInput (gradient n) ψ)) =
        relabel (wordsWorkOfFlat n W_R (fitsQ.trans fitsR)) (maskCatalystInput (gradient n) (maskWordFourier n ψ)) := by
    have hassoc : pRaw = pQ.map (Layer.rename eR) ++ pR ++ pQInv.map (Layer.rename eR) ++ pR ++
        pQ.map (Layer.rename eR) ++ pR := by simp [pRaw, List.append_assoc]
    rw [hassoc]
    exact flat_work_only_oaa fitsQ fitsR pQ pQInv pR hQInv_act hR_act (gradient n)
      (maskWordFourier n) (maskWordFourierInverse n) (mask_word_fourier_inverse_left n)
      hQ_fwd_blk hQ_inv_blk
  -- Lift exact unitary equality through `MainUniform.compileStep`
  have fitsAll : 2 * n ≤ W := (fitsQ.trans fitsR).trans fitsFin
  have hqFlat_exact : ∀ ψ : Ket (Fin n),
      run qFlat (relabel (wordsWorkOfFlat n W fitsAll) (maskCatalystInput (gradient n) ψ)) =
        relabel (wordsWorkOfFlat n W fitsAll) (maskCatalystInput (gradient n) (maskWordFourier n ψ)) :=
    exact_cleanPrefix_preserve (fitsQ.trans fitsR) fitsFin pRaw qFlat hq_act (gradient n)
      (maskWordFourier n) hRaw_exact
  -- Polynomial width bound `W ≤ 1027 ^ D * (n + 4) ^ (2 * D)`
  have hW_lt : W < (t.length + 2) ^ D :=
    read_width_lt_transducer_deg catalyticQFTExactTransducer qFlat hq_read'
  have hW_poly : W ≤ 1027 ^ D * (n + 4) ^ (2 * D) := by
    have hlen : t.length + 2 ≤ 1027 * (n + 4) ^ 2 := by
      have h1 := exactQFTInput_length_le n m
      dsimp only [t]
      clear * - h1
      have h2 : 2 ≤ (n + 4) ^ 2 := by
        rw [sq]
        exact le_trans (show 2 ≤ 4 * 4 by decide) (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _))
      omega
    calc
      W ≤ (t.length + 2) ^ D := hW_lt.le
      _ ≤ (1027 * (n + 4) ^ 2) ^ D := Nat.pow_le_pow_left hlen D
      _ = 1027 ^ D * ((n + 4) ^ 2) ^ D := Nat.mul_pow _ _ _
      _ = 1027 ^ D * (n + 4) ^ (2 * D) := by rw [← pow_mul]
  -- Re-index `Fin W` to `Words n ⊕ Fin (W - 2 * n)`
  let work := W - 2 * n
  have hW_eq : 2 * n + work = W := Nat.add_sub_of_le fitsAll
  let eF := wordsWorkOfFlat n W fitsAll
  let q : Program (Words n ⊕ Fin work) := qFlat.map (Layer.rename eF.symm.toEmbedding)
  have hq_sig := sigma_wordsWorkEquiv_eq_exact hW_eq eF
    (fun u => by rcases u with (i | i) | w
                 · exact (wordsWorkOfFlat_inl_inl_val n W fitsAll i).trans (wordsWorkEquiv_inl_inl_val n work i).symm
                 · exact (wordsWorkOfFlat_inl_inr_val n W fitsAll i).trans (wordsWorkEquiv_inl_inr_val n work i).symm
                 · exact (wordsWorkOfFlat_inr_val n W fitsAll w).trans (wordsWorkEquiv_inr_val n work w).symm) qFlat
  refine ⟨work, q, by rw [hq_sig]; exact hq_read', by simpa [q, depth] using hq_dep,
    by rw [hW_eq]; exact hW_poly, fun ψ => ?_⟩
  have hrun : run q (maskCatalystInput (gradient n) ψ) =
      relabel eF.symm (run qFlat (relabel eF (maskCatalystInput (gradient n) ψ))) := by
    dsimp only [q]; rw [rename_equiv_run]; rfl
  rw [hrun, hqFlat_exact ψ]
  funext z; simp [relabel, Function.comp_def, eF]; rfl

/-- **Existential Advice Corollary (`catalyticQFT_exact_uniform_exists_advice`)**:
For EVERY word size `n : ℕ`, there EXISTS a single `O(n^2)`-bit dyadic completion integer
`m < 2 ^ exactQFTCompletionBits n` (with `exactQFTCompletionBits n ≤ C_b * (n + 4)^2`) such that
the FIXED strict-logspace transducer `catalyticQFTExactTransducer` on `exactQFTInput n m` emits a
constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width (`≤ C * (n + 4)^E`) native
circuit implementing **literal phase-1 exact** Catalytic QFT on `(data, gradient n)`. -/
theorem catalyticQFT_exact_uniform_exists_advice :
    ∃ (C E C_b C_ws : ℕ),
      (∀ N, catalyticQFTExactTransducer.workspaceBits N ≤ C_ws * Nat.clog 2 (N + 2)) ∧
      (∀ n, exactQFTCompletionBits n ≤ C_b * (n + 4) ^ 2) ∧
      ∀ (n : ℕ),
        ∃ (m : ℕ) (work : ℕ) (q : Program (Words n ⊕ Fin work)),
          m < 2 ^ exactQFTCompletionBits n ∧
          read (catalyticQFTExactTransducer.output (exactQFTInput n m)).toList =
            some ⟨2 * n + work, q.map (Layer.rename (wordsWorkEquiv n work).toEmbedding)⟩ ∧
          depth q ≤ MainUniform.uniformDepthBound ∧
          2 * n + work ≤ C * (n + 4) ^ E ∧
          ∀ ψ : Ket (Fin n),
            run q (maskCatalystInput (gradient n) ψ) =
              maskCatalystInput (gradient n) (maskWordFourier n ψ) := by
  obtain ⟨C, E, C_ws, hws, hexact⟩ := catalyticQFT_exact_uniform
  refine ⟨C, E, 1024, C_ws, hws, exactQFTCompletionBits_poly, fun n => ?_⟩
  match n with
  | 0 =>
    obtain ⟨work, q, hread, hdep, hW, hact⟩ := hexact 0 0 (by simp [exactQFTCompletionBits])
      (by simp [exactQFTCompletionBits, maskedQFTCoeff])
    exact ⟨0, work, q, by simp [exactQFTCompletionBits], hread, hdep, hW, hact⟩
  | 1 =>
    obtain ⟨work, q, hread, hdep, hW, hact⟩ := hexact 1 0 (by simp [exactQFTCompletionBits])
      (by simp [exactQFTCompletionBits, maskedQFTCoeff])
    exact ⟨0, work, q, by simp [exactQFTCompletionBits], hread, hdep, hW, hact⟩
  | k + 2 =>
    let s := 32 * (2 * (k + 2) + 5)
    obtain ⟨m, hcap, hmatch⟩ := mask_completion_address_matches k s le_rfl
    have hb_eq : exactQFTCompletionBits (k + 2) = 4 * ((k + 2) * (2 * s)) + 2 * (k + 2) - 1 := by
      simp [exactQFTCompletionBits, s]
    have hcoeff_eq : maskedQFTCoeff (k + 2) = maskScalar (fourierEstimatorWeight k s) := by
      dsimp only [maskedQFTCoeff]
      rw [ite_eq_right (by omega)]
      rfl
    have hm_lt : m < 2 ^ exactQFTCompletionBits (k + 2) := by
      rw [hb_eq]
      clear * - hcap
      have hpos : 0 < 2 ^ (4 * ((k + 2) * (2 * s)) + 2 * (k + 2) - 1) := by positivity
      omega
    have hm_match : (m : ℂ) / (2 : ℂ) ^ exactQFTCompletionBits (k + 2) * ((2 : ℂ) ^ (k + 2))⁻¹ =
        1 - (maskedQFTCoeff (k + 2) : ℂ) := by
      rw [hb_eq, hcoeff_eq]; exact hmatch
    obtain ⟨work, q, hread, hdep, hW, hact⟩ := hexact (k + 2) m hm_lt hm_match
    exact ⟨m, work, q, hm_lt, hread, hdep, hW, hact⟩

end DepthReduction.Uniform.CatalyticQFTUniform
