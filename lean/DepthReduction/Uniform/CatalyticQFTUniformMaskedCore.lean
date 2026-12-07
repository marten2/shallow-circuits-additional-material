module

public import DepthReduction.Uniform.CatalyticQFTUniformCompletion
public import DepthReduction.Exact.CatalyticQFTSector

/-! # Structured Semantic Core for Uniform Constant-Depth Masked Catalytic QFT

Proves that assembling our flat-wire uniform arithmetic primitives (`emitInPlaceAdder`,
`emitInPlaceSubtractor`, `emitMaskProduct`, `emitSampleExponent`, `emitReadoutDecoder`,
`emitGuardedMaskQuotient`, `emitRangeH`, `emitMaskX`, `emitCNOTClock`, `emitSwapBank`,
`emitInverseCompact`) into `Exact.CatalyticQFT.maskRoutedProgram` produces BOTH:
- Forward block: `(p_coeff : ℂ) • maskWordFourier (k + 2)`
- Inverse block: `(p_coeff : ℂ) • maskWordFourierInverse (k + 2)`
with `p_coeff = maskScalar (fourierEstimatorWeight k s)` satisfying
`1 - 1 / (4 * (2 : ℝ)^(k + 2)) ≤ p_coeff ∧ p_coeff ≤ 1` for `32 * (2 * (k + 2) + 5) ≤ s`.

Also provides the semantic-equivalence congruence lemmas (`run_eq_imp_compact_eq`,
`run_eq_rename`, `serial_eq_parallel`, `serial_rename_eq_parallel_rename`) bridging
serialized flat circuits (`serialGen` / `InversePaddedNative.program`) to `maskRoutedProgram`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation
open Exact.ThresholdLayer (writeMove)
open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

noncomputable local instance maskAcceptsWordsDecidable (n : ℕ) (x : QuotientInput n → Bool)
    (z : Fin n → Bool) : Decidable (maskAcceptsWords n x z) := Classical.propDecidable _

/-! ## Section 1: Semantic equivalence congruence lemmas -/

/-- Two programs with identical forward `run` have identical `Inverse.compact` action. -/
theorem run_eq_imp_compact_eq {W : Type} [Fintype W] [DecidableEq W]
    (p₁ p₂ : Program W) (h : ∀ ψ : Ket W, run p₁ ψ = run p₂ ψ) :
    ∀ ψ : Ket W, run (Inverse.compact p₁) ψ = run (Inverse.compact p₂) ψ := by
  intro ψ
  obtain ⟨φ, hφ⟩ := run_surjective p₂ ψ
  rw [linearRun_apply] at hφ
  have h1 : run p₁ φ = ψ := (h φ).trans hφ
  rw [← h1, Inverse.compact_cancel, h1, ← hφ, Inverse.compact_cancel]

/-- Renaming preserves semantic equivalence of programs. -/
theorem run_eq_rename {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (e : I ↪ W) (p₁ p₂ : Program I) (h : ∀ ψ : Ket I, run p₁ ψ = run p₂ ψ) :
    ∀ ψ : Ket W, run (p₁.map (Layer.rename e)) ψ = run (p₂.map (Layer.rename e)) ψ := by
  intro ψ
  rw [← Manuscript.Pair.placeProg_eq, ← Manuscript.Pair.placeProg_eq]
  funext y
  rw [Manuscript.Pair.placeProg_apply, Manuscript.Pair.placeProg_apply, h]

/-- `Inverse.compact` commutes semantically with `Layer.rename`. -/
theorem run_compact_rename {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (e : I ↪ W) (p : Program I) (ψ : Ket W) :
    run (Inverse.compact (p.map (Layer.rename e))) ψ =
      run ((Inverse.compact p).map (Layer.rename e)) ψ := by
  have h : run (p.map (Layer.rename e)) (run ((Inverse.compact p).map (Layer.rename e)) ψ) = ψ := by
    rw [← run_append, ← List.map_append]
    have hid : ∀ φ : Ket I, run (Inverse.compact p ++ p) φ = run ([] : Program I) φ := by
      intro φ; rw [run_append, compact_cancel_right, run_nil]
    rw [run_eq_rename e _ [] hid, List.map_nil, run_nil]
  have h2 := congrArg (run (Inverse.compact (p.map (Layer.rename e)))) h
  rw [Inverse.compact_cancel] at h2
  exact h2.symm

/-- Serial execution on disjoint halves of an equivalence `A ⊕ B ≃ W` has the exact same unitary
action as `parallel p q` renamed along `e`. -/
theorem serial_eq_parallel {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ≃ W) (p : Program A) (q : Program B) (ψ : Ket W) :
    run (p.map (Layer.rename (Function.Embedding.inl.trans e.toEmbedding)) ++
         q.map (Layer.rename (Function.Embedding.inr.trans e.toEmbedding))) ψ =
      run ((parallel p q).map (Layer.rename e.toEmbedding)) ψ := by
  classical
  have hback : relabel e (relabel e.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  rw [← hback]
  let φ : Ket (A ⊕ B) := relabel e.symm ψ
  have hexp : φ = ∑ x : A ⊕ B → Bool, φ x • tensor (basis (x ∘ Sum.inl)) (basis (x ∘ Sum.inr)) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, basis]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      have hne : ¬ (y ∘ Sum.inl = x ∘ Sum.inl ∧ y ∘ Sum.inr = x ∘ Sum.inr) := by
        rintro ⟨hl, hr⟩; apply hx; funext u
        cases u with
        | inl a => exact (congrFun hl a).symm
        | inr b => exact (congrFun hr b).symm
      by_cases hl : y ∘ Sum.inl = x ∘ Sum.inl
      · have hr : y ∘ Sum.inr ≠ x ∘ Sum.inr := fun h => hne ⟨hl, h⟩
        simp [hl, hr]
      · simp [hl]
    · intro h; exact (h (Finset.mem_univ y)).elim
  have hre_sum (f : (A ⊕ B → Bool) → Ket (A ⊕ B)) :
      relabel e (∑ x, f x) = ∑ x, relabel e (f x) := by
    funext z; simp [relabel, Finset.sum_apply]
  have hre_smul (c : ℂ) (ξ : Ket (A ⊕ B)) :
      relabel e (c • ξ) = c • relabel e ξ := by
    funext z; simp [relabel]
  conv_lhs => rw [show relabel e.symm ψ = φ from rfl, hexp, hre_sum]
  conv_rhs => rw [show relabel e.symm ψ = φ from rfl, hexp, hre_sum]
  rw [← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hre_smul, map_smul, map_smul, linearRun_apply, linearRun_apply]
  congr 1
  rw [run_append, rename_left_tensor_run, rename_right_tensor_run, rename_run, parallel_run]

/-- Serial execution in reverse order on disjoint halves ALSO matches `parallel p q`. -/
theorem serial_comm_eq_parallel {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ≃ W) (p : Program A) (q : Program B) (ψ : Ket W) :
    run (q.map (Layer.rename (Function.Embedding.inr.trans e.toEmbedding)) ++
         p.map (Layer.rename (Function.Embedding.inl.trans e.toEmbedding))) ψ =
      run ((parallel p q).map (Layer.rename e.toEmbedding)) ψ := by
  classical
  have hback : relabel e (relabel e.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  rw [← hback]
  let φ : Ket (A ⊕ B) := relabel e.symm ψ
  have hexp : φ = ∑ x : A ⊕ B → Bool, φ x • tensor (basis (x ∘ Sum.inl)) (basis (x ∘ Sum.inr)) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, basis]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      have hne : ¬ (y ∘ Sum.inl = x ∘ Sum.inl ∧ y ∘ Sum.inr = x ∘ Sum.inr) := by
        rintro ⟨hl, hr⟩; apply hx; funext u
        cases u with
        | inl a => exact (congrFun hl a).symm
        | inr b => exact (congrFun hr b).symm
      by_cases hl : y ∘ Sum.inl = x ∘ Sum.inl
      · have hr : y ∘ Sum.inr ≠ x ∘ Sum.inr := fun h => hne ⟨hl, h⟩
        simp [hl, hr]
      · simp [hl]
    · intro h; exact (h (Finset.mem_univ y)).elim
  have hre_sum (f : (A ⊕ B → Bool) → Ket (A ⊕ B)) :
      relabel e (∑ x, f x) = ∑ x, relabel e (f x) := by
    funext z; simp [relabel, Finset.sum_apply]
  have hre_smul (c : ℂ) (ξ : Ket (A ⊕ B)) :
      relabel e (c • ξ) = c • relabel e ξ := by
    funext z; simp [relabel]
  conv_lhs => rw [show relabel e.symm ψ = φ from rfl, hexp, hre_sum]
  conv_rhs => rw [show relabel e.symm ψ = φ from rfl, hexp, hre_sum]
  rw [← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hre_smul, map_smul, map_smul, linearRun_apply, linearRun_apply]
  congr 1
  rw [run_append, rename_right_tensor_run, rename_left_tensor_run, rename_run, parallel_run]

/-- Serial execution along an arbitrary embedding `e : A ⊕ B ↪ W` matches `(parallel p q).map e`. -/
theorem serial_rename_eq_parallel_rename {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ↪ W) (p : Program A) (q : Program B) (ψ : Ket W) :
    run (p.map (Layer.rename (Function.Embedding.inl.trans e)) ++
         q.map (Layer.rename (Function.Embedding.inr.trans e))) ψ =
      run ((parallel p q).map (Layer.rename e)) ψ := by
  have h1 : (p.map (Layer.rename Function.Embedding.inl) ++
      q.map (Layer.rename Function.Embedding.inr)).map (Layer.rename e) =
      p.map (Layer.rename (Function.Embedding.inl.trans e)) ++
        q.map (Layer.rename (Function.Embedding.inr.trans e)) := by
    rw [List.map_append, Manuscript.Pair.map_rename_rename, Manuscript.Pair.map_rename_rename]
  rw [← h1]
  apply run_eq_rename e
  intro φ
  have h2 := serial_eq_parallel (Equiv.refl (A ⊕ B)) p q φ
  have hl : (p.map (Layer.rename (Function.Embedding.inl.trans (Equiv.refl (A ⊕ B)).toEmbedding))) =
      p.map (Layer.rename Function.Embedding.inl) := by rfl
  have hr : (q.map (Layer.rename (Function.Embedding.inr.trans (Equiv.refl (A ⊕ B)).toEmbedding))) =
      q.map (Layer.rename Function.Embedding.inr) := by rfl
  have hp : (parallel p q).map (Layer.rename (Equiv.refl (A ⊕ B)).toEmbedding) = parallel p q := by
    have hgate : ∀ g : Gate (A ⊕ B), g.rename (Equiv.refl (A ⊕ B)).toEmbedding = g := by
      intro g; cases g <;> simp [Gate.rename]
    have hlay : ∀ l : Layer (A ⊕ B), l.rename (Equiv.refl (A ⊕ B)).toEmbedding = l := by
      intro ⟨gs, hpw⟩; simp only [Layer.rename]; congr 1; exact List.map_id'' hgate gs
    exact List.map_id'' hlay (parallel p q)
  rwa [hl, hr, hp] at h2

/-- Reverse-order serial execution along an embedding `e : A ⊕ B ↪ W` matches `(parallel p q).map e`. -/
theorem serial_rename_comm_eq_parallel_rename {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ↪ W) (p : Program A) (q : Program B) (ψ : Ket W) :
    run (q.map (Layer.rename (Function.Embedding.inr.trans e)) ++
         p.map (Layer.rename (Function.Embedding.inl.trans e))) ψ =
      run ((parallel p q).map (Layer.rename e)) ψ := by
  have h1 : (q.map (Layer.rename Function.Embedding.inr) ++
      p.map (Layer.rename Function.Embedding.inl)).map (Layer.rename e) =
      q.map (Layer.rename (Function.Embedding.inr.trans e)) ++
        p.map (Layer.rename (Function.Embedding.inl.trans e)) := by
    rw [List.map_append, Manuscript.Pair.map_rename_rename, Manuscript.Pair.map_rename_rename]
  rw [← h1]
  apply run_eq_rename e
  intro φ
  have h2 := serial_comm_eq_parallel (Equiv.refl (A ⊕ B)) p q φ
  have hl : (p.map (Layer.rename (Function.Embedding.inl.trans (Equiv.refl (A ⊕ B)).toEmbedding))) =
      p.map (Layer.rename Function.Embedding.inl) := by rfl
  have hr : (q.map (Layer.rename (Function.Embedding.inr.trans (Equiv.refl (A ⊕ B)).toEmbedding))) =
      q.map (Layer.rename Function.Embedding.inr) := by rfl
  have hp : (parallel p q).map (Layer.rename (Equiv.refl (A ⊕ B)).toEmbedding) = parallel p q := by
    have hgate : ∀ g : Gate (A ⊕ B), g.rename (Equiv.refl (A ⊕ B)).toEmbedding = g := by
      intro g; cases g <;> simp [Gate.rename]
    have hlay : ∀ l : Layer (A ⊕ B), l.rename (Equiv.refl (A ⊕ B)).toEmbedding = l := by
      intro ⟨gs, hpw⟩; simp only [Layer.rename]; congr 1; exact List.map_id'' hgate gs
    exact List.map_id'' hlay (parallel p q)
  rwa [hl, hr, hp] at h2

/-- Renaming a program along an equivalence `e : A ≃ B` transports `run` by `relabel e`. -/
theorem rename_equiv_run {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (p : Program A) (ψ : Ket B) :
    run (p.map (Layer.rename e.toEmbedding)) ψ = relabel e (run p (relabel e.symm ψ)) := by
  have hback : relabel e (relabel e.symm ψ) = ψ := by
    funext x; simp [relabel, Function.comp_def]
  conv_lhs => rw [← hback]
  exact rename_run e p (relabel e.symm ψ)

/-- `parallel p []` equals `p.map (Layer.rename Function.Embedding.inl)`. -/
theorem parallel_nil_eq_rename_inl {A B : Type} [DecidableEq A] [DecidableEq B] (p : Program A) :
    parallel p ([] : Program B) = p.map (Layer.rename Function.Embedding.inl) := by
  exact Manuscript.Pair.parallel_nil_eq p

/-- Semantic equivalence of `maskRoutedProgram` components lifts to full `maskRoutedProgram`. -/
theorem maskRoutedProgram_run_congr {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (add1 add2 : Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (odd1 odd2 : Program (Words n))
    (prep1 prep2 unmask1 unmask2 : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (mid1 mid2 : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (hadd : ∀ ψ, run add1 ψ = run add2 ψ)
    (hodd : ∀ ψ, run odd1 ψ = run odd2 ψ)
    (hprep : ∀ ψ, run prep1 ψ = run prep2 ψ)
    (hunm : ∀ ψ, run unmask1 ψ = run unmask2 ψ)
    (hmid : ∀ ψ, run mid1 ψ = run mid2 ψ) :
    ∀ ψ, run (maskRoutedProgram add1 odd1 prep1 unmask1 mid1) ψ =
      run (maskRoutedProgram add2 odd2 prep2 unmask2 mid2) ψ := by
  intro ψ
  unfold maskRoutedProgram maskEstimatorWithFourier
  simp only [run_append]
  have hoddInv := run_eq_imp_compact_eq odd1 odd2 hodd
  have h1 := hadd ψ
  have h2 := run_eq_rename (maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D) odd1 odd2 hodd
  have h3 := run_eq_rename (maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D)
    (Inverse.compact odd1) (Inverse.compact odd2) hoddInv
  have hcentral : ∀ φ,
      run (parallel (Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) prep1 ++
        parallel (parallel mid1 ([] : Program (Fin n))) ([] : Program (F ⊕ U)) ++
        Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) unmask1) ([] : Program D)) φ =
      run (parallel (Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) prep2 ++
        parallel (parallel mid2 ([] : Program (Fin n))) ([] : Program (F ⊕ U)) ++
        Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) unmask2) ([] : Program D)) φ := by
    have hpar_eq {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (p1 p2 : Program I) (hp : ∀ χ, run p1 χ = run p2 χ) (φ : Ket (I ⊕ J)) :
        run (parallel p1 ([] : Program J)) φ = run (parallel p2 ([] : Program J)) φ := by
      funext w
      have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext u; cases u <;> rfl
      rw [← hw]
      change Spectator.slice (run (parallel p1 ([] : Program J)) φ) (w ∘ Sum.inr) (w ∘ Sum.inl) =
        Spectator.slice (run (parallel p2 ([] : Program J)) φ) (w ∘ Sum.inr) (w ∘ Sum.inl)
      rw [Spectator.parallel_slice, Spectator.parallel_slice, hp]
    apply hpar_eq
    intro φ
    simp only [run_append]
    rw [Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg_eq,
      Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg_eq]
    rw [run_eq_rename _ prep1 prep2 hprep φ,
      hpar_eq _ _ (hpar_eq mid1 mid2 hmid),
      run_eq_rename _ unmask1 unmask2 hunm]
  simp only [Manuscript.Pair.placeProg_eq] at hcentral ⊢
  rw [h1, h2, hcentral, h3]

/-! ## Section 2: Sign lemmas for `inPlaceAddInv` and `inPlaceSubInv` on arbitrary `wordCharacter` -/

/-- Phase kickback of `inPlaceAddInv n` on any `wordCharacter n scale z`: shifts by `-z * e`. -/
theorem inPlaceAddInv_character_phase (n : ℕ) (scale : ℂ) (z : ZMod (2 ^ n)) (e b : Fin n → Bool) :
    wordCharacter n scale z (fun j : Fin n =>
      inPlaceAddInv n (fun q : Fin (2 * n) =>
        if h : q.val < n then e ⟨q.val, h⟩ else b ⟨q.val - n, by omega⟩) ⟨n + j.val, by omega⟩) =
      ZMod.stdAddChar (-z * wordResidue (wordValue e)) * wordCharacter n scale z b := by
  let x : Fin (2 * n) → Bool := fun q => if h : q.val < n then e ⟨q.val, h⟩ else b ⟨q.val - n, by omega⟩
  have hx_inl : (x ∘ wordsEquiv n) ∘ Sum.inl = e := by
    funext j; simp only [Function.comp_apply, x, wordsEquiv_inl_val, j.isLt, ↓reduceDIte]
  have hx_inr : (x ∘ wordsEquiv n) ∘ Sum.inr = b := by
    funext j
    simp only [Function.comp_apply, x, wordsEquiv_inr_val, show ¬ (n + j.val < n) by omega, ↓reduceDIte]
    exact congrArg b (Fin.ext (by dsimp; omega))
  have hsub := inPlaceAddInv_eq_subtraction n x
  have hfn : (fun j : Fin n => inPlaceAddInv n x ⟨n + j.val, by omega⟩) =
      Exact.SubtractionWrite.subtraction (x ∘ wordsEquiv n) ∘ Sum.inr := by
    funext j
    have h1 := congrFun hsub (.inr j)
    dsimp only [Function.comp_apply] at h1 ⊢
    rw [← h1]
    exact congrArg (inPlaceAddInv n x) (Fin.ext (wordsEquiv_inr_val n j).symm)
  rw [hfn]
  have henc : Exact.SubtractionPreparation.encode (wordValue e) (wordValue b) = x ∘ wordsEquiv n := by
    funext u; rcases u with j | j
    · change wordEquiv n ((wordEquiv n).symm e) j = _
      rw [(wordEquiv n).apply_symm_apply e]; exact (congrFun hx_inl j).symm
    · change wordEquiv n ((wordEquiv n).symm b) j = _
      rw [(wordEquiv n).apply_symm_apply b]; exact (congrFun hx_inr j).symm
  rw [← henc, Exact.SubtractionWrite.subtraction_correct]
  change wordCharacter n scale z (wordEquiv n (wordValue b - wordValue e)) = _
  simp only [wordCharacter, maskedCharacter, wordValue, Equiv.symm_apply_apply, wordResidue_sub]
  have hchar : ZMod.stdAddChar (z * (wordResidue ((wordEquiv n).symm b) -
        wordResidue ((wordEquiv n).symm e))) =
      ZMod.stdAddChar (-z * wordResidue ((wordEquiv n).symm e)) *
        ZMod.stdAddChar (z * wordResidue ((wordEquiv n).symm b)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hchar]; ring

/-- Phase kickback of `inPlaceSubInv n` on any `wordCharacter n scale z`: shifts by `+z * e`. -/
theorem inPlaceSubInv_character_phase (n : ℕ) (scale : ℂ) (z : ZMod (2 ^ n)) (e b : Fin n → Bool) :
    wordCharacter n scale z (fun j : Fin n =>
      inPlaceSubInv n (fun q : Fin (2 * n) =>
        if h : q.val < n then e ⟨q.val, h⟩ else b ⟨q.val - n, by omega⟩) ⟨n + j.val, by omega⟩) =
      ZMod.stdAddChar (z * wordResidue (wordValue e)) * wordCharacter n scale z b := by
  have heq : (fun j : Fin n =>
      inPlaceSubInv n (fun q : Fin (2 * n) =>
        if h : q.val < n then e ⟨q.val, h⟩ else b ⟨q.val - n, by omega⟩) ⟨n + j.val, by omega⟩) =
      wordEquiv n (wordValue b + wordValue e) := by
    funext j
    rw [wordEquiv_apply_testBit, BitVec.toNat_add, Nat.testBit_mod_two_pow,
      decide_eq_true j.isLt, Bool.true_and]
    unfold inPlaceSubInv
    rw [ite_eq_left (by dsimp; omega), show n + j.val - n = j.val by omega]
    apply congrArg (fun v : ℕ => v.testBit j.val)
    apply congrArg₂ (· + ·)
    · have hfn : (fun r : Fin n => if h : n + r.val < n then e ⟨n + r.val, h⟩ else b ⟨n + r.val - n, by omega⟩) = b := by
        funext r; rw [dite_eq_right (by omega)]; exact congrArg b (Fin.ext (by dsimp; omega))
      rw [hfn, wordVal_eq_wordValue_toNat]
    · have hfn : (fun r : Fin n => if h : r.val < n then e ⟨r.val, h⟩ else b ⟨r.val - n, by omega⟩) = e := by
        funext r; rw [dite_eq_left r.isLt]
      rw [hfn, wordVal_eq_wordValue_toNat]
  rw [heq]
  simp only [wordCharacter, maskedCharacter, wordValue, Equiv.symm_apply_apply, wordResidue_add]
  have hchar : ZMod.stdAddChar (z * (wordResidue ((wordEquiv n).symm b) +
        wordResidue ((wordEquiv n).symm e))) =
      ZMod.stdAddChar (z * wordResidue ((wordEquiv n).symm e)) *
        ZMod.stdAddChar (z * wordResidue ((wordEquiv n).symm b)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hchar]; ring

/-! ## Section 3: Generic exponent-phase sandwich (`prepare`, `unmask`, `batch1`, `batch2`) -/

/-- Named wire embedding for the exponent subcircuit in an exponent-phase sandwich. -/
def expPhaseEmbed1 {I R S : Type} (n : ℕ) :
    ((I ⊕ Fin n) ⊕ R) ↪ ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) where
  toFun
    | .inl x => .inl x
    | .inr r => .inr (.inl r)
  inj' := by rintro (x|r) (y|s) h <;> cases h <;> rfl

/-- Named wire embedding for the in-place adder/subtractor in an exponent-phase sandwich. -/
def expPhaseEmbed2 {I R S : Type} (n : ℕ) :
    (Words n ⊕ S) ↪ ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) where
  toFun
    | .inl (.inl i) => .inl (.inr i)
    | .inl (.inr i) => .inr (.inr (.inl i))
    | .inr s => .inr (.inr (.inr s))
  inj' := by rintro ((i|i)|s) ((j|j)|t) h <;> cases h <;> rfl

/-- Named wire embedding for the batch Hadamard bank in batch sample preparation. -/
def batchHadamardEmbed {R S : Type} (n L : ℕ) :
    Fin (L * n) ↪ ((MaskSamples n L ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) where
  toFun q := .inl (.inl (.inr (finProdFinEquiv.symm q)))
  inj' _ _ h := finProdFinEquiv.symm.injective (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))

/-- Named wire embeddings for the estimator middle (`batchReadout`, `pDec`, `pQuot`). -/
def estReadoutEmbed1 (n s : ℕ) (A R : Type) :
    Transcript n s ↪ MaskMiddleWire n s A R where
  toFun tr := .inl (.inl (.inl (.inl (.inl tr))))
  inj' _ _ h := by cases h; rfl

def estReadoutEmbed2 (n s : ℕ) (A R : Type) :
    Transcript n s ↪ MaskMiddleWire n s A R where
  toFun tr := .inl (.inl (.inr (.inl (.inl tr))))
  inj' _ _ h := by cases h; rfl

def estDecEmbed1 (n s : ℕ) (A R : Type) :
    MaskEstimatorWire n s A ↪ MaskMiddleWire n s A R where
  toFun u := .inl (.inl (.inl u))
  inj' _ _ h := by cases h; rfl

def estDecEmbed2 (n s : ℕ) (A R : Type) :
    MaskEstimatorWire n s A ↪ MaskMiddleWire n s A R where
  toFun u := .inl (.inl (.inr u))
  inj' _ _ h := by cases h; rfl

def estQuotEmbed (n s : ℕ) (A R : Type) :
    ((QuotientInput n ⊕ QuotientOutput n) ⊕ R) ↪ MaskMiddleWire n s A R where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl (.inl (.inl (.inr i))))
    | .inl (.inl (.inr i)) => .inl (.inl (.inr (.inl (.inr i))))
    | .inl (.inr o) => .inl (.inr o)
    | .inr r => .inr r
  inj' := by rintro (((i|i)|o)|r) (((j|j)|p)|s) h <;> cases h <;> rfl

/-- Named wire embeddings for the two batch preparations inside `MaskWiredCore`. -/
def middlePrepEmbed1 (n s : ℕ) (A R R₁ S₁ R₂ S₂ : Type) :
    (Transcript n s ⊕ MaskSampleSupport n R₁ S₁) ↪ MaskWiredCore n s A R R₁ S₁ R₂ S₂ where
  toFun
    | .inl tr => .inl (.inl (.inl (.inl (.inl (.inl tr)))))
    | .inr s1 => .inr (.inl s1)
  inj' := by rintro (tr|s1) (tr'|s1') h <;> cases h <;> rfl

def middlePrepEmbed2 (n s : ℕ) (A R R₁ S₁ R₂ S₂ : Type) :
    (Transcript n s ⊕ MaskSampleSupport n R₂ S₂) ↪ MaskWiredCore n s A R R₁ S₁ R₂ S₂ where
  toFun
    | .inl tr => .inl (.inl (.inl (.inr (.inl (.inl tr)))))
    | .inr s2 => .inr (.inr s2)
  inj' := by rintro (tr|s2) (tr'|s2') h <;> cases h <;> rfl

/-- Generic exponent-phase sandwich on `(I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))` built from a clean
XOR exponent circuit `pExp` (`|x, e⟩ ↦ |x, e ⊕ f x⟩`) and a clean in-place adder/subtractor
`pArith` (`inPlaceAddInv` if `reverse = false`, `inPlaceSubInv` if `reverse = true`). -/
theorem uniform_exponent_phase_sandwich {I R S : Type} [Fintype I] [Fintype R] [Fintype S]
    [DecidableEq I] [DecidableEq R] [DecidableEq S]
    (n : ℕ) (f : (I → Bool) → Fin n → Bool) (reverse : Bool)
    (pExp : Program ((I ⊕ Fin n) ⊕ R))
    (hpExp : ∀ φ : Ket (I ⊕ Fin n), run pExp (cleanInput φ) = cleanInput (φ ∘ writeMove f))
    (pArith : Program (Words n ⊕ S))
    (hpArith : ∀ φ : Ket (Words n), run pArith (cleanInput φ) =
      cleanInput (φ ∘ fun w =>
        (if reverse then inPlaceSubInv n else inPlaceAddInv n) (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n)) :
    let prog : Program ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
      pExp.map (Layer.rename (expPhaseEmbed1 (I := I) (R := R) (S := S) n)) ++
      pArith.map (Layer.rename (expPhaseEmbed2 (I := I) (R := R) (S := S) n)) ++
      pExp.map (Layer.rename (expPhaseEmbed1 (I := I) (R := R) (S := S) n))
    ∀ (scale : ℂ) (z : ZMod (2 ^ n)) (φ : Ket I),
      let resources := tensor (basis (fun _ : R => false)) (cleanInput (A := S) (wordCharacter n scale z))
      let embed (χ : Ket I) := tensor (cleanInput (A := Fin n) χ) resources
      run prog (embed φ) = embed (maskedExponentPhase n f (if reverse then z else -z) φ) := by
  intro prog scale z φ resources embed
  let eqExp : (((I ⊕ Fin n) ⊕ R) ⊕ (Fin n ⊕ S)) ≃ ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
    { toFun := fun u => match u with | .inl (.inl x) => .inl x | .inl (.inr r) => .inr (.inl r) | .inr y => .inr (.inr y)
      invFun := fun u => match u with | .inl x => .inl (.inl x) | .inr (.inl r) => .inl (.inr r) | .inr (.inr y) => .inr y
      left_inv := by rintro ((x|r)|y) <;> rfl
      right_inv := by rintro (x|(r|y)) <;> rfl }
  have heExp_eq : expPhaseEmbed1 (I := I) (R := R) (S := S) n = Function.Embedding.inl.trans eqExp.toEmbedding := by
    ext u; rcases u with x | r <;> rfl
  let eqArith : ((Words n ⊕ S) ⊕ (I ⊕ R)) ≃ ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
    { toFun := fun u => match u with
        | .inl (.inl (.inl i)) => .inl (.inr i)
        | .inl (.inl (.inr i)) => .inr (.inr (.inl i))
        | .inl (.inr s) => .inr (.inr (.inr s))
        | .inr (.inl i) => .inl (.inl i)
        | .inr (.inr r) => .inr (.inl r)
      invFun := fun u => match u with
        | .inl (.inl i) => .inr (.inl i)
        | .inl (.inr i) => .inl (.inl (.inl i))
        | .inr (.inl r) => .inr (.inr r)
        | .inr (.inr (.inl i)) => .inl (.inl (.inr i))
        | .inr (.inr (.inr s)) => .inl (.inr s)
      left_inv := by rintro (((i|i)|s)|(i|r)) <;> rfl
      right_inv := by rintro ((i|i)|(r|(i|s))) <;> rfl }
  have heArith_eq : expPhaseEmbed2 (I := I) (R := R) (S := S) n = Function.Embedding.inl.trans eqArith.toEmbedding := by
    ext u; rcases u with ((i | i) | s) <;> rfl
  have hExp_step (χ : Ket (I ⊕ Fin n)) :
      run (pExp.map (Layer.rename (expPhaseEmbed1 (I := I) (R := R) (S := S) n)))
        (relabel eqExp (tensor (cleanInput (A := R) χ) (cleanInput (A := S) (wordCharacter n scale z)))) =
      relabel eqExp (tensor (cleanInput (A := R) (χ ∘ writeMove f)) (cleanInput (A := S) (wordCharacter n scale z))) := by
    rw [heExp_eq, rename_left_tensor_run, hpExp]
  have hembed_eq (χ : Ket I) :
      embed χ = relabel eqExp (tensor (cleanInput (A := R) (cleanInput (A := Fin n) χ))
        (cleanInput (A := S) (wordCharacter n scale z))) := by
    funext w
    simp only [embed, resources, relabel, tensor, cleanInput, basis, Function.comp_def, eqExp, Equiv.coe_fn_mk]
    have hR : (∀ r : R, w (.inr (.inl r)) = false) ↔ (fun r : R => w (.inr (.inl r))) = fun _ => false :=
      ⟨funext, fun h r => congrFun h r⟩
    by_cases h1 : ∀ j : Fin n, w (.inl (.inr j)) = false <;>
      by_cases h2 : ∀ r : R, w (.inr (.inl r)) = false <;>
      by_cases h3 : ∀ s : S, w (.inr (.inr (.inr s))) = false <;>
      simp [h1, h2, h3, ← hR] <;> ring
  dsimp only [prog]
  rw [run_append, run_append, hembed_eq φ, hExp_step]
  let mid1 : Ket ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
    relabel eqExp (tensor (cleanInput (A := R) (cleanInput (A := Fin n) φ ∘ writeMove f))
      (cleanInput (A := S) (wordCharacter n scale z)))
  let mid2 : Ket ((I ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
    relabel eqExp (tensor (cleanInput (A := R) (cleanInput (A := Fin n)
      (maskedExponentPhase n f (if reverse then z else -z) φ) ∘ writeMove f))
      (cleanInput (A := S) (wordCharacter n scale z)))
  have hArith_step : run (pArith.map (Layer.rename (expPhaseEmbed2 (I := I) (R := R) (S := S) n))) mid1 = mid2 := by
    have hsum_gen (ψ : Ket I) :
        relabel eqExp (tensor (cleanInput (A := R) (cleanInput (A := Fin n) ψ ∘ writeMove f))
          (cleanInput (A := S) (wordCharacter n scale z))) =
        ∑ x : I → Bool, ψ x •
          relabel eqArith (tensor (cleanInput (A := S) (tensor (basis (f x)) (wordCharacter n scale z)))
            (tensor (basis x) (basis (fun _ : R => false)))) := by
      funext w
      simp only [relabel, tensor, cleanInput, basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def, writeMove, eqExp, eqArith, Equiv.coe_fn_mk]
      rw [Finset.sum_eq_single (fun i => w (.inl (.inl i)))]
      · have hR : (∀ r : R, w (.inr (.inl r)) = false) ↔ (fun r : R => w (.inr (.inl r))) = fun _ => false :=
          ⟨funext, fun h r => congrFun h r⟩
        have hF : (∀ x : Fin n, w (.inl (.inr x)) = f (fun i => w (.inl (.inl i))) x) ↔
            (fun j : Fin n => w (.inl (.inr j))) = f (fun i => w (.inl (.inl i))) :=
          ⟨funext, fun h j => congrFun h j⟩
        by_cases h1 : ∀ r : R, w (.inr (.inl r)) = false <;>
          by_cases h2 : ∀ s : S, w (.inr (.inr (.inr s))) = false <;>
          by_cases h3 : (fun j : Fin n => w (.inl (.inr j))) = f (fun i => w (.inl (.inl i))) <;>
          simp [h1, h2, h3, ← hR, hF] <;> ring
      · intro x _ hx
        have hne : (fun i : I => w (.inl (.inl i))) ≠ x := hx.symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum1 : mid1 = ∑ x : I → Bool, φ x •
        relabel eqArith (tensor (cleanInput (A := S) (tensor (basis (f x)) (wordCharacter n scale z)))
          (tensor (basis x) (basis (fun _ : R => false)))) := hsum_gen φ
    have hsum2 : mid2 = ∑ x : I → Bool,
        (maskedExponentPhase n f (if reverse then z else -z) φ x) •
        relabel eqArith (tensor (cleanInput (A := S) (tensor (basis (f x)) (wordCharacter n scale z)))
          (tensor (basis x) (basis (fun _ : R => false)))) :=
      hsum_gen (maskedExponentPhase n f (if reverse then z else -z) φ)
    rw [hsum1, hsum2, ← linearRun_apply, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, linearRun_apply, heArith_eq, rename_left_tensor_run, hpArith]
    have hlocal :
        ((tensor (basis (f x)) (wordCharacter n scale z)) ∘ fun w =>
          (if reverse then inPlaceSubInv n else inPlaceAddInv n) (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n) =
        ZMod.stdAddChar ((if reverse then z else -z) * wordResidue (wordValue (f x))) •
          tensor (basis (f x)) (wordCharacter n scale z) := by
      funext u
      simp only [Function.comp_apply, tensor, Pi.smul_apply, smul_eq_mul]
      have hleft : (fun j : Fin n =>
          (if reverse then inPlaceSubInv n else inPlaceAddInv n) (u ∘ (wordsEquiv n).symm)
            (wordsEquiv n (.inl j))) = u ∘ Sum.inl := by
        funext j
        cases reverse <;> simp [inPlaceSubInv, inPlaceAddInv, wordsEquiv_inl_val, show ¬ (n ≤ j.val) by omega]
      have harg : (u ∘ (wordsEquiv n).symm) =
          fun q : Fin (2 * n) => if h : q.val < n then u (.inl ⟨q.val, h⟩) else u (.inr ⟨q.val - n, by omega⟩) := by
        funext q
        by_cases hq : q.val < n
        · rw [dite_eq_left hq]
          have h1 : (wordsEquiv n).symm q = .inl ⟨q.val, hq⟩ := by
            apply (wordsEquiv n).injective; rw [(wordsEquiv n).apply_symm_apply]
            exact Fin.ext (by rw [wordsEquiv_inl_val])
          exact congrArg u h1
        · rw [dite_eq_right hq]
          have h1 : (wordsEquiv n).symm q = .inr ⟨q.val - n, by omega⟩ := by
            apply (wordsEquiv n).injective; rw [(wordsEquiv n).apply_symm_apply]
            exact Fin.ext (by rw [wordsEquiv_inr_val]; dsimp; omega)
          exact congrArg u h1
      have hright : (fun j : Fin n =>
          (if reverse then inPlaceSubInv n else inPlaceAddInv n) (u ∘ (wordsEquiv n).symm)
            (wordsEquiv n (.inr j))) =
          fun j : Fin n => (if reverse then inPlaceSubInv n else inPlaceAddInv n)
            (fun q : Fin (2 * n) => if h : q.val < n then u (.inl ⟨q.val, h⟩) else u (.inr ⟨q.val - n, by omega⟩))
            ⟨n + j.val, by omega⟩ := by
        funext j; rw [harg]
        exact congrArg (fun q' : Fin (2 * n) => (if reverse then inPlaceSubInv n else inPlaceAddInv n)
          (fun q : Fin (2 * n) => if h : q.val < n then u (.inl ⟨q.val, h⟩) else u (.inr ⟨q.val - n, by omega⟩)) q')
          (Fin.ext (show (wordsEquiv n (.inr j)).val = (⟨n + j.val, by omega⟩ : Fin (2 * n)).val from
            wordsEquiv_inr_val n j))
      change basis (f x) (fun j => (if reverse then inPlaceSubInv n else inPlaceAddInv n) (u ∘ (wordsEquiv n).symm)
          (wordsEquiv n (.inl j))) *
        wordCharacter n scale z (fun j => (if reverse then inPlaceSubInv n else inPlaceAddInv n) (u ∘ (wordsEquiv n).symm)
          (wordsEquiv n (.inr j))) = _
      rw [hleft, hright]
      by_cases hu : u ∘ Sum.inl = f x
      · rw [hu]; simp only [basis, ↓reduceIte, one_mul]
        cases reverse
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := inPlaceAddInv_character_phase n scale z (f x) (u ∘ Sum.inr)
          simpa only [← hu, Function.comp_apply] using h1
        · simp only [↓reduceIte]
          have h1 := inPlaceSubInv_character_phase n scale z (f x) (u ∘ Sum.inr)
          simpa only [← hu, Function.comp_apply] using h1
      · simp [basis, hu]
    rw [hlocal]
    funext w
    simp only [relabel, tensor, cleanInput, maskedExponentPhase, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    split_ifs <;> ring
  rw [hArith_step, hExp_step]
  have hinv : (cleanInput (A := Fin n) (maskedExponentPhase n f (if reverse then z else -z) φ) ∘
      writeMove f) ∘ writeMove f =
      cleanInput (A := Fin n) (maskedExponentPhase n f (if reverse then z else -z) φ) := by
    funext u; dsimp only [Function.comp_apply]
    congr 1; funext j; rcases j with j | j
    · rfl
    · simp [writeMove, Bool.xor_assoc]
  rw [hinv, ← hembed_eq]

/-! ## Section 4: Uniform estimator full overlap (`est1 ++ est2 ++ quot ++ est2⁻¹ ++ est1⁻¹`) -/

/-- Exact overlap of our serial uniform estimator
`(ro1 ++ dec1) ++ (ro2 ++ dec2) ++ quot ++ (dec2 ++ ro2⁻¹) ++ (dec1 ++ ro1⁻¹)`,
which uses `batchReadout` (depth 3) and avoids `Inverse.compact` on `dec` by exploiting `dec`'s
involutivity on clean scratch. -/
theorem uniform_estimator_full_weight (k s : ℕ)
    {A R : Type} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (pDec : Program (MaskEstimatorWire (k + 2) s A))
    (hpDec : ∀ φ : Ket (Transcript (k + 2) s ⊕ Fin (k + 2)),
      run pDec (cleanInput φ) = cleanInput (φ ∘ writeMove (maskEstimatorDecode (k + 2) s)))
    (pQuot : Program ((QuotientInput (k + 2) ⊕ QuotientOutput (k + 2)) ⊕ R))
    (hpQuot : ∀ φ : Ket (QuotientInput (k + 2) ⊕ QuotientOutput (k + 2)),
      run pQuot (cleanInput φ) = cleanInput (φ ∘ writeMove (guardedMaskQuotient (k + 2)))) :
    let n := k + 2
    let pRO1 := (batchReadout n s).map (Layer.rename (estReadoutEmbed1 n s A R))
    let pRO2 := (batchReadout n s).map (Layer.rename (estReadoutEmbed2 n s A R))
    let pRO1Inv := (Inverse.compact (batchReadout n s)).map (Layer.rename (estReadoutEmbed1 n s A R))
    let pRO2Inv := (Inverse.compact (batchReadout n s)).map (Layer.rename (estReadoutEmbed2 n s A R))
    let pDec1 := pDec.map (Layer.rename (estDecEmbed1 n s A R))
    let pDec2 := pDec.map (Layer.rename (estDecEmbed2 n s A R))
    let q : Program (MaskMiddleWire n s A R) :=
      (pRO1 ++ pDec1) ++ (pRO2 ++ pDec2) ++
        pQuot.map (Layer.rename (estQuotEmbed n s A R)) ++
      (pDec2 ++ pRO2Inv) ++ (pDec1 ++ pRO1Inv)
    ∀ (a : (ZMod (4 * 2 ^ k))ˣ) (z : Fin n → Bool),
      let r := maskModulusLayout k (wordResidue (wordValue z))
      let ψ := tensor (maskEstimatorInit n s (a : ZMod (4 * 2 ^ k)).val A)
        (maskEstimatorInit n s ((a : ZMod (4 * 2 ^ k)) * r).val A)
      let input := cleanInput (A := R) (tensor ψ (basis (Sum.elim z (fun _ : Unit => false))))
      let test := cleanInput (A := R) (tensor ψ (basis (fun _ : QuotientOutput n => false)))
      ⟪(WithLp.toLp 2 test : Exact.ObliviousAA.RegisterKet (MaskMiddleWire n s A R)),
        Manuscript.nativeIsometry q (WithLp.toLp 2 input)⟫_ℂ =
      ↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
        fourierEstimatorWeight k s (a : ZMod (4 * 2 ^ k)) (b : ZMod (4 * 2 ^ k)) *
        fourierEstimatorWeight k s ((a : ZMod (4 * 2 ^ k)) * r) ((b : ZMod (4 * 2 ^ k)) * r)) := by
  intro n pRO1 pRO2 pRO1Inv pRO2Inv pDec1 pDec2 q a z r ψ input test
  let W := MaskEstimatorWire n s A ⊕ MaskEstimatorWire n s A
  let O := QuotientOutput n
  let pRO : Program (MaskEstimatorWire n s A) :=
    parallel (parallel (batchReadout n s) ([] : Program (Fin n))) ([] : Program A)
  let pROInv : Program (MaskEstimatorWire n s A) :=
    parallel (parallel (Inverse.compact (batchReadout n s)) ([] : Program (Fin n))) ([] : Program A)
  let pEst : Program (MaskEstimatorWire n s A) := pRO ++ pDec
  let pEstInv : Program (MaskEstimatorWire n s A) := pDec ++ pROInv
  let pc : Program W := parallel pEst pEst
  let pcInv : Program W := parallel pEstInv pEstInv
  let ports := maskEstimatorPorts n s A
  let eW : W ↪ MaskMiddleWire n s A R := ⟨fun u => .inl (.inl u), fun _ _ h => by cases h; rfl⟩
  have hD1 : Function.Embedding.inl.trans eW = estDecEmbed1 n s A R := by ext u; rfl
  have hD2 : Function.Embedding.inr.trans eW = estDecEmbed2 n s A R := by ext u; rfl
  have hpRO_rename (e : MaskEstimatorWire n s A ↪ MaskMiddleWire n s A R) (p : Program (Transcript n s)) :
      (parallel (parallel p ([] : Program (Fin n))) ([] : Program A)).map (Layer.rename e) =
        p.map (Layer.rename ((Function.Embedding.inl.trans Function.Embedding.inl).trans e)) := by
    rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename,
      Manuscript.Pair.map_rename_rename]
    rfl
  have hEst1 : pEst.map (Layer.rename (estDecEmbed1 n s A R)) = pRO1 ++ pDec1 := by
    dsimp only [pEst, pRO, pRO1, pDec1]; rw [List.map_append, hpRO_rename]; rfl
  have hEst2 : pEst.map (Layer.rename (estDecEmbed2 n s A R)) = pRO2 ++ pDec2 := by
    dsimp only [pEst, pRO, pRO2, pDec2]; rw [List.map_append, hpRO_rename]; rfl
  have hEstInv1 : pEstInv.map (Layer.rename (estDecEmbed1 n s A R)) = pDec1 ++ pRO1Inv := by
    dsimp only [pEstInv, pROInv, pRO1Inv, pDec1]; rw [List.map_append, hpRO_rename]; rfl
  have hEstInv2 : pEstInv.map (Layer.rename (estDecEmbed2 n s A R)) = pDec2 ++ pRO2Inv := by
    dsimp only [pEstInv, pROInv, pRO2Inv, pDec2]; rw [List.map_append, hpRO_rename]; rfl
  have hpre_eq (χ : Ket (MaskMiddleWire n s A R)) :
      run ((pRO1 ++ pDec1) ++ (pRO2 ++ pDec2)) χ =
        run (parallel (parallel pc ([] : Program O)) ([] : Program R)) χ := by
    have h1 := serial_rename_eq_parallel_rename eW pEst pEst χ
    rw [hD1, hD2, hEst1, hEst2] at h1
    have h2 : parallel (parallel pc ([] : Program O)) ([] : Program R) = pc.map (Layer.rename eW) := by
      rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename]
      rfl
    simpa only [h2] using h1
  have hpost_eq (χ : Ket (MaskMiddleWire n s A R)) :
      run ((pDec2 ++ pRO2Inv) ++ (pDec1 ++ pRO1Inv)) χ =
        run (parallel (parallel pcInv ([] : Program O)) ([] : Program R)) χ := by
    have h1 := serial_rename_comm_eq_parallel_rename eW pEstInv pEstInv χ
    rw [hD1, hD2, hEstInv1, hEstInv2] at h1
    have h2 : parallel (parallel pcInv ([] : Program O)) ([] : Program R) = pcInv.map (Layer.rename eW) := by
      rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename]
      rfl
    simpa only [h2] using h1
  -- Action of `pQuot.map (Layer.rename (estQuotEmbed n s A R))` on `cleanInput (A := R) φ`
  let Rest := (Transcript n s ⊕ A) ⊕ (Transcript n s ⊕ A)
  let eqQ : (((QuotientInput n ⊕ O) ⊕ R) ⊕ Rest) ≃ MaskMiddleWire n s A R :=
    { toFun := fun u => match u with
        | .inl (.inl (.inl (.inl i))) => .inl (.inl (.inl (.inl (.inr i))))
        | .inl (.inl (.inl (.inr i))) => .inl (.inl (.inr (.inl (.inr i))))
        | .inl (.inl (.inr o)) => .inl (.inr o)
        | .inl (.inr r') => .inr r'
        | .inr (.inl (.inl tr)) => .inl (.inl (.inl (.inl (.inl tr))))
        | .inr (.inl (.inr a')) => .inl (.inl (.inl (.inr a')))
        | .inr (.inr (.inl tr)) => .inl (.inl (.inr (.inl (.inl tr))))
        | .inr (.inr (.inr a')) => .inl (.inl (.inr (.inr a')))
      invFun := fun u => match u with
        | .inl (.inl (.inl (.inl (.inl tr)))) => .inr (.inl (.inl tr))
        | .inl (.inl (.inl (.inl (.inr i)))) => .inl (.inl (.inl (.inl i)))
        | .inl (.inl (.inl (.inr a'))) => .inr (.inl (.inr a'))
        | .inl (.inl (.inr (.inl (.inl tr)))) => .inr (.inr (.inl tr))
        | .inl (.inl (.inr (.inl (.inr i)))) => .inl (.inl (.inl (.inr i)))
        | .inl (.inl (.inr (.inr a'))) => .inr (.inr (.inr a'))
        | .inl (.inr o) => .inl (.inl (.inr o))
        | .inr r' => .inl (.inr r')
      left_inv := by rintro ((((i|i)|o)|r')|((tr|a')|(tr|a'))) <;> rfl
      right_inv := by rintro (((((tr|i)|a')|((tr|i)|a'))|o)|r') <;> rfl }
  have heQ_eq : estQuotEmbed n s A R = Function.Embedding.inl.trans eqQ.toEmbedding := by
    ext u; rcases u with (((i | i) | o) | r') <;> rfl
  let G (u : W ⊕ O → Bool) : W ⊕ O → Bool := fun w =>
    match w with
    | .inl x => u (.inl x)
    | .inr o => xor (u (.inr o)) (guardedMaskQuotient n (u ∘ Sum.inl ∘ ports) o)
  have hQuot_act (φ : Ket (W ⊕ O)) :
      run (pQuot.map (Layer.rename (estQuotEmbed n s A R))) (cleanInput (A := R) φ) = cleanInput (A := R) (φ ∘ G) := by
    have hsplit : cleanInput (A := R) φ = ∑ y : Rest → Bool,
        relabel eqQ (tensor (cleanInput (A := R) (fun qin =>
          φ (fun w => match w with
            | .inl (.inl (.inl (.inl tr))) => y (.inl (.inl tr))
            | .inl (.inl (.inl (.inr i))) => qin (.inl (.inl i))
            | .inl (.inl (.inr a')) => y (.inl (.inr a'))
            | .inl (.inr (.inl (.inl tr))) => y (.inr (.inl tr))
            | .inl (.inr (.inl (.inr i))) => qin (.inl (.inr i))
            | .inl (.inr (.inr a')) => y (.inr (.inr a'))
            | .inr o => qin (.inr o))))
          (basis y)) := by
      funext w
      simp only [cleanInput, relabel, tensor, basis, Finset.sum_apply, Function.comp_apply]
      rw [Finset.sum_eq_single (fun u : Rest => w (eqQ (.inr u)))]
      · have hself : (w ∘ eqQ) ∘ Sum.inr = fun u : Rest => w (eqQ (.inr u)) := rfl
        rw [hself, ite_eq_left rfl, mul_one]
        by_cases hR : ∀ r' : R, w (.inr r') = false
        · have hR' : ∀ r' : R, w (eqQ (.inl (.inr r'))) = false := hR
          rw [ite_eq_left hR, ite_eq_left hR']
          apply congrArg φ; funext u
          rcases u with (((tr | i) | a') | ((tr | i) | a')) | o <;> rfl
        · have hR' : ¬ ∀ r' : R, w (eqQ (.inl (.inr r'))) = false := hR
          rw [ite_eq_right hR, ite_eq_right hR']
      · intro y _ hy
        have hne : (w ∘ eqQ) ∘ Sum.inr ≠ y := hy.symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit, ← linearRun_apply, map_sum]
    funext w
    simp only [Finset.sum_apply, linearRun_apply]
    have hterm (y : Rest → Bool) :
        run (pQuot.map (Layer.rename (estQuotEmbed n s A R)))
          (relabel eqQ (tensor (cleanInput (A := R) (fun qin =>
            φ (fun u => match u with
              | .inl (.inl (.inl (.inl tr))) => y (.inl (.inl tr))
              | .inl (.inl (.inl (.inr i))) => qin (.inl (.inl i))
              | .inl (.inl (.inr a')) => y (.inl (.inr a'))
              | .inl (.inr (.inl (.inl tr))) => y (.inr (.inl tr))
              | .inl (.inr (.inl (.inr i))) => qin (.inl (.inr i))
              | .inl (.inr (.inr a')) => y (.inr (.inr a'))
              | .inr o => qin (.inr o)))) (basis y))) w =
        if (fun u : Rest => w (eqQ (.inr u))) = y then cleanInput (A := R) (φ ∘ G) w else 0 := by
      rw [heQ_eq, rename_left_tensor_run, hpQuot]
      simp only [relabel, tensor, cleanInput, basis, Function.comp_apply]
      have hself : (w ∘ eqQ) ∘ Sum.inr = fun u : Rest => w (eqQ (.inr u)) := rfl
      rw [hself]
      by_cases hy : (fun u : Rest => w (eqQ (.inr u))) = y
      · rw [ite_eq_left hy, ite_eq_left hy, mul_one]
        by_cases hR : ∀ r' : R, w (.inr r') = false
        · have hR' : ∀ r' : R, w (eqQ (.inl (.inr r'))) = false := hR
          rw [ite_eq_left hR', ite_eq_left hR]
          apply congrArg φ; funext u
          rcases u with (((tr | i) | a') | ((tr | i) | a')) | o
          · exact (congrFun hy (.inl (.inl tr))).symm
          · rfl
          · exact (congrFun hy (.inl (.inr a'))).symm
          · exact (congrFun hy (.inr (.inl tr))).symm
          · rfl
          · exact (congrFun hy (.inr (.inr a'))).symm
          · simp only [G, writeMove, eqQ, ports, maskEstimatorPorts, Function.comp_def, Equiv.coe_fn_mk]
            congr 1
        · have hR' : ¬ ∀ r' : R, w (eqQ (.inl (.inr r'))) = false := hR
          rw [ite_eq_right hR', ite_eq_right hR]
      · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  -- On any ket clean on `A ⊕ A`, `run pcInv = run (Inverse.compact pc)`!
  have hro_inv (z : Ket (MaskEstimatorWire n s A)) : run pRO (run pROInv z) = z := by
    have h1 : pRO = (batchReadout n s).map (Layer.rename (Function.Embedding.inl.trans Function.Embedding.inl)) := by
      dsimp only [pRO]; rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename]
    have h2 : pROInv = (Inverse.compact (batchReadout n s)).map
        (Layer.rename (Function.Embedding.inl.trans Function.Embedding.inl)) := by
      dsimp only [pROInv]; rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl, Manuscript.Pair.map_rename_rename]
    rw [h1, h2, ← run_append, ← List.map_append]
    have hid : ∀ φ : Ket (Transcript n s),
        run (Inverse.compact (batchReadout n s) ++ batchReadout n s) φ = run ([] : Program (Transcript n s)) φ := by
      intro φ; rw [run_append, compact_cancel_right, run_nil]
    rw [run_eq_rename _ _ [] hid, List.map_nil, run_nil]
  have hpc_clean_inv (ξ : Ket W)
      (hclean : ∀ w : W → Bool, (∃ a' : A, w (.inl (.inr a')) = true) ∨ (∃ a' : A, w (.inr (.inr a')) = true) → ξ w = 0) :
      run pcInv ξ = run (Inverse.compact pc) ξ := by
    have hsq : run pc (run pcInv ξ) = ξ := by
      let eqA : ((Transcript n s ⊕ Fin n) ⊕ (Transcript n s ⊕ Fin n)) ⊕ (A ⊕ A) ≃ W :=
        { toFun := fun u => match u with
            | .inl (.inl x) => .inl (.inl x)
            | .inl (.inr x) => .inr (.inl x)
            | .inr (.inl a') => .inl (.inr a')
            | .inr (.inr a') => .inr (.inr a')
          invFun := fun u => match u with
            | .inl (.inl x) => .inl (.inl x)
            | .inl (.inr a') => .inr (.inl a')
            | .inr (.inl x) => .inl (.inr x)
            | .inr (.inr a') => .inr (.inr a')
          left_inv := by rintro ((x|x)|(a'|a')) <;> rfl
          right_inv := by rintro ((x|a')|(x|a')) <;> rfl }
      have hξ_sum : ξ = ∑ x : ((Transcript n s ⊕ Fin n) ⊕ (Transcript n s ⊕ Fin n)) → Bool,
          ξ (Sum.elim x (fun _ : A ⊕ A => false) ∘ eqA.symm) •
            tensor (cleanInput (A := A) (basis (x ∘ Sum.inl))) (cleanInput (A := A) (basis (x ∘ Sum.inr))) := by
        funext w
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, cleanInput, basis, Function.comp_apply]
        by_cases ha : (∀ a' : A, w (.inl (.inr a')) = false) ∧ (∀ a' : A, w (.inr (.inr a')) = false)
        · rw [Finset.sum_eq_single (fun u => w (eqA (.inl u)))]
          · rw [ite_eq_left ha.1, ite_eq_left ha.2]
            have hl : (w ∘ Sum.inl) ∘ Sum.inl = (fun u => w (eqA (.inl u))) ∘ Sum.inl := rfl
            have hr : (w ∘ Sum.inr) ∘ Sum.inl = (fun u => w (eqA (.inl u))) ∘ Sum.inr := rfl
            rw [hl, hr, ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]
            apply congrArg ξ; funext u
            rcases u with (x | a') | (x | a')
            · rfl
            · exact ha.1 a'
            · rfl
            · exact ha.2 a'
          · intro x _ hx
            by_cases h1 : (w ∘ Sum.inl) ∘ Sum.inl = x ∘ Sum.inl
            · have h2 : (w ∘ Sum.inr) ∘ Sum.inl ≠ x ∘ Sum.inr := by
                intro h2; apply hx; funext u; rcases u with u | u
                · exact (congrFun h1 u).symm
                · exact (congrFun h2 u).symm
              simp [ha.1, ha.2, h1, h2]
            · simp [ha.1, ha.2, h1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hzero : ξ w = 0 := by
            apply hclean
            by_contra hno; push_neg at hno; apply ha
            refine ⟨fun a' => ?_, fun a' => ?_⟩
            · cases h : w (.inl (.inr a')) with | false => rfl | true => exact (hno.1 a' h).elim
            · cases h : w (.inr (.inr a')) with | false => rfl | true => exact (hno.2 a' h).elim
          rw [hzero]
          symm; apply Finset.sum_eq_zero; intro x _
          by_cases h1 : ∀ a' : A, w (.inl (.inr a')) = false
          · have h2 : ¬ ∀ a' : A, w (.inr (.inr a')) = false := fun h2 => ha ⟨h1, h2⟩
            simp [h2]
          · simp [h1]
      have hest_cancel (φ : Ket (Transcript n s ⊕ Fin n)) :
          run pEst (run pEstInv (cleanInput (A := A) φ)) = cleanInput (A := A) φ := by
        dsimp only [pEst, pEstInv]
        rw [run_append, run_append, hro_inv, hpDec, hpDec]
        have hinv : (φ ∘ writeMove (maskEstimatorDecode n s)) ∘ writeMove (maskEstimatorDecode n s) = φ := by
          funext u; dsimp only [Function.comp_apply]; congr 1
          funext j; rcases j with j | j
          · rfl
          · simp [writeMove, Bool.xor_assoc]
        rw [hinv]
      have hpc_term (x1 x2 : Transcript n s ⊕ Fin n → Bool) :
          run pc (run pcInv (tensor (cleanInput (A := A) (basis x1)) (cleanInput (A := A) (basis x2)))) =
            tensor (cleanInput (A := A) (basis x1)) (cleanInput (A := A) (basis x2)) := by
        dsimp only [pc, pcInv]
        rw [parallel_run, parallel_run, hest_cancel, hest_cancel]
      conv_lhs => rw [hξ_sum]
      conv_rhs => rw [hξ_sum]
      rw [← linearRun_apply, ← linearRun_apply, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [map_smul, map_smul, linearRun_apply, linearRun_apply, hpc_term]
    have h2 := congrArg (run (Inverse.compact pc)) hsq
    rw [Inverse.compact_cancel] at h2
    exact h2
  -- Evaluate `run pc ψ` using `batchReadout_action` + `hpDec`!
  have hest_init (u : ℕ) :
      run pEst (maskEstimatorInit n s u A) =
        maskDecodedState (A := A) (transcriptAmplitude n s u) (maskEstimatorDecode n s) := by
    dsimp only [pEst, pRO, maskEstimatorInit]
    rw [run_append, logical_action, parallel_run, run_nil, batchReadout_action, hpDec]
    rfl
  have hdec_pair : run pc ψ = tensor
      (maskDecodedState (A := A) (transcriptAmplitude n s (a : ZMod (4 * 2 ^ k)).val) (maskEstimatorDecode n s))
      (maskDecodedState (A := A) (transcriptAmplitude n s ((a : ZMod (4 * 2 ^ k)) * r).val) (maskEstimatorDecode n s)) := by
    dsimp only [pc, ψ]
    rw [parallel_run, hest_init, hest_init]
  let midClean : Ket W := fun y =>
    if maskAcceptsWords n (y ∘ ports) z then run pc ψ y else 0
  have hmidClean_clean : ∀ w : W → Bool,
      (∃ a' : A, w (.inl (.inr a')) = true) ∨ (∃ a' : A, w (.inr (.inr a')) = true) → midClean w = 0 := by
    intro w hw
    dsimp only [midClean]
    split_ifs
    · rw [hdec_pair]
      rcases hw with ⟨a', ha'⟩ | ⟨a', ha'⟩
      · simp [tensor, maskDecodedState, cleanInput, show ¬ ∀ a : A, w (.inl (.inr a)) = false from fun h => by rw [h a'] at ha'; cases ha']
      · simp [tensor, maskDecodedState, cleanInput, show ¬ ∀ a : A, w (.inr (.inr a)) = false from fun h => by rw [h a'] at ha'; cases ha']
    · rfl
  have hq_slice (x : W → Bool) :
      run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R => false)) =
        run (Inverse.compact pc) midClean x := by
    have hq_split : q =
        (((pRO1 ++ pDec1) ++ (pRO2 ++ pDec2)) ++
        pQuot.map (Layer.rename (estQuotEmbed n s A R))) ++
        ((pDec2 ++ pRO2Inv) ++ (pDec1 ++ pRO1Inv)) := by
      simp [q, List.append_assoc]
    rw [hq_split, run_append, hpost_eq, run_append, hpre_eq]
    dsimp only [input]
    rw [logical_action, parallel_run, run_nil, hQuot_act]
    let t := cleanInput (A := R) ((tensor (run pc ψ) (basis (Sum.elim z (fun _ : Unit => false)))) ∘ G)
    change Spectator.slice (run (parallel (parallel pcInv ([] : Program O)) ([] : Program R)) t)
      (fun _ : R => false) (Sum.elim x (fun _ : O => false)) = _
    rw [Spectator.parallel_slice]
    change Spectator.slice (run (parallel pcInv ([] : Program O)) (Spectator.slice t (fun _ : R => false)))
      (fun _ : O => false) x = _
    rw [Spectator.parallel_slice]
    have hslice_eq : Spectator.slice (Spectator.slice t (fun _ : R => false)) (fun _ : O => false) = midClean := by
      funext y
      simp only [Spectator.slice, t, midClean, cleanInput, Function.comp_apply, tensor, Sum.elim_inr,
        implies_true, ↓reduceIte]
      have hGl : G (Sum.elim (Sum.elim y (fun _ => false)) (fun _ : R => false) ∘ Sum.inl) ∘ Sum.inl = y := rfl
      have hGr : (G (Sum.elim y (fun _ => false)) ∘ Sum.inr = Sum.elim z (fun _ : Unit => false)) ↔
          maskAcceptsWords n (y ∘ ports) z := by
        have hrow : writeMove (guardedMaskQuotient n) (Sum.elim (y ∘ ports) (fun _ => false)) =
            Sum.elim (y ∘ ports) (G (Sum.elim y (fun _ => false)) ∘ Sum.inr) := by
          funext u; rcases u with u | o
          · rfl
          · simp [writeMove, G, Function.comp_def]
        rw [← mask_quotient_zero_iff (k + 1) (y ∘ ports) z, hrow]
        constructor
        · intro h; funext u; rcases u with u | o
          · rfl
          · exact congrFun h o
        · intro h; funext o; exact congrFun h (.inr o)
      rw [hGl]
      simp [basis, hGr, mul_ite]
    rw [hslice_eq, hpc_clean_inv midClean hmidClean_clean]
  rw [mask_estimator_full_overlap]
  have hres : (WithLp.toLp 2 (fun x => run q input (Sum.elim (Sum.elim x (fun _ => false)) (fun _ : R => false))) :
        Exact.ObliviousAA.RegisterKet W) =
      Manuscript.nativeIsometry (Inverse.compact pc) (WithLp.toLp 2 midClean) := by
    ext x
    rw [WithLp.ofLp_toLp, Manuscript.nativeIsometry_apply, WithLp.ofLp_toLp]
    exact hq_slice x
  rw [hres]
  have hover := mask_native_projected_overlap pc (WithLp.toLp 2 ψ) (fun y => maskAcceptsWords n (y ∘ ports) z)
  dsimp only at hover
  have hproj_eq : (WithLp.toLp 2 (fun y => if maskAcceptsWords n (y ∘ ports) z then
        Manuscript.nativeIsometry pc (WithLp.toLp 2 ψ) y else 0) : Exact.ObliviousAA.RegisterKet W) =
      WithLp.toLp 2 midClean := by
    ext y; simp only [midClean, Manuscript.nativeIsometry_apply]
  rw [hproj_eq] at hover
  rw [hover]
  have hnorm_eq : (∑ y : W → Bool, if maskAcceptsWords n (y ∘ ports) z then
        ‖Manuscript.nativeIsometry pc (WithLp.toLp 2 ψ) y‖ ^ 2 else 0) =
      ∑ y : W → Bool, if maskAcceptsWords n (y ∘ ports) z then ‖run pc ψ y‖ ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro y _; simp [Manuscript.nativeIsometry_apply]
  rw [hnorm_eq, hdec_pair]
  apply congrArg Complex.ofReal
  let accept (u v : Fin n → Bool) := maskAcceptsWords n (Sum.elim u v) z
  have hpair_w := maskDecodedPair_weight (A := A)
    (transcriptAmplitude n s (a : ZMod (4 * 2 ^ k)).val)
    (transcriptAmplitude n s ((a : ZMod (4 * 2 ^ k)) * r).val)
    (maskEstimatorDecode n s) accept
  have hacc_eq : (∑ y : W → Bool, if maskAcceptsWords n (y ∘ ports) z then
        ‖tensor (maskDecodedState (A := A) (transcriptAmplitude n s (a : ZMod (4 * 2 ^ k)).val) (maskEstimatorDecode n s))
          (maskDecodedState (A := A) (transcriptAmplitude n s ((a : ZMod (4 * 2 ^ k)) * r).val) (maskEstimatorDecode n s)) y‖ ^ 2 else 0) =
      ∑ y : W → Bool, if accept (((y ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((y ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) then
        ‖tensor (maskDecodedState (A := A) (transcriptAmplitude n s (a : ZMod (4 * 2 ^ k)).val) (maskEstimatorDecode n s))
          (maskDecodedState (A := A) (transcriptAmplitude n s ((a : ZMod (4 * 2 ^ k)) * r).val) (maskEstimatorDecode n s)) y‖ ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro y _
    have hp_eq : y ∘ ports = Sum.elim (((y ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) (((y ∘ Sum.inr) ∘ Sum.inl) ∘ Sum.inr) := by
      funext u; rcases u with u | u <;> rfl
    rw [hp_eq]
  rw [hacc_eq, hpair_w]
  let e : (Transcript n s → Bool) ≃ (ReadoutSlot n s → Bool) :=
    Equiv.arrowCongr (maskedTranscriptLayout n s).symm (Equiv.refl Bool)
  have he (x : Transcript n s → Bool) : e x = x ∘ maskedTranscriptLayout n s := rfl
  classical
  let f (x : (ReadoutSlot n s → Bool) × (ReadoutSlot n s → Bool)) :=
    if maskAcceptance (decodeResidue k s) (decodeResidue k s) r x then
      ‖maskedReadoutAmp k s (a : ZMod (4 * 2 ^ k)).val x.1‖ ^ 2 *
        ‖maskedReadoutAmp k s ((a : ZMod (4 * 2 ^ k)) * r).val x.2‖ ^ 2 else 0
  trans ∑ x, f x
  · rw [← Equiv.sum_comp (e.prodCongr e) f]
    apply Finset.sum_congr rfl; intro x _
    rcases x with ⟨x1, x2⟩
    simp only [f, accept, Equiv.prodCongr_apply, Prod.map_apply, he, n, r, maskEstimatorAmp_layout,
      maskEstimatorAcceptance_layout]
  · exact maskedReadout_overlap k s a r

/-! ## Section 5: Uniform batch preparation (`prep1`, `prep2`) and `middle` assembly -/

/-- Uniform batch preparation on `(MaskSamples n L ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))` using `H^(L*n)`
+ `sampleExponent` + `inPlaceAddInv`/`inPlaceSubInv` + `sampleExponent`. -/
theorem uniform_batch_prep_sector (n L : ℕ) {R S : Type} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (reverse : Bool)
    (pSE : Program ((MaskSamples n L ⊕ Fin n) ⊕ R))
    (hpSE : ∀ φ : Ket (MaskSamples n L ⊕ Fin n), run pSE (cleanInput φ) = cleanInput (φ ∘ writeMove (sampleExponent n L)))
    (pArith : Program (Words n ⊕ S))
    (hpArith : ∀ φ : Ket (Words n), run pArith (cleanInput φ) =
      cleanInput (φ ∘ fun w =>
        (if reverse then inPlaceSubInv n else inPlaceAddInv n) (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n)) :
    let out : Program ((MaskSamples n L ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
      [Seed.Native.allH (L * n)].map (Layer.rename (batchHadamardEmbed (R := R) (S := S) n L)) ++
      (pSE.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n L) (R := R) (S := S) n)) ++
       pArith.map (Layer.rename (expPhaseEmbed2 (I := MaskSamples n L) (R := R) (S := S) n)) ++
       pSE.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n L) (R := R) (S := S) n)))
    ∀ scale z (ψ : Ket (Fin n)),
      let resources := tensor (basis (fun _ : R => false)) (cleanInput (A := S) (wordCharacter n scale z))
      let embed (φ : Ket (MaskSamples n L)) := tensor (cleanInput (A := Fin n) φ) resources
      let input := embed (tensor ψ (basis (fun _ : Fin L × Fin n => false)))
      run out input = embed (maskBatchLift n L (if reverse then z else -z) ψ) ∧
      (∀ φ : Ket (MaskSamples n L),
        (∃ χ, run out (embed φ) = embed χ) ∧ (∃ χ, run (Inverse.compact out) (embed φ) = embed χ)) ∧
      (∀ a (σ : Ket (Fin L × Fin n)),
        let fixed := fun τ => embed (tensor (basis a) τ)
        (∃ τ, run out (fixed σ) = fixed τ) ∧ (∃ τ, run (Inverse.compact out) (fixed σ) = fixed τ)) := by
  intro out scale z ψ resources embed input
  let e : Fin (L * n) ≃ Fin L × Fin n := finProdFinEquiv.symm
  let hs : Program (Fin L × Fin n) := [Seed.Native.allH (L * n)].map (Layer.rename e.toEmbedding)
  let pre : Program (MaskSamples n L) := parallel ([] : Program (Fin n)) hs
  let prep : Program ((MaskSamples n L ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) :=
    parallel (parallel pre ([] : Program (Fin n))) ([] : Program (R ⊕ (Fin n ⊕ S)))
  have hprep_eq : [Seed.Native.allH (L * n)].map (Layer.rename (batchHadamardEmbed (R := R) (S := S) n L)) = prep := by
    dsimp only [prep, pre, hs]
    rw [parallel_nil_eq_rename_inl, parallel_nil_eq_rename_inl]
    have hpar_r : parallel ([] : Program (Fin n)) ([Seed.Native.allH (L * n)].map (Layer.rename e.toEmbedding)) =
        ([Seed.Native.allH (L * n)].map (Layer.rename e.toEmbedding)).map (Layer.rename Function.Embedding.inr) := by
      change (([Seed.Native.allH (L * n)].map (Layer.rename e.toEmbedding)).map (parallelLayer idle)) = _
      apply List.map_congr_left; intro l _; cases l; rfl
    rw [hpar_r, Manuscript.Pair.map_rename_rename, Manuscript.Pair.map_rename_rename,
      Manuscript.Pair.map_rename_rename]
    rfl
  have hphase := uniform_exponent_phase_sandwich n (sampleExponent n L) reverse pSE hpSE pArith hpArith scale z
  have hstep (φ : Ket (MaskSamples n L)) :
      run out (embed φ) =
        embed (maskedExponentPhase n (sampleExponent n L) (if reverse then z else -z) (run pre φ)) := by
    dsimp only [out]
    rw [run_append, hprep_eq]
    have hinit : run prep (embed φ) = embed (run pre φ) := by
      dsimp only [embed, prep]; rw [parallel_run, run_nil, logical_action]
    rw [hinit]
    exact hphase (run pre φ)
  have hf : run out input = embed (maskBatchLift n L (if reverse then z else -z) ψ) := by
    rw [hstep]
    let uniform : Ket (Fin L × Fin n) := fun _ => Slots.scale ^ (L * n)
    have he0 : relabel e (basis (fun _ : Fin (L * n) => false)) = basis (fun _ : Fin L × Fin n => false) := by
      funext x
      simp [relabel, basis, show x ∘ e = (fun _ => false) ↔ x = (fun _ => false) from
        ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by simp [h]⟩]
    have Hword : run hs (basis (fun _ : Fin L × Fin n => false)) = uniform := by
      rw [← he0]; dsimp only [hs]; rw [rename_run]; funext y
      rw [relabel, run_singleton, Seed.Native.hadamard_basis]
      simp [Seed.Native.character, Slots.phase, uniform]
    have hpre0 : run pre (tensor ψ (basis (fun _ : Fin L × Fin n => false))) = tensor ψ uniform := by
      dsimp only [pre]; rw [parallel_run, run_nil, Hword]
    rw [hpre0, maskBatch_phase]
  refine ⟨hf, ?_, ?_⟩
  · intro φ
    refine ⟨⟨_, hstep φ⟩, ?_⟩
    obtain ⟨χ, hχ⟩ := run_surjective pre (maskedExponentPhase n (sampleExponent n L) (-(if reverse then z else -z)) φ)
    rw [linearRun_apply] at hχ
    have hcancel := maskedExponentPhase_cancel n (sampleExponent n L) (-(if reverse then z else -z)) φ
    rw [neg_neg] at hcancel
    have himg := hstep χ
    rw [hχ, hcancel] at himg
    exact ⟨χ, by rw [← himg, Inverse.compact_cancel]⟩
  · intro a σ
    let label := if reverse then z else -z
    let f := fun y => sampleExponent n L (Sum.elim a y)
    have hfix (τ : Ket (Fin L × Fin n)) :
        run out (embed (tensor (basis a) τ)) =
          embed (tensor (basis a) (maskedExponentPhase n f label (run hs τ))) := by
      rw [hstep]; dsimp only [pre]; rw [parallel_run, run_nil]
      apply congrArg embed; funext x
      by_cases hx : x ∘ Sum.inl = a
      · have he : Sum.elim a (x ∘ Sum.inr) = x := by
          funext i; cases i with | inl v => exact (congrFun hx v).symm | inr v => rfl
        simp [maskedExponentPhase, tensor, basis, hx, f, he, label]
      · simp [maskedExponentPhase, tensor, basis, hx]
    refine ⟨⟨_, hfix σ⟩, ?_⟩
    obtain ⟨τ, hτ⟩ := run_surjective hs (maskedExponentPhase n f (-label) σ)
    rw [linearRun_apply] at hτ
    have hcancel := maskedExponentPhase_cancel n f (-label) σ
    rw [neg_neg] at hcancel
    have himg := hfix τ
    rw [hτ, hcancel] at himg
    exact ⟨τ, by dsimp only; rw [← himg, Inverse.compact_cancel]⟩

/-- Equivalence matching `MaskSamples n (s + s) ⊕ Fin n ⊕ (R ⊕ (Fin n ⊕ S))` to
`Transcript n s ⊕ MaskSampleSupport n R S` via `maskBatchLayout n s`. -/
def batchTranscriptEquiv (n s : ℕ) (R S : Type) :
    ((MaskSamples n (s + s) ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))) ≃
      (Transcript n s ⊕ MaskSampleSupport n R S) where
  toFun
    | .inl (.inl (.inl i)) => .inr (.inl (.inl i))
    | .inl (.inl (.inr p)) => .inl ((maskBatchLayout n s).symm p)
    | .inl (.inr i) => .inr (.inl (.inr i))
    | .inr (.inl r) => .inr (.inr (.inl r))
    | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inl i)))
    | .inr (.inr (.inr s')) => .inr (.inr (.inr (.inr s')))
  invFun
    | .inl tr => .inl (.inl (.inr (maskBatchLayout n s tr)))
    | .inr (.inl (.inl i)) => .inl (.inl (.inl i))
    | .inr (.inl (.inr i)) => .inl (.inr i)
    | .inr (.inr (.inl r)) => .inr (.inl r)
    | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inl i))
    | .inr (.inr (.inr (.inr s'))) => .inr (.inr (.inr s'))
  left_inv := by rintro ((((i|p)|i)|(r|(i|s')))) <;> simp
  right_inv := by rintro (tr|((i|i)|(r|(i|s')))) <;> simp

/-- Transport `uniform_batch_prep_sector` across `batchTranscriptEquiv` onto
`Transcript n s ⊕ MaskSampleSupport n R S`, matching `native_mask_batch_on_transcript_sector`. -/
theorem uniform_batch_on_transcript_sector (n s : ℕ) {R S : Type} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (reverse : Bool)
    (pBatch : Program ((MaskSamples n (s + s) ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))))
    (hBatch : ∀ scale z (ψ : Ket (Fin n)),
      let resources := tensor (basis (fun _ : R => false)) (cleanInput (A := S) (wordCharacter n scale z))
      let embed (φ : Ket (MaskSamples n (s + s))) := tensor (cleanInput (A := Fin n) φ) resources
      let input := embed (tensor ψ (basis (fun _ : Fin (s + s) × Fin n => false)))
      run pBatch input = embed (maskBatchLift n (s + s) (if reverse then z else -z) ψ) ∧
      (∀ a (σ : Ket (Fin (s + s) × Fin n)),
        let fixed := fun τ => embed (tensor (basis a) τ)
        (∃ τ, run pBatch (fixed σ) = fixed τ) ∧ (∃ τ, run (Inverse.compact pBatch) (fixed σ) = fixed τ))) :
    let pTr : Program (Transcript n s ⊕ MaskSampleSupport n R S) :=
      pBatch.map (Layer.rename (batchTranscriptEquiv n s R S).toEmbedding)
    ∀ (scale : ℂ) (z : ZMod (2 ^ n)) (a : Fin n → Bool),
      let sup := maskSampleSupportKet n R S scale z a
      let target := sampleInput n s (((if reverse then z else -z) * wordResidue (wordValue a)).val)
      run pTr (tensor (basis (fun _ : Transcript n s => false)) sup) = tensor target sup ∧
      ∀ σ : Ket (Transcript n s),
        (∃ τ, run pTr (tensor σ sup) = tensor τ sup) ∧
        (∃ τ, run (Inverse.compact pTr) (tensor σ sup) = tensor τ sup) := by
  intro pTr scale z a sup target
  let e := batchTranscriptEquiv n s R S
  let resources := tensor (basis (fun _ : R => false)) (cleanInput (A := S) (wordCharacter n scale z))
  let embed (φ : Ket (MaskSamples n (s + s))) := tensor (cleanInput (A := Fin n) φ) resources
  have hrel (τ : Ket (Transcript n s)) :
      relabel e (embed (tensor (basis a) (relabel (maskBatchLayout n s) τ))) = tensor τ sup := by
    funext x
    simp only [relabel, embed, resources, tensor, cleanInput, basis, maskSampleSupportKet, sup,
      Function.comp_def, e, batchTranscriptEquiv, Equiv.coe_fn_mk]
    have htr : (fun tr : Transcript n s => x (.inl ((maskBatchLayout n s).symm (maskBatchLayout n s tr)))) =
        fun tr => x (.inl tr) := by funext tr; simp
    rw [htr]
    by_cases h1 : ∀ j : Fin n, x (.inr (.inl (.inr j))) = false <;>
      by_cases h2 : ∀ s' : S, x (.inr (.inr (.inr (.inr s')))) = false <;>
      simp [h1, h2] <;> ring
  have hzero : relabel (maskBatchLayout n s) (basis (fun _ : Transcript n s => false)) =
      basis (fun _ : Fin (s + s) × Fin n => false) := by
    funext w; simp [relabel, basis, show w ∘ maskBatchLayout n s = (fun _ => false) ↔ w = (fun _ => false) from
      ⟨fun h => funext fun p => by simpa using congrFun h ((maskBatchLayout n s).symm p), fun h => by simp [h]⟩]
  constructor
  · have h1 := (hBatch scale z (basis a)).1
    dsimp only at h1
    rw [maskBatch_basis] at h1
    rw [← hrel (basis (fun _ => false)), hzero]
    dsimp only [pTr]
    rw [rename_run, h1, hrel target]
  · intro σ
    obtain ⟨⟨τ1, hτ1⟩, ⟨τ2, hτ2⟩⟩ := (hBatch scale z (basis a)).2 a (relabel (maskBatchLayout n s) σ)
    dsimp only at hτ1 hτ2
    have hback (χ : Ket (Fin (s + s) × Fin n)) :
        relabel (maskBatchLayout n s) (relabel (maskBatchLayout n s).symm χ) = χ := by
      funext p; simp [relabel, Function.comp_def]
    refine ⟨⟨relabel (maskBatchLayout n s).symm τ1, ?_⟩, ⟨relabel (maskBatchLayout n s).symm τ2, ?_⟩⟩
    · rw [← hrel σ]; dsimp only [pTr]; rw [rename_run]
      dsimp only [embed, resources]; rw [hτ1]; change relabel e (embed (tensor (basis a) τ1)) = _
      conv_lhs => rw [← hback τ1]
      exact hrel _
    · have himg : run pTr (tensor (relabel (maskBatchLayout n s).symm τ2) sup) = tensor σ sup := by
        rw [← hrel (relabel (maskBatchLayout n s).symm τ2), hback τ2]
        dsimp only [pTr]; rw [rename_run]
        have hc : run pBatch (embed (tensor (basis a) τ2)) =
            embed (tensor (basis a) (relabel (maskBatchLayout n s) σ)) := by
          dsimp only [embed, resources]; rw [← hτ2, compact_cancel_right]
        rw [hc, hrel σ]
      rw [← himg, Inverse.compact_cancel]

/-- Assemble `middle` from our uniform `p₁`, `p₂`, `est` using serial `prep = prep₁ ++ prep₂`,
and prove BOTH `MaskWiredRetainedSector` AND `MaskRoutedBasisCoefficients`! -/
theorem uniform_middle_sector_and_basis (k s : ℕ)
    (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (p₁ : Program (Transcript (k + 2) s ⊕ MaskSampleSupport (k + 2) R₁.Wire S₁.Wire))
    (p₂ : Program (Transcript (k + 2) s ⊕ MaskSampleSupport (k + 2) R₂.Wire S₂.Wire))
    (q : Program (MaskMiddleWire (k + 2) s A.Wire R.Wire))
    (hp₁ : ∀ (scale : ℂ) (a : Fin (k + 2) → Bool),
      let sup := maskSampleSupportKet (k + 2) R₁.Wire S₁.Wire scale (-1) a
      run p₁ (tensor (basis (fun _ : Transcript (k + 2) s => false)) sup) =
        tensor (sampleInput (k + 2) s (wordResidue (wordValue a)).val) sup ∧
      ∀ σ : Ket (Transcript (k + 2) s),
        (∃ τ, run p₁ (tensor σ sup) = tensor τ sup) ∧
        (∃ τ, run (Inverse.compact p₁) (tensor σ sup) = tensor τ sup))
    (hp₂ : ∀ (scale : ℂ) (z a : Fin (k + 2) → Bool),
      let sup := maskSampleSupportKet (k + 2) R₂.Wire S₂.Wire scale (wordResidue (wordValue z)) a
      run p₂ (tensor (basis (fun _ : Transcript (k + 2) s => false)) sup) =
        tensor (sampleInput (k + 2) s (wordResidue (wordValue z) * wordResidue (wordValue a)).val) sup ∧
      ∀ σ : Ket (Transcript (k + 2) s),
        (∃ τ, run p₂ (tensor σ sup) = tensor τ sup) ∧
        (∃ τ, run (Inverse.compact p₂) (tensor σ sup) = tensor τ sup))
    (hq : ∀ (a : (ZMod (4 * 2 ^ k))ˣ) (z : Fin (k + 2) → Bool),
      let n := k + 2
      let r := maskModulusLayout k (wordResidue (wordValue z))
      let ψ := tensor (maskEstimatorInit n s (a : ZMod (4 * 2 ^ k)).val A.Wire)
        (maskEstimatorInit n s ((a : ZMod (4 * 2 ^ k)) * r).val A.Wire)
      let input := cleanInput (A := R.Wire) (tensor ψ (basis (Sum.elim z (fun _ : Unit => false))))
      let test := cleanInput (A := R.Wire) (tensor ψ (basis (fun _ : QuotientOutput n => false)))
      ⟪(WithLp.toLp 2 test : Exact.ObliviousAA.RegisterKet (MaskMiddleWire n s A.Wire R.Wire)),
        Manuscript.nativeIsometry q (WithLp.toLp 2 input)⟫_ℂ =
      ↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
        fourierEstimatorWeight k s (a : ZMod (4 * 2 ^ k)) (b : ZMod (4 * 2 ^ k)) *
        fourierEstimatorWeight k s ((a : ZMod (4 * 2 ^ k)) * r) ((b : ZMod (4 * 2 ^ k)) * r))) :
    let n := k + 2
    let prep : Program (MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) :=
      p₁.map (Layer.rename (middlePrepEmbed1 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) ++
      p₂.map (Layer.rename (middlePrepEmbed2 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire))
    let middle : Program (MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) :=
      prep ++ parallel q ([] : Program (MaskSampleSupport n R₁.Wire S₁.Wire ⊕ MaskSampleSupport n R₂.Wire S₂.Wire)) ++
        Inverse.compact prep
    MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
    MaskRoutedBasisCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  intro n prep middle
  -- Helper evaluating `run prep` on product inputs
  have hprep_tensor (u1 u1' u2 u2' : Ket (Transcript n s))
      (α : Ket (MaskSampleSupport n R₁.Wire S₁.Wire)) (β : Ket (MaskSampleSupport n R₂.Wire S₂.Wire))
      (h1 : run p₁ (tensor u1 α) = tensor u1' α) (h2 : run p₂ (tensor u2 β) = tensor u2' β)
      (a1 a2 : Ket (Fin n)) (w1 w2 : Ket A.Wire) (out : Ket (QuotientOutput n)) (wr : Ket R.Wire) :
      run prep (tensor (tensor (tensor (tensor (tensor (tensor u1 a1) w1) (tensor (tensor u2 a2) w2)) out) wr)
          (tensor α β)) =
        tensor (tensor (tensor (tensor (tensor (tensor u1' a1) w1) (tensor (tensor u2' a2) w2)) out) wr)
          (tensor α β) := by
    let eq1 : (Transcript n s ⊕ MaskSampleSupport n R₁.Wire S₁.Wire) ⊕
        (((Fin n ⊕ A.Wire) ⊕ MaskEstimatorWire n s A.Wire) ⊕ QuotientOutput n ⊕ R.Wire ⊕ MaskSampleSupport n R₂.Wire S₂.Wire) ≃
        MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire :=
      { toFun := fun x => match x with
          | .inl (.inl tr) => .inl (.inl (.inl (.inl (.inl (.inl tr)))))
          | .inl (.inr s1) => .inr (.inl s1)
          | .inr (.inl (.inl (.inl d1))) => .inl (.inl (.inl (.inl (.inl (.inr d1)))))
          | .inr (.inl (.inl (.inr aw1))) => .inl (.inl (.inl (.inl (.inr aw1))))
          | .inr (.inl (.inr me2)) => .inl (.inl (.inl (.inr me2)))
          | .inr (.inr (.inl o)) => .inl (.inl (.inr o))
          | .inr (.inr (.inr (.inl r'))) => .inl (.inr r')
          | .inr (.inr (.inr (.inr s2))) => .inr (.inr s2)
        invFun := fun x => match x with
          | .inl (.inl (.inl (.inl (.inl (.inl tr))))) => .inl (.inl tr)
          | .inl (.inl (.inl (.inl (.inl (.inr d1))))) => .inr (.inl (.inl (.inl d1)))
          | .inl (.inl (.inl (.inl (.inr aw1)))) => .inr (.inl (.inl (.inr aw1)))
          | .inl (.inl (.inl (.inr me2))) => .inr (.inl (.inr me2))
          | .inl (.inl (.inr o)) => .inr (.inr (.inl o))
          | .inl (.inr r') => .inr (.inr (.inr (.inl r')))
          | .inr (.inl s1) => .inl (.inr s1)
          | .inr (.inr s2) => .inr (.inr (.inr (.inr s2)))
        left_inv := by rintro ((tr|s1)|(((d1|aw1)|me2)|(o|(r'|s2)))) <;> rfl
        right_inv := by rintro (((((((tr|d1)|aw1)|me2)|o)|r')|(s1|s2))) <;> rfl }
    have he1 : middlePrepEmbed1 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire =
        Function.Embedding.inl.trans eq1.toEmbedding := by
      ext x; rcases x with tr | s1 <;> rfl
    let eq2 : (Transcript n s ⊕ MaskSampleSupport n R₂.Wire S₂.Wire) ⊕
        ((MaskEstimatorWire n s A.Wire ⊕ (Fin n ⊕ A.Wire)) ⊕ QuotientOutput n ⊕ R.Wire ⊕ MaskSampleSupport n R₁.Wire S₁.Wire) ≃
        MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire :=
      { toFun := fun x => match x with
          | .inl (.inl tr) => .inl (.inl (.inl (.inr (.inl (.inl tr)))))
          | .inl (.inr s2) => .inr (.inr s2)
          | .inr (.inl (.inl me1)) => .inl (.inl (.inl (.inl me1)))
          | .inr (.inl (.inr (.inl d2))) => .inl (.inl (.inl (.inr (.inl (.inr d2)))))
          | .inr (.inl (.inr (.inr aw2))) => .inl (.inl (.inl (.inr (.inr aw2))))
          | .inr (.inr (.inl o)) => .inl (.inl (.inr o))
          | .inr (.inr (.inr (.inl r'))) => .inl (.inr r')
          | .inr (.inr (.inr (.inr s1))) => .inr (.inl s1)
        invFun := fun x => match x with
          | .inl (.inl (.inl (.inl me1))) => .inr (.inl (.inl me1))
          | .inl (.inl (.inl (.inr (.inl (.inl tr))))) => .inl (.inl tr)
          | .inl (.inl (.inl (.inr (.inl (.inr d2))))) => .inr (.inl (.inr (.inl d2)))
          | .inl (.inl (.inl (.inr (.inr aw2)))) => .inr (.inl (.inr (.inr aw2)))
          | .inl (.inl (.inr o)) => .inr (.inr (.inl o))
          | .inl (.inr r') => .inr (.inr (.inr (.inl r')))
          | .inr (.inl s1) => .inr (.inr (.inr (.inr s1)))
          | .inr (.inr s2) => .inl (.inr s2)
        left_inv := by rintro ((tr|s2)|((me1|(d2|aw2))|(o|(r'|s1)))) <;> rfl
        right_inv := by rintro (((((me1|((tr|d2)|aw2))|o)|r')|(s1|s2))) <;> rfl }
    have he2 : middlePrepEmbed2 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire =
        Function.Embedding.inl.trans eq2.toEmbedding := by
      ext x; rcases x with tr | s2 <;> rfl
    have hpack1 (u : Ket (Transcript n s)) :
        tensor (tensor (tensor (tensor (tensor (tensor u a1) w1) (tensor (tensor u2 a2) w2)) out) wr) (tensor α β) =
          relabel eq1 (tensor (tensor u α)
            (tensor (tensor (tensor a1 w1) (tensor (tensor u2 a2) w2)) (tensor out (tensor wr β)))) := by
      funext x; simp only [relabel, tensor, eq1, Equiv.coe_fn_mk, Function.comp_def]; ring
    have hpack2 (v : Ket (Transcript n s)) :
        tensor (tensor (tensor (tensor (tensor (tensor u1' a1) w1) (tensor (tensor v a2) w2)) out) wr) (tensor α β) =
          relabel eq2 (tensor (tensor v β)
            (tensor (tensor (tensor (tensor u1' a1) w1) (tensor a2 w2)) (tensor out (tensor wr α)))) := by
      funext x; simp only [relabel, tensor, eq2, Equiv.coe_fn_mk, Function.comp_def]; ring
    dsimp only [prep]
    rw [run_append, hpack1 u1, he1, rename_left_tensor_run, h1, ← hpack1 u1',
      hpack2 u2, he2, rename_left_tensor_run, h2, ← hpack2 u2']
  -- Step A: `MaskWiredRetainedSector`
  have hsector : MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle := by
    intro a z η ξ
    have hprep_sec : ∀ φ : Ket (MaskMiddleWire n s A.Wire R.Wire),
        (∃ φ', run prep (tensor φ η) = tensor φ' η) ∧
        (∃ φ', run (Inverse.compact prep) (tensor φ η) = tensor φ' η) := by
      have hbasis (x : MaskMiddleWire n s A.Wire R.Wire → Bool) :
          ∃ φ', run prep (tensor (basis x) η) = tensor φ' η := by
        have hdecomp : basis x =
            tensor (tensor (tensor
              (tensor (tensor (basis fun tr => x (.inl (.inl (.inl (.inl (.inl tr))))))
                (basis fun d1 => x (.inl (.inl (.inl (.inl (.inr d1)))))))
                (basis fun aw1 => x (.inl (.inl (.inl (.inr aw1))))))
              (tensor (tensor (basis fun tr => x (.inl (.inl (.inr (.inl (.inl tr))))))
                (basis fun d2 => x (.inl (.inl (.inr (.inl (.inr d2)))))))
                (basis fun aw2 => x (.inl (.inl (.inr (.inr aw2)))))))
              (basis fun o => x (.inl (.inr o))))
              (basis fun r' => x (.inr r')) := by
          funext y
          simp only [tensor, basis, Function.comp_def]
          by_cases hy : y = x
          · subst hy; simp
          · rw [ite_eq_right hy]
            have ⟨u, hu⟩ : ∃ u, y u ≠ x u := by
              by_contra h; push_neg at h; exact hy (funext h)
            rcases u with (((((tr | d1) | aw1) | ((tr | d2) | aw2)) | o) | r')
            · have hne : (fun tr => y (.inl (.inl (.inl (.inl (.inl tr)))))) ≠
                  (fun tr => x (.inl (.inl (.inl (.inl (.inl tr)))))) := fun h => hu (congrFun h tr)
              simp [hne]
            · have hne : (fun d1 => y (.inl (.inl (.inl (.inl (.inr d1)))))) ≠
                  (fun d1 => x (.inl (.inl (.inl (.inl (.inr d1)))))) := fun h => hu (congrFun h d1)
              simp [hne]
            · have hne : (fun aw1 => y (.inl (.inl (.inl (.inr aw1))))) ≠
                  (fun aw1 => x (.inl (.inl (.inl (.inr aw1))))) := fun h => hu (congrFun h aw1)
              simp [hne]
            · have hne : (fun tr => y (.inl (.inl (.inr (.inl (.inl tr)))))) ≠
                  (fun tr => x (.inl (.inl (.inr (.inl (.inl tr)))))) := fun h => hu (congrFun h tr)
              simp [hne]
            · have hne : (fun d2 => y (.inl (.inl (.inr (.inl (.inr d2)))))) ≠
                  (fun d2 => x (.inl (.inl (.inr (.inl (.inr d2)))))) := fun h => hu (congrFun h d2)
              simp [hne]
            · have hne : (fun aw2 => y (.inl (.inl (.inr (.inr aw2))))) ≠
                  (fun aw2 => x (.inl (.inl (.inr (.inr aw2))))) := fun h => hu (congrFun h aw2)
              simp [hne]
            · have hne : (fun o => y (.inl (.inr o))) ≠
                  (fun o => x (.inl (.inr o))) := fun h => hu (congrFun h o)
              simp [hne]
            · have hne : (fun r' => y (.inr r')) ≠
                  (fun r' => x (.inr r')) := fun h => hu (congrFun h r')
              simp [hne]
        obtain ⟨τ1, hτ1⟩ := ((hp₁ (Slots.scale ^ n) a).2 _).1
        obtain ⟨τ2, hτ2⟩ := ((hp₂ (Slots.scale ^ n) z a).2 _).1
        rw [hdecomp]
        exact ⟨_, hprep_tensor _ τ1 _ τ2 _ _ hτ1 hτ2 _ _ _ _ _ _⟩
      -- Lift from basis to arbitrary `φ` via finite-dimensional injectivity -> surjectivity
      let T : Ket (MaskMiddleWire n s A.Wire R.Wire) →ₗ[ℂ]
          Ket (MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) :=
        { toFun := fun u => tensor u η
          map_add' := by intros; ext x; simp [tensor, add_mul]
          map_smul' := by intros; ext x; simp [tensor, mul_assoc] }
      have hmem (u : Ket (MaskMiddleWire n s A.Wire R.Wire)) : linearRun prep (T u) ∈ LinearMap.range T := by
        have hexp : u = ∑ x : MaskMiddleWire n s A.Wire R.Wire → Bool, u x • basis x := by
          funext x; simp [basis, Finset.sum_apply, mul_ite]
        rw [hexp]
        simp only [map_sum, map_smul]
        apply Submodule.sum_mem; intro x _
        apply Submodule.smul_mem
        obtain ⟨v, hv⟩ := hbasis x
        exact ⟨v, by rw [linearRun_apply]; exact hv.symm⟩
      let F : LinearMap.range T →ₗ[ℂ] LinearMap.range T :=
        ((linearRun prep).comp (LinearMap.range T).subtype).codRestrict _ (by rintro ⟨_, u, rfl⟩; exact hmem u)
      have honto : Function.Surjective F := LinearMap.surjective_of_injective fun x y heq => by
        apply Subtype.ext
        have h1 : run prep x.val = run prep y.val := by
          simpa only [F, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
            linearRun_apply] using congrArg Subtype.val heq
        simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact prep)) h1
      intro φ
      obtain ⟨⟨_, v, rfl⟩, hv⟩ := honto ⟨T φ, ⟨φ, rfl⟩⟩
      have heq : run prep (tensor v η) = tensor φ η := by
        simpa only [F, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          linearRun_apply, T, LinearMap.coe_mk, AddHom.coe_mk] using congrArg Subtype.val hv
      obtain ⟨w, hw⟩ := hmem φ
      exact ⟨⟨w, by simpa only [linearRun_apply, T, LinearMap.coe_mk, AddHom.coe_mk] using hw.symm⟩,
        ⟨v, by rw [← heq, Inverse.compact_cancel]⟩⟩
    -- Forward and inverse sector preservation for `middle = prep ++ parallel q [] ++ Inverse.compact prep`
    have hmid_fwd : ∀ φ, ∃ φ', run middle (tensor φ η) = tensor φ' η := fun φ => by
      obtain ⟨u, hu⟩ := (hprep_sec φ).1
      obtain ⟨v, hv⟩ := (hprep_sec (run q u)).2
      exact ⟨v, by dsimp only [middle]; rw [run_append, run_append, hu, parallel_run, run_nil, hv]⟩
    have hmid_inv : ∀ φ, ∃ φ', run (Inverse.compact middle) (tensor φ η) = tensor φ' η := fun φ => by
      obtain ⟨u, hu⟩ := (hprep_sec φ).1
      obtain ⟨v, hv⟩ := (hprep_sec (run (Inverse.compact q) u)).2
      have himg : run middle (tensor v η) = tensor φ η := by
        dsimp only [middle]
        have hu' : run prep (tensor v η) = tensor (run (Inverse.compact q) u) η := by
          rw [← hv, compact_cancel_right]
        have hv' : run (Inverse.compact prep) (tensor u η) = tensor φ η := by
          rw [← hu, Inverse.compact_cancel]
        rw [run_append, run_append, hu', parallel_run, run_nil, compact_cancel_right, hv']
      exact ⟨v, by rw [← himg, Inverse.compact_cancel]⟩
    exact ⟨hmid_fwd ξ, hmid_inv ξ⟩
  -- Step B: Fixed-weight overlap of `middle`, then lift via Sol's exact 4-step chain to `MaskRoutedBasisCoefficients`!
  have hfixed_weight (a : (ZMod (4 * 2 ^ k))ˣ) (z : Fin n → Bool) :
      let r := wordResidue (wordValue z)
      let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
      let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) a₀)
        (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n) r a₀)
      let zero : Ket (Transcript n s) := basis (fun _ => false)
      let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
      ⟪(WithLp.toLp 2 (tensor (raw (fun _ => false)) η) : Exact.ObliviousAA.RegisterKet _),
        Manuscript.nativeIsometry middle
          (WithLp.toLp 2 (tensor (raw (Sum.elim z (fun _ : Unit => false))) η))⟫_ℂ =
      ↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
        fourierEstimatorWeight k s a.val b.val *
        fourierEstimatorWeight k s (a.val * maskModulusLayout k r) (b.val * maskModulusLayout k r)) := by
    dsimp only
    let r := wordResidue (wordValue z)
    let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
    let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) a₀)
      (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n) r a₀)
    have ha₀_res : maskModulusLayout k (wordResidue (wordValue a₀)) = a.val := by
      change maskModulusLayout k (wordResidue ((wordEquiv n).symm (wordEquiv n _))) = _
      rw [Equiv.symm_apply_apply]
      have hv : (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val).toNat =
          ((maskModulusLayout k).symm a.val).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
      rw [wordResidue, hv, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    have hval1 : (wordResidue (wordValue a₀)).val = (a : ZMod (4 * 2 ^ k)).val := by
      rw [← ha₀_res]; exact (ZMod.ringEquivCongr_val _ _).symm
    have hval2 : (r * wordResidue (wordValue a₀)).val = ((a : ZMod (4 * 2 ^ k)) * maskModulusLayout k r).val := by
      rw [← ha₀_res, mul_comm (maskModulusLayout k _), ← map_mul]
      exact (ZMod.ringEquivCongr_val _ _).symm
    have hstep (out : QuotientOutput n → Bool) :
        run prep (tensor (maskEstimatorBoundary n s A.Wire R.Wire (basis (fun _ => false)) (basis (fun _ => false)) out) η) =
        tensor (maskEstimatorBoundary n s A.Wire R.Wire
          (sampleInput n s (a : ZMod (4 * 2 ^ k)).val)
          (sampleInput n s ((a : ZMod (4 * 2 ^ k)) * maskModulusLayout k r).val) out) η := by
      simp only [maskEstimatorBoundary, Manuscript.Pair.cleanInput_eq_tensor]
      have h1 := (hp₁ (Slots.scale ^ n) a₀).1
      have h2 := (hp₂ (Slots.scale ^ n) z a₀).1
      rw [hval1] at h1; rw [hval2] at h2
      exact hprep_tensor _ _ _ _ _ _ h1 h2 _ _ _ _ _ _
    rw [mask_placed_sandwich_overlap prep q _ _ _ _ _ _ (hstep _) (hstep _)]
    rw [mask_tensor_inner, mask_sample_support_inner_self, mask_sample_support_inner_self, mul_one, mul_one]
    exact hq a z
  -- Fixed coefficient (following `native_mask_wired_fixed_coefficient_width`)
  have hfixed_coeff (a : (ZMod (4 * 2 ^ k))ˣ) (z : Fin n → Bool) (v : _ → Bool) :
      let r := wordResidue (wordValue z)
      let a₀ := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
      let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) a₀)
        (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n) r a₀)
      let zero : Ket (Transcript n s) := basis (fun _ => false)
      let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
      run middle (tensor (raw (Sum.elim z (fun _ : Unit => false))) η) (Sum.elim (fun _ => false) v) =
      (↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
        fourierEstimatorWeight k s a.val b.val *
        fourierEstimatorWeight k s (a.val * maskModulusLayout k r) (b.val * maskModulusLayout k r)) : ℂ) * η v := by
    dsimp only
    have hw := hfixed_weight a z
    dsimp only at hw
    obtain ⟨u, hu⟩ := (hsector _ z _).1
    have act (φ : Ket _) : Manuscript.nativeIsometry middle (WithLp.toLp 2 φ) = WithLp.toLp 2 (run middle φ) := by
      ext x; exact Manuscript.nativeIsometry_apply middle _ x
    rw [act, hu, mask_tensor_inner, mask_tensor_inner, mask_sample_support_inner_self,
      mask_sample_support_inner_self, mul_one, mul_one, maskEstimatorBoundary_blank] at hw
    rw [PiLp.inner_apply, Finset.sum_eq_single (fun _ => false)] at hw
    · have zero : Sum.elim (Sum.elim (fun _ => false) (fun _ => false)) (fun _ => false) =
          (fun _ : MaskMiddleWire n s A.Wire R.Wire => false) := by
        funext i; rcases i with (i | i) | i <;> rfl
      rw [zero] at hw
      simp [basis, RCLike.inner_apply] at hw
      rw [hu, tensor]
      change u (fun _ => false) * tensor _ _ v = _
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using congrArg (fun q' => q' * _) hw
    · intro j _ hj
      have zero : Sum.elim (Sum.elim (fun _ => false) (fun _ => false)) (fun _ => false) =
          (fun _ : MaskMiddleWire n s A.Wire R.Wire => false) := by
        funext i; rcases i with (i | i) | i <;> rfl
      simp [basis, zero, hj]
    · simp
  -- Matching superposition coefficient (following `native_mask_wired_matching_coefficient_width`)
  have hmatch_coeff (c : (ZMod (4 * 2 ^ k))ˣ → ℂ) (z : Fin n → Bool) (v : _ → Bool) (m : (ZMod (4 * 2 ^ k))ˣ)
      (hread : (fun i => v (.inl (.inl (.inl i)))) =
        wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm m.val).val)) :
      let r := wordResidue (wordValue z)
      let a₀ (a : (ZMod (4 * 2 ^ k))ˣ) := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
      let η (a : (ZMod (4 * 2 ^ k))ˣ) :=
        tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) (a₀ a))
          (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n) r (a₀ a))
      let zero : Ket (Transcript n s) := basis (fun _ => false)
      let raw := maskEstimatorBoundary n s A.Wire R.Wire zero zero
      run middle (∑ a, c a • tensor (raw (Sum.elim z (fun _ : Unit => false))) (η a))
        (Sum.elim (fun _ => false) v) =
      c m * ((↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
        fourierEstimatorWeight k s m.val b.val *
        fourierEstimatorWeight k s (m.val * maskModulusLayout k r) (b.val * maskModulusLayout k r)) : ℂ) * η m v) := by
    dsimp only
    rw [← linearRun_apply, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linearRun_apply]
    have hsum : (∑ a : (ZMod (4 * 2 ^ k))ˣ, c a * run middle _ (Sum.elim (fun _ => false) v)) =
        ∑ a : (ZMod (4 * 2 ^ k))ˣ, c a * ((↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
          fourierEstimatorWeight k s a.val b.val *
          fourierEstimatorWeight k s (a.val * maskModulusLayout k (wordResidue (wordValue z)))
            (b.val * maskModulusLayout k (wordResidue (wordValue z)))) : ℂ) * _) :=
      Finset.sum_congr rfl fun a _ => congrArg (c a * ·) (hfixed_coeff a z v)
    rw [hsum]
    apply Finset.sum_eq_single m
    · intro j _ hj
      let enc (a : (ZMod (4 * 2 ^ k))ˣ) := wordEquiv n (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val)
      have decode (a : (ZMod (4 * 2 ^ k))ˣ) : maskModulusLayout k (wordResidue (wordValue (enc a))) = a.val := by
        change maskModulusLayout k (wordResidue ((wordEquiv n).symm (wordEquiv n _))) = _
        rw [Equiv.symm_apply_apply]
        have hv : (BitVec.ofNat n ((maskModulusLayout k).symm a.val).val).toNat =
            ((maskModulusLayout k).symm a.val).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [wordResidue, hv, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
      have different : (fun i => v (.inl (.inl (.inl i)))) ≠ enc j := fun eq =>
        hj (Units.ext (by rw [← decode j, ← decode m, ← eq, hread]))
      have no : cleanInput (A := Fin n) (basis (enc j)) ((v ∘ Sum.inl) ∘ Sum.inl) = 0 := by
        unfold cleanInput; simp only [basis]
        split_ifs with h1 h2
        · exact (different h2).elim
        · rfl
        · rfl
      simp only [tensor, maskSampleSupportKet]
      rw [show cleanInput (basis _) _ = 0 from no]; ring
    · simp
  -- Prepared middle coefficient (following `native_mask_prepared_middle_coefficient_with_sector_width`)
  have hprep_mid : MaskPreparedMiddleCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
    intro P Q U D _ _ _ _ _ _ _ _ p odd prepare x t f u d m v hp ho hprepare
    dsimp only
    intro matchWord
    rw [mask_prepared_prefix_core_sum k s p odd prepare x t f u d hp ho hprepare]
    rw [← linearRun_apply, map_smul, Pi.smul_apply, linearRun_apply, smul_eq_mul]
    exact congrArg (_ * ·) (hmatch_coeff (fun _ => Slots.scale ^ (k + 1))
      (wordEquiv (k + 2) (wordValue x + wordValue t)) v m matchWord)
  -- Prepared unmasked coefficient (following `native_mask_prepared_unmasked_coefficient_with_sector_width`)
  have hprep_unmask : MaskPreparedUnmaskedCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
    intro P Q P' Q' D _ _ _ _ _ _ _ _ _ _ p odd prepare unmask x t g v m hp ho hprepare hunmask
    dsimp only
    let label (t : Fin n → Bool) := wordResidue (wordValue x + wordValue t)
    let weight (t : Fin n → Bool) : ℂ := ↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
      fourierEstimatorWeight k s m.val b.val *
      fourierEstimatorWeight k s (m.val * maskModulusLayout k (label t))
        (b.val * maskModulusLayout k (label t)))
    let ψ : Ket (Fin n) := fun t => Slots.scale ^ n * (Slots.scale ^ (k + 1) * weight t)
    let F := MaskPhasePrivate n P Q
    let U := MaskPhasePrivate n P' Q'
    let ports := maskEstimatorSpine n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U
    let add := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
    let oddPorts := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
    let a := (maskUnitWordEquiv k m).val
    let pairWord (γ v : Fin n → Bool) : MaskSampleSupport n R₁.Wire S₁.Wire ⊕
        MaskSampleSupport n R₂.Wire S₂.Wire → Bool :=
      Sum.elim (maskCleanResourceWord a γ) (maskCleanResourceWord a v)
    let coreWord (γ v : Fin n → Bool) : MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire → Bool :=
      Sum.elim (fun _ => false) (pairWord γ v)
    let y₀ := Sum.elim (Sum.elim (coreWord g v) t) (fun _ : F ⊕ U => false)
    let y := Sum.elim y₀ (fun _ : D => false)
    let φ := run (Manuscript.Pair.placeProg add p ++ Manuscript.Pair.placeProg oddPorts odd)
      (maskPrefixInput (A := A.Wire) (R := R.Wire) (R₁ := R₁.Wire) (S₁ := S₁.Wire)
        (R₂ := R₂.Wire) (S₂ := S₂.Wire) (P := P) (Q := Q) (U := U)
        maskPrefixZeroSpectator (basis x))
    let e := (maskFourierRoute n P' Q' F).trans (maskFourierSwap n U F)
    have he := mask_with_fourier_unmask_coefficient_labels prepare unmask middle
      φ y ψ (Slots.scale ^ n) label (fun h => hunmask _ _ _ _ _ h)
    have lab (t : Fin n → Bool) : label t - wordResidue (wordValue t) = wordResidue (wordValue x) := by
      simp [label, wordResidue_add]
    rw [he]
    swap
    · funext q'
      let b := Manuscript.Pair.glue ports (Sum.elim q' (y₀ ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) y₀
      let qt := fun i => q' (.inl (.inl (.inl i)))
      let qg := fun i => q' (.inr (.inr (.inl i)))
      let qv := fun i => q' (.inl (.inl (.inr i)))
      let qu : U → Bool := fun i => match i with
        | .inl j => q' (.inl (.inr j))
        | .inr (.inl j) => q' (.inr (.inl j))
        | .inr (.inr j) => q' (.inr (.inr (.inr j)))
      obtain ⟨hbcore, hbg, hbv, hbt, hbu, hbf⟩ :=
        mask_unmask_core_resource_coordinates n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire
          P' Q' F y₀ q'
      have readWord : b = Sum.elim (Sum.elim (coreWord qg qv) qt) (Sum.elim (fun _ : F => false) qu) := by
        funext i
        rcases i with ((i | (i | i)) | i) | (i | i)
        · exact hbcore i
        · refine (hbg i).trans ?_; rcases i with (i | i) | (i | (i | i)) <;> rfl
        · refine (hbv i).trans ?_; rcases i with (i | i) | (i | (i | i)) <;> rfl
        · exact hbt i
        · exact hbf i
        · rcases i with i | (i | i) <;> first | exact hbu (.inl i) | exact hbu (.inr (.inl i)) | exact hbu (.inr (.inr i))
      change run middle (Spectator.slice (Spectator.slice
          (run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ (fun _ => false)))
          (b ∘ Sum.inr)) (b ∘ Sum.inl ∘ Sum.inr)) (b ∘ Sum.inl ∘ Sum.inl) = _
      rw [readWord]
      have hc := hprep_mid p odd prepare x qt (fun _ : F => false) qu (fun _ : D => false)
        m (pairWord qg qv) hp ho hprepare rfl
      change run middle (Spectator.slice (Spectator.slice
          (run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ (fun _ => false)))
          (Sum.elim (fun _ : F => false) qu)) qt) (coreWord qg qv) = _
      rw [hc]
      have cleanQ : (∀ i, qu i = false) ↔
          (∀ i : Fin n, q' (.inl (.inr i)) = false) ∧
          (fun i : P' => q' (.inr (.inl i))) = (fun _ => false) ∧
          ∀ i : Q', q' (.inr (.inr (.inr i))) = false :=
        ⟨fun h => ⟨fun i => h (.inl i), funext fun i => h (.inr (.inl i)), fun i => h (.inr (.inr i))⟩,
         fun ⟨h1, h2, h3⟩ u => match u with | .inl i => h1 i | .inr (.inl i) => congrFun h2 i | .inr (.inr i) => h3 i⟩
      have rr : wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt))) = label qt := by
        simp [wordValue, label, n]
      have gr : wordCharacter n (Slots.scale ^ n) (-1) qg = gradient n qg := by
        rw [Exact.PhaseGradientBlock.scale_pow_sqrt]; exact (gradient_character n qg).symm
      have readg : maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) a (maskCleanResourceWord a qg) =
          wordCharacter n (Slots.scale ^ n) (-1) qg := by
        simp [maskSampleSupportKet, maskCleanResourceWord, tensor, cleanInput, basis]
      have readv : maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n) (label qt) a (maskCleanResourceWord a qv) =
          wordCharacter n (Slots.scale ^ n) (label qt) qv := by
        simp [maskSampleSupportKet, maskCleanResourceWord, tensor, cleanInput, basis]
      change ((if (∀ i : F, (fun _ : F => false) i = false) ∧ (∀ i, qu i = false) ∧
          (∀ i : D, (fun _ : D => false) i = false) then Slots.scale ^ n else 0) *
          (Slots.scale ^ (k + 1) * ((↑(∑ b : (ZMod (4 * 2 ^ k))ˣ,
            fourierEstimatorWeight k s m.val b.val *
            fourierEstimatorWeight k s (m.val * maskModulusLayout k
              (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))))
              (b.val * maskModulusLayout k (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))))) : ℂ) *
            (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale ^ n) (-1) a (maskCleanResourceWord a qg) *
             maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale ^ n)
              (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))) a
              (maskCleanResourceWord a qv))))) = _
      rw [rr, readg, readv, gr]
      simp only [tensor, cleanInput, basis, Function.comp_def, cleanQ, ite_and, implies_true, true_and, and_true]
      dsimp only [ψ, weight, qt, qg, qv, n]
      by_cases h1 : ∀ i : Fin (k + 2), q' (.inl (.inr i)) = false <;>
        by_cases h2 : (fun i : P' => q' (.inr (.inl i))) = (fun _ => false) <;>
        by_cases h3 : ∀ i : Q', q' (.inr (.inr (.inr i))) = false <;>
        simp only [h1, h2, h3, implies_true, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero] <;> ring
    have localWord : y ∘ Sum.inl ∘ ports ∘ e ∘ Sum.inl =
        Sum.elim (Sum.elim (Sum.elim t v) (fun _ => false))
          (Sum.elim (fun _ => false) (Sum.elim g (fun _ => false))) := by
      funext j; rcases j with (((j | j) | j) | (j | (j | j))) <;> rfl
    change tensor (cleanInput (A := Fin n) (fun w : Words n → Bool =>
        ψ (w ∘ Sum.inl) * wordCharacter n (Slots.scale ^ n)
          (label (w ∘ Sum.inl) - wordResidue (wordValue (w ∘ Sum.inl))) (w ∘ Sum.inr)))
        (tensor (basis (fun _ : P' => false)) (cleanInput (A := Q') (gradient n)))
        (y ∘ Sum.inl ∘ ports ∘ e ∘ Sum.inl) = _
    rw [localWord]
    simp [tensor, cleanInput, basis, Function.comp_def, lab, ψ, weight, label, wordResidue_add]
    ring
  -- Routed basis coefficients (following `native_mask_routed_basis_coefficient_with_sector_width`)
  have hrouted : MaskRoutedBasisCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
    intro P Q P' Q' D _ _ _ _ _ _ _ _ _ _ p odd prepare unmask x g v hp ho hprepare hunmask
    dsimp only
    rw [← mask_routed_clean_output_word (k + 2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire
      (MaskPhasePrivate (k + 2) P Q) (MaskPhasePrivate (k + 2) P' Q') D v g]
    rw [← mask_native_weight_sum k s x]
    let F := MaskPhasePrivate n P Q
    let U := MaskPhasePrivate n P' Q'
    let W := MaskRoutedWire n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U ⊕ D
    let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
    let tPorts := maskAdditiveWordPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
    let o := maskOutputPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
    let coreTest (b : Fin n → Bool) : MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire → Bool :=
      Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b g) (maskCleanResourceWord b v))
    let bodyWord (t b : Fin n → Bool) : W → Bool :=
      Sum.elim (Sum.elim (Sum.elim (coreTest b) t) (fun _ => false)) (fun _ => false)
    let beforeSwap := bodyWord (fun _ => false) (fun _ => false)
    let y := Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap
    have ha : y ∘ a = (fun _ => false) := by
      funext j
      change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
      rw [Manuscript.Pair.glue_out]
      · rcases j with j | j <;> rfl
      · rintro ⟨i, hi⟩; rcases i with i | i <;> rcases j with j | j <;> cases hi
    have ht : y ∘ tPorts = (fun _ => false) := by
      funext j
      change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
      rw [Manuscript.Pair.glue_out]
      · rfl
      · rintro ⟨(i | i), hi⟩ <;> cases hi
    have swap : Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y = beforeSwap := by
      funext i
      by_cases inside : i ∈ Set.range o
      · obtain ⟨j, rfl⟩ := inside
        rw [Manuscript.Pair.glue_e]
        change y (o (Sum.swap j)) = _
        rw [show y (o (Sum.swap j)) = Sum.elim v (fun _ => false) (Sum.swap j) from Manuscript.Pair.glue_e _ _ _ _]
        cases j <;> rfl
      · rw [Manuscript.Pair.glue_out _ _ _ _ inside]; exact Manuscript.Pair.glue_out _ _ _ _ inside
    have write (t b : Fin n → Bool) :
        Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue tPorts t beforeSwap) = bodyWord t b := by
      funext j
      rcases j with (((((j | (j | j)) | j) | ((j | j) | (j | (j | j))) | ((j | j) | (j | (j | j)))) | j) | j) | j
      all_goals first
        | change Manuscript.Pair.glue a _ _ (a (.inl j)) = _; rw [Manuscript.Pair.glue_e]; rfl
        | change Manuscript.Pair.glue a _ _ (a (.inr j)) = _; rw [Manuscript.Pair.glue_e]; rfl
        | change Manuscript.Pair.glue a _ _ (tPorts j) = _
          rw [Manuscript.Pair.glue_out, Manuscript.Pair.glue_e]
          · rfl
          · rintro ⟨(i | i), hi⟩ <;> cases hi
        | rw [Manuscript.Pair.glue_out, Manuscript.Pair.glue_out]
          · rfl
          · rintro ⟨i, hi⟩ <;> cases hi
          · rintro ⟨(i | i), hi⟩ <;> cases hi
    have hsum_odd (fn : (Fin (k + 2) → Bool) → ℂ) :
        (∑ a', star (oddMaskKet (k + 1) a') * fn a') =
          ∑ m : (ZMod (4 * 2 ^ k))ˣ, star (Slots.scale ^ (k + 1)) * fn (maskUnitWordEquiv k m).val := by
      classical
      simp only [oddMaskKet]
      conv_lhs =>
        arg 2
        intro a'
        rw [apply_ite star, ite_mul, star_zero, zero_mul]
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (p := fun b : Fin (k + 2) → Bool => b 0 = true) _ (fun x => by simp)]
      exact ((maskUnitWordEquiv k).sum_comp (fun a' =>
        star (Slots.scale ^ (k + 1)) * fn a'.val)).symm
    rw [mask_routed_program_coefficient odd ho _ _ _ _ _ y ha ht, swap]
    simp_rw [hsum_odd]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro m _
    have actual := hprep_unmask p odd prepare unmask x t g v m hp ho hprepare hunmask
    dsimp only at actual; rw [run_append] at actual
    have move := write t (maskUnitWordEquiv k m).val
    change _ * (_ * run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D))
        (run (Manuscript.Pair.placeProg a odd) (run (Manuscript.Pair.placeProg
          (maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D) p)
            (maskPrefixInput maskPrefixZeroSpectator (basis x))))
        (Manuscript.Pair.glue a (Sum.elim (maskUnitWordEquiv k m).val (maskUnitWordEquiv k m).val)
          (Manuscript.Pair.glue tPorts t beforeSwap))) = _
    rw [move, actual]
    have realScale : star Slots.scale = Slots.scale := by simp [Slots.scale]
    simp only [star_mul, star_pow, realScale]; ring
  exact ⟨hsector, hrouted⟩

/-! ## Section 6: Certificates for uniform `add`, `odd`, `prepare`, `unmask`, and master routed theorem -/

/-- Exact scalar bounds for `maskScalar (fourierEstimatorWeight k s)` when `32*(2*(k+2)+5) ≤ s`. -/
theorem maskScalar_concrete_bounds (k s : ℕ) (budget : 32 * (2 * (k + 2) + 5) ≤ s) :
    1 - 1 / (4 * (2 : ℝ) ^ (k + 2)) ≤ maskScalar (fourierEstimatorWeight k s) ∧
    maskScalar (fourierEstimatorWeight k s) ≤ 1 := by
  obtain ⟨a, ha_le, hp_eq, hcap, _⟩ := concrete_masked_completion k s budget
  let B := 4 * ((k + 2) * (2 * s)) + 2 * (k + 2) - 1
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hp_val : maskScalar (fourierEstimatorWeight k s) = (a : ℝ) / (2 : ℝ) ^ B := hp_eq
  rw [hp_val]
  constructor
  · have hcap_r : 4 * (2 : ℝ) ^ (k + 2) * ((2 : ℝ) ^ B - (a : ℝ)) ≤ (2 : ℝ) ^ B := by
      have h1 : ((4 * (2 ^ (k + 2) * (2 ^ B - a)) : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hcap
      have hsub : ((2 ^ B - a : ℕ) : ℝ) = (2 : ℝ) ^ B - (a : ℝ) := by
        rw [Nat.cast_sub ha_le]; push_cast; rfl
      push_cast at h1; rw [hsub] at h1; linarith
    have hdiff : 1 - (a : ℝ) / (2 : ℝ) ^ B ≤ 1 / (4 * (2 : ℝ) ^ (k + 2)) := by
      rw [one_sub_div h2B_pos.ne', div_le_div_iff₀ h2B_pos (by positivity)]
      linarith
    linarith
  · rw [div_le_one h2B_pos]
    exact_mod_cast ha_le

/-- Certificate for uniform additive superposition `addProg` built from `H^n` + `emitInPlaceAdder`. -/
theorem uniform_add_cert (n : ℕ) {D : Type} [Fintype D] [DecidableEq D]
    (pAdd : Program (Words n ⊕ D))
    (hpAdd : ∀ φ : Ket (Words n), run pAdd (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv n (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n)) :
    let addProg : Program (Words n ⊕ D) :=
      parallel (parallel [Seed.Native.allH n] ([] : Program (Fin n))) ([] : Program D) ++ pAdd
    ∀ ψ : Ket (Fin n),
      run addProg (cleanInput (A := D) (tensor (basis (fun _ : Fin n => false)) ψ)) =
        cleanInput (A := D) (maskedAdditiveInput n ψ) := by
  intro addProg ψ
  dsimp only [addProg]
  rw [run_append, logical_action, parallel_run, run_nil, hpAdd]
  apply congrArg cleanInput
  funext x
  let a := wordValue (x ∘ Sum.inl)
  let b := wordValue (x ∘ Sum.inr)
  have henc : Exact.SubtractionPreparation.encode a b = x := by
    funext i; rcases i with i | i
    · exact congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inl)) i
    · exact congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inr)) i
  have hsub : inPlaceAddInv n (x ∘ (wordsEquiv n).symm) ∘ wordsEquiv n =
      Exact.SubtractionWrite.subtraction x := by
    have h1 := inPlaceAddInv_eq_subtraction n (x ∘ (wordsEquiv n).symm)
    have hcomp : (x ∘ (wordsEquiv n).symm) ∘ wordsEquiv n = x := by
      funext u; simp [Function.comp_def]
    rwa [hcomp] at h1
  dsimp only [Function.comp_apply]
  rw [hsub, ← henc, Exact.SubtractionWrite.subtraction_correct]
  simp only [tensor, run_singleton, Seed.Native.hadamard_basis, Seed.Native.character,
    Bool.false_and, Slots.phase, Bool.false_eq_true, ite_false, Finset.prod_const_one, mul_one,
    maskedAdditiveInput]
  change Slots.scale ^ n * ψ (wordEquiv n (b - a)) =
    Slots.scale ^ n * ψ (wordEquiv n (wordValue (wordEquiv n b) - wordValue (wordEquiv n a)))
  simp only [wordValue, Equiv.symm_apply_apply]

/-- Certificates for uniform `prepare` and `unmask` built from `emitMaskProduct`,
`emitInPlaceAdder`, and `emitInPlaceSubtractor`. -/
theorem uniform_prepare_unmask_certs (n : ℕ) {P Q P' Q' : Type}
    [Fintype P] [Fintype Q] [Fintype P'] [Fintype Q']
    [DecidableEq P] [DecidableEq Q] [DecidableEq P'] [DecidableEq Q']
    (pProd1 : Program ((Words n ⊕ Fin n) ⊕ P))
    (hpProd1 : ∀ φ : Ket (Words n ⊕ Fin n), run pProd1 (cleanInput φ) = cleanInput (φ ∘ writeMove (maskProduct n)))
    (pAdd : Program (Words n ⊕ Q))
    (hpAdd : ∀ φ : Ket (Words n), run pAdd (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv n (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n))
    (pProd2 : Program ((Words n ⊕ Fin n) ⊕ P'))
    (hpProd2 : ∀ φ : Ket (Words n ⊕ Fin n), run pProd2 (cleanInput φ) = cleanInput (φ ∘ writeMove (maskProduct n)))
    (pSub : Program (Words n ⊕ Q'))
    (hpSub : ∀ φ : Ket (Words n), run pSub (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceSubInv n (w ∘ (wordsEquiv n).symm) ∘ wordsEquiv n)) :
    let pPrep : Program (MaskPhaseWire n P Q) :=
      parallel (parallel (parallel ([] : Program (Fin n)) [Seed.Native.allH n]) ([] : Program (Fin n)))
        ([] : Program (P ⊕ (Fin n ⊕ Q))) ++
      (pProd1.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P) (S := Q) n)) ++
       pAdd.map (Layer.rename (expPhaseEmbed2 (I := Words n) (R := P) (S := Q) n)) ++
       pProd1.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P) (S := Q) n)))
    let pUnmask : Program (MaskPhaseWire n P' Q') :=
      pProd2.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P') (S := Q') n)) ++
      pSub.map (Layer.rename (expPhaseEmbed2 (I := Words n) (R := P') (S := Q') n)) ++
      pProd2.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P') (S := Q') n))
    let F := MaskPhasePrivate n P Q
    let U := MaskPhasePrivate n P' Q'
    let prepare : Program (MaskFourierSpine n ⊕ (F ⊕ U)) := maskRouteStage (E := U) pPrep
    let unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)) :=
      (maskRouteStage (E := F) pUnmask).map (Layer.rename (maskFourierSwap n U F).toEmbedding)
    (∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U))) (y : _ → Bool) (ψ : Ket (Fin n)),
      let e := maskFourierRoute n P Q U
      let resources := tensor (basis (fun _ : P => false)) (cleanInput (A := Q) (gradient n))
      let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
      Spectator.slice φ y = embed (tensor ψ (basis (fun _ : Fin n => false))) →
      Spectator.slice (relabel e.symm (run prepare (relabel e φ))) y = embed (maskFourierLift n ψ)) ∧
    (∀ (φ : Ket (MaskPhaseWire n P' Q' ⊕ (Fin n ⊕ F))) (y : _ → Bool)
      (scale : ℂ) (z : (Fin n → Bool) → ZMod (2 ^ n)) (ψ : Ket (Fin n)),
      let e := (maskFourierRoute n P' Q' F).trans (maskFourierSwap n U F)
      let resources := tensor (basis (fun _ : P' => false)) (cleanInput (A := Q') (gradient n))
      let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
      Spectator.slice φ y = embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
      Spectator.slice (relabel e.symm (run unmask (relabel e φ))) y =
        embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
          (z (x ∘ Sum.inl) - wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) ∧
    (∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U))) (y : _ → Bool) (χ : Ket (Words n)),
      let e := maskFourierRoute n P Q U
      let resources := tensor (basis (fun _ : P => false)) (cleanInput (A := Q) (gradient n))
      let embed (η : Ket (Words n)) := tensor (cleanInput (A := Fin n) η) resources
      Spectator.slice φ y = embed χ →
      ∃ η, Spectator.slice (relabel e.symm (run (Inverse.compact prepare) (relabel e φ))) y = embed η) := by
  intro pPrep pUnmask F U prepare unmask
  have hgrad : gradient n = wordCharacter n (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ (-1) := funext (gradient_character n)
  have hphase1 := uniform_exponent_phase_sandwich n (maskProduct n) false pProd1 hpProd1 pAdd hpAdd
    (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ (-1)
  have hphase2 := uniform_exponent_phase_sandwich n (maskProduct n) true pProd2 hpProd2 pSub hpSub
    (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ (-1)
  have hprod_exp (x : Words n → Bool) :
      wordResidue (wordValue (maskProduct n x)) =
        wordResidue (wordValue (x ∘ Sum.inl)) * wordResidue (wordValue (x ∘ Sum.inr)) := by
    unfold maskProduct wordValue
    rw [Equiv.symm_apply_apply, ← mask_wordResidue_mul]
  let pre : Program (Words n) := parallel ([] : Program (Fin n)) [Seed.Native.allH n]
  have hpPrep_step (χ : Ket (Words n)) :
      let resources := tensor (basis (fun _ : P => false)) (cleanInput (A := Q) (gradient n))
      let embed (η : Ket (Words n)) := tensor (cleanInput (A := Fin n) η) resources
      run pPrep (embed χ) = embed (maskedExponentPhase n (maskProduct n) 1 (run pre χ)) := by
    intro resources embed
    dsimp only [pPrep]
    rw [run_append]
    have hinit : run (parallel (parallel pre ([] : Program (Fin n))) ([] : Program (P ⊕ (Fin n ⊕ Q)))) (embed χ) =
        embed (run pre χ) := by
      dsimp only [embed]; rw [parallel_run, run_nil, logical_action]
    rw [hinit]
    simpa only [embed, resources, hgrad, Bool.false_eq_true, ↓reduceIte, neg_neg] using hphase1 (run pre χ)
  refine ⟨?_, ?_, ?_⟩
  · intro φ y ψ e resources embed hslice
    rw [maskRouteStage_slice, hslice, hpPrep_step]
    let uniform : Ket (Fin n) := fun _ => Slots.scale ^ n
    have hH : run [Seed.Native.allH n] (basis (fun _ : Fin n => false)) = uniform := by
      funext w; rw [run_singleton, Seed.Native.hadamard_basis]
      simp [Seed.Native.character, Slots.phase, uniform]
    have hpre0 : run pre (tensor ψ (basis (fun _ : Fin n => false))) = tensor ψ uniform := by
      dsimp only [pre]; rw [parallel_run, run_nil, hH]
    rw [hpre0]
    congr 1; funext x
    rw [maskedExponentPhase, one_mul, hprod_exp]
    simp only [tensor, uniform, maskFourierLift, wordCharacter, maskedCharacter]; ring
  · intro φ y scale z ψ e resources embed hslice
    have hcomp (χ : Ket (MaskPhaseWire n P' Q' ⊕ (Fin n ⊕ F))) :
        relabel e χ = relabel (maskFourierSwap n U F) (relabel (maskFourierRoute n P' Q' F) χ) := rfl
    have hback (χ : Ket (MaskFourierSpine n ⊕ (U ⊕ F))) :
        relabel e.symm (relabel (maskFourierSwap n U F) χ) =
          relabel (maskFourierRoute n P' Q' F).symm χ := by
      funext x; dsimp only [relabel, e]; congr 1; funext x_1
      dsimp only [Function.comp_apply]
      rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    change Spectator.slice (relabel e.symm (run unmask (relabel e φ))) y = _
    rw [hcomp, show unmask = _ from rfl, rename_run, hback, maskRouteStage_slice, hslice]
    have h2 := hphase2 (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))
    have h2' : run pUnmask (embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))) =
        embed (maskedExponentPhase n (maskProduct n) (-1)
          (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))) := by
      simpa only [embed, resources, hgrad, pUnmask, ↓reduceIte] using h2
    rw [h2']
    congr 1; funext x
    simp only [maskedExponentPhase, hprod_exp, wordCharacter, maskedCharacter]
    have hchar : ZMod.stdAddChar ((-1 : ZMod (2 ^ n)) * (wordResidue (wordValue (x ∘ Sum.inl)) *
          wordResidue (wordValue (x ∘ Sum.inr)))) *
        ZMod.stdAddChar (z (x ∘ Sum.inl) * wordResidue (wordValue (x ∘ Sum.inr))) =
        ZMod.stdAddChar ((z (x ∘ Sum.inl) - wordResidue (wordValue (x ∘ Sum.inl))) *
          wordResidue (wordValue (x ∘ Sum.inr))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc
      ZMod.stdAddChar (-1 * (wordResidue (wordValue (x ∘ Sum.inl)) * wordResidue (wordValue (x ∘ Sum.inr)))) *
          (ψ (x ∘ Sum.inl) * (scale * ZMod.stdAddChar (z (x ∘ Sum.inl) * wordResidue (wordValue (x ∘ Sum.inr)))))
          = ψ (x ∘ Sum.inl) * (scale * (ZMod.stdAddChar (-1 * (wordResidue (wordValue (x ∘ Sum.inl)) *
              wordResidue (wordValue (x ∘ Sum.inr)))) *
            ZMod.stdAddChar (z (x ∘ Sum.inl) * wordResidue (wordValue (x ∘ Sum.inr))))) := by ring
      _ = _ := by rw [hchar]
  · intro φ y χ e resources embed hslice
    obtain ⟨ξ, hξ⟩ := run_surjective pre (maskedExponentPhase n (maskProduct n) (-1) χ)
    rw [linearRun_apply] at hξ
    have hcancel := maskedExponentPhase_cancel n (maskProduct n) (-1) χ
    rw [neg_neg] at hcancel
    have himg : run pPrep (embed ξ) = embed χ := by rw [hpPrep_step, hξ, hcancel]
    refine ⟨ξ, ?_⟩
    rw [show prepare = maskRouteStage (E := U) pPrep from rfl, maskRouteStage,
      mask_route_inverse_slice, hslice, ← himg, Inverse.compact_cancel]

/-- Master structured theorem: given our uniform constant-depth component circuits (`pAdd`, `pSub`,
`pProd`, `pSE`, `pDec`, `pCRT`, `odd`) satisfying their clean-prefix specs, `maskRoutedProgram`
achieves BOTH forward `(p_coeff : ℂ) • maskWordFourier (k + 2)` AND compact-inverse
`(p_coeff : ℂ) • maskWordFourierInverse (k + 2)` blocks with
`1 - 1 / (4 * (2 : ℝ)^(k + 2)) ≤ p_coeff ∧ p_coeff ≤ 1`. -/
theorem uniform_maskRouted_forward_inverse (k s : ℕ) (budget : 32 * (2 * (k + 2) + 5) ≤ s)
    (A R R₁ S₁ R₂ S₂ P Q P' Q' D : Paper.Composition.Register)
    (pAdd : Program (Words (k + 2) ⊕ D.Wire))
    (hpAdd : ∀ φ : Ket (Words (k + 2)), run pAdd (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv (k + 2) (w ∘ (wordsEquiv (k + 2)).symm) ∘ wordsEquiv (k + 2)))
    (odd : Program (Words (k + 2)))
    (ho : run odd (basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k + 1) (x ∘ Sum.inl) else 0)
    (pProd1 : Program ((Words (k + 2) ⊕ Fin (k + 2)) ⊕ P.Wire))
    (hpProd1 : ∀ φ : Ket (Words (k + 2) ⊕ Fin (k + 2)),
      run pProd1 (cleanInput φ) = cleanInput (φ ∘ writeMove (maskProduct (k + 2))))
    (pAddF : Program (Words (k + 2) ⊕ Q.Wire))
    (hpAddF : ∀ φ : Ket (Words (k + 2)), run pAddF (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv (k + 2) (w ∘ (wordsEquiv (k + 2)).symm) ∘ wordsEquiv (k + 2)))
    (pProd2 : Program ((Words (k + 2) ⊕ Fin (k + 2)) ⊕ P'.Wire))
    (hpProd2 : ∀ φ : Ket (Words (k + 2) ⊕ Fin (k + 2)),
      run pProd2 (cleanInput φ) = cleanInput (φ ∘ writeMove (maskProduct (k + 2))))
    (pSubU : Program (Words (k + 2) ⊕ Q'.Wire))
    (hpSubU : ∀ φ : Ket (Words (k + 2)), run pSubU (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceSubInv (k + 2) (w ∘ (wordsEquiv (k + 2)).symm) ∘ wordsEquiv (k + 2)))
    (pSE1 : Program ((MaskSamples (k + 2) (s + s) ⊕ Fin (k + 2)) ⊕ R₁.Wire))
    (hpSE1 : ∀ φ : Ket (MaskSamples (k + 2) (s + s) ⊕ Fin (k + 2)),
      run pSE1 (cleanInput φ) = cleanInput (φ ∘ writeMove (sampleExponent (k + 2) (s + s))))
    (pAdd1 : Program (Words (k + 2) ⊕ S₁.Wire))
    (hpAdd1 : ∀ φ : Ket (Words (k + 2)), run pAdd1 (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceAddInv (k + 2) (w ∘ (wordsEquiv (k + 2)).symm) ∘ wordsEquiv (k + 2)))
    (pSE2 : Program ((MaskSamples (k + 2) (s + s) ⊕ Fin (k + 2)) ⊕ R₂.Wire))
    (hpSE2 : ∀ φ : Ket (MaskSamples (k + 2) (s + s) ⊕ Fin (k + 2)),
      run pSE2 (cleanInput φ) = cleanInput (φ ∘ writeMove (sampleExponent (k + 2) (s + s))))
    (pSub2 : Program (Words (k + 2) ⊕ S₂.Wire))
    (hpSub2 : ∀ φ : Ket (Words (k + 2)), run pSub2 (cleanInput φ) =
      cleanInput (φ ∘ fun w => inPlaceSubInv (k + 2) (w ∘ (wordsEquiv (k + 2)).symm) ∘ wordsEquiv (k + 2)))
    (pDec : Program (MaskEstimatorWire (k + 2) s A.Wire))
    (hpDec : ∀ φ : Ket (Transcript (k + 2) s ⊕ Fin (k + 2)),
      run pDec (cleanInput φ) = cleanInput (φ ∘ writeMove (maskEstimatorDecode (k + 2) s)))
    (pQuot : Program ((QuotientInput (k + 2) ⊕ QuotientOutput (k + 2)) ⊕ R.Wire))
    (hpQuot : ∀ φ : Ket (QuotientInput (k + 2) ⊕ QuotientOutput (k + 2)),
      run pQuot (cleanInput φ) = cleanInput (φ ∘ writeMove (guardedMaskQuotient (k + 2)))) :
    let n := k + 2
    let F := MaskPhasePrivate n P.Wire Q.Wire
    let U := MaskPhasePrivate n P'.Wire Q'.Wire
    let addProg : Program (Words n ⊕ D.Wire) :=
      parallel (parallel [Seed.Native.allH n] ([] : Program (Fin n))) ([] : Program D.Wire) ++ pAdd
    let pPrep : Program (MaskPhaseWire n P.Wire Q.Wire) :=
      parallel (parallel (parallel ([] : Program (Fin n)) [Seed.Native.allH n]) ([] : Program (Fin n)))
        ([] : Program (P.Wire ⊕ (Fin n ⊕ Q.Wire))) ++
      (pProd1.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P.Wire) (S := Q.Wire) n)) ++
       pAddF.map (Layer.rename (expPhaseEmbed2 (I := Words n) (R := P.Wire) (S := Q.Wire) n)) ++
       pProd1.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P.Wire) (S := Q.Wire) n)))
    let pUnmask : Program (MaskPhaseWire n P'.Wire Q'.Wire) :=
      pProd2.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P'.Wire) (S := Q'.Wire) n)) ++
      pSubU.map (Layer.rename (expPhaseEmbed2 (I := Words n) (R := P'.Wire) (S := Q'.Wire) n)) ++
      pProd2.map (Layer.rename (expPhaseEmbed1 (I := Words n) (R := P'.Wire) (S := Q'.Wire) n))
    let prepare : Program (MaskFourierSpine n ⊕ (F ⊕ U)) := maskRouteStage (E := U) pPrep
    let unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)) :=
      (maskRouteStage (E := F) pUnmask).map (Layer.rename (maskFourierSwap n U F).toEmbedding)
    let pBatch1 := [Seed.Native.allH ((s + s) * n)].map
        (Layer.rename (batchHadamardEmbed (R := R₁.Wire) (S := S₁.Wire) n (s + s))) ++
      (pSE1.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := R₁.Wire) (S := S₁.Wire) n)) ++
       pAdd1.map (Layer.rename (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := R₁.Wire) (S := S₁.Wire) n)) ++
       pSE1.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := R₁.Wire) (S := S₁.Wire) n)))
    let pBatch2 := [Seed.Native.allH ((s + s) * n)].map
        (Layer.rename (batchHadamardEmbed (R := R₂.Wire) (S := S₂.Wire) n (s + s))) ++
      (pSE2.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := R₂.Wire) (S := S₂.Wire) n)) ++
       pSub2.map (Layer.rename (expPhaseEmbed2 (I := MaskSamples n (s + s)) (R := R₂.Wire) (S := S₂.Wire) n)) ++
       pSE2.map (Layer.rename (expPhaseEmbed1 (I := MaskSamples n (s + s)) (R := R₂.Wire) (S := S₂.Wire) n)))
    let pTr1 := pBatch1.map (Layer.rename (batchTranscriptEquiv n s R₁.Wire S₁.Wire).toEmbedding)
    let pTr2 := pBatch2.map (Layer.rename (batchTranscriptEquiv n s R₂.Wire S₂.Wire).toEmbedding)
    let prep :=
      pTr1.map (Layer.rename (middlePrepEmbed1 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) ++
      pTr2.map (Layer.rename (middlePrepEmbed2 n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire))
    let pRO1 := (batchReadout n s).map (Layer.rename (estReadoutEmbed1 n s A.Wire R.Wire))
    let pRO2 := (batchReadout n s).map (Layer.rename (estReadoutEmbed2 n s A.Wire R.Wire))
    let pRO1Inv := (Inverse.compact (batchReadout n s)).map (Layer.rename (estReadoutEmbed1 n s A.Wire R.Wire))
    let pRO2Inv := (Inverse.compact (batchReadout n s)).map (Layer.rename (estReadoutEmbed2 n s A.Wire R.Wire))
    let pDec1 := pDec.map (Layer.rename (estDecEmbed1 n s A.Wire R.Wire))
    let pDec2 := pDec.map (Layer.rename (estDecEmbed2 n s A.Wire R.Wire))
    let est := (pRO1 ++ pDec1) ++ (pRO2 ++ pDec2) ++
      pQuot.map (Layer.rename (estQuotEmbed n s A.Wire R.Wire)) ++
      (pDec2 ++ pRO2Inv) ++ (pDec1 ++ pRO1Inv)
    let middle := prep ++ parallel est ([] : Program (MaskSampleSupport n R₁.Wire S₁.Wire ⊕ MaskSampleSupport n R₂.Wire S₂.Wire)) ++
      Inverse.compact prep
    let addPorts := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    let ports := maskRoutedCatalystPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D.Wire
    letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut ports)
    let e := Manuscript.Pair.placeEquiv ports
    let q := maskRoutedProgram (Manuscript.Pair.placeProg addPorts addProg) odd prepare unmask middle
    let r := maskScalar (fourierEstimatorWeight k s)
    (1 - 1 / (4 * (2 : ℝ) ^ n) ≤ r ∧ r ≤ 1) ∧
    (∀ ψ : Ket (Fin n),
      relabel e (maskWorkProjection (relabel e.symm (run q (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourier n ψ))) ∧
    (∀ ψ : Ket (Fin n),
      relabel e (maskWorkProjection (relabel e.symm (run (Inverse.compact q) (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourierInverse n ψ))) := by
  intro n F U addProg pPrep pUnmask prepare unmask pBatch1 pBatch2 pTr1 pTr2 prep
    pRO1 pRO2 pRO1Inv pRO2Inv pDec1 pDec2 est middle addPorts ports e q r
  letI : Fintype (Manuscript.Pair.PlaceOut ports) := Fintype.ofFinite _
  have haddCert := uniform_add_cert n pAdd hpAdd
  obtain ⟨hprepCert, hunmaskCert, hprepInvCert⟩ :=
    uniform_prepare_unmask_certs n pProd1 hpProd1 pAddF hpAddF pProd2 hpProd2 pSubU hpSubU
  have hestCert := uniform_estimator_full_weight k s pDec hpDec pQuot hpQuot
  have hbp1 := uniform_batch_on_transcript_sector n s false pBatch1 (fun scale z ψ => by
    obtain ⟨h1, _, h3⟩ := uniform_batch_prep_sector n (s + s) false pSE1 hpSE1 pAdd1 hpAdd1 scale z ψ
    exact ⟨h1, h3⟩)
  have hbp2 := uniform_batch_on_transcript_sector n s true pBatch2 (fun scale z ψ => by
    obtain ⟨h1, _, h3⟩ := uniform_batch_prep_sector n (s + s) true pSE2 hpSE2 pSub2 hpSub2 scale z ψ
    exact ⟨h1, h3⟩)
  obtain ⟨hsector, hcoeff⟩ := uniform_middle_sector_and_basis k s A R R₁ S₁ R₂ S₂ pTr1 pTr2 est
    (fun scale a => by
      have h1 := hbp1 scale (-1) a
      simpa only [Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul] using h1)
    (fun scale z a => by
      have h2 := hbp2 scale (wordResidue (wordValue z)) a
      simpa only [↓reduceIte] using h2)
    hestCert
  have hfwd : ∀ ψ : Ket (Fin n),
      relabel e (maskWorkProjection (relabel e.symm (run q (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourier n ψ)) := by
    refine mask_routed_work_block_of_basis e q (gradient n) ((r : ℂ) • maskWordFourier n) ?_
    intro x v g
    have h := hcoeff addProg odd prepare unmask x g v haddCert ho hprepCert hunmaskCert
    dsimp only at h
    have hglue : Manuscript.Pair.glue ports (Sum.elim v g) (fun _ => false) =
        Sum.elim (Sum.elim v g) (fun _ => false) ∘ e.symm := by
      funext j; simp [Manuscript.Pair.glue, e]
    rw [mask_prefix_input_eq_clean, hglue] at h
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mask_word_fourier_basis]
    exact h
  have hinv : ∀ ψ : Ket (Fin n),
      relabel e (maskWorkProjection (relabel e.symm (run (Inverse.compact q) (relabel e (maskCatalystInput (gradient n) ψ))))) =
        relabel e (maskCatalystInput (gradient n) ((r : ℂ) • maskWordFourierInverse n ψ)) := by
    apply mask_routed_projected_inverse e q r hfwd
    intro ψ
    apply mask_routed_inverse_sector_from_middle addProg odd prepare unmask middle ψ
    exact mask_central_inverse_sector k s A R R₁ S₁ R₂ S₂ P Q P' Q' D middle hsector odd ho ψ
      prepare unmask hprepInvCert hunmaskCert
  exact ⟨maskScalar_concrete_bounds k s budget, hfwd, hinv⟩

end DepthReduction.Uniform.CatalyticQFTUniform
