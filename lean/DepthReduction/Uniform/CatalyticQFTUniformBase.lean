module

public import DepthReduction.Uniform.ArithmeticUniform
public import DepthReduction.Exact.CatalyticQFTSector

/-! # Base uniform combinators and arithmetic building blocks for Catalytic QFT

Provides shared strict-logspace combinators and verified bridges between `ArithmeticUniform`
flat-wire circuits (`Fin W`, `cleanPrefix`) and `Exact.CatalyticQFT` structured registers
(`Words n`, `maskCatalystInput`, `maskWorkProjection`), plus constant-depth (`≤ H₀`)
strict-logspace emitters for:
- `emitMaskProduct` (`maskProduct n` modulo `2 ^ n`),
- `emitSampleExponent` (`sampleExponent n L` modulo `2 ^ n`). -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 1: Depth-cap helper, branching transducer, and inverse/padding bridges -/

theorem le_stepDepthCap_of_linear {d h : ℕ} (hd : d ≤ 100 * h + 500) (hh : h = H₀) :
    d ≤ MainUniform.stepDepthCap := by
  subst hh; exact hd

/-- Branch between two strict-logspace transducers based on a position-0 `Query` condition
(nonzero selects `mYes`, zero selects `mNo`). -/
def selectTransducer (cond : Query) (mYes mNo : Transducer) : Transducer where
  lengthQuery := chooseEqQ (constQ cond) (smallQuery 0) mNo.lengthQuery mYes.lengthQuery
  bitQuery := chooseEqQ (constQ cond) (smallQuery 0) mNo.bitQuery mYes.bitQuery

theorem selectTransducer_output_ne_zero (cond : Query) (mYes mNo : Transducer) (t : Input)
    (h : cond.eval t 0 ≠ 0) :
    (selectTransducer cond mYes mNo).output t = mYes.output t := by
  apply Input.eq_of_read
  · change (chooseEqQ (constQ cond) (smallQuery 0) mNo.lengthQuery mYes.lengthQuery).eval t 0 =
      mYes.lengthQuery.eval t 0
    rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_right h]
  · intro i
    have hlen : (selectTransducer cond mYes mNo).lengthQuery.eval t 0 = mYes.lengthQuery.eval t 0 := by
      change (chooseEqQ (constQ cond) (smallQuery 0) mNo.lengthQuery mYes.lengthQuery).eval t 0 = _
      rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_right h]
    simp only [Transducer.output, Input.read, hlen]
    by_cases hi : i < mYes.lengthQuery.eval t 0
    · rw [dite_eq_left hi, dite_eq_left hi]
      change ((chooseEqQ (constQ cond) (smallQuery 0) mNo.bitQuery mYes.bitQuery).eval t i).testBit 0 = _
      rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_right h]
    · rw [dite_eq_right hi, dite_eq_right hi]

theorem selectTransducer_output_eq_zero (cond : Query) (mYes mNo : Transducer) (t : Input)
    (h : cond.eval t 0 = 0) :
    (selectTransducer cond mYes mNo).output t = mNo.output t := by
  apply Input.eq_of_read
  · change (chooseEqQ (constQ cond) (smallQuery 0) mNo.lengthQuery mYes.lengthQuery).eval t 0 =
      mNo.lengthQuery.eval t 0
    rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_left h]
  · intro i
    have hlen : (selectTransducer cond mYes mNo).lengthQuery.eval t 0 = mNo.lengthQuery.eval t 0 := by
      change (chooseEqQ (constQ cond) (smallQuery 0) mNo.lengthQuery mYes.lengthQuery).eval t 0 = _
      rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_left h]
    simp only [Transducer.output, Input.read, hlen]
    by_cases hi : i < mNo.lengthQuery.eval t 0
    · rw [dite_eq_left hi, dite_eq_left hi]
      change ((chooseEqQ (constQ cond) (smallQuery 0) mNo.bitQuery mYes.bitQuery).eval t i).testBit 0 = _
      rw [chooseEqQ_eval, constQ_eval, smallQuery_eval, ite_eq_left h]
    · rw [dite_eq_right hi, dite_eq_right hi]

/-- Surjectivity of `linearRun p` on finite wire spaces (since `Inverse.compact p` is a left inverse). -/
theorem run_surjective {W : Type} [Fintype W] [DecidableEq W] (p : Program W) :
    Function.Surjective (linearRun p) := by
  apply LinearMap.surjective_of_injective
  intro x y he
  simp only [linearRun_apply] at he
  simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) he

/-- `Inverse.compact p` is also a right inverse of `p` on finite wire spaces. -/
theorem compact_cancel_right {W : Type} [Fintype W] [DecidableEq W] (p : Program W) (ψ : Ket W) :
    run p (run (Inverse.compact p) ψ) = ψ := by
  obtain ⟨φ, hφ⟩ := run_surjective p ψ
  rw [linearRun_apply] at hφ
  rw [← hφ, Inverse.compact_cancel]

/-- `InversePaddedNative.program` has identical unitary action to `Inverse.compact`. -/
theorem inversePadded_eq_compact {W : Type} [Fintype W] [DecidableEq W] (p : Program W) (ψ : Ket W) :
    run (InversePaddedNative.program p) ψ = run (Inverse.compact p) ψ := by
  obtain ⟨φ, hφ⟩ := run_surjective p ψ
  rw [linearRun_apply] at hφ
  rw [← hφ, InversePaddedNative.program_cancel, Inverse.compact_cancel]

/-- Any clean-prefix forward simulation automatically gives the corresponding clean-prefix
inverse simulation for `Inverse.compact`. -/
theorem inverseCompact_cleanPrefix_of_forward {w W : ℕ} (fits : w ≤ W)
    (p : Program (Fin w)) (q : Program (Fin W))
    (hfwd : ∀ ψ : Ket (Fin w), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ))
    (χ : Ket (Fin w)) :
    run (Inverse.compact q) (cleanPrefix fits χ) = cleanPrefix fits (run (Inverse.compact p) χ) := by
  have h1 : run q (cleanPrefix fits (run (Inverse.compact p) χ)) = cleanPrefix fits χ := by
    rw [hfwd, compact_cancel_right]
  have h2 := congrArg (run (Inverse.compact q)) h1
  rw [Inverse.compact_cancel] at h2
  exact h2.symm

/-- Same clean-prefix inverse preservation for `InversePaddedNative.program`. -/
theorem inversePadded_cleanPrefix_of_forward {w W : ℕ} (fits : w ≤ W)
    (p : Program (Fin w)) (q : Program (Fin W))
    (hfwd : ∀ ψ : Ket (Fin w), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ))
    (χ : Ket (Fin w)) :
    run (InversePaddedNative.program q) (cleanPrefix fits χ) =
      cleanPrefix fits (run (InversePaddedNative.program p) χ) := by
  rw [inversePadded_eq_compact, inversePadded_eq_compact]
  exact inverseCompact_cleanPrefix_of_forward fits p q hfwd χ

/-- Strict-logspace inverse transducer wrapper returning `InversePaddedNative.program p`. -/
def emitInverseCompact (m : Transducer) : Transducer :=
  InversePaddedNative.emit m (declaredCircuitWidth m)

theorem emitInverseCompact_read (m : Transducer) (t : Input) {w : ℕ} (p : Program (Fin w))
    (decoded : read (m.output t).toList = some ⟨w, p⟩) :
    ∃ pInv : Program (Fin w),
      read ((emitInverseCompact m).output t).toList = some ⟨w, pInv⟩ ∧
      depth pInv = 4 * depth p ∧
      ∀ ψ : Ket (Fin w), run pInv ψ = run (Inverse.compact p) ψ :=
  ⟨InversePaddedNative.program p,
    InversePaddedNative.emit_read_of_read m t p decoded,
    InversePaddedNative.program_depth p,
    inversePadded_eq_compact p⟩

theorem clamp_le (v W : ℕ) : (if v < W then v else 0) ≤ W := by
  split_ifs <;> omega

/-! ## Section 2: Bridges between `ArithmeticUniform` and `Exact.CatalyticQFT` -/

theorem wordEquiv_apply_testBit (n : ℕ) (a : BitVec n) (j : Fin n) :
    wordEquiv n a j = a.toNat.testBit j.val := rfl

theorem wordVal_eq_wordValue_toNat (n : ℕ) (x : Fin n → Bool) :
    wordVal x = (wordValue x).toNat := by
  have hbits : ∀ j : Fin n, x j = (wordValue x).toNat.testBit j.val := fun j => by
    have h1 := congrFun ((wordEquiv n).apply_symm_apply x) j
    rw [wordEquiv_apply_testBit] at h1
    exact h1.symm
  have hlt : (wordValue x).toNat < 2 ^ n := (wordValue x).isLt
  have hsum : ∑ j : Fin n, ((wordValue x).toNat.testBit j.val).toNat * 2 ^ j.val =
      (wordValue x).toNat := by
    have h1 := Exact.CatalyticQFT.maskBinary_weight n (wordValue x).toNat hlt
    calc
      ∑ j : Fin n, ((wordValue x).toNat.testBit j.val).toNat * 2 ^ j.val
          = ∑ j : Fin n, 2 ^ j.val * ((wordValue x).toNat.testBit j.val).toNat :=
            Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
      _ = (wordValue x).toNat := h1
  unfold wordVal
  calc
    ∑ j : Fin n, (x j).toNat * 2 ^ j.val
        = ∑ j : Fin n, ((wordValue x).toNat.testBit j.val).toNat * 2 ^ j.val :=
          Finset.sum_congr rfl fun j _ => by rw [hbits j]
    _ = (wordValue x).toNat := hsum

/-- Canonical wire equivalence `Words n ≃ Fin (2 * n)` (`inl i ↦ i`, `inr i ↦ n + i`). -/
def wordsEquiv (n : ℕ) : Words n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] theorem wordsEquiv_inl_val (n : ℕ) (i : Fin n) : (wordsEquiv n (.inl i)).val = i.val := by
  simp [wordsEquiv]

@[simp] theorem wordsEquiv_inr_val (n : ℕ) (i : Fin n) :
    (wordsEquiv n (.inr i)).val = n + i.val := by
  simp [wordsEquiv, Nat.add_comm]

/-- Canonical wire equivalence `(Words n ⊕ Fin work) ≃ Fin (2 * n + work)`. -/
def wordsWorkEquiv (n work : ℕ) : (Words n ⊕ Fin work) ≃ Fin (2 * n + work) :=
  (Equiv.sumCongr (wordsEquiv n) (Equiv.refl (Fin work))).trans finSumFinEquiv

@[simp] theorem wordsWorkEquiv_inl_inl_val (n work : ℕ) (i : Fin n) :
    (wordsWorkEquiv n work (.inl (.inl i))).val = i.val := by
  simp [wordsWorkEquiv]

@[simp] theorem wordsWorkEquiv_inl_inr_val (n work : ℕ) (i : Fin n) :
    (wordsWorkEquiv n work (.inl (.inr i))).val = n + i.val := by
  simp [wordsWorkEquiv]

@[simp] theorem wordsWorkEquiv_inr_val (n work : ℕ) (w : Fin work) :
    (wordsWorkEquiv n work (.inr w)).val = 2 * n + w.val := by
  simp [wordsWorkEquiv, Nat.add_comm]

/-- Relating `inPlaceAddInv w` to `SubtractionWrite.subtraction` via `wordsEquiv w`. -/
theorem inPlaceAddInv_eq_subtraction (w : ℕ) (x : Fin (2 * w) → Bool) :
    inPlaceAddInv w x ∘ wordsEquiv w = Exact.SubtractionWrite.subtraction (x ∘ wordsEquiv w) := by
  let a := wordValue ((x ∘ wordsEquiv w) ∘ Sum.inl)
  let b := wordValue ((x ∘ wordsEquiv w) ∘ Sum.inr)
  have ea : wordEquiv w a = (x ∘ wordsEquiv w) ∘ Sum.inl := (wordEquiv w).apply_symm_apply _
  have eb : wordEquiv w b = (x ∘ wordsEquiv w) ∘ Sum.inr := (wordEquiv w).apply_symm_apply _
  have henc : Exact.SubtractionPreparation.encode a b = x ∘ wordsEquiv w := by
    funext q; rcases q with j | j
    · exact congrFun ea j
    · exact congrFun eb j
  rw [← henc, Exact.SubtractionWrite.subtraction_correct]
  have ha_val : wordVal (fun j : Fin w => x ⟨j.val, by omega⟩) = a.toNat := by
    have hfn : (fun j : Fin w => x ⟨j.val, by omega⟩) = (x ∘ wordsEquiv w) ∘ Sum.inl := by
      funext j; exact congrArg x (Fin.ext (wordsEquiv_inl_val w j).symm)
    rw [hfn]; exact wordVal_eq_wordValue_toNat w _
  have hb_val : wordVal (fun j : Fin w => x ⟨w + j.val, by omega⟩) = b.toNat := by
    have hfn : (fun j : Fin w => x ⟨w + j.val, by omega⟩) = (x ∘ wordsEquiv w) ∘ Sum.inr := by
      funext j; exact congrArg x (Fin.ext (wordsEquiv_inr_val w j).symm)
    rw [hfn]; exact wordVal_eq_wordValue_toNat w _
  have hsub_val : (((b.toNat : ZMod (2 ^ w)) - (a.toNat : ZMod (2 ^ w))).val) = (b - a).toNat := by
    have hne : NeZero (2 ^ w) := ⟨by positivity⟩
    have hcast : ((b - a).toNat : ZMod (2 ^ w)) = (b.toNat : ZMod (2 ^ w)) - (a.toNat : ZMod (2 ^ w)) := by
      have h1 : wordResidue (b - a) = wordResidue b - wordResidue a := wordResidue_sub b a
      simpa [wordResidue] using h1
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (b - a).isLt]
  funext q
  rcases q with j | j
  · change inPlaceAddInv w x (wordsEquiv w (.inl j)) = wordEquiv w a j
    rw [ea]
    unfold inPlaceAddInv
    rw [ite_eq_right (by rw [wordsEquiv_inl_val]; omega)]
    rfl
  · change inPlaceAddInv w x (wordsEquiv w (.inr j)) = wordEquiv w (b - a) j
    rw [wordEquiv_apply_testBit]
    unfold inPlaceAddInv
    rw [ite_eq_left (by rw [wordsEquiv_inr_val]; omega), wordsEquiv_inr_val,
      show w + j.val - w = j.val by omega, ha_val, hb_val, hsub_val]

/-- Relabelling a flat `Fin W` circuit (`2 * n ≤ W`) to `Words n ⊕ Fin (W - 2 * n)`. -/
def wordsWorkOfFlat (n W : ℕ) (fits : 2 * n ≤ W) : (Words n ⊕ Fin (W - 2 * n)) ≃ Fin W :=
  (wordsWorkEquiv n (W - 2 * n)).trans (finCongr (by omega))

@[simp] theorem wordsWorkOfFlat_inl_inl_val (n W : ℕ) (fits : 2 * n ≤ W) (i : Fin n) :
    (wordsWorkOfFlat n W fits (.inl (.inl i))).val = i.val := by
  simp [wordsWorkOfFlat]

@[simp] theorem wordsWorkOfFlat_inl_inr_val (n W : ℕ) (fits : 2 * n ≤ W) (i : Fin n) :
    (wordsWorkOfFlat n W fits (.inl (.inr i))).val = n + i.val := by
  simp [wordsWorkOfFlat]

@[simp] theorem wordsWorkOfFlat_inr_val (n W : ℕ) (fits : 2 * n ≤ W) (w : Fin (W - 2 * n)) :
    (wordsWorkOfFlat n W fits (.inr w)).val = 2 * n + w.val := by
  simp [wordsWorkOfFlat]

theorem wordsWorkOfFlat_cleanPrefix {n W0 W1 : ℕ} (fits0 : 2 * n ≤ W0) (fits : W0 ≤ W1)
    (γ : Ket (Fin n)) (ψ : Ket (Fin n)) :
    cleanPrefix fits (relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ ψ)) =
      relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) (maskCatalystInput γ ψ) := by
  funext x
  simp only [cleanPrefix, relabel, cleanInput, maskCatalystInput, Function.comp_apply,
    writePrefixClean_iff, tensor, LinearMap.coe_mk, AddHom.coe_mk]
  have h1_iff :
      ((∀ q : Fin W1, W0 ≤ q.val → x q = false) ∧
       (∀ w : Fin (W0 - 2 * n), x (writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w)))) = false)) ↔
      (∀ w : Fin (W1 - 2 * n), x (wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w)) = false) := by
    constructor
    · rintro ⟨hhi, hlo⟩ w
      by_cases hlt : 2 * n + w.val < W0
      · have hfin : wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w) =
            writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr ⟨w.val, by omega⟩))) :=
          Fin.ext (by
            rw [writePrefixLayout_left_val, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])
        rw [hfin]; exact hlo ⟨w.val, by omega⟩
      · exact hhi _ (by rw [wordsWorkOfFlat_inr_val]; omega)
    · intro hall
      refine ⟨fun q hq => ?_, fun w => ?_⟩
      · have hfin : q = wordsWorkOfFlat n W1 (fits0.trans fits) (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) :=
          Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)
        rw [hfin]; exact hall ⟨q.val - 2 * n, by have := q.isLt; omega⟩
      · have hfin : writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w))) =
            wordsWorkOfFlat n W1 (fits0.trans fits) (.inr ⟨w.val, by have := w.isLt; omega⟩) :=
          Fin.ext (by
            rw [writePrefixLayout_left_val, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])
        rw [hfin]; exact hall ⟨w.val, by have := w.isLt; omega⟩
  by_cases hc : ∀ w : Fin (W1 - 2 * n), x (wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w)) = false
  · obtain ⟨hhi, hlo⟩ := h1_iff.mpr hc
    rw [ite_eq_left hhi, ite_eq_left hlo, ite_eq_left hc]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply congrArg ψ; funext i; apply congrArg x; apply Fin.ext
      rw [writePrefixLayout_left_val, wordsWorkOfFlat_inl_inl_val, wordsWorkOfFlat_inl_inl_val]
    · apply congrArg γ; funext i; apply congrArg x; apply Fin.ext
      rw [writePrefixLayout_left_val, wordsWorkOfFlat_inl_inr_val, wordsWorkOfFlat_inl_inr_val]
  · rw [ite_eq_right hc]
    by_cases hhi : ∀ q : Fin W1, W0 ≤ q.val → x q = false
    · rw [ite_eq_left hhi]
      have hnlo : ¬ ∀ w : Fin (W0 - 2 * n),
          x (writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w)))) = false :=
        fun hlo => hc (h1_iff.mp ⟨hhi, hlo⟩)
      rw [ite_eq_right hnlo]
    · rw [ite_eq_right hhi]

theorem wordsWorkOfFlat_cleanPrefix_proj {n W0 W1 : ℕ} (fits0 : 2 * n ≤ W0) (fits : W0 ≤ W1)
    (χ : Ket (Fin W0)) :
    relabel (wordsWorkOfFlat n W1 (fits0.trans fits))
      (maskWorkProjection (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)).symm (cleanPrefix fits χ))) =
      cleanPrefix fits (relabel (wordsWorkOfFlat n W0 fits0)
        (maskWorkProjection (relabel (wordsWorkOfFlat n W0 fits0).symm χ))) := by
  funext x
  simp only [relabel, maskWorkProjection, cleanPrefix, cleanInput, Function.comp_apply,
    writePrefixClean_iff, LinearMap.coe_mk, AddHom.coe_mk]
  have h1_iff :
      ((∀ q : Fin W1, W0 ≤ q.val → x q = false) ∧
       (∀ w : Fin (W0 - 2 * n), x (writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w)))) = false)) ↔
      (∀ w : Fin (W1 - 2 * n), x (wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w)) = false) := by
    constructor
    · rintro ⟨hhi, hlo⟩ w
      by_cases hlt : 2 * n + w.val < W0
      · have hfin : wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w) =
            writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr ⟨w.val, by omega⟩))) :=
          Fin.ext (by
            rw [writePrefixLayout_left_val, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])
        rw [hfin]; exact hlo ⟨w.val, by omega⟩
      · exact hhi _ (by rw [wordsWorkOfFlat_inr_val]; omega)
    · intro hall
      refine ⟨fun q hq => ?_, fun w => ?_⟩
      · have hfin : q = wordsWorkOfFlat n W1 (fits0.trans fits) (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) :=
          Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)
        rw [hfin]; exact hall ⟨q.val - 2 * n, by have := q.isLt; omega⟩
      · have hfin : writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w))) =
            wordsWorkOfFlat n W1 (fits0.trans fits) (.inr ⟨w.val, by have := w.isLt; omega⟩) :=
          Fin.ext (by
            rw [writePrefixLayout_left_val, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])
        rw [hfin]; exact hall ⟨w.val, by have := w.isLt; omega⟩
  have hcomp1 : (x ∘ wordsWorkOfFlat n W1 (fits0.trans fits)) ∘ (wordsWorkOfFlat n W1 (fits0.trans fits)).symm = x := by
    funext r; exact congrArg x (Equiv.apply_symm_apply _ r)
  have hcomp0 : (((x ∘ writePrefixLayout W0 W1 fits) ∘ Sum.inl) ∘ wordsWorkOfFlat n W0 fits0) ∘
      (wordsWorkOfFlat n W0 fits0).symm = (x ∘ writePrefixLayout W0 W1 fits) ∘ Sum.inl := by
    funext r; exact congrArg ((x ∘ writePrefixLayout W0 W1 fits) ∘ Sum.inl) (Equiv.apply_symm_apply _ r)
  have hiff_hi :
      (∀ a : Fin (W1 - W0),
        x ((wordsWorkOfFlat n W1 (fits0.trans fits)) ((wordsWorkOfFlat n W1 (fits0.trans fits)).symm
          (writePrefixLayout W0 W1 fits (.inr a)))) = false) ↔
      (∀ q : Fin W1, W0 ≤ q.val → x q = false) := by
    have hsimp : ∀ a : Fin (W1 - W0),
        (wordsWorkOfFlat n W1 (fits0.trans fits)) ((wordsWorkOfFlat n W1 (fits0.trans fits)).symm
          (writePrefixLayout W0 W1 fits (.inr a))) = writePrefixLayout W0 W1 fits (.inr a) :=
      fun a => Equiv.apply_symm_apply _ _
    simp_rw [hsimp]
    exact writePrefixClean_iff fits x
  by_cases hc : ∀ w : Fin (W1 - 2 * n), x (wordsWorkOfFlat n W1 (fits0.trans fits) (.inr w)) = false
  · obtain ⟨hhi, hlo⟩ := h1_iff.mpr hc
    rw [ite_eq_left hc, ite_eq_left (hiff_hi.mpr hhi), ite_eq_left hhi, ite_eq_left hlo, hcomp1, hcomp0]
  · rw [ite_eq_right hc]
    by_cases hhi : ∀ q : Fin W1, W0 ≤ q.val → x q = false
    · rw [ite_eq_left hhi]
      have hnlo : ¬ ∀ w : Fin (W0 - 2 * n),
          x (writePrefixLayout W0 W1 fits (.inl (wordsWorkOfFlat n W0 fits0 (.inr w)))) = false :=
        fun hlo => hc (h1_iff.mp ⟨hhi, hlo⟩)
      rw [ite_eq_right hnlo]
    · rw [ite_eq_right hhi]

/-- Compiling a flat circuit via `MainUniform.compileStep` (or any clean-prefix preserving step)
preserves its catalyst-sector `maskWorkProjection` block encoding in BOTH directions. -/
theorem block_cleanPrefix_preserve {n W0 W1 : ℕ} (fits0 : 2 * n ≤ W0) (fits : W0 ≤ W1)
    (p : Program (Fin W0)) (q : Program (Fin W1))
    (hfwd : ∀ ψ : Ket (Fin W0), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ))
    (γ : Ket (Fin n)) (T : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hblock : ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W0 fits0).symm
        (run p (relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ (T ψ)) :
    ∀ ψ : Ket (Fin n),
      maskWorkProjection (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)).symm
        (run q (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) (maskCatalystInput γ ψ)))) =
      maskCatalystInput γ (T ψ) := by
  intro ψ
  have h1 : run q (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) (maskCatalystInput γ ψ)) =
      cleanPrefix fits (run p (relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ ψ))) := by
    rw [← wordsWorkOfFlat_cleanPrefix fits0 fits γ ψ, hfwd]
  have h2 := wordsWorkOfFlat_cleanPrefix_proj fits0 fits
    (run p (relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ ψ)))
  rw [← h1, hblock ψ, wordsWorkOfFlat_cleanPrefix fits0 fits γ (T ψ)] at h2
  have h3 := congrArg (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)).symm) h2
  have hcancel (ξ : Ket (Words n ⊕ Fin (W1 - 2 * n))) :
      relabel (wordsWorkOfFlat n W1 (fits0.trans fits)).symm
        (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) ξ) = ξ := by
    funext y; simp [relabel, Function.comp_def]
  rwa [hcancel, hcancel] at h3

/-- Same preservation for exact (zero-postselection) catalyst-sector unitary implementations. -/
theorem exact_cleanPrefix_preserve {n W0 W1 : ℕ} (fits0 : 2 * n ≤ W0) (fits : W0 ≤ W1)
    (p : Program (Fin W0)) (q : Program (Fin W1))
    (hfwd : ∀ ψ : Ket (Fin W0), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ))
    (γ : Ket (Fin n)) (T : Ket (Fin n) →ₗ[ℂ] Ket (Fin n))
    (hexact : ∀ ψ : Ket (Fin n),
      run p (relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ ψ)) =
        relabel (wordsWorkOfFlat n W0 fits0) (maskCatalystInput γ (T ψ))) :
    ∀ ψ : Ket (Fin n),
      run q (relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) (maskCatalystInput γ ψ)) =
        relabel (wordsWorkOfFlat n W1 (fits0.trans fits)) (maskCatalystInput γ (T ψ)) := by
  intro ψ
  rw [← wordsWorkOfFlat_cleanPrefix fits0 fits γ ψ, hfwd, hexact ψ,
    wordsWorkOfFlat_cleanPrefix fits0 fits γ (T ψ)]

private theorem layer_eq_of_gates {W : Type} [DecidableEq W] {l1 l2 : Layer W}
    (h : l1.gates = l2.gates) : l1 = l2 := by
  cases l1; cases l2; cases h; rfl

private theorem gate_rename_comp {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (u : Gate A) :
    (u.rename f).rename g = u.rename (f.trans g) := by
  cases u <;> simp [Gate.rename, Finset.map_map]

/-- Renaming a circuit onto the left side of a product decomposition acts on the left tensor factor. -/
theorem rename_left_tensor_run {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ≃ W) (p : Program A) (ψ : Ket A) (χ : Ket B) :
    run (p.map (Layer.rename (Function.Embedding.inl.trans e.toEmbedding))) (relabel e (tensor ψ χ)) =
      relabel e (tensor (run p ψ) χ) := by
  have hpar : parallel p ([] : Program B) = p.map (parallelLayer · idle) := by
    cases p <;> rfl
  have hmap : p.map (Layer.rename (Function.Embedding.inl.trans e.toEmbedding)) =
      (parallel p ([] : Program B)).map (Layer.rename e.toEmbedding) := by
    rw [hpar, List.map_map]
    apply List.map_congr_left
    intro l _
    apply layer_eq_of_gates
    simp only [Function.comp_apply, Layer.rename, parallelLayer, idle, List.map_nil, List.append_nil,
      List.map_map]
    apply List.map_congr_left
    intro g _
    exact (gate_rename_comp Function.Embedding.inl e.toEmbedding g).symm
  rw [hmap, rename_run, parallel_run, run_nil]

/-- Renaming a circuit onto the right side of a product decomposition acts on the right tensor factor. -/
theorem rename_right_tensor_run {A B W : Type} [DecidableEq A] [DecidableEq B] [DecidableEq W]
    (e : A ⊕ B ≃ W) (q : Program B) (ψ : Ket A) (χ : Ket B) :
    run (q.map (Layer.rename (Function.Embedding.inr.trans e.toEmbedding))) (relabel e (tensor ψ χ)) =
      relabel e (tensor ψ (run q χ)) := by
  have hmap : q.map (Layer.rename (Function.Embedding.inr.trans e.toEmbedding)) =
      (parallel ([] : Program A) q).map (Layer.rename e.toEmbedding) := by
    change q.map _ = (q.map (parallelLayer idle)).map _
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    apply layer_eq_of_gates
    simp only [Function.comp_apply, Layer.rename, parallelLayer, idle, List.map_nil, List.nil_append,
      List.map_map]
    apply List.map_congr_left
    intro g _
    exact (gate_rename_comp Function.Embedding.inr e.toEmbedding g).symm
  rw [hmap, rename_run, parallel_run, run_nil]

/-! ## Section 3: Constant-depth modular multiplication (`emitMaskProduct`) -/

/-- Out-of-place modular `2 ^ n` multiplication XOR bijection on `Fin (3 * n)`:
`|a, b, c⟩ ↦ |a, b, c ⊕ (a * b mod 2^n)⟩`. -/
def maskProductWord (n : ℕ) (x : Fin (3 * n) → Bool) : Fin (3 * n) → Bool :=
  fun q =>
    if 2 * n ≤ q.val then
      xor (x q) ((wordVal (wordA x) * wordVal (wordB x)).testBit (q.val - 2 * n))
    else x q

theorem maskProductWord_involutive (n : ℕ) : Function.Involutive (maskProductWord n) := by
  intro x
  have hA : wordA (maskProductWord n x) = wordA x := by
    funext j; simp [wordA, maskProductWord, show ¬ (2 * n ≤ j.val) by omega]
  have hB : wordB (maskProductWord n x) = wordB x := by
    funext j; simp [wordB, maskProductWord, show ¬ (2 * n ≤ n + j.val) by omega]
  funext q
  by_cases hq : 2 * n ≤ q.val
  · change (if 2 * n ≤ q.val then
        xor (maskProductWord n x q)
          ((wordVal (wordA (maskProductWord n x)) * wordVal (wordB (maskProductWord n x))).testBit (q.val - 2 * n))
      else maskProductWord n x q) = x q
    rw [ite_eq_left hq, hA, hB]
    unfold maskProductWord
    rw [ite_eq_left hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [maskProductWord, hq]

theorem maskProductWord_eq_maskProduct (n : ℕ) (x : Fin (3 * n) → Bool) (j : Fin n) :
    maskProductWord n x ⟨2 * n + j.val, by omega⟩ =
      xor (x ⟨2 * n + j.val, by omega⟩)
        (maskProduct n (Sum.elim (wordA x) (wordB x)) j) := by
  unfold maskProductWord
  rw [ite_eq_left (by dsimp; omega), show 2 * n + j.val - 2 * n = j.val by omega]
  apply congrArg (xor _)
  unfold maskProduct
  rw [wordEquiv_apply_testBit, BitVec.toNat_mul, Nat.testBit_mod_two_pow,
    decide_eq_true j.isLt, Bool.true_and]
  have hl : (Sum.elim (wordA x) (wordB x) ∘ Sum.inl) = wordA x := rfl
  have hr : (Sum.elim (wordA x) (wordB x) ∘ Sum.inr) = wordB x := rfl
  rw [hl, hr, ← wordVal_eq_wordValue_toNat, ← wordVal_eq_wordValue_toNat]

/-- Constant-depth (`≤ H₀`), strict-logspace out-of-place `n`-bit modular multiplication XOR emitter
`|a, b, c⟩ ↦ |a, b, c ⊕ (a * b mod 2^n)⟩` via schoolbook shifted-AND rows and `emitManySum n n`. -/
noncomputable def emitMaskProduct (nQ : Query) : Transducer :=
  let n := constQ nQ
  let n2 := mulQ n n
  let msM := emitManySum n n
  let msDataW := addQ n2 n
  let msScr := subQ (constQ (declaredCircuitWidth msM)) msDataW
  let aCopyBase := mulQ (smallQuery 3) n
  let bCopyBase := addQ aCopyBase n2
  let zeroBase := addQ bCopyBase n2
  let prodBase := addQ zeroBase n2
  let msScrBase := addQ prodBase n2
  let W := addQ msScrBase msScr
  let aFan := emitRangeFanout W n id (fun r => addQ aCopyBase (mulQ r n)) (fun _ => n)
  let bFan := emitRangeFanout W n (fun c => addQ n c) (fun c => addQ bCopyBase (mulQ c n)) (fun _ => n)
  let toffA (p : Query) : Query := addQ aCopyBase p
  let toffB (p : Query) : Query :=
    let r := divQ p n
    let j := modQ p n
    chooseLtQ j r (addQ zeroBase p) (addQ bCopyBase (addQ (mulQ (subQ j r) n) r))
  let toffT (p : Query) : Query := addQ prodBase p
  let toff := emitToffoliBank W n2 toffA toffB toffT
  let msPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n2 (addQ prodBase j')
        (chooseLtQ j' msDataW (addQ (mulQ (smallQuery 2) n) (subQ j' n2))
          (addQ msScrBase (subQ j' msDataW)))) j
  let tMS := routeCircuit msM W msPort
  let raw := serialGen aFan (serialGen bFan (serialGen toff
    (serialGen tMS (serialGen toff (serialGen bFan aFan)))))
  MainUniform.compileStep.comp raw

theorem emitMaskProduct_exact (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    ∃ (W : ℕ) (fits : 3 * n ≤ W) (p : Program (Fin W)),
      read ((emitMaskProduct nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitMaskProduct nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (3 * n)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ maskProductWord n) := by
  let n_Q := constQ nQ
  let n2_Q := mulQ n_Q n_Q
  have hn' : n_Q.eval t 0 = n := by rw [constQ_eval, hn]
  obtain ⟨W_ms, fitsMS, pMS, hMS_read, hMS_dep, _, hMS_act⟩ := emitManySum_exact n_Q n_Q t hn' hn'
  obtain ⟨clMS, hbytesMS, _⟩ := decodedWidthSource (emitManySum n_Q n_Q) t pMS hMS_read
  have hWms : (declaredCircuitWidth (emitManySum n_Q n_Q)).eval t 0 = W_ms :=
    declaredCircuitWidth_coded _ t ⟨W_ms, clMS⟩ hbytesMS 0
  let n2 := n * n
  let msDataW := n2 + n
  let msScr := W_ms - msDataW
  let aCopyBase := 3 * n
  let bCopyBase := aCopyBase + n2
  let zeroBase := bCopyBase + n2
  let prodBase := zeroBase + n2
  let msScrBase := prodBase + n2
  let W_raw := msScrBase + msScr
  let msDataW_Q := addQ n2_Q n_Q
  let msScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum n_Q n_Q))) msDataW_Q
  let aCopyBase_Q := mulQ (smallQuery 3) n_Q
  let bCopyBase_Q := addQ aCopyBase_Q n2_Q
  let zeroBase_Q := addQ bCopyBase_Q n2_Q
  let prodBase_Q := addQ zeroBase_Q n2_Q
  let msScrBase_Q := addQ prodBase_Q n2_Q
  let W_raw_Q := addQ msScrBase_Q msScr_Q
  have hQ (i : ℕ) :
      n_Q.eval t i = n ∧ n2_Q.eval t i = n2 ∧ msDataW_Q.eval t i = msDataW ∧
      msScr_Q.eval t i = msScr ∧ aCopyBase_Q.eval t i = aCopyBase ∧
      bCopyBase_Q.eval t i = bCopyBase ∧ zeroBase_Q.eval t i = zeroBase ∧
      prodBase_Q.eval t i = prodBase ∧ msScrBase_Q.eval t i = msScrBase ∧
      W_raw_Q.eval t i = W_raw := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h2 : n2_Q.eval t i = n2 := by simp only [n2_Q, mulQ_eval, h1]; rfl
    have h3 : (constQ (declaredCircuitWidth (emitManySum n_Q n_Q))).eval t i = W_ms := by
      rw [constQ_eval, hWms]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [msDataW_Q, msScr_Q, aCopyBase_Q, bCopyBase_Q, zeroBase_Q,
      prodBase_Q, msScrBase_Q, W_raw_Q, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
      h1, h2, h3] <;> rfl
  -- Stage 1: `aFan`
  have haFan_lt (r : ℕ) (hr : r < n) : aCopyBase + r * n + n ≤ bCopyBase := by
    have h1 : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  obtain ⟨lAF, hAF_read, _, hAF_act⟩ := emitRangeFanout_read W_raw_Q n_Q id
    (fun r => addQ aCopyBase_Q (mulQ r n_Q)) (fun _ => n_Q) t
    id (fun r => aCopyBase + r * n) (fun _ => n)
    (hQ 0).2.2.2.2.2.2.2.2.2 hn'
    (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, (hQ i).1, (hQ i).2.2.2.2.1])
    (fun _ i _ => (hQ i).1)
    (fun r hr => by dsimp; omega)
    (fun r hr => by have := haFan_lt r hr; omega)
    (fun r _ => by dsimp; omega)
    (fun r1 r2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, fun q hq => by
      by_cases hlt : r1 < r2
      · have hle : (r1 + 1) * n ≤ r2 * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have hle : (r2 + 1) * n ≤ r1 * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩)
  -- Stage 2: `bFan`
  have hbFan_lt (c : ℕ) (hc : c < n) : bCopyBase + c * n + n ≤ zeroBase := by
    have h1 : (c + 1) * n ≤ n * n := Nat.mul_le_mul_right n hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  obtain ⟨lBF, hBF_read, _, hBF_act⟩ := emitRangeFanout_read W_raw_Q n_Q (fun c => addQ n_Q c)
    (fun c => addQ bCopyBase_Q (mulQ c n_Q)) (fun _ => n_Q) t
    (fun c => n + c) (fun c => bCopyBase + c * n) (fun _ => n)
    (hQ 0).2.2.2.2.2.2.2.2.2 hn'
    (fun gQ i _ => by simp only [addQ_eval, (hQ i).1])
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, (hQ i).1, (hQ i).2.2.2.2.2.1])
    (fun _ i _ => (hQ i).1)
    (fun c hc => by omega)
    (fun c hc => by have := hbFan_lt c hc; omega)
    (fun c hc => by omega)
    (fun c1 c2 h1 h2 hne => ⟨by omega, by omega, by omega, fun q hq => by
      by_cases hlt : c1 < c2
      · have hle : (c1 + 1) * n ≤ c2 * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have hle : (c2 + 1) * n ≤ c1 * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle; omega⟩)
  -- Stage 3: `toff`
  let tAFn (p : ℕ) : ℕ := aCopyBase + p
  let tBFn (p : ℕ) : ℕ :=
    let r := p / n; let j := p % n
    if j < r then zeroBase + p else bCopyBase + ((j - r) * n + r)
  let tTFn (p : ℕ) : ℕ := prodBase + p
  have htB_range (p : ℕ) (hp : p < n2) :
      bCopyBase ≤ tBFn p ∧ tBFn p < prodBase := by
    have hn_pos : 0 < n := by by_contra h0; simp [n2, show n = 0 by omega] at hp
    have hr : p / n < n := (Nat.div_lt_iff_lt_mul hn_pos).mpr hp
    have hj : p % n < n := Nat.mod_lt p hn_pos
    dsimp [tBFn]
    split_ifs with hlt
    · omega
    · have hle_sub : p % n - p / n ≤ p % n := Nat.sub_le _ _
      have hsub : p % n - p / n + 1 ≤ n := by omega
      have h1 : (p % n - p / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hsub
      rw [Nat.add_mul, Nat.one_mul] at h1
      have hprod : (p % n - p / n) * n + p / n < n2 := by dsimp only [n2]; omega
      dsimp only [prodBase, zeroBase]
      omega
  have htB_inj (p1 p2 : ℕ) (h1 : p1 < n2) (h2 : p2 < n2) (heq : tBFn p1 = tBFn p2) : p1 = p2 := by
    have hn_pos : 0 < n := by by_contra h0; simp [n2, show n = 0 by omega] at h1
    have hr1 : p1 / n < n := (Nat.div_lt_iff_lt_mul hn_pos).mpr h1
    have hj1 : p1 % n < n := Nat.mod_lt p1 hn_pos
    have hr2 : p2 / n < n := (Nat.div_lt_iff_lt_mul hn_pos).mpr h2
    have hj2 : p2 % n < n := Nat.mod_lt p2 hn_pos
    have hm1 : (p1 % n - p1 / n) * n + p1 / n < n2 := by
      have hle_sub : p1 % n - p1 / n ≤ p1 % n := Nat.sub_le _ _
      have hsub : p1 % n - p1 / n + 1 ≤ n := by omega
      have hle : (p1 % n - p1 / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hsub
      rw [Nat.add_mul, Nat.one_mul] at hle; dsimp only [n2]; omega
    have hm2 : (p2 % n - p2 / n) * n + p2 / n < n2 := by
      have hle_sub : p2 % n - p2 / n ≤ p2 % n := Nat.sub_le _ _
      have hsub : p2 % n - p2 / n + 1 ≤ n := by omega
      have hle : (p2 % n - p2 / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hsub
      rw [Nat.add_mul, Nat.one_mul] at hle; dsimp only [n2]; omega
    dsimp [tBFn] at heq
    split_ifs at heq with c1 c2
    · omega
    · omega
    · omega
    · have hsum : (p1 % n - p1 / n) * n + p1 / n = (p2 % n - p2 / n) * n + p2 / n := by omega
      have hdiv := congrArg (· / n) hsum
      have hmod := congrArg (· % n) hsum
      rw [Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hr1, Nat.add_zero,
          Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hr2, Nat.add_zero] at hdiv
      rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1,
          Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2] at hmod
      have hdm1 := Nat.div_add_mod' p1 n
      have hdm2 := Nat.div_add_mod' p2 n
      have hmod_eq : p1 % n = p2 % n := by omega
      rw [← hdm1, ← hdm2, hmod, hmod_eq]
  obtain ⟨pToff, hToff_read, hToff_dep, _, hToff_act⟩ := emitToffoliBank_read W_raw_Q n2_Q
    (fun p => addQ aCopyBase_Q p)
    (fun p => chooseLtQ (modQ p n_Q) (divQ p n_Q) (addQ zeroBase_Q p)
      (addQ bCopyBase_Q (addQ (mulQ (subQ (modQ p n_Q) (divQ p n_Q)) n_Q) (divQ p n_Q))))
    (fun p => addQ prodBase_Q p) t tAFn tBFn tTFn
    (hQ 0).2.2.2.2.2.2.2.2.2 (hQ 0).2.1
    (fun sQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.1, tAFn])
    (fun sQ i _ => by
      simp only [chooseLtQ_eval, modQ_eval, divQ_eval, addQ_eval, mulQ_eval, subQ_eval,
        (hQ i).1, (hQ i).2.2.2.2.2.1, (hQ i).2.2.2.2.2.2.1, tBFn])
    (fun sQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.2.2.2.1, tTFn])
    (fun p hp => by dsimp [tAFn]; omega)
    (fun p hp => by have := htB_range p hp; omega)
    (fun p hp => by dsimp [tTFn]; omega)
    (fun p hp => by have := htB_range p hp; dsimp [tAFn, tTFn]; omega)
    (fun p1 p2 h1 h2 hne x hx1 hx2 => by
      have hb1 := htB_range p1 h1
      have hb2 := htB_range p2 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hne (by dsimp [tAFn] at h; omega)
      · dsimp [tAFn] at h; omega
      · dsimp [tAFn, tTFn] at h; omega
      · dsimp [tAFn] at h; omega
      · exact hne (htB_inj p1 p2 h1 h2 h)
      · dsimp [tTFn] at h; omega
      · dsimp [tAFn, tTFn] at h; omega
      · dsimp [tTFn] at h; omega
      · exact hne (by dsimp [tTFn] at h; omega))
  -- Stage 4: `tMS`
  have heMS_lt (j : Fin W_ms) :
      (if j.val < n2 then prodBase + j.val
       else if j.val < msDataW then 2 * n + (j.val - n2)
       else msScrBase + (j.val - msDataW)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eMS : Fin W_ms ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < n2 then prodBase + j.val
      else if j.val < msDataW then 2 * n + (j.val - n2)
      else msScrBase + (j.val - msDataW), heMS_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let msPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' n2_Q (addQ prodBase_Q j')
        (chooseLtQ j' msDataW_Q (addQ (mulQ (smallQuery 2) n_Q) (subQ j' n2_Q))
          (addQ msScrBase_Q (subQ j' msDataW_Q)))) j
  have ⟨hTMS_read, _⟩ := routeCircuit_read_of_read (emitManySum n_Q n_Q) W_raw_Q msPort t
    (fun j => let v := if j < n2 then prodBase + j else if j < msDataW then 2 * n + (j - n2)
      else msScrBase + (j - msDataW); if v < W_raw then v else 0)
    pMS eMS hMS_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [msPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2])
    (fun j => by dsimp [eMS]; rw [ite_eq_left (heMS_lt j)])
    (fun j => clamp_le _ W_raw)
  let pTMS := pMS.map (Layer.rename eMS)
  let pRaw : Program (Fin W_raw) :=
    [lAF] ++ ([lBF] ++ (pToff ++ (pTMS ++ (pToff ++ ([lBF] ++ [lAF])))))
  have hRaw_read :
      read ((serialGen (emitRangeFanout W_raw_Q n_Q id (fun r => addQ aCopyBase_Q (mulQ r n_Q)) (fun _ => n_Q))
        (serialGen (emitRangeFanout W_raw_Q n_Q (fun c => addQ n_Q c) (fun c => addQ bCopyBase_Q (mulQ c n_Q)) (fun _ => n_Q))
        (serialGen (emitToffoliBank W_raw_Q n2_Q
            (fun p => addQ aCopyBase_Q p)
            (fun p => chooseLtQ (modQ p n_Q) (divQ p n_Q) (addQ zeroBase_Q p)
              (addQ bCopyBase_Q (addQ (mulQ (subQ (modQ p n_Q) (divQ p n_Q)) n_Q) (divQ p n_Q))))
            (fun p => addQ prodBase_Q p))
        (serialGen (routeCircuit (emitManySum n_Q n_Q) W_raw_Q msPort)
        (serialGen (emitToffoliBank W_raw_Q n2_Q
            (fun p => addQ aCopyBase_Q p)
            (fun p => chooseLtQ (modQ p n_Q) (divQ p n_Q) (addQ zeroBase_Q p)
              (addQ bCopyBase_Q (addQ (mulQ (subQ (modQ p n_Q) (divQ p n_Q)) n_Q) (divQ p n_Q))))
            (fun p => addQ prodBase_Q p))
        (serialGen (emitRangeFanout W_raw_Q n_Q (fun c => addQ n_Q c) (fun c => addQ bCopyBase_Q (mulQ c n_Q)) (fun _ => n_Q))
          (emitRangeFanout W_raw_Q n_Q id (fun r => addQ aCopyBase_Q (mulQ r n_Q)) (fun _ => n_Q)))))))).output t).toList =
      some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hAF_read
      (serialGen_read _ _ t W_raw _ _ hBF_read
        (serialGen_read _ _ t W_raw _ _ hToff_read
          (serialGen_read _ _ t W_raw _ _ hTMS_read
            (serialGen_read _ _ t W_raw _ _ hToff_read
              (serialGen_read _ _ t W_raw _ _ hBF_read hAF_read)))))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = depth pMS + 26 := by
      simp only [pRaw, pTMS, depth, List.length_append, List.length_map, List.length_singleton]
      have d1 : pToff.length = 11 := hToff_dep
      have d2 : pMS.length = depth pMS := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitMaskProduct nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitMaskProduct, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : 3 * n ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitMaskProduct nQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ maskProductWord n) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define explicit involutive bit-maps for the 4 stages
  let fAF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ r : Fin n, aCopyBase + r.val * n ≤ q.val ∧ q.val < aCopyBase + r.val * n + n then
      xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fBF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ c : Fin n, bCopyBase + c.val * n ≤ q.val ∧ q.val < bCopyBase + c.val * n + n then
      xor (y q) (y ⟨n + h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fToff (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ p : Fin n2, tTFn p.val = q.val then
      xor (y q)
        (y ⟨tAFn h.choose.val, by have := h.choose.isLt; dsimp [tAFn]; omega⟩ &&
         y ⟨tBFn h.choose.val, by have := htB_range h.choose.val h.choose.isLt; omega⟩)
    else y q
  let fMS := placedInvolutive fitsMS eMS (sumTreeWord n n)
  have hfAF_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (aCopyBase ≤ q.val ∧ q.val < bCopyBase)) : fAF y q = y q := by
    have hno : ¬ ∃ r : Fin n, aCopyBase + r.val * n ≤ q.val ∧ q.val < aCopyBase + r.val * n + n := by
      rintro ⟨r, h1, h2⟩; have := haFan_lt r.val r.isLt; omega
    exact dite_eq_right hno
  have hfBF_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (bCopyBase ≤ q.val ∧ q.val < zeroBase)) : fBF y q = y q := by
    have hno : ¬ ∃ c : Fin n, bCopyBase + c.val * n ≤ q.val ∧ q.val < bCopyBase + c.val * n + n := by
      rintro ⟨c, h1, h2⟩; have := hbFan_lt c.val c.isLt; omega
    exact dite_eq_right hno
  have hfToff_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (prodBase ≤ q.val ∧ q.val < msScrBase)) : fToff y q = y q := by
    have hno : ¬ ∃ p : Fin n2, tTFn p.val = q.val := by
      rintro ⟨p, hp⟩; have := p.isLt; dsimp [tTFn] at hp; omega
    exact dite_eq_right hno
  have hfMS_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) : fMS y q = y q := by
    by_cases hmem : ∃ j : Fin msDataW, eMS ⟨j.val, j.isLt.trans_le fitsMS⟩ = q
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hjn2 : j.val < n2
      · dsimp only [fMS]; rw [placedInvolutive_at_data fitsMS eMS _ y j]
        dsimp [sumTreeWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hq; dsimp [eMS]; rw [ite_eq_right hjn2, ite_eq_left j.isLt]; omega
    · dsimp only [fMS, placedInvolutive]; rw [dite_eq_right hmem]
  have hfAF_at (y : Fin W_raw → Bool) (r j : Fin n) :
      fAF y ⟨aCopyBase + (r.val * n + j.val), by have := haFan_lt r.val r.isLt; omega⟩ =
        xor (y ⟨aCopyBase + (r.val * n + j.val), by have := haFan_lt r.val r.isLt; omega⟩)
          (y ⟨r.val, by omega⟩) := by
    have hex : ∃ r' : Fin n, aCopyBase + r'.val * n ≤ aCopyBase + (r.val * n + j.val) ∧
        aCopyBase + (r.val * n + j.val) < aCopyBase + r'.val * n + n := ⟨r, by omega, by omega⟩
    have hch : hex.choose = r := by
      by_contra hne
      have hs := hex.choose_spec
      by_cases hlt : hex.choose.val < r.val
      · have hle : (hex.choose.val + 1) * n ≤ r.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have hle : (r.val + 1) * n ≤ hex.choose.val * n :=
          Nat.mul_le_mul_right n (by have : hex.choose.val ≠ r.val := fun e => hne (Fin.ext e); omega)
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
    dsimp [fAF]; rw [dite_eq_left hex]
    exact congrArg (xor _) (congrArg y (Fin.ext (by dsimp; rw [congrArg Fin.val hch])))
  have hfBF_at (y : Fin W_raw → Bool) (c r : Fin n) :
      fBF y ⟨bCopyBase + (c.val * n + r.val), by have := hbFan_lt c.val c.isLt; omega⟩ =
        xor (y ⟨bCopyBase + (c.val * n + r.val), by have := hbFan_lt c.val c.isLt; omega⟩)
          (y ⟨n + c.val, by omega⟩) := by
    have hex : ∃ c' : Fin n, bCopyBase + c'.val * n ≤ bCopyBase + (c.val * n + r.val) ∧
        bCopyBase + (c.val * n + r.val) < bCopyBase + c'.val * n + n := ⟨c, by omega, by omega⟩
    have hch : hex.choose = c := by
      by_contra hne
      have hs := hex.choose_spec
      by_cases hlt : hex.choose.val < c.val
      · have hle : (hex.choose.val + 1) * n ≤ c.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
      · have hle : (c.val + 1) * n ≤ hex.choose.val * n :=
          Nat.mul_le_mul_right n (by have : hex.choose.val ≠ c.val := fun e => hne (Fin.ext e); omega)
        rw [Nat.add_mul, Nat.one_mul] at hle; omega
    dsimp [fBF]; rw [dite_eq_left hex]
    exact congrArg (xor _) (congrArg y (Fin.ext (by dsimp; rw [congrArg Fin.val hch])))
  have hfToff_at (y : Fin W_raw → Bool) (p : Fin n2) :
      fToff y ⟨prodBase + p.val, by omega⟩ =
        xor (y ⟨prodBase + p.val, by omega⟩)
          (y ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ &&
           y ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩) := by
    have hex : ∃ p' : Fin n2, tTFn p'.val = prodBase + p.val := ⟨p, rfl⟩
    have hch : hex.choose = p := Fin.ext (by have := hex.choose_spec; dsimp [tTFn] at this; omega)
    dsimp [fToff]; rw [dite_eq_left hex]
    apply congrArg (xor _)
    exact congrArg₂ (· && ·)
      (congrArg y (Fin.ext (by dsimp; rw [congrArg Fin.val hch])))
      (congrArg y (Fin.ext (by dsimp; rw [congrArg Fin.val hch])))
  have hfMS_at_out (y : Fin W_raw → Bool) (j : Fin n) :
      fMS y ⟨2 * n + j.val, by omega⟩ =
        xor (y ⟨2 * n + j.val, by omega⟩)
          ((∑ r : Fin n, wordVal (fun c : Fin n =>
            y ⟨prodBase + (r.val * n + c.val), by
              have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)).testBit j.val) := by
    have he : eMS ⟨n2 + j.val, by omega⟩ = ⟨2 * n + j.val, by omega⟩ := by
      apply Fin.ext; dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fMS]; rw [← he, placedInvolutive_at_data fitsMS eMS _ y ⟨n2 + j.val, by omega⟩]
    dsimp [sumTreeWord]; rw [ite_eq_left (by omega), show n2 + j.val - n2 = j.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => k.testBit j.val)
    apply Finset.sum_congr rfl; intro r _; apply congrArg wordVal; funext c
    apply congrArg y; apply Fin.ext; dsimp [eMS]
    have hlt : r.val * n + c.val < n2 := by
      have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [ite_eq_left hlt]
  -- Execute the 7 stages!
  have hrun_MS : ∀ ξ : Ket (Fin W_raw),
      (∀ y : Fin W_raw → Bool, (∃ j : Fin W_ms, msDataW ≤ j.val ∧ y (eMS j) = true) → ξ y = 0) →
      run pTMS ξ = ξ ∘ fMS := fun ξ hξ =>
    placed_cleanPrefix_perm fitsMS eMS pMS (sumTreeWord n n) hMS_act ξ hξ
  have hcMS : ∀ y : Fin W_raw → Bool,
      (∃ j : Fin W_ms, msDataW ≤ j.val ∧ y (eMS j) = true) →
      (((cleanPrefix fitsRaw φ ∘ fAF) ∘ fBF) ∘ fToff) y = 0 := by
    intro y ⟨j, hj, hyt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : msScrBase ≤ (eMS j).val := by
      dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eMS j) (by omega)
      rw [hfAF_out _ _ (by omega), hfBF_out _ _ (by omega), hfToff_out _ _ (by omega), hyt] at this
      cases this)]
  have hsAF (ξ : Ket (Fin W_raw)) : run [lAF] ξ = ξ ∘ fAF := hAF_act ξ
  have hsBF (ξ : Ket (Fin W_raw)) : run [lBF] ξ = ξ ∘ fBF := hBF_act ξ
  have hsToff (ξ : Ket (Fin W_raw)) : run pToff ξ = ξ ∘ fToff := hToff_act ξ
  have hrun_all :
      run pRaw (cleanPrefix fitsRaw φ) =
        ((((((cleanPrefix fitsRaw φ ∘ fAF) ∘ fBF) ∘ fToff) ∘ fMS) ∘ fToff) ∘ fBF) ∘ fAF := by
    simp only [pRaw, run_append]
    rw [hsAF (cleanPrefix fitsRaw φ),
      hsBF (cleanPrefix fitsRaw φ ∘ fAF),
      hsToff ((cleanPrefix fitsRaw φ ∘ fAF) ∘ fBF),
      hrun_MS _ hcMS, hsToff, hsBF, hsAF]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fAF x
  let y2 := fBF y1
  let y3 := fToff y2
  let y4 := fMS y3
  let y5 := fToff y4
  let y6 := fBF y5
  let y7 := fAF y6
  have hy4_agree (q : Fin W_raw) (hq : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) : y4 q = y3 q :=
    hfMS_out y3 q hq
  have hy5_eq (q : Fin W_raw) (hq : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) : y5 q = y2 q := by
    by_cases hpr : prodBase ≤ q.val ∧ q.val < msScrBase
    · let p : Fin n2 := ⟨q.val - prodBase, by omega⟩
      have hq_fin : q = ⟨prodBase + p.val, by omega⟩ := Fin.ext (by dsimp [p]; omega)
      rw [hq_fin]; dsimp only [y5]
      rw [hfToff_at y4 p]
      have ha1 : y4 ⟨prodBase + p.val, by omega⟩ = y3 ⟨prodBase + p.val, by omega⟩ :=
        hy4_agree _ (by dsimp; omega)
      have ha2 : y4 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ =
          y3 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ :=
        hy4_agree _ (by dsimp [tAFn]; omega)
      have ha3 : y4 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ =
          y3 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ :=
        hy4_agree _ (by have := htB_range p.val p.isLt; dsimp only; omega)
      rw [ha1, ha2, ha3]
      have hy3_p : y3 ⟨prodBase + p.val, by omega⟩ =
          xor (y2 ⟨prodBase + p.val, by omega⟩)
            (y2 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ &&
             y2 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩) := hfToff_at y2 p
      have hy3_a : y3 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ =
          y2 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ :=
        hfToff_out y2 _ (by dsimp [tAFn]; omega)
      have hy3_b : y3 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ =
          y2 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ :=
        hfToff_out y2 _ (by have := htB_range p.val p.isLt; dsimp only; omega)
      rw [hy3_p, hy3_a, hy3_b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y5]; rw [hfToff_out y4 q hpr, hy4_agree q hq]; dsimp only [y3]; rw [hfToff_out y2 q hpr]
  have hy6_eq (q : Fin W_raw) (hq : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) : y6 q = y1 q := by
    by_cases hbc : bCopyBase ≤ q.val ∧ q.val < zeroBase
    · have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        subst hn0; simp [bCopyBase, zeroBase, aCopyBase, n2] at hbc
      let off := q.val - bCopyBase
      have hoff : off < n2 := by omega
      let c : Fin n := ⟨off / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hoff⟩
      let r : Fin n := ⟨off % n, Nat.mod_lt off hn_pos⟩
      have hq_fin : q = ⟨bCopyBase + (c.val * n + r.val), by have := hbFan_lt c.val c.isLt; omega⟩ :=
        Fin.ext (by dsimp [c, r, off]; have := Nat.div_add_mod' (q.val - bCopyBase) n; omega)
      rw [hq_fin]; dsimp only [y6]
      rw [hfBF_at y5 c r, hy5_eq _ (by dsimp; omega), hy5_eq _ (by dsimp; omega)]
      have hy2_cr : y2 ⟨bCopyBase + (c.val * n + r.val), by have := hbFan_lt c.val c.isLt; omega⟩ =
          xor (y1 ⟨bCopyBase + (c.val * n + r.val), by have := hbFan_lt c.val c.isLt; omega⟩)
            (y1 ⟨n + c.val, by omega⟩) := hfBF_at y1 c r
      have hy2_c : y2 ⟨n + c.val, by omega⟩ = y1 ⟨n + c.val, by omega⟩ :=
        hfBF_out y1 _ (by dsimp; omega)
      rw [hy2_cr, hy2_c, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y6]; rw [hfBF_out y5 q hbc, hy5_eq q hq]; dsimp only [y2]; rw [hfBF_out y1 q hbc]
  have hy7_eq (q : Fin W_raw) (hq : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) : y7 q = x q := by
    by_cases hac : aCopyBase ≤ q.val ∧ q.val < bCopyBase
    · have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        subst hn0; simp [aCopyBase, bCopyBase, n2] at hac
      let off := q.val - aCopyBase
      have hoff : off < n2 := by omega
      let r : Fin n := ⟨off / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hoff⟩
      let j : Fin n := ⟨off % n, Nat.mod_lt off hn_pos⟩
      have hq_fin : q = ⟨aCopyBase + (r.val * n + j.val), by have := haFan_lt r.val r.isLt; omega⟩ :=
        Fin.ext (by dsimp [r, j, off]; have := Nat.div_add_mod' (q.val - aCopyBase) n; omega)
      rw [hq_fin]; dsimp only [y7]
      rw [hfAF_at y6 r j, hy6_eq _ (by dsimp; omega), hy6_eq _ (by dsimp; omega)]
      have hy1_rj : y1 ⟨aCopyBase + (r.val * n + j.val), by have := haFan_lt r.val r.isLt; omega⟩ =
          xor (x ⟨aCopyBase + (r.val * n + j.val), by have := haFan_lt r.val r.isLt; omega⟩)
            (x ⟨r.val, by omega⟩) := hfAF_at x r j
      have hy1_r : y1 ⟨r.val, by omega⟩ = x ⟨r.val, by omega⟩ :=
        hfAF_out x _ (by dsimp; omega)
      rw [hy1_rj, hy1_r, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y7]; rw [hfAF_out y6 q hac, hy6_eq q hq]; dsimp only [y1]; rw [hfAF_out x q hac]
  have hclean_iff : (∀ r : Fin W_raw, 3 * n ≤ r.val → y7 r = false) ↔
      (∀ r : Fin W_raw, 3 * n ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy7_eq r (by omega)]
  by_cases hxc : ∀ r : Fin W_raw, 3 * n ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ
    funext i
    have hval := writePrefixLayout_left_val (3 * n) W_raw fitsRaw i
    have hfin : writePrefixLayout (3 * n) W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : 2 * n ≤ i.val
    · let j : Fin n := ⟨i.val - 2 * n, by omega⟩
      have hfin_j : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨2 * n + j.val, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hi_j : i = ⟨2 * n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hmp_i : maskProductWord n ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl) i =
          xor (x (writePrefixLayout (3 * n) W_raw fitsRaw (.inl ⟨2 * n + j.val, by omega⟩)))
            (maskProduct n (Sum.elim (wordA ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl))
              (wordB ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl))) j) := by
        calc
          maskProductWord n ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl) i
              = maskProductWord n ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl) ⟨2 * n + j.val, by omega⟩ :=
                congrArg _ hi_j
          _ = _ := maskProductWord_eq_maskProduct n _ j
      rw [hmp_i, hfin_j]
      change y7 ⟨2 * n + j.val, by omega⟩ = _
      have hy7_out : y7 ⟨2 * n + j.val, by omega⟩ = y4 ⟨2 * n + j.val, by omega⟩ := by
        dsimp only [y7, y6, y5]
        rw [hfAF_out _ _ (by dsimp; omega), hfBF_out _ _ (by dsimp; omega), hfToff_out _ _ (by dsimp; omega)]
      rw [hy7_out]
      dsimp only [y4]
      rw [hfMS_at_out y3 j]
      have hy3_out : y3 ⟨2 * n + j.val, by omega⟩ = x ⟨2 * n + j.val, by omega⟩ := by
        dsimp only [y3, y2, y1]
        rw [hfToff_out _ _ (by dsimp; omega), hfBF_out _ _ (by dsimp; omega), hfAF_out _ _ (by dsimp; omega)]
      rw [hy3_out]
      have hfin_out : x (writePrefixLayout (3 * n) W_raw fitsRaw (.inl ⟨2 * n + j.val, by omega⟩)) =
          x ⟨2 * n + j.val, by omega⟩ :=
        congrArg x (Fin.ext (writePrefixLayout_left_val (3 * n) W_raw fitsRaw ⟨2 * n + j.val, by omega⟩))
      rw [hfin_out]
      apply congrArg (xor _)
      let wPair : Words n → Bool :=
        Sum.elim (wordA ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl))
                 (wordB ((x ∘ writePrefixLayout (3 * n) W_raw fitsRaw) ∘ Sum.inl))
      have hprod_row (r c : Fin n) :
          y3 ⟨prodBase + (r.val * n + c.val), by
            have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ =
            (maskProductRows n).value wPair (r, c) := by
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        let p : Fin n2 := ⟨r.val * n + c.val, by
          have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
        have hp_div : p.val / n = r.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
        have hp_mod : p.val % n = c.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        dsimp only [y3]
        rw [hfToff_at y2 p]
        have hy2_prod : y2 ⟨prodBase + p.val, by omega⟩ = false := by
          dsimp only [y2, y1]
          rw [hfBF_out _ _ (by dsimp; omega), hfAF_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have hy2_a : y2 ⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ = x ⟨r.val, by omega⟩ := by
          have hfa : (⟨tAFn p.val, by have := p.isLt; dsimp [tAFn]; omega⟩ : Fin W_raw) =
              ⟨aCopyBase + (r.val * n + c.val), by have := haFan_lt r.val r.isLt; omega⟩ := rfl
          rw [hfa]; dsimp only [y2]
          rw [hfBF_out _ _ (by have := haFan_lt r.val r.isLt; have := c.isLt; dsimp; omega)]
          dsimp only [y1]; rw [hfAF_at x r c, hxc _ (by dsimp; omega), Bool.false_xor]
        have hy2_b : y2 ⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ =
            if r ≤ c then x ⟨n + (c.val - r.val), by omega⟩ else false := by
          by_cases hrc : r ≤ c
          · have hnot : ¬ (p.val % n < p.val / n) := by rw [hp_div, hp_mod]; exact Nat.not_lt_of_ge hrc
            let d : Fin n := ⟨c.val - r.val, by have := c.isLt; omega⟩
            have hfb : (⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ : Fin W_raw) =
                ⟨bCopyBase + (d.val * n + r.val), by have := hbFan_lt d.val d.isLt; omega⟩ := by
              apply Fin.ext; dsimp [tBFn, d]; rw [ite_eq_right hnot, hp_div, hp_mod]
            rw [hfb, ite_eq_left hrc]; dsimp only [y2]
            rw [hfBF_at y1 d r]; dsimp only [y1]
            rw [hfAF_out _ _ (by dsimp; omega), hfAF_out _ _ (by dsimp; omega),
              hxc _ (by dsimp; omega), Bool.false_xor]
          · have hlt : p.val % n < p.val / n := by rw [hp_div, hp_mod]; exact Nat.lt_of_not_ge hrc
            have hfb : (⟨tBFn p.val, by have := htB_range p.val p.isLt; omega⟩ : Fin W_raw) =
                ⟨zeroBase + p.val, by omega⟩ := by
              apply Fin.ext; dsimp [tBFn]; rw [ite_eq_left hlt]
            rw [hfb, ite_eq_right hrc]; dsimp only [y2, y1]
            rw [hfBF_out _ _ (by dsimp; omega), hfAF_out _ _ (by dsimp; omega)]
            exact hxc _ (by dsimp; omega)
        rw [hy2_prod, Bool.false_xor, hy2_a, hy2_b, maskProductRows_value]
        have hwa : wPair (.inl r) = x ⟨r.val, by omega⟩ := by
          dsimp [wPair, wordA]; exact congrArg x (Fin.ext (writePrefixLayout_left_val (3 * n) W_raw fitsRaw ⟨r.val, by omega⟩))
        have hwb : wPair (.inr ⟨c.val - r.val, (Nat.sub_le _ _).trans_lt c.isLt⟩) =
            x ⟨n + (c.val - r.val), by omega⟩ := by
          dsimp [wPair, wordB]
          exact congrArg x (Fin.ext (writePrefixLayout_left_val (3 * n) W_raw fitsRaw ⟨n + (c.val - r.val), by omega⟩))
        rw [hwa, hwb]
      have hsum_eq :
          (∑ r : Fin n, wordVal (fun c : Fin n =>
            y3 ⟨prodBase + (r.val * n + c.val), by
              have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) =
          ∑ r : Fin n, (wordValue (fun c : Fin n => (maskProductRows n).value wPair (r, c))).toNat := by
        apply Finset.sum_congr rfl; intro r _
        rw [wordVal_eq_wordValue_toNat]
        apply congrArg BitVec.toNat; apply congrArg wordValue; funext c; exact hprod_row r c
      rw [hsum_eq]
      change manySumFunction n n ((maskProductRows n).value wPair) j = maskProduct n wPair j
      exact congrFun (congrFun (maskProduct_sum n) wPair) j
    · change y7 ⟨i.val, by omega⟩ = _
      rw [hy7_eq _ (by dsimp; omega)]
      dsimp [maskProductWord]; rw [ite_eq_right hi]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitMaskProduct_workspace (nQ : Query) :
    ∃ C, ∀ N, (emitMaskProduct nQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitMaskProduct nQ).workspaceBits_le⟩

/-! ## Section 4: Constant-depth sample-exponent oracle (`emitSampleExponent`) -/

/-- Out-of-place XOR bijection for `sampleExponent n L` on `Fin (n + L * n + n)`:
`|a, (w_0, ..., w_{L-1}), out⟩ ↦ |a, (w_0, ..., w_{L-1}), out ⊕ (a * ∑_r w_r mod 2^n)⟩`. -/
def sampleExponentWord (n L : ℕ) (x : Fin (n + L * n + n) → Bool) : Fin (n + L * n + n) → Bool :=
  fun q =>
    if n + L * n ≤ q.val then
      let aVal := wordVal (fun i : Fin n => x ⟨i.val, by omega⟩)
      let sumVal := ∑ r : Fin L, wordVal (fun i : Fin n => x ⟨n + (r.val * n + i.val), by
        have h1 : (r.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n r.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
      xor (x q) ((aVal * sumVal).testBit (q.val - (n + L * n)))
    else x q

theorem sampleExponentWord_eq_sampleExponent (n L : ℕ) (x : Fin (n + L * n + n) → Bool)
    (j : Fin n) :
    let msInput : MaskSamples n L → Bool :=
      Sum.elim (fun i : Fin n => x ⟨i.val, by omega⟩)
        (fun p : Fin L × Fin n => x ⟨n + (p.1.val * n + p.2.val), by
          have h1 : (p.1.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n p.1.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)
    sampleExponentWord n L x ⟨n + L * n + j.val, by omega⟩ =
      xor (x ⟨n + L * n + j.val, by omega⟩) (sampleExponent n L msInput j) := by
  intro msInput
  unfold sampleExponentWord
  rw [ite_eq_left (by dsimp; omega), show n + L * n + j.val - (n + L * n) = j.val by omega]
  apply congrArg (xor _)
  unfold sampleExponent
  rw [wordEquiv_apply_testBit, BitVec.toNat_mul]
  have hsum_bv :
      (∑ r : Fin L, wordValue (fun i : Fin n => msInput (.inr (r, i)))).toNat =
        (∑ r : Fin L, (wordValue (fun i : Fin n => msInput (.inr (r, i)))).toNat) % 2 ^ n := by
    have num (s : Finset (Fin L)) :
        (∑ r ∈ s, wordValue (fun i : Fin n => msInput (.inr (r, i)))).toNat =
          (∑ r ∈ s, (wordValue (fun i : Fin n => msInput (.inr (r, i)))).toNat) % 2 ^ n := by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert r s hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, BitVec.toNat_add, ih, Nat.add_mod_mod]
    exact num Finset.univ
  rw [hsum_bv, Nat.mul_mod_mod, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  have ha : wordVal (fun i : Fin n => x ⟨i.val, by omega⟩) =
      (wordValue (msInput ∘ Sum.inl)).toNat := wordVal_eq_wordValue_toNat n _
  have hs : (∑ r : Fin L, wordVal (fun i : Fin n => x ⟨n + (r.val * n + i.val), by
      have h1 : (r.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) =
      ∑ r : Fin L, (wordValue (fun i : Fin n => msInput (.inr (r, i)))).toNat :=
    Finset.sum_congr rfl fun r _ => wordVal_eq_wordValue_toNat n _
  rw [ha, hs]

/-- Constant-depth (`≤ H₀`), strict-logspace `sampleExponent n L` XOR emitter on
`Fin (n + L * n + n)`: runs `emitManySum L n` into a clean `n`-bit buffer, then
`emitMaskProduct n`, then uncomputes the sum buffer. -/
noncomputable def emitSampleExponent (nQ LQ : Query) : Transducer :=
  let n := constQ nQ
  let L := constQ LQ
  let Ln := mulQ L n
  let inW := addQ n Ln
  let dataW := addQ inW n
  let msM := emitManySum L n
  let mpM := emitMaskProduct n
  let msDataW := addQ Ln n
  let msScr := subQ (constQ (declaredCircuitWidth msM)) msDataW
  let mpScr := subQ (constQ (declaredCircuitWidth mpM)) (mulQ (smallQuery 3) n)
  let sumBufBase := dataW
  let msScrBase := addQ sumBufBase n
  let mpScrBase := addQ msScrBase msScr
  let W := addQ mpScrBase mpScr
  let msPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' Ln (addQ n j')
        (chooseLtQ j' msDataW (addQ sumBufBase (subQ j' Ln))
          (addQ msScrBase (subQ j' msDataW)))) j
  let mpPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n j'
        (chooseLtQ j' (mulQ (smallQuery 2) n) (addQ sumBufBase (subQ j' n))
          (chooseLtQ j' (mulQ (smallQuery 3) n) (addQ inW (subQ j' (mulQ (smallQuery 2) n)))
            (addQ mpScrBase (subQ j' (mulQ (smallQuery 3) n)))))) j
  let tMS := routeCircuit msM W msPort
  let tMP := routeCircuit mpM W mpPort
  MainUniform.compileStep.comp (serialGen tMS (serialGen tMP tMS))

theorem emitSampleExponent_exact (nQ LQ : Query) (t : Input) {n L : ℕ}
    (hn : nQ.eval t 0 = n) (hL : LQ.eval t 0 = L) :
    ∃ (W : ℕ) (fits : n + L * n + n ≤ W) (p : Program (Fin W)),
      read ((emitSampleExponent nQ LQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitSampleExponent nQ LQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (n + L * n + n)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ sampleExponentWord n L) := by
  let n_Q := constQ nQ
  let L_Q := constQ LQ
  have hn' : n_Q.eval t 0 = n := by rw [constQ_eval, hn]
  have hL' : L_Q.eval t 0 = L := by rw [constQ_eval, hL]
  obtain ⟨W_ms, fitsMS, pMS, hMS_read, hMS_dep, _, hMS_act⟩ := emitManySum_exact L_Q n_Q t hL' hn'
  obtain ⟨W_mp, fitsMP, pMP, hMP_read, hMP_dep, _, hMP_act⟩ := emitMaskProduct_exact n_Q t hn'
  obtain ⟨clMS, hbytesMS, _⟩ := decodedWidthSource (emitManySum L_Q n_Q) t pMS hMS_read
  have hWms : (declaredCircuitWidth (emitManySum L_Q n_Q)).eval t 0 = W_ms :=
    declaredCircuitWidth_coded _ t ⟨W_ms, clMS⟩ hbytesMS 0
  obtain ⟨clMP, hbytesMP, _⟩ := decodedWidthSource (emitMaskProduct n_Q) t pMP hMP_read
  have hWmp : (declaredCircuitWidth (emitMaskProduct n_Q)).eval t 0 = W_mp :=
    declaredCircuitWidth_coded _ t ⟨W_mp, clMP⟩ hbytesMP 0
  let Ln := L * n
  let inW := n + Ln
  let dataW := inW + n
  let msDataW := Ln + n
  let msScr := W_ms - msDataW
  let mpScr := W_mp - 3 * n
  let sumBufBase := dataW
  let msScrBase := sumBufBase + n
  let mpScrBase := msScrBase + msScr
  let W_raw := mpScrBase + mpScr
  let Ln_Q := mulQ L_Q n_Q
  let inW_Q := addQ n_Q Ln_Q
  let dataW_Q := addQ inW_Q n_Q
  let msDataW_Q := addQ Ln_Q n_Q
  let msScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum L_Q n_Q))) msDataW_Q
  let mpScr_Q := subQ (constQ (declaredCircuitWidth (emitMaskProduct n_Q))) (mulQ (smallQuery 3) n_Q)
  let msScrBase_Q := addQ dataW_Q n_Q
  let mpScrBase_Q := addQ msScrBase_Q msScr_Q
  let W_raw_Q := addQ mpScrBase_Q mpScr_Q
  have hQ (i : ℕ) :
      n_Q.eval t i = n ∧ L_Q.eval t i = L ∧ Ln_Q.eval t i = Ln ∧
      inW_Q.eval t i = inW ∧ dataW_Q.eval t i = dataW ∧ msDataW_Q.eval t i = msDataW ∧
      msScr_Q.eval t i = msScr ∧ mpScr_Q.eval t i = mpScr ∧
      msScrBase_Q.eval t i = msScrBase ∧ mpScrBase_Q.eval t i = mpScrBase ∧
      W_raw_Q.eval t i = W_raw := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h2 : L_Q.eval t i = L := by rw [constQ_eval, hL]
    have h3 : (constQ (declaredCircuitWidth (emitManySum L_Q n_Q))).eval t i = W_ms := by
      rw [constQ_eval, hWms]
    have h4 : (constQ (declaredCircuitWidth (emitMaskProduct n_Q))).eval t i = W_mp := by
      rw [constQ_eval, hWmp]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [Ln_Q, inW_Q, dataW_Q, msDataW_Q, msScr_Q, mpScr_Q,
      msScrBase_Q, mpScrBase_Q, W_raw_Q, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
      h1, h2, h3, h4]; rfl)
  have heMS_lt (j : Fin W_ms) :
      (if j.val < Ln then n + j.val
       else if j.val < msDataW then sumBufBase + (j.val - Ln)
       else msScrBase + (j.val - msDataW)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eMS : Fin W_ms ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < Ln then n + j.val
      else if j.val < msDataW then sumBufBase + (j.val - Ln)
      else msScrBase + (j.val - msDataW), heMS_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have heMP_lt (j : Fin W_mp) :
      (if j.val < n then j.val
       else if j.val < 2 * n then sumBufBase + (j.val - n)
       else if j.val < 3 * n then inW + (j.val - 2 * n)
       else mpScrBase + (j.val - 3 * n)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eMP : Fin W_mp ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < n then j.val
      else if j.val < 2 * n then sumBufBase + (j.val - n)
      else if j.val < 3 * n then inW + (j.val - 2 * n)
      else mpScrBase + (j.val - 3 * n), heMP_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let msPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' Ln_Q (addQ n_Q j')
        (chooseLtQ j' msDataW_Q (addQ dataW_Q (subQ j' Ln_Q))
          (addQ msScrBase_Q (subQ j' msDataW_Q)))) j
  let mpPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' n_Q j'
        (chooseLtQ j' (mulQ (smallQuery 2) n_Q) (addQ dataW_Q (subQ j' n_Q))
          (chooseLtQ j' (mulQ (smallQuery 3) n_Q) (addQ inW_Q (subQ j' (mulQ (smallQuery 2) n_Q)))
            (addQ mpScrBase_Q (subQ j' (mulQ (smallQuery 3) n_Q)))))) j
  have ⟨hTMS_read, _⟩ := routeCircuit_read_of_read (emitManySum L_Q n_Q) W_raw_Q msPort t
    (fun j => let v := if j < Ln then n + j else if j < msDataW then sumBufBase + (j - Ln)
      else msScrBase + (j - msDataW); if v < W_raw then v else 0)
    pMS eMS hMS_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [msPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hq.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eMS]; rw [ite_eq_left (heMS_lt j)])
    (fun j => clamp_le _ W_raw)
  have ⟨hTMP_read, _⟩ := routeCircuit_read_of_read (emitMaskProduct n_Q) W_raw_Q mpPort t
    (fun j => let v := if j < n then j else if j < 2 * n then sumBufBase + (j - n)
      else if j < 3 * n then inW + (j - 2 * n) else mpScrBase + (j - 3 * n); if v < W_raw then v else 0)
    pMP eMP hMP_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [mpPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, hq.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eMP]; rw [ite_eq_left (heMP_lt j)])
    (fun j => clamp_le _ W_raw)
  let pTMS := pMS.map (Layer.rename eMS)
  let pTMP := pMP.map (Layer.rename eMP)
  let pRaw := pTMS ++ (pTMP ++ pTMS)
  have hRaw_read :
      read ((serialGen (routeCircuit (emitManySum L_Q n_Q) W_raw_Q msPort)
        (serialGen (routeCircuit (emitMaskProduct n_Q) W_raw_Q mpPort)
          (routeCircuit (emitManySum L_Q n_Q) W_raw_Q msPort))).output t).toList =
      some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hTMS_read (serialGen_read _ _ t W_raw _ _ hTMP_read hTMS_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pMS + depth pMP := by
      simp only [pRaw, pTMS, pTMP, depth, List.length_append, List.length_map]
      have d1 : pMS.length = depth pMS := rfl
      have d2 : pMP.length = depth pMP := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitSampleExponent nQ LQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitSampleExponent, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitSampleExponent nQ LQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ sampleExponentWord n L) by
    rw [hRaw_act, cleanPrefix_trans]
  let fMS := placedInvolutive fitsMS eMS (sumTreeWord L n)
  let fMP := placedInvolutive fitsMP eMP (maskProductWord n)
  have hfMS_out (y : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (sumBufBase ≤ r.val ∧ r.val < msScrBase)) : fMS y r = y r := by
    by_cases hmem : ∃ j : Fin msDataW, eMS ⟨j.val, j.isLt.trans_le fitsMS⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hj : j.val < Ln
      · dsimp only [fMS]; rw [placedInvolutive_at_data fitsMS eMS _ y j]
        dsimp [sumTreeWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eMS]; rw [ite_eq_right hj, ite_eq_left j.isLt]; omega
    · dsimp only [fMS, placedInvolutive]; rw [dite_eq_right hmem]
  have hfMP_out (y : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (inW ≤ r.val ∧ r.val < dataW)) : fMP y r = y r := by
    by_cases hmem : ∃ j : Fin (3 * n), eMP ⟨j.val, j.isLt.trans_le fitsMP⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hj : j.val < 2 * n
      · dsimp only [fMP]; rw [placedInvolutive_at_data fitsMP eMP _ y j]
        dsimp [maskProductWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eMP]
        rw [ite_eq_right (by omega), ite_eq_right hj, ite_eq_left j.isLt]; omega
    · dsimp only [fMP, placedInvolutive]; rw [dite_eq_right hmem]
  have hfMS_at_buf (y : Fin W_raw → Bool) (b : Fin n) :
      fMS y ⟨sumBufBase + b.val, by omega⟩ =
        xor (y ⟨sumBufBase + b.val, by omega⟩)
          ((∑ r : Fin L, wordVal (fun i : Fin n => y ⟨n + (r.val * n + i.val), by
            have h1 : (r.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n r.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)).testBit b.val) := by
    have he : eMS ⟨Ln + b.val, by omega⟩ = ⟨sumBufBase + b.val, by omega⟩ := by
      apply Fin.ext; dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fMS]; rw [← he, placedInvolutive_at_data fitsMS eMS _ y ⟨Ln + b.val, by omega⟩]
    dsimp [sumTreeWord]; rw [ite_eq_left (by omega), show Ln + b.val - Ln = b.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => k.testBit b.val)
    apply Finset.sum_congr rfl; intro r _; apply congrArg wordVal; funext i
    apply congrArg y; apply Fin.ext; dsimp [eMS]
    have hlt : r.val * n + i.val < Ln := by
      have h1 : (r.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [ite_eq_left hlt]
  have hfMP_at_out (y : Fin W_raw → Bool) (b : Fin n) :
      fMP y ⟨inW + b.val, by omega⟩ =
        xor (y ⟨inW + b.val, by omega⟩)
          ((wordVal (fun i : Fin n => y ⟨i.val, by omega⟩) *
            wordVal (fun i : Fin n => y ⟨sumBufBase + i.val, by omega⟩)).testBit b.val) := by
    have he : eMP ⟨2 * n + b.val, by omega⟩ = ⟨inW + b.val, by omega⟩ := by
      apply Fin.ext; dsimp [eMP]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fMP]; rw [← he, placedInvolutive_at_data fitsMP eMP _ y ⟨2 * n + b.val, by omega⟩]
    dsimp [maskProductWord]; rw [ite_eq_left (by omega), show 2 * n + b.val - 2 * n = b.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => k.testBit b.val)
    congr 1
    · apply congrArg wordVal; funext i; apply congrArg y; apply Fin.ext
      dsimp [eMP, wordA]; rw [ite_eq_left i.isLt]
    · apply congrArg wordVal; funext i; apply congrArg y; apply Fin.ext
      dsimp [eMP, wordB]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have hrun_MS := fun ξ hξ => placed_cleanPrefix_perm fitsMS eMS pMS (sumTreeWord L n) hMS_act ξ hξ
  have hrun_MP := fun ξ hξ => placed_cleanPrefix_perm fitsMP eMP pMP (maskProductWord n) hMP_act ξ hξ
  have hc1 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_ms, msDataW ≤ j.val ∧ y (eMS j) = true) →
      cleanPrefix fitsRaw φ y = 0 := by
    intro y ⟨j, hj, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : msScrBase ≤ (eMS j).val := by
      dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eMS j) (by omega); rw [hyt] at this; cases this)]
  have hc2 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_mp, 3 * n ≤ j.val ∧ y (eMP j) = true) →
      (cleanPrefix fitsRaw φ ∘ fMS) y = 0 := by
    intro y ⟨j, hj, hyt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : mpScrBase ≤ (eMP j).val := by
      dsimp [eMP]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eMP j) (by omega); rw [hfMS_out y _ (by omega), hyt] at this; cases this)]
  have hc3 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_ms, msDataW ≤ j.val ∧ y (eMS j) = true) →
      ((cleanPrefix fitsRaw φ ∘ fMS) ∘ fMP) y = 0 := by
    intro y ⟨j, hj, hyt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : msScrBase ≤ (eMS j).val := by
      dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eMS j) (by omega)
      rw [hfMS_out _ _ (by omega), hfMP_out _ _ (by omega), hyt] at this; cases this)]
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = ((cleanPrefix fitsRaw φ ∘ fMS) ∘ fMP) ∘ fMS := by
    simp only [pRaw, run_append]
    rw [hrun_MS _ hc1, hrun_MP _ hc2, hrun_MS _ hc3]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fMS x
  let y2 := fMP y1
  let y3 := fMS y2
  have hy3_ge (r : Fin W_raw) (hr : dataW ≤ r.val) : y3 r = x r := by
    by_cases hbuf : sumBufBase ≤ r.val ∧ r.val < msScrBase
    · let b : Fin n := ⟨r.val - sumBufBase, by omega⟩
      have hr_fin : r = ⟨sumBufBase + b.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [hr_fin]; dsimp only [y3]; rw [hfMS_at_buf y2 b]
      have hy2_in (q : Fin W_raw) (hq : q.val < inW) : y2 q = x q := by
        dsimp only [y2, y1]; rw [hfMP_out _ _ (by omega), hfMS_out _ _ (by omega)]
      have hsum_eq :
          (∑ k : Fin L, wordVal (fun i : Fin n => y2 ⟨n + (k.val * n + i.val), by
            have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) =
          ∑ k : Fin L, wordVal (fun i : Fin n => x ⟨n + (k.val * n + i.val), by
            have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
        apply Finset.sum_congr rfl; intro k _; apply congrArg wordVal; funext i
        exact hy2_in _ (by
          have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; dsimp [inW]; omega)
      rw [hsum_eq]; dsimp only [y2]; rw [hfMP_out y1 _ (by omega)]
      dsimp only [y1]; rw [hfMS_at_buf x b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y3, y2, y1]
      rw [hfMS_out _ r hbuf, hfMP_out _ r (by omega), hfMS_out _ r hbuf]
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y3 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy3_ge r hr]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ
    funext i
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw i
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : inW ≤ i.val
    · let b : Fin n := ⟨i.val - inW, by omega⟩
      have hfin_b : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨inW + b.val, by omega⟩ :=
        Fin.ext (by dsimp [b]; omega)
      rw [hfin_b]
      change y3 ⟨inW + b.val, by omega⟩ = _
      dsimp only [y3]; rw [hfMS_out y2 _ (by dsimp; omega)]
      dsimp only [y2]; rw [hfMP_at_out y1 b]
      have hy1_out : y1 ⟨inW + b.val, by omega⟩ = x ⟨inW + b.val, by omega⟩ := by
        dsimp only [y1]; rw [hfMS_out x _ (by dsimp; omega)]
      have hy1_a : (fun j : Fin n => y1 ⟨j.val, by omega⟩) = (fun j : Fin n => x ⟨j.val, by omega⟩) := by
        funext j; dsimp only [y1]; rw [hfMS_out x _ (by dsimp; omega)]
      have hy1_buf : wordVal (fun j : Fin n => y1 ⟨sumBufBase + j.val, by omega⟩) =
          (∑ k : Fin L, wordVal (fun j : Fin n => x ⟨n + (k.val * n + j.val), by
            have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) % 2 ^ n := by
        let S := (∑ k : Fin L, wordVal (fun r : Fin n => x ⟨n + (k.val * n + r.val), by
          have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) % 2 ^ n
        have hbits (j : Fin n) : y1 ⟨sumBufBase + j.val, by omega⟩ = S.testBit j.val := by
          dsimp only [y1, S]; rw [hfMS_at_buf x j, hxc _ (by dsimp; omega), Bool.false_xor,
            Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
        have hSlt : S < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
        have hrec := Exact.CatalyticQFT.maskBinary_weight n S hSlt
        unfold wordVal
        calc
          ∑ j : Fin n, (y1 ⟨sumBufBase + j.val, by omega⟩).toNat * 2 ^ j.val
              = ∑ j : Fin n, 2 ^ j.val * (S.testBit j.val).toNat :=
                Finset.sum_congr rfl fun j _ => by rw [hbits j, Nat.mul_comm]
          _ = S := hrec
      rw [hy1_out, hy1_a, hy1_buf]
      dsimp only [sampleExponentWord]
      rw [ite_eq_left hi, show i.val - (n + L * n) = b.val from rfl]
      change xor (x ⟨inW + b.val, by omega⟩) _ = xor (x (writePrefixLayout dataW W_raw fitsRaw (.inl i))) _
      rw [hfin, hfin_b]
      apply congrArg (xor _)
      have htb (u : ℕ) : (u % 2 ^ n).testBit b.val = u.testBit b.val := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true b.isLt, Bool.true_and]
      rw [← htb, Nat.mul_mod_mod, htb]
      apply congrArg (fun k : ℕ => k.testBit b.val)
      refine congrArg₂ (· * ·) ?_ ?_
      · apply congrArg wordVal; funext r
        exact congrArg x (Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨r.val, by omega⟩).symm)
      · apply Finset.sum_congr rfl; intro k _; apply congrArg wordVal; funext r
        exact congrArg x (Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨n + (k.val * n + r.val), by
          have h1 : (k.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n k.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩).symm)
    · change y3 ⟨i.val, by omega⟩ = _
      dsimp only [sampleExponentWord]; rw [ite_eq_right hi]
      dsimp only [y3, y2, y1]
      rw [hfMS_out _ _ (by dsimp; omega), hfMP_out _ _ (by dsimp; omega), hfMS_out _ _ (by dsimp; omega)]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitSampleExponent_workspace (nQ LQ : Query) :
    ∃ C, ∀ N, (emitSampleExponent nQ LQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitSampleExponent nQ LQ).workspaceBits_le⟩

end DepthReduction.Uniform.CatalyticQFTUniform
