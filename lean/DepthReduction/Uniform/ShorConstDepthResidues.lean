module

public import DepthReduction.Uniform.ShorConstDepthLookup
public import DepthReduction.Uniform.ShorResidueSourceTruth
public import DepthReduction.Uniform.ShorRawCRTArmTape
public import DepthReduction.Uniform.ShorSubtotalReconstruction

/-! # Stage 1: Constant-Depth Uniform CRT Residue Bank (`ShorConstDepthResidues`)

Exports:
1. All strict-logspace dimension queries on `src.tape` (`srcExpWidthQ`, `srcResWidthQ`,
   `srcCRTBoundQ`, `srcArmsQ`, `srcAddrWidthQ`, `srcAddrRowsQ`, `srcLogQ`, `srcShiftQ`,
   `srcHighWidthQ`, `srcRoundedWidthQ`, `srcSubtotalWidthQ`, `srcRadixQ`, `srcExpSumWidthQ`,
   `srcCorrRowsQ`, `srcPaddedWidthQ`, `srcModulusAtQ`) and their `_eval` lemmas.
2. Reusable `conjugate_cleanPrefix` compute-act-uncompute theorem and `repPlacedWord_involutive` /
   `sumTreeWord_involutive` helpers.
3. `emitResidueBank`: constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width,
   strict-logspace circuit computing `|x, res⟩ ↦ |x, res ⊕ residueBits(x)⟩` where each sorted
   odd CRT site `i < s` receives the `b`-bit binary residue `selectedProduct src.factor x % q_i`. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorConstDepth

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ArithmeticUniform
open ShorUniform ShorCRTBankRank ShorManySum ShorRawCRTArm ShorResidueSource
open ShorWideCorrectionTape ShorProductCoefficientStream
open ShorParityEmit (serialGen)
open Exact.ShorModExp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Source Dimension Queries -/

def srcExpWidthQ : Query := constQ ShorResidueSource.factorCount
def srcResWidthQ : Query := constQ ShorWideCorrectionTape.sourceCorrectionWidth
def srcCRTBoundQ : Query := constQ ShorUniform.sourceCRTBound
def srcArmsQ : Query := constQ ShorUniform.sourceCRTCount
def srcAddrWidthQ : Query := clog2SuccQ srcCRTBoundQ
def srcAddrRowsQ : Query := constQ ShorRawCRTArm.sourceAddressRows
def srcLogQ : Query := clog2SuccQ srcArmsQ
def srcShiftQ : Query := addQ srcLogQ (smallQuery 2)
def srcHighWidthQ : Query := addQ srcLogQ (smallQuery 1)
def srcRoundedWidthQ : Query := constQ ShorManySum.roundedWidthQuery
def srcSubtotalWidthQ : Query := constQ ShorManySum.subtotalWidthQuery
def srcRadixQ : Query := constQ ShorResidueSource.sourceRadix
def srcExpSumWidthQ : Query := clog2SuccQ srcRadixQ
def srcCorrRowsQ : Query := constQ ShorWideCorrectionTape.sourceCorrectionRows
def srcPaddedWidthQ : Query := addQ (addQ srcResWidthQ (smallQuery 1)) inputLengthQuery

def srcModulusAtQ (rankQ : Query) : Query :=
  .reindex ShorUniform.sourceCRTModulus (.reindex ShorUniform.sourceCRTPrime rankQ)

abbrev expSumWidth (src : Source) : ℕ :=
  Nat.clog 2 ((src.exponentWidth * src.crtBound + 1) + 1)

theorem srcExpWidthQ_eval (src : Source) (i : ℕ) :
    srcExpWidthQ.eval src.tape i = src.exponentWidth := by
  rw [srcExpWidthQ, constQ_eval, factorCount_eval]

theorem srcResWidthQ_eval (src : Source) (i : ℕ) :
    srcResWidthQ.eval src.tape i = src.residueWidth := by
  rw [srcResWidthQ, constQ_eval, sourceCorrectionWidth_eval]

theorem srcCRTBoundQ_eval (src : Source) (i : ℕ) :
    srcCRTBoundQ.eval src.tape i = src.crtBound := by
  rw [srcCRTBoundQ, constQ_eval, sourceCRTBound_eval]

theorem srcArmsQ_eval (src : Source) (i : ℕ) :
    srcArmsQ.eval src.tape i = sourceArms src := by
  rw [srcArmsQ, constQ_eval, sourceCRTCount_eval]

theorem srcAddrWidthQ_eval (src : Source) (i : ℕ) :
    srcAddrWidthQ.eval src.tape i = addressWidth src := by
  rw [srcAddrWidthQ, clog2SuccQ_eval, srcCRTBoundQ_eval]

theorem srcAddrRowsQ_eval (src : Source) (i : ℕ) :
    srcAddrRowsQ.eval src.tape i = 2 ^ addressWidth src := by
  rw [srcAddrRowsQ, constQ_eval, sourceAddressRows_eval]

theorem srcLogQ_eval (src : Source) (i : ℕ) :
    srcLogQ.eval src.tape i = sourceLog src := by
  rw [srcLogQ, clog2SuccQ_eval, srcArmsQ_eval]

theorem srcShiftQ_eval (src : Source) (i : ℕ) :
    srcShiftQ.eval src.tape i = sourceLog src + 2 := by
  rw [srcShiftQ, addQ_eval, srcLogQ_eval, smallQuery_eval]

theorem srcHighWidthQ_eval (src : Source) (i : ℕ) :
    srcHighWidthQ.eval src.tape i = sourceLog src + 1 := by
  rw [srcHighWidthQ, addQ_eval, srcLogQ_eval, smallQuery_eval]

theorem srcRoundedWidthQ_eval (src : Source) (i : ℕ) :
    srcRoundedWidthQ.eval src.tape i = roundedWordWidth src := by
  rw [srcRoundedWidthQ, constQ_eval, roundedWidthQuery_eval]

theorem srcSubtotalWidthQ_eval (src : Source) (i : ℕ) :
    srcSubtotalWidthQ.eval src.tape i = subtotalWordWidth src := by
  rw [srcSubtotalWidthQ, constQ_eval, subtotalWidthQuery_eval]

theorem srcRadixQ_eval (src : Source) (i : ℕ) :
    srcRadixQ.eval src.tape i = src.exponentWidth * src.crtBound + 1 := by
  rw [srcRadixQ, constQ_eval, sourceRadix_eval]

theorem srcExpSumWidthQ_eval (src : Source) (i : ℕ) :
    srcExpSumWidthQ.eval src.tape i = expSumWidth src := by
  rw [srcExpSumWidthQ, clog2SuccQ_eval, srcRadixQ_eval]

theorem srcCorrRowsQ_eval (src : Source) (i : ℕ) :
    srcCorrRowsQ.eval src.tape i = 2 ^ (sourceLog src + 1) := by
  rw [srcCorrRowsQ, constQ_eval, sourceCorrectionRows_eval]

theorem srcPaddedWidthQ_eval (src : Source) (i : ℕ) :
    srcPaddedWidthQ.eval src.tape i = src.paddedWidth := by
  rw [srcPaddedWidthQ, addQ_eval, addQ_eval, srcResWidthQ_eval, smallQuery_eval, inputLengthQuery_eval]
  rfl

theorem srcModulusAtQ_eval (src : Source) (rankQ : Query) (pos : ℕ)
    (i : Fin (sourceArms src)) (hr : rankQ.eval src.tape pos = i.val) :
    (srcModulusAtQ rankQ).eval src.tape pos =
      oddBankModulus src.crtBound (sortedPermutation src.crtBound i) := by
  change sourceCRTModulus.eval src.tape (sourceCRTPrime.eval src.tape (rankQ.eval src.tape pos)) = _
  rw [hr]
  exact (sourceCRTFields_eval src i).2.1

/-! ## Section 2: Reusable Involution, Concatenation, and Conjugate-Uncompute Helpers -/

theorem sumTreeWord_involutive (u K : ℕ) : Function.Involutive (sumTreeWord u K) := by
  intro x; funext q
  by_cases hq : u * K ≤ q.val
  · have harg (i : Fin u) :
        (fun j : Fin K => sumTreeWord u K x ⟨i.val * K + j.val, by
          have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
          have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.succ_mul]; omega
          omega⟩) =
        (fun j : Fin K => x ⟨i.val * K + j.val, by
          have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
          have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.succ_mul]; omega
          omega⟩) := by
      funext j
      have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
      rw [Nat.succ_mul] at hi
      dsimp only [sumTreeWord]
      rw [dite_eq_right (by have := j.isLt; omega)]
    have hstep (y : Fin (u * K + K) → Bool) :
        sumTreeWord u K y q = xor (y q)
          ((∑ i : Fin u, wordVal (fun j : Fin K => y ⟨i.val * K + j.val, by
            have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
            have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.succ_mul]; omega
            omega⟩)).testBit (q.val - u * K)) := by
      unfold sumTreeWord; rw [dite_eq_left hq]
    rw [hstep (sumTreeWord u K x)]
    have hsum : (∑ i : Fin u, wordVal (fun j : Fin K => sumTreeWord u K x ⟨i.val * K + j.val, by
        have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
        have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.succ_mul]; omega
        omega⟩)) =
      (∑ i : Fin u, wordVal (fun j : Fin K => x ⟨i.val * K + j.val, by
        have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
        have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.succ_mul]; omega
        omega⟩)) := Finset.sum_congr rfl fun i _ => congrArg wordVal (harg i)
    rw [hsum, hstep x, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · unfold sumTreeWord; rw [dite_eq_right hq, dite_eq_right hq]

theorem repPlacedWord_involutive {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    {f : (Fin k → Bool) → Fin k → Bool} (hf : Function.Involutive f) :
    Function.Involutive (repPlacedWord fits e f) := by
  intro x; funext q
  by_cases hex : ∃ p : Fin R × Fin k, e p.1 ⟨p.2.val, p.2.isLt.trans_le fits⟩ = q
  · obtain ⟨⟨s, i⟩, rfl⟩ := hex
    rw [repPlacedWord_at_data fits e hdisj f]
    have hcomp : (fun j : Fin k => repPlacedWord fits e f x (e s ⟨j.val, j.isLt.trans_le fits⟩)) =
        f (fun j => x (e s ⟨j.val, j.isLt.trans_le fits⟩)) :=
      funext fun j => repPlacedWord_at_data fits e hdisj f x s j
    rw [hcomp, hf]
  · unfold repPlacedWord; rw [dite_eq_right hex, dite_eq_right hex]

theorem cleanPrefix_zero_of_step_fix {dataW W : ℕ} (fits : dataW ≤ W) (φ : Ket (Fin dataW))
    (g : (Fin W → Bool) → Fin W → Bool) (x : Fin W → Bool) (q : Fin W)
    (hq : dataW ≤ q.val) (hfix : g x q = x q) (hxt : x q = true) :
    (cleanPrefix fits φ ∘ g) x = 0 := by
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  rw [ite_eq_right (fun h => by have h0 := h q hq; rw [hfix, hxt] at h0; cases h0)]

/-- General compute-act-uncompute theorem for a symmetric constant-depth stage `pPre ++ pMid ++ pPreRev`. -/
theorem conjugate_cleanPrefix {inW dataW W_raw : ℕ} (fits : dataW ≤ W_raw)
    (φ : Ket (Fin dataW))
    (gFwd gRev fMid : (Fin W_raw → Bool) → Fin W_raw → Bool)
    (hInv : ∀ x, gFwd (gRev x) = x)
    (hgFwd_fix_out : ∀ x (q : Fin W_raw), inW ≤ q.val → q.val < dataW → gFwd x q = x q)
    (hgFwd_indep_out : ∀ x₁ x₂ : Fin W_raw → Bool,
      (∀ q : Fin W_raw, ¬ (inW ≤ q.val ∧ q.val < dataW) → x₁ q = x₂ q) →
      ∀ q : Fin W_raw, ¬ (inW ≤ q.val ∧ q.val < dataW) → gFwd x₁ q = gFwd x₂ q)
    (hfMid_only_out : ∀ x (q : Fin W_raw), ¬ (inW ≤ q.val ∧ q.val < dataW) → fMid x q = x q)
    (target : (Fin dataW → Bool) → Fin dataW → Bool)
    (htarget_in : ∀ v (i : Fin dataW), i.val < inW → target v i = v i)
    (htarget_out : ∀ x : Fin W_raw → Bool,
      (∀ q : Fin W_raw, dataW ≤ q.val → x q = false) →
      ∀ i : Fin dataW, inW ≤ i.val →
        fMid (gRev x) ⟨i.val, i.isLt.trans_le fits⟩ =
          target ((x ∘ writePrefixLayout dataW W_raw fits) ∘ Sum.inl) i) :
    (((cleanPrefix fits φ ∘ gFwd) ∘ fMid) ∘ gRev) = cleanPrefix fits (φ ∘ target) := by
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let z := gFwd (fMid (gRev x))
  have hz_outside (q : Fin W_raw) (hq : ¬ (inW ≤ q.val ∧ q.val < dataW)) : z q = x q := by
    have hagree : ∀ q' : Fin W_raw, ¬ (inW ≤ q'.val ∧ q'.val < dataW) → fMid (gRev x) q' = gRev x q' :=
      fun q' hq' => hfMid_only_out (gRev x) q' hq'
    change gFwd (fMid (gRev x)) q = x q
    rw [hgFwd_indep_out _ _ hagree q hq, hInv]
  have hc_iff : (∀ q : Fin W_raw, dataW ≤ q.val → z q = false) ↔
      (∀ q : Fin W_raw, dataW ≤ q.val → x q = false) :=
    ⟨fun h q hq => by rw [← hz_outside q (by omega)]; exact h q hq,
     fun h q hq => by rw [hz_outside q (by omega)]; exact h q hq⟩
  change (if ∀ q : Fin W_raw, dataW ≤ q.val → z q = false then
      φ ((z ∘ writePrefixLayout dataW W_raw fits) ∘ Sum.inl) else 0) =
    (if ∀ q : Fin W_raw, dataW ≤ q.val → x q = false then
      φ (target ((x ∘ writePrefixLayout dataW W_raw fits) ∘ Sum.inl)) else 0)
  by_cases hxc : ∀ q : Fin W_raw, dataW ≤ q.val → x q = false
  · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hfin : writePrefixLayout dataW W_raw fits (.inl i) = ⟨i.val, i.isLt.trans_le fits⟩ :=
      Fin.ext (writePrefixLayout_left_val dataW W_raw fits i)
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : inW ≤ i.val
    · change gFwd (fMid (gRev x)) ⟨i.val, i.isLt.trans_le fits⟩ = _
      rw [hgFwd_fix_out _ _ hi i.isLt]
      exact htarget_out x hxc i hi
    · rw [hz_outside ⟨i.val, i.isLt.trans_le fits⟩ (by dsimp only; omega),
        htarget_in _ i (by omega)]
      dsimp only [Function.comp_apply]; rw [hfin]
  · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]

theorem wordVal_concat_double {b : ℕ} (v : Fin (2 * b) → Bool) :
    wordVal v =
      wordVal (fun j : Fin b => v ⟨j.val, by omega⟩) +
      2 ^ b * wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩) := by
  have hlt : wordVal (fun j : Fin b => v ⟨j.val, by omega⟩) +
      2 ^ b * wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩) < 2 ^ (2 * b) := by
    have h1 := wordVal_lt (fun j : Fin b => v ⟨j.val, by omega⟩)
    have h2 := wordVal_lt (fun j : Fin b => v ⟨b + j.val, by omega⟩)
    conv_rhs => rw [show 2 * b = b + b by omega, pow_add]
    have hmul : 2 ^ b * (wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩) + 1) ≤ 2 ^ b * 2 ^ b :=
      Nat.mul_le_mul_left (2 ^ b) h2
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 2 * b
  · rw [wordVal_testBit v ⟨k, hk⟩]
    by_cases hkb : k < b
    · have hlo : (wordVal (fun j : Fin b => v ⟨j.val, by omega⟩) +
          2 ^ b * wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩)).testBit k =
          (wordVal (fun j : Fin b => v ⟨j.val, by omega⟩)).testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ b = 2 ^ k * (2 * 2 ^ (b - k - 1)) := by
          rw [← pow_succ', ← pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hlo, wordVal_testBit (fun j : Fin b => v ⟨j.val, by omega⟩) ⟨k, hkb⟩]
    · have hsub : k - b < b := by omega
      have hhi : (wordVal (fun j : Fin b => v ⟨j.val, by omega⟩) +
          2 ^ b * wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩)).testBit k =
          (wordVal (fun j : Fin b => v ⟨b + j.val, by omega⟩)).testBit (k - b) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hk_eq : k = b + (k - b) := by omega
        conv_lhs => rw [hk_eq, pow_add, ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
          Nat.div_eq_of_lt (wordVal_lt _), Nat.zero_add]
      rw [hhi, wordVal_testBit (fun j : Fin b => v ⟨b + j.val, by omega⟩) ⟨k - b, hsub⟩]
      exact congrArg v (Fin.ext (by dsimp only; omega))
  · have hge : 2 * b ≤ k := Nat.le_of_not_lt hk
    rw [Nat.testBit_lt_two_pow ((wordVal_lt v).trans_le (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) hge))]

theorem selectedProduct_mod_eq_mul_pow {r p g q : ℕ} (a v b : Fin r → ℕ)
    (hfac : ∀ j : Fin r, a j ≡ p ^ v j * g ^ b j [MOD q])
    (x : Fin r → Bool) :
    selectedProduct a x % q =
      ((p ^ (∑ j : Fin r, if x j then v j else 0) % q) *
       (g ^ (∑ j : Fin r, if x j then b j else 0) % q)) % q := by
  have hcong (s : Finset (Fin r)) :
      (∏ j ∈ s, if x j then a j else 1) ≡
      (∏ j ∈ s, p ^ (if x j then v j else 0)) * (∏ j ∈ s, g ^ (if x j then b j else 0)) [MOD q] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
      have hre : (p ^ (if x j then v j else 0) * ∏ k ∈ s, p ^ (if x k then v k else 0)) *
          (g ^ (if x j then b j else 0) * ∏ k ∈ s, g ^ (if x k then b k else 0)) =
          (p ^ (if x j then v j else 0) * g ^ (if x j then b j else 0)) *
          ((∏ k ∈ s, p ^ (if x k then v k else 0)) * (∏ k ∈ s, g ^ (if x k then b k else 0))) := by ring
      rw [hre]
      apply Nat.ModEq.mul _ ih
      cases hx : x j
      · simp [Nat.ModEq.refl]
      · simpa only [hx, ↓reduceIte] using hfac j
  have hU := hcong Finset.univ
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hU
  change selectedProduct a x % q = _
  rw [selectedProduct, hU, Nat.mul_mod]

/-! ## Section 3: Stage 1 — Constant-Depth CRT Residue Bank -/

/-- Exact logical XOR action of Stage 1 on `Fin (r + s * b)`:
preserves `x : Fin r` and XORs `(selectedProduct src.factor x % q_i).testBit t` into output bit
`r + i * b + t` for every sorted CRT site `i < s` and bit `t < b`. -/
noncomputable def residueBankWord (src : Source)
    (x : Fin (src.exponentWidth + sourceArms src * addressWidth src) → Bool) :
    Fin (src.exponentWidth + sourceArms src * addressWidth src) → Bool :=
  fun q =>
    if h : src.exponentWidth ≤ q.val then
      let rel := q.val - src.exponentWidth
      let b := addressWidth src
      have hb : 0 < b := Nat.clog_pos (by decide) (by unfold Source.crtBound; omega)
      have hi : rel / b < sourceArms src := (Nat.div_lt_iff_lt_mul hb).mpr (by have := q.isLt; dsimp only [rel, b]; omega)
      let site : Fin (sourceArms src) := ⟨rel / b, hi⟩
      let modq := oddBankModulus src.crtBound (sortedPermutation src.crtBound site)
      let xIn : Fin src.exponentWidth → Bool := fun j => x ⟨j.val, by omega⟩
      xor (x q) ((selectedProduct src.factor xIn % modq).testBit (rel % b))
    else x q

theorem residueBankWord_involutive (src : Source) : Function.Involutive (residueBankWord src) := by
  intro x; funext q
  by_cases hq : src.exponentWidth ≤ q.val
  · have hb : 0 < addressWidth src := Nat.clog_pos (by decide) (by unfold Source.crtBound; omega)
    have hi : (q.val - src.exponentWidth) / addressWidth src < sourceArms src :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by have := q.isLt; omega)
    have hxIn : (fun j : Fin src.exponentWidth => residueBankWord src x ⟨j.val, by omega⟩) =
        (fun j : Fin src.exponentWidth => x ⟨j.val, by omega⟩) := by
      funext j; dsimp only [residueBankWord]; rw [dite_eq_right (by omega)]
    have hstep (y : Fin (src.exponentWidth + sourceArms src * addressWidth src) → Bool) :
        residueBankWord src y q = xor (y q)
          ((selectedProduct src.factor (fun j : Fin src.exponentWidth => y ⟨j.val, by omega⟩) %
            oddBankModulus src.crtBound (sortedPermutation src.crtBound ⟨(q.val - src.exponentWidth) / addressWidth src, hi⟩)).testBit
              ((q.val - src.exponentWidth) % addressWidth src)) := by
      unfold residueBankWord; rw [dite_eq_left hq]
    rw [hstep, hxIn, hstep, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · unfold residueBankWord; rw [dite_eq_right hq, dite_eq_right hq]

/-- Table query for Step 1b: at `site = 2 * i` gives `(p_i ^ k % q_i).testBit bit`,
at `site = 2 * i + 1` gives `(g_i ^ k % q_i).testBit bit`. -/
def powTableBitQ (siteQ kQ bitQ : Query) : Query :=
  let rankQ := divQ siteQ (smallQuery 2)
  let countQ := chooseEqQ (modQ siteQ (smallQuery 2)) (smallQuery 0) kQ (mulQ kQ srcRadixQ)
  let baseQ := addQ inputLengthQuery (smallQuery 2)
  let posQ := addQ (mulQ rankQ (powQ baseQ 8)) (addQ (mulQ countQ (powQ baseQ 2)) bitQ)
  bit0Q (.reindex ShorResidueSource.sourceTruthBit posQ)

/-- Table query for Step 1c: at site `i`, packed `(u, w)` index `k = u + 2^b * w`,
gives `((u * w) % q_i).testBit bit`. -/
def mulTableBitQ (iQ kQ bitQ : Query) : Query :=
  testBitQ (modQ (mulQ (modQ kQ srcAddrRowsQ) (divQ kQ srcAddrRowsQ)) (srcModulusAtQ iQ)) bitQ

private def rb_twoS_Q : Query := mulQ (smallQuery 2) srcArmsQ
private def rb_twoB_Q : Query := mulQ (smallQuery 2) srcAddrWidthQ
private def rb_B2_Q : Query := mulQ srcAddrRowsQ srcAddrRowsQ
private noncomputable def rb_msRL : Transducer := emitManySum srcExpWidthQ srcExpSumWidthQ
private noncomputable def rb_powLU : Transducer :=
  emitParallelTableLookup rb_twoS_Q srcExpSumWidthQ srcRadixQ srcAddrWidthQ powTableBitQ
private noncomputable def rb_mulLU : Transducer :=
  emitParallelTableLookup srcArmsQ rb_twoB_Q rb_B2_Q srcAddrWidthQ mulTableBitQ
private noncomputable def rb_W_ms_Q : Query := constQ (declaredCircuitWidth rb_msRL)
private noncomputable def rb_W_pow_Q : Query := constQ (declaredCircuitWidth rb_powLU)
private noncomputable def rb_W_mul_Q : Query := constQ (declaredCircuitWidth rb_mulLU)
private def rb_rL_Q : Query := mulQ srcExpWidthQ srcExpSumWidthQ
private def rb_msData_Q : Query := addQ rb_rL_Q srcExpSumWidthQ
private noncomputable def rb_msScr_Q : Query := subQ rb_W_ms_Q rb_msData_Q
private def rb_twoSL_Q : Query := mulQ rb_twoS_Q srcExpSumWidthQ
private def rb_twoSB_Q : Query := mulQ rb_twoS_Q srcAddrWidthQ
private def rb_powData_Q : Query := addQ rb_twoSL_Q rb_twoSB_Q
private noncomputable def rb_powScr_Q : Query := subQ rb_W_pow_Q rb_powData_Q
private def rb_resLen_Q : Query := mulQ srcArmsQ srcAddrWidthQ
private def rb_mulData_Q : Query := addQ (mulQ srcArmsQ rb_twoB_Q) rb_resLen_Q
private noncomputable def rb_mulScr_Q : Query := subQ rb_W_mul_Q rb_mulData_Q
private def rb_dataW_Q : Query := addQ srcExpWidthQ rb_resLen_Q
private def rb_xCopyBase_Q : Query := rb_dataW_Q
private def rb_totalW_Q : Query := mulQ srcExpWidthQ rb_twoSL_Q
private def rb_msInBase_Q : Query := addQ rb_xCopyBase_Q rb_totalW_Q
private def rb_expSumBase_Q : Query := addQ rb_msInBase_Q (mulQ rb_twoS_Q rb_rL_Q)
private def rb_msScrBase_Q : Query := addQ rb_expSumBase_Q rb_twoSL_Q
private noncomputable def rb_uwBase_Q : Query := addQ rb_msScrBase_Q (mulQ rb_twoS_Q rb_msScr_Q)
private noncomputable def rb_powScrBase_Q : Query := addQ rb_uwBase_Q rb_twoSB_Q
private noncomputable def rb_mulScrBase_Q : Query := addQ rb_powScrBase_Q rb_powScr_Q
private noncomputable def rb_W_raw_Q : Query := addQ rb_mulScrBase_Q rb_mulScr_Q
private def rb_baseQ : Query := addQ inputLengthQuery (smallQuery 2)

private noncomputable def rb_tFanX : Transducer :=
  emitRangeFanout rb_W_raw_Q srcExpWidthQ id
    (fun row => addQ rb_xCopyBase_Q (mulQ row rb_twoSL_Q)) (fun _ => rb_twoSL_Q)

private noncomputable def rb_tMaskW : Transducer :=
  emitCNOTClock rb_W_raw_Q rb_totalW_Q
    (fun g => addQ rb_xCopyBase_Q g)
    (fun g =>
      let row := divQ g rb_twoSL_Q
      let rem := modQ g rb_twoSL_Q
      let site := divQ rem srcExpSumWidthQ
      let bit := modQ rem srcExpSumWidthQ
      addQ rb_msInBase_Q (addQ (mulQ site rb_rL_Q) (addQ (mulQ row srcExpSumWidthQ) bit)))
    (fun g =>
      let row := divQ g rb_twoSL_Q
      let rem := modQ g rb_twoSL_Q
      let site := divQ rem srcExpSumWidthQ
      let bit := modQ rem srcExpSumWidthQ
      let rank := divQ site (smallQuery 2)
      let pos := addQ (mulQ rank rb_baseQ) row
      let wVal := chooseEqQ (modQ site (smallQuery 2)) (smallQuery 0)
        (.reindex ShorResidueSource.valuationAt pos)
        (.reindex ShorResidueSource.logarithmAt pos)
      testBitQ wVal bit)

private noncomputable def rb_msPort (site j : Query) : Query :=
  chooseLtQ j rb_rL_Q
    (addQ rb_msInBase_Q (addQ (mulQ site rb_rL_Q) j))
    (chooseLtQ j rb_msData_Q
      (addQ rb_expSumBase_Q (addQ (mulQ site srcExpSumWidthQ) (subQ j rb_rL_Q)))
      (addQ rb_msScrBase_Q (addQ (mulQ site rb_msScr_Q) (subQ j rb_msData_Q))))

private noncomputable def rb_tSumVB : Transducer :=
  replicateCircuit rb_twoS_Q rb_msRL rb_W_raw_Q rb_msPort

private noncomputable def rb_powPort (j : Query) : Query :=
  chooseLtQ j rb_twoSL_Q
    (addQ rb_expSumBase_Q j)
    (chooseLtQ j rb_powData_Q
      (addQ rb_uwBase_Q (subQ j rb_twoSL_Q))
      (chooseLtQ j rb_W_pow_Q (addQ rb_powScrBase_Q (subQ j rb_powData_Q)) (smallQuery 0)))

private noncomputable def rb_tPowLU : Transducer :=
  routeCircuit rb_powLU rb_W_raw_Q rb_powPort

private noncomputable def rb_mulPort (j : Query) : Query :=
  chooseLtQ j (mulQ srcArmsQ rb_twoB_Q)
    (addQ rb_uwBase_Q j)
    (chooseLtQ j rb_mulData_Q
      (addQ srcExpWidthQ (subQ j (mulQ srcArmsQ rb_twoB_Q)))
      (chooseLtQ j rb_W_mul_Q (addQ rb_mulScrBase_Q (subQ j rb_mulData_Q)) (smallQuery 0)))

private noncomputable def rb_tMulLU : Transducer :=
  routeCircuit rb_mulLU rb_W_raw_Q rb_mulPort

private noncomputable def rb_raw : Transducer :=
  serialGen rb_tFanX <|
  serialGen rb_tMaskW <|
  serialGen rb_tSumVB <|
  serialGen rb_tPowLU <|
  serialGen rb_tMulLU <|
  serialGen rb_tPowLU <|
  serialGen rb_tSumVB <|
  serialGen rb_tMaskW rb_tFanX

/-- Constant-depth (`≤ MainUniform.uniformDepthBound`), polynomial-width, strict-logspace
emitter for Stage 1 (all sorted odd CRT prime-power residues in parallel). -/
@[no_expose] noncomputable def emitResidueBank : Transducer :=
  MainUniform.compileStep.comp rb_raw

private theorem pos_of_lt_mul_right {a b c : ℕ} (h : c < a * b) : 0 < b := by
  by_contra hb
  have hb0 : b = 0 := by omega
  rw [hb0, Nat.mul_zero] at h; omega

private noncomputable def rb_powFn (src : Source) (site k bit : ℕ) : Bool :=
  let s := sourceArms src
  let K := src.crtBound
  if h : site / 2 < s then
    let i : Fin s := ⟨site / 2, h⟩
    let j := sortedPermutation K i
    let p := oddBankPrime K j
    let g := sourceGenerator.eval src.tape i.val
    let q := oddBankModulus K j
    if site % 2 = 0 then (p ^ k % q).testBit bit else (g ^ k % q).testBit bit
  else false

private noncomputable def rb_mulFn (src : Source) (i k bit : ℕ) : Bool :=
  let s := sourceArms src
  let K := src.crtBound
  let B := 2 ^ addressWidth src
  if h : i < s then
    let q := oddBankModulus K (sortedPermutation K ⟨i, h⟩)
    (((k % B) * (k / B)) % q).testBit bit
  else false

private noncomputable def rb_weightVal (src : Source) (site row : ℕ) : ℕ :=
  let k := position src.tape (site / 2) row
  if site % 2 = 0 then valuationAt.eval src.tape k else logarithmAt.eval src.tape k

private noncomputable def rb_cnotCtrl (src : Source) (g : ℕ) : ℕ :=
  (src.exponentWidth + sourceArms src * addressWidth src) + g

private noncomputable def rb_cnotTgt (src : Source) (g : ℕ) : ℕ :=
  let r := src.exponentWidth
  let s := sourceArms src
  let b := addressWidth src
  let L := expSumWidth src
  let rL := r * L
  let twoSL := 2 * s * L
  let msInBase := (r + s * b) + r * twoSL
  let row := g / twoSL
  let rem := g % twoSL
  let site := rem / L
  let bit := rem % L
  msInBase + site * rL + row * L + bit

private noncomputable def rb_cnotAct (src : Source) (g : ℕ) : Bool :=
  let s := sourceArms src
  let L := expSumWidth src
  let twoSL := 2 * s * L
  let row := g / twoSL
  let rem := g % twoSL
  let site := rem / L
  let bit := rem % L
  (rb_weightVal src site row).testBit bit

private theorem rb_cnotTgt_inj (src : Source) (g₁ g₂ : ℕ)
    (hg1 : g₁ < src.exponentWidth * (2 * sourceArms src * expSumWidth src))
    (hg2 : g₂ < src.exponentWidth * (2 * sourceArms src * expSumWidth src))
    (heq : rb_cnotTgt src g₁ = rb_cnotTgt src g₂) : g₁ = g₂ := by
  let r := src.exponentWidth
  let s := sourceArms src
  let L := expSumWidth src
  let rL := r * L
  let twoSL := 2 * s * L
  change g₁ < r * twoSL at hg1
  change g₂ < r * twoSL at hg2
  have hL_pos : 0 < L := Nat.clog_pos (by decide) (by dsimp only [L, expSumWidth, Source.crtBound]; omega)
  have htwoSL_pos : 0 < twoSL := pos_of_lt_mul_right hg1
  have hr_pos : 0 < r := by
    by_contra hr0; have : r = 0 := by omega
    rw [this, Nat.zero_mul] at hg1; omega
  have hrel : ((g₁ % twoSL) / L) * rL + (g₁ / twoSL) * L + (g₁ % twoSL) % L =
      ((g₂ % twoSL) / L) * rL + (g₂ / twoSL) * L + (g₂ % twoSL) % L := by
    change (r + s * addressWidth src) + r * twoSL + ((g₁ % twoSL) / L) * rL + (g₁ / twoSL) * L + (g₁ % twoSL) % L =
      (r + s * addressWidth src) + r * twoSL + ((g₂ % twoSL) / L) * rL + (g₂ / twoSL) * L + (g₂ % twoSL) % L at heq
    omega
  have hb1 : (g₁ % twoSL) % L < L := Nat.mod_lt _ hL_pos
  have hb2 : (g₂ % twoSL) % L < L := Nat.mod_lt _ hL_pos
  have hr1 : g₁ / twoSL < r := (Nat.div_lt_iff_lt_mul htwoSL_pos).mpr hg1
  have hr2 : g₂ / twoSL < r := (Nat.div_lt_iff_lt_mul htwoSL_pos).mpr hg2
  have hrel' : (((g₁ % twoSL) / L) * r + g₁ / twoSL) * L + (g₁ % twoSL) % L =
      (((g₂ % twoSL) / L) * r + g₂ / twoSL) * L + (g₂ % twoSL) % L := by
    dsimp only [rL] at hrel; linarith
  have hbit := congrArg (· % L) hrel'
  rw [Nat.mul_add_mod_of_lt hb1, Nat.mul_add_mod_of_lt hb2] at hbit
  have hdivL := congrArg (· / L) hrel'
  rw [mul_add_div_right_eq hb1, mul_add_div_right_eq hb2] at hdivL
  have hrow := congrArg (· % r) hdivL
  rw [Nat.mul_add_mod_of_lt hr1, Nat.mul_add_mod_of_lt hr2] at hrow
  have hsite := congrArg (· / r) hdivL
  rw [mul_add_div_right_eq hr1, mul_add_div_right_eq hr2] at hsite
  have hrem : g₁ % twoSL = g₂ % twoSL := by
    rw [← Nat.div_add_mod' (g₁ % twoSL) L, ← Nat.div_add_mod' (g₂ % twoSL) L, hsite, hbit]
  rw [← Nat.div_add_mod' g₁ twoSL, ← Nat.div_add_mod' g₂ twoSL, hrow, hrem]

/-- Pure forward algebraic trace of Stage 1 on clean scratch, parameterized by opaque
`fFanX`/`fMaskW`/`fSumVB`/`fPowLU`/`fMulLU` and `eMS`/`ePow`/`eMul`. -/
private theorem rb_forward_trace (src : Source)
    (W_ms W_pow W_mul W_raw : ℕ)
    (fitsMS : src.exponentWidth * expSumWidth src + expSumWidth src ≤ W_ms)
    (fitsPow : (2 * sourceArms src) * expSumWidth src + (2 * sourceArms src) * addressWidth src ≤ W_pow)
    (fitsMul : sourceArms src * (2 * addressWidth src) + sourceArms src * addressWidth src ≤ W_mul)
    (hW_raw :
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let twoB := 2 * b; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b; let powData := twoSL + twoSB; let powScr := W_pow - powData
      let resLen := s * b; let mulData := s * twoB + resLen; let mulScr := W_mul - mulData
      W_raw = r + resLen + r * twoSL + twoS * rL + twoSL + twoS * msScr + twoSB + powScr + mulScr)
    (eMS : Fin (2 * sourceArms src) → Fin W_ms ↪ Fin W_raw)
    (heMS_disj : ∀ s₁ s₂ : Fin (2 * sourceArms src), s₁ ≠ s₂ → ∀ a b, eMS s₁ a ≠ eMS s₂ b)
    (ePow : Fin W_pow ↪ Fin W_raw)
    (eMul : Fin W_mul ↪ Fin W_raw)
    (heMS_val : ∀ (site : Fin (2 * sourceArms src)) (j : Fin W_ms),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let msInBase := (r + s * b) + r * twoSL
      let expSumBase := msInBase + twoS * rL; let msScrBase := expSumBase + twoSL
      (eMS site j).val =
        if j.val < rL then msInBase + site.val * rL + j.val
        else if j.val < msData then expSumBase + site.val * L + (j.val - rL)
        else msScrBase + site.val * msScr + (j.val - msData))
    (hePow_val : ∀ j : Fin W_pow,
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b; let powData := twoSL + twoSB
      let msInBase := (r + s * b) + r * twoSL; let expSumBase := msInBase + twoS * rL
      let msScrBase := expSumBase + twoSL; let uwBase := msScrBase + twoS * msScr
      let powScrBase := uwBase + twoSB
      (ePow j).val =
        if j.val < twoSL then expSumBase + j.val
        else if j.val < powData then uwBase + (j.val - twoSL)
        else powScrBase + (j.val - powData))
    (heMul_val : ∀ j : Fin W_mul,
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let twoB := 2 * b; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b; let powData := twoSL + twoSB; let powScr := W_pow - powData
      let mulData := s * twoB + s * b; let msInBase := (r + s * b) + r * twoSL
      let expSumBase := msInBase + twoS * rL; let msScrBase := expSumBase + twoSL
      let uwBase := msScrBase + twoS * msScr; let powScrBase := uwBase + twoSB
      let mulScrBase := powScrBase + powScr
      (eMul j).val =
        if j.val < s * twoB then uwBase + j.val
        else if j.val < mulData then r + (j.val - s * twoB)
        else mulScrBase + (j.val - mulData))
    (fFanX fMaskW fSumVB fPowLU fMulLU : (Fin W_raw → Bool) → Fin W_raw → Bool)
    (hfSumVB_def : fSumVB = repPlacedWord fitsMS eMS (sumTreeWord src.exponentWidth (expSumWidth src)))
    (hfPowLU_def : fPowLU = placedInvolutive fitsPow ePow
      (parallelLookupWord (2 * sourceArms src) (expSumWidth src) (src.exponentWidth * src.crtBound + 1) (addressWidth src) (rb_powFn src)))
    (hfMulLU_def : fMulLU = placedInvolutive fitsMul eMul
      (parallelLookupWord (sourceArms src) (2 * addressWidth src) (2 ^ addressWidth src * 2 ^ addressWidth src) (addressWidth src) (rb_mulFn src)))
    (hfFanX_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let xCopyBase := r + s * b; let msInBase := xCopyBase + r * (2 * s * L)
      ¬ (xCopyBase ≤ q.val ∧ q.val < msInBase) → fFanX x q = x q)
    (hfFanX_at : ∀ (x : Fin W_raw → Bool) (row : Fin src.exponentWidth) (rem : Fin (2 * sourceArms src * expSumWidth src))
      (h1 : src.exponentWidth + sourceArms src * addressWidth src + row.val * (2 * sourceArms src * expSumWidth src) + rem.val < W_raw)
      (h2 : row.val < W_raw),
      fFanX x ⟨src.exponentWidth + sourceArms src * addressWidth src + row.val * (2 * sourceArms src * expSumWidth src) + rem.val, h1⟩ =
        xor (x ⟨src.exponentWidth + sourceArms src * addressWidth src + row.val * (2 * sourceArms src * expSumWidth src) + rem.val, h1⟩)
          (x ⟨row.val, h2⟩))
    (hfMaskW_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msInBase := (r + s * b) + r * (twoS * L)
      let expSumBase := msInBase + twoS * rL
      ¬ (msInBase ≤ q.val ∧ q.val < expSumBase) → fMaskW x q = x q)
    (hfMaskW_at : ∀ (x : Fin W_raw → Bool) (site : Fin (2 * sourceArms src)) (row : Fin src.exponentWidth) (bit : Fin (expSumWidth src))
      (h1 : (src.exponentWidth + sourceArms src * addressWidth src) + src.exponentWidth * (2 * sourceArms src * expSumWidth src) +
        site.val * (src.exponentWidth * expSumWidth src) + row.val * expSumWidth src + bit.val < W_raw)
      (h2 : (src.exponentWidth + sourceArms src * addressWidth src) + row.val * (2 * sourceArms src * expSumWidth src) +
        (site.val * expSumWidth src + bit.val) < W_raw),
      fMaskW x ⟨(src.exponentWidth + sourceArms src * addressWidth src) + src.exponentWidth * (2 * sourceArms src * expSumWidth src) +
          site.val * (src.exponentWidth * expSumWidth src) + row.val * expSumWidth src + bit.val, h1⟩ =
        xor (x ⟨(src.exponentWidth + sourceArms src * addressWidth src) + src.exponentWidth * (2 * sourceArms src * expSumWidth src) +
            site.val * (src.exponentWidth * expSumWidth src) + row.val * expSumWidth src + bit.val, h1⟩)
          (if (rb_weightVal src site.val row.val).testBit bit.val then
            x ⟨(src.exponentWidth + sourceArms src * addressWidth src) + row.val * (2 * sourceArms src * expSumWidth src) +
              (site.val * expSumWidth src + bit.val), h2⟩
           else false))
    (hfSumVB_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let twoSL := twoS * L
      let msInBase := (r + s * b) + r * twoSL; let expSumBase := msInBase + twoS * rL; let msScrBase := expSumBase + twoSL
      ¬ (expSumBase ≤ q.val ∧ q.val < msScrBase) → fSumVB x q = x q)
    (hfPowLU_outside : ∀ (x : Fin W_raw → Bool) (q : Fin W_raw),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b
      let msInBase := (r + s * b) + r * twoSL; let expSumBase := msInBase + twoS * rL
      let msScrBase := expSumBase + twoSL; let uwBase := msScrBase + twoS * msScr; let powScrBase := uwBase + twoSB
      ¬ (uwBase ≤ q.val ∧ q.val < powScrBase) → fPowLU x q = x q)
    (fitsRaw : src.exponentWidth + sourceArms src * addressWidth src ≤ W_raw)
    (x : Fin W_raw → Bool)
    (hxc : ∀ q : Fin W_raw, src.exponentWidth + sourceArms src * addressWidth src ≤ q.val → x q = false)
    (outIdx : Fin (src.exponentWidth + sourceArms src * addressWidth src))
    (hout_ge : src.exponentWidth ≤ outIdx.val) :
    fMulLU ((fPowLU ∘ fSumVB ∘ fMaskW ∘ fFanX) x) ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
      residueBankWord src (x ∘ writePrefixLayout (src.exponentWidth + sourceArms src * addressWidth src) W_raw fitsRaw ∘ Sum.inl) outIdx := by
  let t := src.tape
  let r := src.exponentWidth
  let s := sourceArms src
  let K := src.crtBound
  let b := addressWidth src
  let B := 2 ^ b
  let B2 := B * B
  let R := r * K + 1
  let L := expSumWidth src
  let twoS := 2 * s
  let twoB := 2 * b
  have hK7 : 7 ≤ K := by unfold K Source.crtBound; omega
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hR_pos : 0 < R := by dsimp only [R]; omega
  have hL_pos : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hR_lt_2L : R < 2 ^ L := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (R + 1))
  have hB_pos : 0 < B := Nat.two_pow_pos b
  have hK_lt_B : K < B := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (K + 1))
  let rL := r * L
  let msData := rL + L
  let msScr := W_ms - msData
  let twoSL := twoS * L
  let twoSB := twoS * b
  let powData := twoSL + twoSB
  let powScr := W_pow - powData
  let resLen := s * b
  let mulData := s * twoB + resLen
  let mulScr := W_mul - mulData
  let dataW := r + resLen
  let xCopyBase := dataW
  let totalW := r * twoSL
  let msInBase := xCopyBase + totalW
  let expSumBase := msInBase + twoS * rL
  let msScrBase := expSumBase + twoSL
  let uwBase := msScrBase + twoS * msScr
  let powScrBase := uwBase + twoSB
  let mulScrBase := powScrBase + powScr
  change W_raw = mulScrBase + mulScr at hW_raw
  change msData ≤ W_ms at fitsMS
  change powData ≤ W_pow at fitsPow
  change mulData ≤ W_mul at fitsMul
  change dataW ≤ W_raw at fitsRaw
  change ∀ q : Fin W_raw, dataW ≤ q.val → x q = false at hxc
  change ∀ (site : Fin twoS) (j : Fin W_ms), (eMS site j).val =
    if j.val < rL then msInBase + site.val * rL + j.val
    else if j.val < msData then expSumBase + site.val * L + (j.val - rL)
    else msScrBase + site.val * msScr + (j.val - msData) at heMS_val
  change ∀ j : Fin W_pow, (ePow j).val =
    if j.val < twoSL then expSumBase + j.val
    else if j.val < powData then uwBase + (j.val - twoSL)
    else powScrBase + (j.val - powData) at hePow_val
  change ∀ j : Fin W_mul, (eMul j).val =
    if j.val < s * twoB then uwBase + j.val
    else if j.val < mulData then r + (j.val - s * twoB)
    else mulScrBase + (j.val - mulData) at heMul_val
  have htwoSB_eq : s * twoB = twoSB := by dsimp only [twoB, twoSB, twoS]; ring
  have htotalW_eq : twoS * rL = totalW := by dsimp only [totalW, twoSL, rL]; ring
  have hWms_eq : W_ms = msData + msScr := (Nat.add_sub_of_le fitsMS).symm
  have hWpow_eq : W_pow = powData + powScr := (Nat.add_sub_of_le fitsPow).symm
  have hWmul_eq : W_mul = mulData + mulScr := (Nat.add_sub_of_le fitsMul).symm
  change ∀ x q, ¬ (xCopyBase ≤ q.val ∧ q.val < msInBase) → fFanX x q = x q at hfFanX_outside
  change ∀ x q, ¬ (msInBase ≤ q.val ∧ q.val < expSumBase) → fMaskW x q = x q at hfMaskW_outside
  change ∀ x q, ¬ (expSumBase ≤ q.val ∧ q.val < msScrBase) → fSumVB x q = x q at hfSumVB_outside
  change ∀ x q, ¬ (uwBase ≤ q.val ∧ q.val < powScrBase) → fPowLU x q = x q at hfPowLU_outside
  let z1 := fFanX x
  let z2 := fMaskW z1
  let z3 := fSumVB z2
  let z4 := fPowLU z3
  dsimp only [Function.comp_apply]
  change fMulLU z4 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ =
    residueBankWord src (x ∘ writePrefixLayout dataW W_raw fitsRaw ∘ Sum.inl) outIdx
  let xIn : Fin r → Bool := fun row => x ⟨row.val, by omega⟩
  have hz1_copy (row : Fin r) (rem : Fin twoSL) :
      z1 ⟨xCopyBase + row.val * twoSL + rem.val, by
        have h1 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h1; have := rem.isLt; omega⟩ = xIn row := by
    have h1 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h1
    dsimp only [z1]
    rw [hfFanX_at x row rem (by have := rem.isLt; change xCopyBase + row.val * twoSL + rem.val < W_raw; omega)
        (by have := row.isLt; omega),
      hxc _ (by change dataW ≤ xCopyBase + row.val * twoSL + rem.val; omega), Bool.false_xor]
  have hz2_msIn (site : Fin twoS) (row : Fin r) (bit : Fin L) :
      z2 ⟨msInBase + site.val * rL + row.val * L + bit.val, by
        have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2; have := bit.isLt; omega⟩ =
        (if (rb_weightVal src site.val row.val).testBit bit.val then xIn row else false) := by
    have h1r := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1r
    have h2s := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2s
    have h1s := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1s
    have h2r := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2r
    dsimp only [z2]
    rw [hfMaskW_at z1 site row bit
      (by have := bit.isLt; change msInBase + site.val * rL + row.val * L + bit.val < W_raw; omega)
      (by have := bit.isLt; change xCopyBase + row.val * twoSL + (site.val * L + bit.val) < W_raw; omega)]
    have h0 : z1 ⟨msInBase + site.val * rL + row.val * L + bit.val, by
        have := bit.isLt; omega⟩ = false := by
      dsimp only [z1]; rw [hfFanX_outside x _ (by dsimp only; omega)]; exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    have hrem_lt : site.val * L + bit.val < twoSL := by have := bit.isLt; omega
    have hcopy := hz1_copy row ⟨site.val * L + bit.val, hrem_lt⟩
    cases (rb_weightVal src site.val row.val).testBit bit.val
    · rfl
    · simpa only [↓reduceIte] using hcopy
  let expTotal (site : Fin twoS) : ℕ :=
    ∑ row : Fin r, if xIn row then rb_weightVal src site.val row.val else 0
  have hweight_le (site : Fin twoS) (row : Fin r) : rb_weightVal src site.val row.val ≤ K := by
    let idx : Fin s := ⟨site.val / 2, by omega⟩
    let j := sortedPermutation K idx
    have hw := sourceResidueWeights_eval src idx row
    have hq_props := oddBankPrime_properties hK7 j
    have he_le_q : oddBankExponent K j ≤ oddBankModulus K j :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq_props.1.two_le _)
    dsimp only [rb_weightVal]
    split_ifs
    · exact hw.1.trans (he_le_q.trans hq_props.2.2)
    · exact hw.2.1.le.trans hq_props.2.2
  have hexpTotal_lt_R (site : Fin twoS) : expTotal site < R := by
    have hsum_le : expTotal site ≤ ∑ _ : Fin r, K :=
      Finset.sum_le_sum fun row _ => by
        cases xIn row
        · simp
        · simpa only [↓reduceIte] using hweight_le site row
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
    dsimp only [R]; omega
  have hz3_exp (site : Fin twoS) (bit : Fin L) :
      z3 ⟨expSumBase + site.val * L + bit.val, by
        have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩ =
        (expTotal site).testBit bit.val := by
    have he : eMS site ⟨rL + bit.val, by omega⟩ = ⟨expSumBase + site.val * L + bit.val, by
        have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩ := by
      apply Fin.ext; rw [heMS_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [z3]; rw [hfSumVB_def]
    conv_lhs => rw [← he]
    rw [repPlacedWord_at_data fitsMS eMS heMS_disj (sumTreeWord r L) z2 site ⟨rL + bit.val, by omega⟩]
    dsimp only [sumTreeWord]
    rw [dite_eq_left (by dsimp only [rL]; omega), he]
    have h0 : z2 ⟨expSumBase + site.val * L + bit.val, by
        have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩ = false := by
      dsimp only [z2, z1]; rw [hfMaskW_outside _ _ (by dsimp only; omega), hfFanX_outside _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    have hsub : rL + bit.val - r * L = bit.val := by dsimp only [rL]; omega
    rw [hsub]
    apply congrArg (fun v : ℕ => v.testBit bit.val)
    refine Finset.sum_congr rfl fun row _ => ?_
    have hrow_word : (fun j : Fin L => z2 (eMS site ⟨row.val * L + j.val, by
          have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩)) =
        (fun j : Fin L => (if xIn row then rb_weightVal src site.val row.val else 0).testBit j.val) := by
      funext j
      have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1
      have hej : eMS site ⟨row.val * L + j.val, by have := j.isLt; omega⟩ =
          ⟨msInBase + site.val * rL + row.val * L + j.val, by
            have h2 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2; have := j.isLt; omega⟩ := by
        apply Fin.ext; rw [heMS_val]; dsimp only; rw [ite_eq_left (by have := j.isLt; omega)]; omega
      rw [hej, hz2_msIn site row j]
      cases hx : xIn row
      · simp
      · simp only [↓reduceIte]; cases (rb_weightVal src site.val row.val).testBit j.val <;> rfl
    rw [hrow_word, wordVal_of_testBit]
    have hlt2L : (if xIn row then rb_weightVal src site.val row.val else 0) < 2 ^ L := by
      cases xIn row
      · simp [Nat.two_pow_pos L]
      · simp only [↓reduceIte]
        have hw := hweight_le site row
        have hK_lt_R : K < R := by
          have hr_pos : 0 < r := Nat.zero_lt_of_lt row.isLt
          have : 1 * K ≤ r * K := Nat.mul_le_mul_right K hr_pos
          dsimp only [R]; omega
        exact Nat.lt_of_le_of_lt hw (hK_lt_R.trans hR_lt_2L)
    exact Nat.mod_eq_of_lt hlt2L
  have hz4_uw (site : Fin twoS) (bit : Fin b) :
      z4 ⟨uwBase + site.val * b + bit.val, by
        have h1 := Nat.mul_le_mul_right b site.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega⟩ =
        rb_powFn src site.val (expTotal site) bit.val := by
    have h1 := Nat.mul_le_mul_right b site.isLt; rw [Nat.succ_mul] at h1
    have he : ePow ⟨twoSL + (site.val * b + bit.val), by have := bit.isLt; omega⟩ =
        ⟨uwBase + site.val * b + bit.val, by have := bit.isLt; omega⟩ := by
      apply Fin.ext; rw [hePow_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by have := bit.isLt; omega)]; omega
    dsimp only [z4]; rw [hfPowLU_def]
    conv_lhs => rw [← he]
    rw [placedInvolutive_at_data fitsPow ePow _ z3 ⟨twoSL + (site.val * b + bit.val), by have := bit.isLt; omega⟩]
    dsimp only [parallelLookupWord]
    rw [dite_eq_left (by change twoSL ≤ twoSL + (site.val * b + bit.val); omega), he]
    have h0 : z3 ⟨uwBase + site.val * b + bit.val, by have := bit.isLt; omega⟩ = false := by
      dsimp only [z3, z2, z1]
      rw [hfSumVB_outside _ _ (by dsimp only; omega), hfMaskW_outside _ _ (by dsimp only; omega),
        hfFanX_outside _ _ (by dsimp only; omega)]
      exact hxc _ (by dsimp only; omega)
    rw [h0, Bool.false_xor]
    have hsub : twoSL + (site.val * b + bit.val) - twoS * L = site.val * b + bit.val := by
      dsimp only [twoSL]; omega
    have hdivb : (twoSL + (site.val * b + bit.val) - twoS * L) / b = site.val := by
      rw [hsub]; exact mul_add_div_right_eq bit.isLt
    have hmodb : (twoSL + (site.val * b + bit.val) - twoS * L) % b = bit.val := by
      rw [hsub]; exact Nat.mul_add_mod_of_lt bit.isLt
    have hidx_eq : wordVal (fun j : Fin L => z3 (ePow ⟨((twoSL + (site.val * b + bit.val) - twoS * L) / b) * L + j.val, by
          have h1L := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1L
          rw [hdivb]; have := j.isLt; omega⟩)) = expTotal site := by
      have harg : (fun j : Fin L => z3 (ePow ⟨((twoSL + (site.val * b + bit.val) - twoS * L) / b) * L + j.val, by
            have h1L := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1L
            rw [hdivb]; have := j.isLt; omega⟩)) =
          (fun j : Fin L => (expTotal site).testBit j.val) := by
        funext j
        have h1L := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1L
        have hej : ePow ⟨((twoSL + (site.val * b + bit.val) - twoS * L) / b) * L + j.val, by
              rw [hdivb]; have := j.isLt; omega⟩ =
            ⟨expSumBase + site.val * L + j.val, by have := j.isLt; omega⟩ := by
          apply Fin.ext; rw [hePow_val]; dsimp only
          simp only [hdivb]; rw [ite_eq_left (by have := j.isLt; omega)]; omega
        rw [hej, hz3_exp site j]
      rw [harg, wordVal_of_testBit, Nat.mod_eq_of_lt ((hexpTotal_lt_R site).trans hR_lt_2L)]
    rw [hidx_eq, ite_eq_left (hexpTotal_lt_R site), hdivb, hmodb]
  let rel := outIdx.val - r
  have hrel_lt : rel < s * b := by
    have hout_lt : outIdx.val < r + s * b := outIdx.isLt
    dsimp only [rel]; omega
  let iSite : Fin s := ⟨rel / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr hrel_lt⟩
  let bitO : Fin b := ⟨rel % b, Nat.mod_lt _ hb_pos⟩
  have he_out : eMul ⟨s * twoB + rel, by omega⟩ = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    apply Fin.ext; rw [heMul_val]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only [rel]; omega
  rw [hfMulLU_def]
  conv_lhs => rw [← he_out]
  rw [placedInvolutive_at_data fitsMul eMul _ z4 ⟨s * twoB + rel, by omega⟩]
  dsimp only [parallelLookupWord]
  rw [dite_eq_left (by change s * twoB ≤ s * twoB + rel; omega), he_out]
  have hz4_out : z4 ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ = x ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ := by
    dsimp only [z4, z3, z2, z1]
    rw [hfPowLU_outside _ _ (by dsimp only; omega), hfSumVB_outside _ _ (by dsimp only; omega),
      hfMaskW_outside _ _ (by dsimp only; omega), hfFanX_outside _ _ (by dsimp only; omega)]
  rw [hz4_out]
  have hfin_out : writePrefixLayout dataW W_raw fitsRaw (.inl outIdx) = ⟨outIdx.val, outIdx.isLt.trans_le fitsRaw⟩ :=
    Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw outIdx)
  dsimp only [residueBankWord]
  rw [dite_eq_left hout_ge]
  dsimp only [Function.comp_apply]; rw [hfin_out]
  apply congrArg (xor _)
  have hsub_rel : s * twoB + rel - s * twoB = rel := by omega
  have hdiv_i : (s * twoB + rel - s * twoB) / b = iSite.val := by rw [hsub_rel]
  have hmod_o : (s * twoB + rel - s * twoB) % b = bitO.val := by rw [hsub_rel]
  let jPerm := sortedPermutation K iSite
  let pVal := oddBankPrime K jPerm
  let gVal := sourceGenerator.eval t iSite.val
  let qVal := oddBankModulus K jPerm
  have hq_props := oddBankPrime_properties hK7 jPerm
  have hq_pos : 0 < qVal := Nat.pow_pos hq_props.1.pos
  have hq_lt_B : qVal < B := hq_props.2.2.trans_lt hK_lt_B
  let siteEven : Fin twoS := ⟨2 * iSite.val, by dsimp only [twoS]; omega⟩
  let siteOdd : Fin twoS := ⟨2 * iSite.val + 1, by dsimp only [twoS]; omega⟩
  let uVal := pVal ^ expTotal siteEven % qVal
  let wVal := gVal ^ expTotal siteOdd % qVal
  have hu_lt_B : uVal < B := (Nat.mod_lt _ hq_pos).trans hq_lt_B
  have hw_lt_B : wVal < B := (Nat.mod_lt _ hq_pos).trans hq_lt_B
  have hidx_uw : wordVal (fun d : Fin twoB => z4 (eMul ⟨((s * twoB + rel - s * twoB) / b) * twoB + d.val, by
        rw [hdiv_i]; have h1 := Nat.mul_le_mul_right twoB iSite.isLt; rw [Nat.succ_mul] at h1; have := d.isLt; omega⟩)) =
      uVal + B * wVal := by
    rw [wordVal_concat_double]
    have hlow : (fun d : Fin b => z4 (eMul ⟨((s * twoB + rel - s * twoB) / b) * twoB + d.val, by
          rw [hdiv_i]; have h1 := Nat.mul_le_mul_right twoB iSite.isLt; rw [Nat.succ_mul] at h1; have := d.isLt; omega⟩)) =
        (fun d : Fin b => uVal.testBit d.val) := by
      funext d
      have h1 := Nat.mul_le_mul_right twoB iSite.isLt; rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right b siteEven.isLt; rw [Nat.succ_mul] at h2
      have hed : eMul ⟨((s * twoB + rel - s * twoB) / b) * twoB + d.val, by rw [hdiv_i]; have := d.isLt; omega⟩ =
          ⟨uwBase + siteEven.val * b + d.val, by have := d.isLt; omega⟩ := by
        apply Fin.ext; rw [heMul_val]; dsimp only
        simp only [hdiv_i]; rw [ite_eq_left (by have := d.isLt; omega)]
        dsimp only [siteEven, twoB]; ring
      rw [hed, hz4_uw siteEven d]
      dsimp only [rb_powFn, siteEven]
      rw [dite_eq_left (show 2 * iSite.val / 2 < s by omega), ite_eq_left (by omega)]
      have hdiv2 : (⟨2 * iSite.val / 2, by omega⟩ : Fin s) = iSite := Fin.ext (by dsimp only; omega)
      rw [hdiv2]
    have hhigh : (fun d : Fin b => z4 (eMul ⟨((s * twoB + rel - s * twoB) / b) * twoB + (b + d.val), by
          rw [hdiv_i]; have h1 := Nat.mul_le_mul_right twoB iSite.isLt; rw [Nat.succ_mul] at h1; have := d.isLt; omega⟩)) =
        (fun d : Fin b => wVal.testBit d.val) := by
      funext d
      have h1 := Nat.mul_le_mul_right twoB iSite.isLt; rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right b siteOdd.isLt; rw [Nat.succ_mul] at h2
      have hed : eMul ⟨((s * twoB + rel - s * twoB) / b) * twoB + (b + d.val), by rw [hdiv_i]; have := d.isLt; omega⟩ =
          ⟨uwBase + siteOdd.val * b + d.val, by have := d.isLt; omega⟩ := by
        apply Fin.ext; rw [heMul_val]; dsimp only
        simp only [hdiv_i]; rw [ite_eq_left (by have := d.isLt; omega)]
        dsimp only [siteOdd, twoB]; ring
      rw [hed, hz4_uw siteOdd d]
      dsimp only [rb_powFn, siteOdd]
      rw [dite_eq_left (show (2 * iSite.val + 1) / 2 < s by omega), ite_eq_right (by omega)]
      have hdiv2 : (⟨(2 * iSite.val + 1) / 2, by omega⟩ : Fin s) = iSite := Fin.ext (by dsimp only; omega)
      rw [hdiv2, show (2 * iSite.val + 1) / 2 = iSite.val by omega]
    rw [hlow, hhigh, wordVal_of_testBit, wordVal_of_testBit, Nat.mod_eq_of_lt hu_lt_B, Nat.mod_eq_of_lt hw_lt_B]
  have huw_lt_B2 : uVal + B * wVal < B2 := by
    have h1 : B * (wVal + 1) ≤ B * B := Nat.mul_le_mul_left B hw_lt_B
    rw [Nat.mul_add, Nat.mul_one] at h1; dsimp only [B2]; omega
  rw [hidx_uw, ite_eq_left huw_lt_B2, hdiv_i, hmod_o]
  dsimp only [rb_mulFn]; rw [dite_eq_left iSite.isLt]
  have hmod_u : (uVal + B * wVal) % B = uVal := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt_B]
  have hdiv_w : (uVal + B * wVal) / B = wVal := by
    rw [Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hu_lt_B, Nat.zero_add]
  rw [hmod_u, hdiv_w]
  have hxIn_eq : (fun j : Fin r => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) = xIn := by
    funext j; apply congrArg x; apply Fin.ext; exact writePrefixLayout_left_val dataW W_raw fitsRaw _
  rw [hxIn_eq]
  apply congrArg (fun v : ℕ => v.testBit bitO.val)
  have hprod := selectedProduct_mod_eq_mul_pow
    (a := src.factor)
    (v := fun row => valuationAt.eval t (position t iSite.val row.val))
    (b := fun row => logarithmAt.eval t (position t iSite.val row.val))
    (fun row => (sourceResidueWeights_eval src iSite row).2.2) xIn
  have heven_eq : expTotal siteEven = ∑ row : Fin r, if xIn row then valuationAt.eval t (position t iSite.val row.val) else 0 := by
    refine Finset.sum_congr rfl fun row _ => ?_
    cases xIn row
    · rfl
    · simp only [↓reduceIte, rb_weightVal, siteEven, show 2 * iSite.val % 2 = 0 by omega,
        show 2 * iSite.val / 2 = iSite.val by omega]; rfl
  have hodd_eq : expTotal siteOdd = ∑ row : Fin r, if xIn row then logarithmAt.eval t (position t iSite.val row.val) else 0 := by
    refine Finset.sum_congr rfl fun row _ => ?_
    cases xIn row
    · rfl
    · simp only [↓reduceIte, rb_weightVal, siteOdd, show (2 * iSite.val + 1) % 2 ≠ 0 by omega,
        show (2 * iSite.val + 1) / 2 = iSite.val by omega, ↓reduceIte]; rfl
  rw [hprod]
  dsimp only [uVal, wVal, pVal, gVal, qVal, jPerm]
  rw [heven_eq, hodd_eq]

/-- Pure Query-free, Transducer-free semantic proof of the raw 9-step Stage-1 circuit. -/
private theorem rb_raw_semantic (src : Source)
    (W_ms W_pow W_mul W_raw : ℕ)
    (fitsMS : src.exponentWidth * expSumWidth src + expSumWidth src ≤ W_ms)
    (fitsPow : (2 * sourceArms src) * expSumWidth src + (2 * sourceArms src) * addressWidth src ≤ W_pow)
    (fitsMul : sourceArms src * (2 * addressWidth src) + sourceArms src * addressWidth src ≤ W_mul)
    (hW_raw :
      let r := src.exponentWidth
      let s := sourceArms src
      let b := addressWidth src
      let L := expSumWidth src
      let twoS := 2 * s
      let twoB := 2 * b
      let rL := r * L
      let msData := rL + L
      let msScr := W_ms - msData
      let twoSL := twoS * L
      let twoSB := twoS * b
      let powData := twoSL + twoSB
      let powScr := W_pow - powData
      let resLen := s * b
      let mulData := s * twoB + resLen
      let mulScr := W_mul - mulData
      W_raw = r + resLen + r * twoSL + twoS * rL + twoSL + twoS * msScr + twoSB + powScr + mulScr)
    (pFanX pMaskW : Program (Fin W_raw))
    (pMS : Program (Fin W_ms)) (pPow : Program (Fin W_pow)) (pMul : Program (Fin W_mul))
    (eMS : Fin (2 * sourceArms src) → Fin W_ms ↪ Fin W_raw)
    (heMS_disj : ∀ s₁ s₂ : Fin (2 * sourceArms src), s₁ ≠ s₂ → ∀ a b, eMS s₁ a ≠ eMS s₂ b)
    (ePow : Fin W_pow ↪ Fin W_raw)
    (eMul : Fin W_mul ↪ Fin W_raw)
    (heMS_val : ∀ (site : Fin (2 * sourceArms src)) (j : Fin W_ms),
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L
      let msInBase := (r + s * b) + r * twoSL
      let expSumBase := msInBase + twoS * rL
      let msScrBase := expSumBase + twoSL
      (eMS site j).val =
        if j.val < rL then msInBase + site.val * rL + j.val
        else if j.val < msData then expSumBase + site.val * L + (j.val - rL)
        else msScrBase + site.val * msScr + (j.val - msData))
    (hePow_val : ∀ j : Fin W_pow,
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b; let powData := twoSL + twoSB
      let msInBase := (r + s * b) + r * twoSL
      let expSumBase := msInBase + twoS * rL
      let msScrBase := expSumBase + twoSL
      let uwBase := msScrBase + twoS * msScr
      let powScrBase := uwBase + twoSB
      (ePow j).val =
        if j.val < twoSL then expSumBase + j.val
        else if j.val < powData then uwBase + (j.val - twoSL)
        else powScrBase + (j.val - powData))
    (heMul_val : ∀ j : Fin W_mul,
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoS := 2 * s; let twoB := 2 * b; let rL := r * L; let msData := rL + L; let msScr := W_ms - msData
      let twoSL := twoS * L; let twoSB := twoS * b; let powData := twoSL + twoSB; let powScr := W_pow - powData
      let mulData := s * twoB + s * b
      let msInBase := (r + s * b) + r * twoSL
      let expSumBase := msInBase + twoS * rL
      let msScrBase := expSumBase + twoSL
      let uwBase := msScrBase + twoS * msScr
      let powScrBase := uwBase + twoSB
      let mulScrBase := powScrBase + powScr
      (eMul j).val =
        if j.val < s * twoB then uwBase + j.val
        else if j.val < mulData then r + (j.val - s * twoB)
        else mulScrBase + (j.val - mulData))
    (hFanX_act : ∀ ψ : Ket (Fin W_raw), run pFanX ψ = fun x =>
      let r := src.exponentWidth; let s := sourceArms src; let b := addressWidth src; let L := expSumWidth src
      let twoSL := 2 * s * L; let xCopyBase := r + s * b
      ψ fun q =>
        if h : ∃ row : Fin r, xCopyBase + row.val * twoSL ≤ q.val ∧ q.val < xCopyBase + row.val * twoSL + twoSL then
          xor (x q) (x ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
        else x q)
    (hMaskW_act : ∀ ψ : Ket (Fin W_raw), run pMaskW ψ = fun x =>
      let totalW := src.exponentWidth * (2 * sourceArms src * expSumWidth src)
      ψ fun q =>
        if h : ∃ g : Fin totalW, rb_cnotAct src g.val = true ∧ rb_cnotTgt src g.val = q.val then
          xor (x q) (x ⟨rb_cnotCtrl src h.choose.val, by dsimp only [rb_cnotCtrl]; have := h.choose.isLt; omega⟩)
        else x q)
    (hMS_act : ∀ φ : Ket (Fin (src.exponentWidth * expSumWidth src + expSumWidth src)),
      run pMS (cleanPrefix fitsMS φ) = cleanPrefix fitsMS (φ ∘ sumTreeWord src.exponentWidth (expSumWidth src)))
    (hPow_act : ∀ φ : Ket (Fin ((2 * sourceArms src) * expSumWidth src + (2 * sourceArms src) * addressWidth src)),
      run pPow (cleanPrefix fitsPow φ) = cleanPrefix fitsPow (φ ∘
        parallelLookupWord (2 * sourceArms src) (expSumWidth src) (src.exponentWidth * src.crtBound + 1) (addressWidth src) (rb_powFn src)))
    (hMul_act : ∀ φ : Ket (Fin (sourceArms src * (2 * addressWidth src) + sourceArms src * addressWidth src)),
      run pMul (cleanPrefix fitsMul φ) = cleanPrefix fitsMul (φ ∘
        parallelLookupWord (sourceArms src) (2 * addressWidth src) (2 ^ addressWidth src * 2 ^ addressWidth src) (addressWidth src) (rb_mulFn src)))
    (fitsRaw : src.exponentWidth + sourceArms src * addressWidth src ≤ W_raw)
    (φ : Ket (Fin (src.exponentWidth + sourceArms src * addressWidth src))) :
    let pSumVB := repProgram eMS heMS_disj pMS
    let pPowLU := pPow.map (Layer.rename ePow)
    let pMulLU := pMul.map (Layer.rename eMul)
    let pRaw := pFanX ++ (pMaskW ++ (pSumVB ++ (pPowLU ++ (pMulLU ++
      (pPowLU ++ (pSumVB ++ (pMaskW ++ pFanX)))))))
    run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ residueBankWord src) := by
  let t := src.tape
  let r := src.exponentWidth
  let s := sourceArms src
  let K := src.crtBound
  let b := addressWidth src
  let B := 2 ^ b
  let B2 := B * B
  let R := r * K + 1
  let L := expSumWidth src
  let twoS := 2 * s
  let twoB := 2 * b
  have hK7 : 7 ≤ K := by unfold K Source.crtBound; omega
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hR_pos : 0 < R := by dsimp only [R]; omega
  have hL_pos : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hR_lt_2L : R < 2 ^ L := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (R + 1))
  have hB_pos : 0 < B := Nat.two_pow_pos b
  have hK_lt_B : K < B := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (K + 1))
  let rL := r * L
  let msData := rL + L
  let msScr := W_ms - msData
  let twoSL := twoS * L
  let twoSB := twoS * b
  let powData := twoSL + twoSB
  let powScr := W_pow - powData
  let resLen := s * b
  let mulData := s * twoB + resLen
  let mulScr := W_mul - mulData
  let dataW := r + resLen
  let xCopyBase := dataW
  let totalW := r * twoSL
  let msInBase := xCopyBase + totalW
  let expSumBase := msInBase + twoS * rL
  let msScrBase := expSumBase + twoSL
  let uwBase := msScrBase + twoS * msScr
  let powScrBase := uwBase + twoSB
  let mulScrBase := powScrBase + powScr
  change W_raw = mulScrBase + mulScr at hW_raw
  change msData ≤ W_ms at fitsMS
  change powData ≤ W_pow at fitsPow
  change mulData ≤ W_mul at fitsMul
  change dataW ≤ W_raw at fitsRaw
  change ∀ (site : Fin twoS) (j : Fin W_ms), (eMS site j).val =
    if j.val < rL then msInBase + site.val * rL + j.val
    else if j.val < msData then expSumBase + site.val * L + (j.val - rL)
    else msScrBase + site.val * msScr + (j.val - msData) at heMS_val
  change ∀ j : Fin W_pow, (ePow j).val =
    if j.val < twoSL then expSumBase + j.val
    else if j.val < powData then uwBase + (j.val - twoSL)
    else powScrBase + (j.val - powData) at hePow_val
  change ∀ j : Fin W_mul, (eMul j).val =
    if j.val < s * twoB then uwBase + j.val
    else if j.val < mulData then r + (j.val - s * twoB)
    else mulScrBase + (j.val - mulData) at heMul_val
  have hcnotCtrl_eq (g : ℕ) : rb_cnotCtrl src g = xCopyBase + g := rfl
  have hcnotTgt_eq (g : ℕ) : rb_cnotTgt src g = msInBase + ((g % twoSL) / L) * rL + (g / twoSL) * L + (g % twoSL) % L := rfl
  have htwoSB_eq : s * twoB = twoSB := by dsimp only [twoB, twoSB, twoS]; ring
  have htotalW_eq : twoS * rL = totalW := by dsimp only [totalW, twoSL, rL]; ring
  have hWms_eq : W_ms = msData + msScr := (Nat.add_sub_of_le fitsMS).symm
  have hWpow_eq : W_pow = powData + powScr := (Nat.add_sub_of_le fitsPow).symm
  have hWmul_eq : W_mul = mulData + mulScr := (Nat.add_sub_of_le fitsMul).symm
  let pSumVB := repProgram eMS heMS_disj pMS
  let pPowLU := pPow.map (Layer.rename ePow)
  let pMulLU := pMul.map (Layer.rename eMul)
  let pRaw := pFanX ++ (pMaskW ++ (pSumVB ++ (pPowLU ++ (pMulLU ++
    (pPowLU ++ (pSumVB ++ (pMaskW ++ pFanX)))))))
  change run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ residueBankWord src)
  let fFanX : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ row : Fin r, xCopyBase + row.val * twoSL ≤ q.val ∧ q.val < xCopyBase + row.val * twoSL + twoSL then
      xor (x q) (x ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
    else x q
  let fMaskW : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
    if h : ∃ g : Fin totalW, rb_cnotAct src g.val = true ∧ rb_cnotTgt src g.val = q.val then
      xor (x q) (x ⟨rb_cnotCtrl src h.choose.val, by rw [hcnotCtrl_eq]; have := h.choose.isLt; omega⟩)
    else x q
  let fSumVB : (Fin W_raw → Bool) → Fin W_raw → Bool := repPlacedWord fitsMS eMS (sumTreeWord r L)
  let fPowLU : (Fin W_raw → Bool) → Fin W_raw → Bool :=
    placedInvolutive fitsPow ePow (parallelLookupWord twoS L R b (rb_powFn src))
  let fMulLU : (Fin W_raw → Bool) → Fin W_raw → Bool :=
    placedInvolutive fitsMul eMul (parallelLookupWord s twoB B2 b (rb_mulFn src))
  have hfFanX_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (xCopyBase ≤ q.val ∧ q.val < msInBase)) : fFanX x q = x q := by
    dsimp only [fFanX]
    have hno : ¬ ∃ row : Fin r, xCopyBase + row.val * twoSL ≤ q.val ∧ q.val < xCopyBase + row.val * twoSL + twoSL := by
      rintro ⟨row, h1, h2⟩
      have hmul := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at hmul; omega
    rw [dite_eq_right hno]
  have hfFanX_at (x : Fin W_raw → Bool) (row : Fin r) (rem : Fin twoSL) :
      fFanX x ⟨xCopyBase + row.val * twoSL + rem.val, by
        have h1 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h1; have := rem.isLt; omega⟩ =
        xor (x ⟨xCopyBase + row.val * twoSL + rem.val, by
          have h1 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h1; have := rem.isLt; omega⟩)
          (x ⟨row.val, by omega⟩) := by
    dsimp only [fFanX]
    have hex : ∃ row' : Fin r, xCopyBase + row'.val * twoSL ≤ xCopyBase + row.val * twoSL + rem.val ∧
        xCopyBase + row.val * twoSL + rem.val < xCopyBase + row'.val * twoSL + twoSL :=
      ⟨row, by omega, by have := rem.isLt; omega⟩
    have hch : hex.choose.val = row.val := by
      have h1 := hex.choose_spec
      have hlt : xCopyBase + row.val * twoSL + rem.val - (xCopyBase + hex.choose.val * twoSL) < twoSL := by omega
      have hrel : row.val * twoSL + rem.val = hex.choose.val * twoSL +
          (xCopyBase + row.val * twoSL + rem.val - (xCopyBase + hex.choose.val * twoSL)) := by omega
      have hdiv := congrArg (· / twoSL) hrel
      rw [mul_add_div_right_eq rem.isLt, mul_add_div_right_eq hlt] at hdiv
      exact hdiv.symm
    rw [dite_eq_left hex]; exact congrArg (xor _) (congrArg x (Fin.ext hch))
  have hfFanX_inv : Function.Involutive fFanX := by
    intro x; funext q
    by_cases hq : xCopyBase ≤ q.val ∧ q.val < msInBase
    · have htwoSL_pos : 0 < twoSL := pos_of_lt_mul_right (show q.val - xCopyBase < r * twoSL by omega)
      let row : Fin r := ⟨(q.val - xCopyBase) / twoSL, (Nat.div_lt_iff_lt_mul htwoSL_pos).mpr (by omega)⟩
      let rem : Fin twoSL := ⟨(q.val - xCopyBase) % twoSL, Nat.mod_lt _ htwoSL_pos⟩
      have hq_fin : q = ⟨xCopyBase + row.val * twoSL + rem.val, by
          have h1 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h1; have := rem.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [row, rem]; have := Nat.div_add_mod' (q.val - xCopyBase) twoSL; omega
      rw [hq_fin, hfFanX_at, hfFanX_at, hfFanX_outside x ⟨row.val, by omega⟩ (by dsimp only; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hfFanX_outside _ q hq, hfFanX_outside x q hq]
  have hfMaskW_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (msInBase ≤ q.val ∧ q.val < expSumBase)) : fMaskW x q = x q := by
    dsimp only [fMaskW]
    have hno : ¬ ∃ g : Fin totalW, rb_cnotAct src g.val = true ∧ rb_cnotTgt src g.val = q.val := by
      rintro ⟨g, _, htgt⟩
      have htwoSL_pos : 0 < twoSL := pos_of_lt_mul_right g.isLt
      have hrow : g.val / twoSL < r := (Nat.div_lt_iff_lt_mul htwoSL_pos).mpr g.isLt
      have hsite : (g.val % twoSL) / L < twoS := (Nat.div_lt_iff_lt_mul hL_pos).mpr (Nat.mod_lt _ htwoSL_pos)
      have hbit : (g.val % twoSL) % L < L := Nat.mod_lt _ hL_pos
      have h1 := Nat.mul_le_mul_right L hrow; rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right rL hsite; rw [Nat.succ_mul] at h2
      rw [hcnotTgt_eq] at htgt; omega
    rw [dite_eq_right hno]
  have hfMaskW_at (x : Fin W_raw → Bool) (site : Fin twoS) (row : Fin r) (bit : Fin L) :
      fMaskW x ⟨msInBase + site.val * rL + row.val * L + bit.val, by
        have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2
        have := bit.isLt; omega⟩ =
        xor (x ⟨msInBase + site.val * rL + row.val * L + bit.val, by
          have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1
          have h2 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2
          have := bit.isLt; omega⟩)
          (if (rb_weightVal src site.val row.val).testBit bit.val then
            x ⟨xCopyBase + row.val * twoSL + (site.val * L + bit.val), by
              have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1
              have h2 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2
              have := bit.isLt; omega⟩
           else false) := by
    have hrem_lt : site.val * L + bit.val < twoSL := by
      have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1; have := bit.isLt; omega
    let g0 := row.val * twoSL + (site.val * L + bit.val)
    have hg0_lt : g0 < totalW := by
      have h2 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2; dsimp only [g0, totalW]; omega
    have hg0_div : g0 / twoSL = row.val := mul_add_div_right_eq hrem_lt
    have hg0_mod : g0 % twoSL = site.val * L + bit.val := Nat.mul_add_mod_of_lt hrem_lt
    have hg0_site : (g0 % twoSL) / L = site.val := by rw [hg0_mod]; exact mul_add_div_right_eq bit.isLt
    have hg0_bit : (g0 % twoSL) % L = bit.val := by rw [hg0_mod]; exact Nat.mul_add_mod_of_lt bit.isLt
    have hg0_tgt : rb_cnotTgt src g0 = msInBase + site.val * rL + row.val * L + bit.val := by
      rw [hcnotTgt_eq, hg0_div, hg0_site, hg0_bit]
    dsimp only [fMaskW]
    cases hact : (rb_weightVal src site.val row.val).testBit bit.val
    · rw [ite_eq_right (by decide), Bool.xor_false]
      have hno : ¬ ∃ g : Fin totalW, rb_cnotAct src g.val = true ∧ rb_cnotTgt src g.val = msInBase + site.val * rL + row.val * L + bit.val := by
        rintro ⟨g, ha, ht⟩
        have hge : g.val = g0 := rb_cnotTgt_inj src g.val g0 g.isLt hg0_lt (ht.trans hg0_tgt.symm)
        rw [hge] at ha; dsimp only [rb_cnotAct] at ha; rw [hg0_div, hg0_site, hg0_bit, hact] at ha; cases ha
      rw [dite_eq_right hno]
    · rw [ite_eq_left rfl]
      have hex : ∃ g : Fin totalW, rb_cnotAct src g.val = true ∧ rb_cnotTgt src g.val = msInBase + site.val * rL + row.val * L + bit.val :=
        ⟨⟨g0, hg0_lt⟩, by dsimp only [rb_cnotAct]; rw [hg0_div, hg0_site, hg0_bit, hact], hg0_tgt⟩
      have hch : hex.choose.val = g0 := rb_cnotTgt_inj src hex.choose.val g0 hex.choose.isLt hg0_lt (hex.choose_spec.2.trans hg0_tgt.symm)
      rw [dite_eq_left hex]
      exact congrArg (xor _) (congrArg x (Fin.ext (by dsimp only; rw [hcnotCtrl_eq, hch]; dsimp only [g0]; omega)))
  have hfMaskW_inv : Function.Involutive fMaskW := by
    intro x; funext q
    by_cases hq : msInBase ≤ q.val ∧ q.val < expSumBase
    · have hrel : q.val - msInBase < twoS * rL := by omega
      have hrL_pos : 0 < rL := pos_of_lt_mul_right hrel
      have hr_pos : 0 < r := by
        by_contra hr0; have : r = 0 := by omega
        dsimp only [rL] at hrL_pos; rw [this, Nat.zero_mul] at hrL_pos; omega
      let site : Fin twoS := ⟨(q.val - msInBase) / rL, (Nat.div_lt_iff_lt_mul hrL_pos).mpr hrel⟩
      let inner := (q.val - msInBase) % rL
      have hinner_lt : inner < r * L := Nat.mod_lt _ hrL_pos
      let row : Fin r := ⟨inner / L, (Nat.div_lt_iff_lt_mul hL_pos).mpr hinner_lt⟩
      let bit : Fin L := ⟨inner % L, Nat.mod_lt _ hL_pos⟩
      have hq_fin : q = ⟨msInBase + site.val * rL + row.val * L + bit.val, by
          have h1 := Nat.mul_le_mul_right L row.isLt; rw [Nat.succ_mul] at h1
          have h2 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h2
          have := bit.isLt; omega⟩ := by
        apply Fin.ext; dsimp only [site, row, bit, inner]
        have h1 := Nat.div_add_mod' (q.val - msInBase) rL
        have h2 := Nat.div_add_mod' ((q.val - msInBase) % rL) L
        omega
      rw [hq_fin, hfMaskW_at, hfMaskW_at]
      have hctrl_out : fMaskW x ⟨xCopyBase + row.val * twoSL + (site.val * L + bit.val), by
            have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1
            have h2 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2
            have := bit.isLt; omega⟩ =
          x ⟨xCopyBase + row.val * twoSL + (site.val * L + bit.val), by
            have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1
            have h2 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2
            have := bit.isLt; omega⟩ :=
        hfMaskW_outside x _ (by
          have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1
          have h2 := Nat.mul_le_mul_right twoSL row.isLt; rw [Nat.succ_mul] at h2
          have := bit.isLt; dsimp only; omega)
      rw [hctrl_out, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hfMaskW_outside _ q hq, hfMaskW_outside x q hq]
  have hfSumVB_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (expSumBase ≤ q.val ∧ q.val < msScrBase)) : fSumVB x q = x q := by
    by_cases hmem : ∃ u : Fin twoS × Fin msData, eMS u.1 ⟨u.2.val, u.2.isLt.trans_le fitsMS⟩ = q
    · obtain ⟨⟨site, i⟩, rfl⟩ := hmem
      by_cases hi : i.val < rL
      · dsimp only [fSumVB]; rw [repPlacedWord_at_data fitsMS eMS heMS_disj _ x site i]
        dsimp only [sumTreeWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heMS_val]; dsimp only
        have hi2 : i.val < msData := i.isLt
        rw [ite_eq_right (by omega), ite_eq_left hi2]
        have h1 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h1; omega
    · dsimp only [fSumVB, repPlacedWord]; rw [dite_eq_right hmem]
  have hfPowLU_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (uwBase ≤ q.val ∧ q.val < powScrBase)) : fPowLU x q = x q := by
    by_cases hmem : ∃ i : Fin powData, ePow ⟨i.val, i.isLt.trans_le fitsPow⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < twoSL
      · dsimp only [fPowLU]; rw [placedInvolutive_at_data fitsPow ePow _ x i]
        dsimp only [parallelLookupWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [hePow_val]; dsimp only
        have hi2 : i.val < powData := i.isLt
        rw [ite_eq_right (by omega), ite_eq_left hi2]; omega
    · dsimp only [fPowLU, placedInvolutive]; rw [dite_eq_right hmem]
  have hfMulLU_only_out (x : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (r ≤ q.val ∧ q.val < dataW)) : fMulLU x q = x q := by
    by_cases hmem : ∃ i : Fin mulData, eMul ⟨i.val, i.isLt.trans_le fitsMul⟩ = q
    · obtain ⟨i, rfl⟩ := hmem
      by_cases hi : i.val < s * twoB
      · dsimp only [fMulLU]; rw [placedInvolutive_at_data fitsMul eMul _ x i]
        dsimp only [parallelLookupWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hq; rw [heMul_val]; dsimp only
        have hi2 : i.val < mulData := i.isLt
        rw [ite_eq_right (by omega), ite_eq_left hi2]; omega
    · dsimp only [fMulLU, placedInvolutive]; rw [dite_eq_right hmem]
  have hmsScr_range (site : Fin twoS) (j : Fin W_ms) (hj : msData ≤ j.val) :
      msScrBase ≤ (eMS site j).val ∧ (eMS site j).val < uwBase := by
    rw [heMS_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 := Nat.mul_le_mul_right msScr site.isLt; rw [Nat.succ_mul] at h1
    have := j.isLt; omega
  have hpowScr_range (j : Fin W_pow) (hj : powData ≤ j.val) :
      powScrBase ≤ (ePow j).val ∧ (ePow j).val < mulScrBase := by
    rw [hePow_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := j.isLt; omega
  have hmulScr_range (j : Fin W_mul) (hj : mulData ≤ j.val) :
      mulScrBase ≤ (eMul j).val ∧ (eMul j).val < W_raw := by
    rw [heMul_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := j.isLt; omega
  -- Evaluate `run pRaw (cleanPrefix fitsRaw φ)` cleanly via the 9 steps (right-associated)
  have hFanX_run (ψ : Ket (Fin W_raw)) : run pFanX ψ = ψ ∘ fFanX := hFanX_act ψ
  have hMaskW_run (ψ : Ket (Fin W_raw)) : run pMaskW ψ = ψ ∘ fMaskW := hMaskW_act ψ
  have hSumVB_def : fSumVB = repPlacedWord fitsMS eMS (sumTreeWord r L) := rfl
  have hPowLU_def : fPowLU = placedInvolutive fitsPow ePow (parallelLookupWord twoS L R b (rb_powFn src)) := rfl
  have hMulLU_def : fMulLU = placedInvolutive fitsMul eMul (parallelLookupWord s twoB B2 b (rb_mulFn src)) := rfl
  let gFwd := fFanX ∘ fMaskW ∘ fSumVB ∘ fPowLU
  let gRev := fPowLU ∘ fSumVB ∘ fMaskW ∘ fFanX
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ gRev) := by
    have s1 : run pFanX (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw φ ∘ fFanX := hFanX_run _
    have s2 : run pMaskW (cleanPrefix fitsRaw φ ∘ fFanX) = cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW) := by
      rw [hMaskW_run, Function.comp_assoc]
    have s3 : run pSumVB (cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW)) =
        cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW ∘ fSumVB) := by
      have h := repProgram_placed_cleanPrefix_perm fitsMS eMS heMS_disj pMS (sumTreeWord r L) hMS_act
        (cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW)) (by
          intro x ⟨site, j, hj, hxt⟩
          have hrng := hmsScr_range site j hj
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (fFanX ∘ fMaskW) x (eMS site j) (by omega)
            (by dsimp only [Function.comp_apply]; rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega)]) hxt)
      rw [h, ← hSumVB_def]; simp only [Function.comp_assoc]
    have s4 : run pPowLU (cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW ∘ fSumVB)) =
        cleanPrefix fitsRaw φ ∘ gFwd := by
      have h := placed_cleanPrefix_perm fitsPow ePow pPow (parallelLookupWord twoS L R b (rb_powFn src)) hPow_act
        (cleanPrefix fitsRaw φ ∘ (fFanX ∘ fMaskW ∘ fSumVB)) (by
          intro x ⟨j, hj, hxt⟩
          have hrng := hpowScr_range j hj
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (fFanX ∘ fMaskW ∘ fSumVB) x (ePow j) (by omega)
            (by dsimp only [Function.comp_apply]
                rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega), hfSumVB_outside _ _ (by omega)]) hxt)
      rw [h, ← hPowLU_def]; simp only [gFwd, Function.comp_assoc]
    have s5 : run pMulLU (cleanPrefix fitsRaw φ ∘ gFwd) = cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU) := by
      have h := placed_cleanPrefix_perm fitsMul eMul pMul (parallelLookupWord s twoB B2 b (rb_mulFn src)) hMul_act
        (cleanPrefix fitsRaw φ ∘ gFwd) (by
          intro x ⟨j, hj, hxt⟩
          have hrng := hmulScr_range j hj
          exact cleanPrefix_zero_of_step_fix fitsRaw φ gFwd x (eMul j) (by omega)
            (by dsimp only [gFwd, Function.comp_apply]
                rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega),
                  hfSumVB_outside _ _ (by omega), hfPowLU_outside _ _ (by omega)]) hxt)
      rw [h, ← hMulLU_def]; simp only [Function.comp_assoc]
    have s6 : run pPowLU (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU) := by
      have h := placed_cleanPrefix_perm fitsPow ePow pPow (parallelLookupWord twoS L R b (rb_powFn src)) hPow_act
        (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU)) (by
          intro x ⟨j, hj, hxt⟩
          have hrng := hpowScr_range j hj
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ fMulLU) x (ePow j) (by omega)
            (by dsimp only [gFwd, Function.comp_apply]
                rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega),
                  hfSumVB_outside _ _ (by omega), hfPowLU_outside _ _ (by omega),
                  hfMulLU_only_out _ _ (by omega)]) hxt)
      rw [h, ← hPowLU_def]; simp only [Function.comp_assoc]
    have s7 : run pSumVB (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU ∘ fSumVB) := by
      have h := repProgram_placed_cleanPrefix_perm fitsMS eMS heMS_disj pMS (sumTreeWord r L) hMS_act
        (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU)) (by
          intro x ⟨site, j, hj, hxt⟩
          have hrng := hmsScr_range site j hj
          exact cleanPrefix_zero_of_step_fix fitsRaw φ (gFwd ∘ fMulLU ∘ fPowLU) x (eMS site j) (by omega)
            (by dsimp only [gFwd, Function.comp_apply]
                rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega),
                  hfSumVB_outside _ _ (by omega), hfPowLU_outside _ _ (by omega),
                  hfMulLU_only_out _ _ (by omega), hfPowLU_outside _ _ (by omega)]) hxt)
      rw [h, ← hSumVB_def]; simp only [Function.comp_assoc]
    have s8 : run pMaskW (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU ∘ fSumVB)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU ∘ fSumVB ∘ fMaskW) := by
      rw [hMaskW_run]; simp only [Function.comp_assoc]
    have s9 : run pFanX (cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ fPowLU ∘ fSumVB ∘ fMaskW)) =
        cleanPrefix fitsRaw φ ∘ (gFwd ∘ fMulLU ∘ gRev) := by
      rw [hFanX_run]; simp only [gRev, Function.comp_assoc]
    simp only [pRaw, run_append]
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]
  rw [hrun_all, ← Function.comp_assoc, ← Function.comp_assoc]
  -- Apply `conjugate_cleanPrefix`!
  have hfSumVB_inv : Function.Involutive fSumVB :=
    repPlacedWord_involutive fitsMS eMS heMS_disj (sumTreeWord_involutive r L)
  have hfPowLU_inv : Function.Involutive fPowLU :=
    placedInvolutive_involutive fitsPow ePow (parallelLookupWord_involutive twoS L R b (rb_powFn src))
  have hInv (x : Fin W_raw → Bool) : gFwd (gRev x) = x := by
    dsimp only [gFwd, gRev, Function.comp_apply]
    rw [hfPowLU_inv, hfSumVB_inv, hfMaskW_inv, hfFanX_inv]
  have hgFwd_fix_out (x : Fin W_raw → Bool) (q : Fin W_raw) (h1 : r ≤ q.val) (h2 : q.val < dataW) :
      gFwd x q = x q := by
    dsimp only [gFwd, Function.comp_apply]
    rw [hfFanX_outside _ _ (by omega), hfMaskW_outside _ _ (by omega),
      hfSumVB_outside _ _ (by omega), hfPowLU_outside _ _ (by omega)]
  have hgFwd_indep_out : ∀ x₁ x₂ : Fin W_raw → Bool,
      (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → x₁ q = x₂ q) →
      ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → gFwd x₁ q = gFwd x₂ q := by
    have hstep_indep_fan : ∀ a b : Fin W_raw → Bool,
        (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → fFanX a q = fFanX b q := by
      intro a b hab q hq
      dsimp only [fFanX]; split_ifs with h
      · rw [hab q hq, hab ⟨h.choose.val, by omega⟩ (by dsimp only; omega)]
      · exact hab q hq
    have hstep_indep_mask : ∀ a b : Fin W_raw → Bool,
        (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → fMaskW a q = fMaskW b q := by
      intro a b hab q hq
      dsimp only [fMaskW]; split_ifs with h
      · rw [hab q hq, hab ⟨rb_cnotCtrl src h.choose.val, by rw [hcnotCtrl_eq]; have := h.choose.isLt; omega⟩
          (by dsimp only; rw [hcnotCtrl_eq]; omega)]
      · exact hab q hq
    have hstep_indep_sum : ∀ a b : Fin W_raw → Bool,
        (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → fSumVB a q = fSumVB b q := by
      intro a b hab q hq
      dsimp only [fSumVB, repPlacedWord]; split_ifs with h
      · have hfn : (fun j : Fin msData => a (eMS h.choose.1 ⟨j.val, j.isLt.trans_le fitsMS⟩)) =
            (fun j : Fin msData => b (eMS h.choose.1 ⟨j.val, j.isLt.trans_le fitsMS⟩)) := by
          funext j; apply hab; rw [heMS_val]; dsimp only; split_ifs <;> omega
        rw [hfn]
      · exact hab q hq
    have hstep_indep_pow : ∀ a b : Fin W_raw → Bool,
        (∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → a q = b q) →
        ∀ q : Fin W_raw, ¬ (r ≤ q.val ∧ q.val < dataW) → fPowLU a q = fPowLU b q := by
      intro a b hab q hq
      dsimp only [fPowLU, placedInvolutive]; split_ifs with h
      · have hfn : (fun j : Fin powData => a (ePow ⟨j.val, j.isLt.trans_le fitsPow⟩)) =
            (fun j : Fin powData => b (ePow ⟨j.val, j.isLt.trans_le fitsPow⟩)) := by
          funext j; apply hab; rw [hePow_val]; dsimp only; split_ifs <;> omega
        rw [hfn]
      · exact hab q hq
    intro x₁ x₂ h12 q hq
    dsimp only [gFwd, Function.comp_apply]
    have hp := hstep_indep_pow x₁ x₂ h12
    have hs := hstep_indep_sum (fPowLU x₁) (fPowLU x₂) hp
    have hm := hstep_indep_mask (fSumVB (fPowLU x₁)) (fSumVB (fPowLU x₂)) hs
    exact hstep_indep_fan (fMaskW (fSumVB (fPowLU x₁))) (fMaskW (fSumVB (fPowLU x₂))) hm q hq
  refine conjugate_cleanPrefix (inW := r) fitsRaw φ gFwd gRev fMulLU hInv
    hgFwd_fix_out hgFwd_indep_out hfMulLU_only_out (residueBankWord src)
    (fun v i hi => by dsimp only [residueBankWord]; rw [dite_eq_right (by omega)]) ?_
  intro x hxc outIdx hout_ge
  exact rb_forward_trace src W_ms W_pow W_mul W_raw fitsMS fitsPow fitsMul hW_raw
    eMS heMS_disj ePow eMul heMS_val hePow_val heMul_val
    fFanX fMaskW fSumVB fPowLU fMulLU hSumVB_def hPowLU_def hMulLU_def
    hfFanX_outside (fun x row rem _ _ => hfFanX_at x row rem)
    hfMaskW_outside (fun x site row bit _ _ => hfMaskW_at x site row bit)
    hfSumVB_outside hfPowLU_outside fitsRaw x hxc outIdx hout_ge


set_option maxHeartbeats 1200000 in
theorem emitResidueBank_exact (src : Source) :
    ∃ (W : ℕ) (fits : src.exponentWidth + sourceArms src * addressWidth src ≤ W)
      (p : Program (Fin W)),
      read (emitResidueBank.output src.tape).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (src.tape.length + 2) ^ emitResidueBank.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (src.exponentWidth + sourceArms src * addressWidth src)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ residueBankWord src) := by
  let t := src.tape
  let r := src.exponentWidth
  let s := sourceArms src
  let K := src.crtBound
  let b := addressWidth src
  let B := 2 ^ b
  let B2 := B * B
  let R := r * K + 1
  let L := expSumWidth src
  let twoS := 2 * s
  let twoB := 2 * b
  have hK7 : 7 ≤ K := by unfold K Source.crtBound; omega
  have hb_pos : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hR_pos : 0 < R := by dsimp only [R]; omega
  have hL_pos : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hR_lt_2L : R < 2 ^ L := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (R + 1))
  have hR_le_2L : R ≤ 2 ^ L := hR_lt_2L.le
  have hB_pos : 0 < B := Nat.two_pow_pos b
  have hB2_eq : B2 = 2 ^ twoB := by
    dsimp only [B2, B, twoB]; rw [← pow_add, show b + b = 2 * b by omega]
  have hB2_le : B2 ≤ 2 ^ twoB := hB2_eq.le
  have hK_lt_B : K < B := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (K + 1))
  have hb_le_col : b ≤ lookupColumns src := addressWidth_le src
  have hlookupRows : lookupRows src = R * R := by
    unfold lookupRows occurrenceBlock R; ring
  -- Queries matching `emitResidueBank` (reusing named `rb_*` constants for O(1) kernel defeq)
  let rQ := srcExpWidthQ
  let sQ := srcArmsQ
  let bQ := srcAddrWidthQ
  let B_Q := srcAddrRowsQ
  let R_Q := srcRadixQ
  let L_Q := srcExpSumWidthQ
  let twoS_Q := rb_twoS_Q
  let twoB_Q := rb_twoB_Q
  let B2_Q := rb_B2_Q
  let msRL := rb_msRL
  let powLU := rb_powLU
  let mulLU := rb_mulLU
  have hrQ (i : ℕ) : rQ.eval t i = r := srcExpWidthQ_eval src i
  have hsQ (i : ℕ) : sQ.eval t i = s := srcArmsQ_eval src i
  have hbQ (i : ℕ) : bQ.eval t i = b := srcAddrWidthQ_eval src i
  have hB_Q (i : ℕ) : B_Q.eval t i = B := srcAddrRowsQ_eval src i
  have hR_Q (i : ℕ) : R_Q.eval t i = R := srcRadixQ_eval src i
  have hL_Q (i : ℕ) : L_Q.eval t i = L := srcExpSumWidthQ_eval src i
  have htwoS_Q (i : ℕ) : twoS_Q.eval t i = twoS := by
    rw [show twoS_Q = mulQ (smallQuery 2) sQ from rfl, mulQ_eval, smallQuery_eval, hsQ]
  have htwoB_Q (i : ℕ) : twoB_Q.eval t i = twoB := by
    rw [show twoB_Q = mulQ (smallQuery 2) bQ from rfl, mulQ_eval, smallQuery_eval, hbQ]
  have hB2_Q (i : ℕ) : B2_Q.eval t i = B2 := by
    rw [show B2_Q = mulQ B_Q B_Q from rfl, mulQ_eval, hB_Q]
  -- Table functions for Steps 4 and 5
  let powFn := rb_powFn src
  let mulFn := rb_mulFn src
  -- Decode the 3 constant-depth sub-circuits
  obtain ⟨W_ms, fitsMS, pMS, hMS_read, hMS_dep, hdropMS, hMS_act⟩ :=
    emitManySum_exact rQ L_Q t (hrQ 0) (hL_Q 0)
  obtain ⟨clMS, hbytesMS, hdropMS2⟩ := decodedWidthSource msRL t pMS hMS_read
  have hWms : (declaredCircuitWidth msRL).eval t 0 = W_ms :=
    declaredCircuitWidth_coded msRL t ⟨W_ms, clMS⟩ hbytesMS 0
  clear hdropMS hdropMS2 hbytesMS clMS
  have hpowTable : ∀ (siteQ kQ bitQ : Query) (pos : ℕ),
      siteQ.eval t pos < twoS → kQ.eval t pos < R → bitQ.eval t pos < b →
      (powTableBitQ siteQ kQ bitQ).eval t pos = (powFn (siteQ.eval t pos) (kQ.eval t pos) (bitQ.eval t pos)).toNat := by
    intro siteQ kQ bitQ pos hsite hk hbit
    have hrank_lt : siteQ.eval t pos / 2 < s := by omega
    let i : Fin s := ⟨siteQ.eval t pos / 2, hrank_lt⟩
    let j := sortedPermutation K i
    have hbase : (addQ inputLengthQuery (smallQuery 2)).eval t pos = t.length + 2 := by
      simp only [addQ_eval, inputLengthQuery_eval, smallQuery_eval]
    have hcount : (chooseEqQ (modQ siteQ (smallQuery 2)) (smallQuery 0) kQ (mulQ kQ srcRadixQ)).eval t pos =
        if siteQ.eval t pos % 2 = 0 then kQ.eval t pos else kQ.eval t pos * R := by
      rw [chooseEqQ_eval, modQ_eval, mulQ_eval, smallQuery_eval, smallQuery_eval, hR_Q pos]
    have hpos_eq :
        (addQ (mulQ (divQ siteQ (smallQuery 2)) (powQ (addQ inputLengthQuery (smallQuery 2)) 8))
          (addQ (mulQ (chooseEqQ (modQ siteQ (smallQuery 2)) (smallQuery 0) kQ (mulQ kQ srcRadixQ))
            (powQ (addQ inputLengthQuery (smallQuery 2)) 2)) bitQ)).eval t pos =
        truthPosition t i.val (if siteQ.eval t pos % 2 = 0 then kQ.eval t pos else kQ.eval t pos * R) (bitQ.eval t pos) := by
      simp only [addQ_eval, mulQ_eval, divQ_eval, powQ_eval, smallQuery_eval, hbase, hcount,
        truthPosition, addressOf]; rfl
    rw [powTableBitQ, bit0Q_eval]
    change ((sourceTruthBit.eval t _).testBit 0).toNat = _
    rw [hpos_eq]
    apply congrArg Bool.toNat
    dsimp only [powFn, rb_powFn]; rw [dite_eq_left hrank_lt]
    by_cases hpar : siteQ.eval t pos % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_left hpar]
      have hcnt : kQ.eval t pos < lookupRows src := by
        rw [hlookupRows]
        exact hk.trans_le (Nat.le_mul_of_pos_right R hR_pos)
      rw [sourceTruthBit_forCount src i (kQ.eval t pos) (bitQ.eval t pos) hcnt (hbit.trans_le hb_le_col)]
      rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, pow_zero, mul_one]
    · rw [ite_eq_right hpar, ite_eq_right hpar]
      have hcnt : kQ.eval t pos * R < lookupRows src := by
        rw [hlookupRows]; exact Nat.mul_lt_mul_of_pos_right hk hR_pos
      rw [sourceTruthBit_forCount src i (kQ.eval t pos * R) (bitQ.eval t pos) hcnt (hbit.trans_le hb_le_col)]
      rw [Nat.mul_mod_left, pow_zero, one_mul, Nat.mul_div_left _ hR_pos]
  obtain ⟨W_pow, fitsPow, pPow, hPow_read, hPow_dep, hdropPow, hPow_act⟩ :=
    emitParallelTableLookup_exact twoS_Q L_Q R_Q bQ powTableBitQ t powFn
      (htwoS_Q 0) (hL_Q 0) (hR_Q 0) (hbQ 0) hR_le_2L hpowTable
  obtain ⟨clPow, hbytesPow, hdropPow2⟩ := decodedWidthSource powLU t pPow hPow_read
  have hWpow : (declaredCircuitWidth powLU).eval t 0 = W_pow :=
    declaredCircuitWidth_coded powLU t ⟨W_pow, clPow⟩ hbytesPow 0
  clear hdropPow hdropPow2 hbytesPow clPow hpowTable hlookupRows hb_le_col
  have hmulTable : ∀ (iQ kQ bitQ : Query) (pos : ℕ),
      iQ.eval t pos < s → kQ.eval t pos < B2 → bitQ.eval t pos < b →
      (mulTableBitQ iQ kQ bitQ).eval t pos = (mulFn (iQ.eval t pos) (kQ.eval t pos) (bitQ.eval t pos)).toNat := by
    intro iQ kQ bitQ pos hi _ _
    rw [mulTableBitQ, testBitQ_eval]
    have hmod_at : (srcModulusAtQ iQ).eval t pos = oddBankModulus K (sortedPermutation K ⟨iQ.eval t pos, hi⟩) :=
      srcModulusAtQ_eval src iQ pos ⟨iQ.eval t pos, hi⟩ rfl
    rw [modQ_eval, mulQ_eval, modQ_eval, divQ_eval, hB_Q pos, hmod_at]
    dsimp only [mulFn, rb_mulFn]; rw [dite_eq_left hi]
  obtain ⟨W_mul, fitsMul, pMul, hMul_read, hMul_dep, hdropMul, hMul_act⟩ :=
    emitParallelTableLookup_exact sQ twoB_Q B2_Q bQ mulTableBitQ t mulFn
      (hsQ 0) (htwoB_Q 0) (hB2_Q 0) (hbQ 0) hB2_le hmulTable
  obtain ⟨clMul, hbytesMul, hdropMul2⟩ := decodedWidthSource mulLU t pMul hMul_read
  have hWmul : (declaredCircuitWidth mulLU).eval t 0 = W_mul :=
    declaredCircuitWidth_coded mulLU t ⟨W_mul, clMul⟩ hbytesMul 0
  clear hdropMul hdropMul2 hbytesMul clMul hmulTable hB2_le hB2_eq hR_le_2L
  -- Wire layout constants
  let rL := r * L
  let msData := rL + L
  let msScr := W_ms - msData
  let twoSL := twoS * L
  let twoSB := twoS * b
  let powData := twoSL + twoSB
  let powScr := W_pow - powData
  let resLen := s * b
  let mulData := s * twoB + resLen
  let mulScr := W_mul - mulData
  let dataW := r + resLen
  let xCopyBase := dataW
  let totalW := r * twoSL
  let msInBase := xCopyBase + totalW
  let expSumBase := msInBase + twoS * rL
  let msScrBase := expSumBase + twoSL
  let uwBase := msScrBase + twoS * msScr
  let powScrBase := uwBase + twoSB
  let mulScrBase := powScrBase + powScr
  let W_raw := mulScrBase + mulScr
  have htwoSB_eq : s * twoB = twoSB := by dsimp only [twoSB, twoS, twoB]; ring
  have htotalW_eq : twoS * rL = totalW := by dsimp only [totalW, rL, twoSL]; ring
  have hWms_eq : W_ms = msData + msScr := by dsimp only [msData, rL, msScr]; omega
  have hWpow_eq : W_pow = powData + powScr := by dsimp only [powData, twoSL, twoSB, powScr]; omega
  have hWmul_eq : W_mul = mulData + mulScr := by dsimp only [mulData, resLen, mulScr]; omega
  -- Query abbreviations matching `emitResidueBank` (reusing named `rb_*` constants!)
  let W_ms_Q := rb_W_ms_Q
  let W_pow_Q := rb_W_pow_Q
  let W_mul_Q := rb_W_mul_Q
  let rL_Q := rb_rL_Q
  let msData_Q := rb_msData_Q
  let msScr_Q := rb_msScr_Q
  let twoSL_Q := rb_twoSL_Q
  let twoSB_Q := rb_twoSB_Q
  let powData_Q := rb_powData_Q
  let powScr_Q := rb_powScr_Q
  let resLen_Q := rb_resLen_Q
  let mulData_Q := rb_mulData_Q
  let mulScr_Q := rb_mulScr_Q
  let dataW_Q := rb_dataW_Q
  let xCopyBase_Q := rb_xCopyBase_Q
  let totalW_Q := rb_totalW_Q
  let msInBase_Q := rb_msInBase_Q
  let expSumBase_Q := rb_expSumBase_Q
  let msScrBase_Q := rb_msScrBase_Q
  let uwBase_Q := rb_uwBase_Q
  let powScrBase_Q := rb_powScrBase_Q
  let mulScrBase_Q := rb_mulScrBase_Q
  let W_raw_Q := rb_W_raw_Q
  have hW_ms_Q (i : ℕ) : W_ms_Q.eval t i = W_ms := (constQ_eval _ t i).trans hWms
  have hW_pow_Q (i : ℕ) : W_pow_Q.eval t i = W_pow := (constQ_eval _ t i).trans hWpow
  have hW_mul_Q (i : ℕ) : W_mul_Q.eval t i = W_mul := (constQ_eval _ t i).trans hWmul
  have hrL_Q (i : ℕ) : rL_Q.eval t i = rL := by rw [show rL_Q = mulQ rQ L_Q from rfl, mulQ_eval, hrQ, hL_Q]
  have hmsData_Q (i : ℕ) : msData_Q.eval t i = msData := by rw [show msData_Q = addQ rL_Q L_Q from rfl, addQ_eval, hrL_Q, hL_Q]
  have hmsScr_Q (i : ℕ) : msScr_Q.eval t i = msScr := by rw [show msScr_Q = subQ W_ms_Q msData_Q from rfl, subQ_eval, hW_ms_Q, hmsData_Q]
  have htwoSL_Q (i : ℕ) : twoSL_Q.eval t i = twoSL := by rw [show twoSL_Q = mulQ twoS_Q L_Q from rfl, mulQ_eval, htwoS_Q, hL_Q]
  have htwoSB_Q (i : ℕ) : twoSB_Q.eval t i = twoSB := by rw [show twoSB_Q = mulQ twoS_Q bQ from rfl, mulQ_eval, htwoS_Q, hbQ]
  have hpowData_Q (i : ℕ) : powData_Q.eval t i = powData := by rw [show powData_Q = addQ twoSL_Q twoSB_Q from rfl, addQ_eval, htwoSL_Q, htwoSB_Q]
  have hpowScr_Q (i : ℕ) : powScr_Q.eval t i = powScr := by rw [show powScr_Q = subQ W_pow_Q powData_Q from rfl, subQ_eval, hW_pow_Q, hpowData_Q]
  have hresLen_Q (i : ℕ) : resLen_Q.eval t i = resLen := by rw [show resLen_Q = mulQ sQ bQ from rfl, mulQ_eval, hsQ, hbQ]
  have hmulData_Q (i : ℕ) : mulData_Q.eval t i = mulData := by rw [show mulData_Q = addQ (mulQ sQ twoB_Q) resLen_Q from rfl, addQ_eval, mulQ_eval, hsQ, htwoB_Q, hresLen_Q]
  have hmulScr_Q (i : ℕ) : mulScr_Q.eval t i = mulScr := by rw [show mulScr_Q = subQ W_mul_Q mulData_Q from rfl, subQ_eval, hW_mul_Q, hmulData_Q]
  have hxCopyBase_Q (i : ℕ) : xCopyBase_Q.eval t i = xCopyBase := by rw [show xCopyBase_Q = addQ rQ resLen_Q from rfl, addQ_eval, hrQ, hresLen_Q]
  have htotalW_Q (i : ℕ) : totalW_Q.eval t i = totalW := by rw [show totalW_Q = mulQ rQ twoSL_Q from rfl, mulQ_eval, hrQ, htwoSL_Q]
  have hmsInBase_Q (i : ℕ) : msInBase_Q.eval t i = msInBase := by rw [show msInBase_Q = addQ xCopyBase_Q totalW_Q from rfl, addQ_eval, hxCopyBase_Q, htotalW_Q]
  have hexpSumBase_Q (i : ℕ) : expSumBase_Q.eval t i = expSumBase := by rw [show expSumBase_Q = addQ msInBase_Q (mulQ twoS_Q rL_Q) from rfl, addQ_eval, hmsInBase_Q, mulQ_eval, htwoS_Q, hrL_Q]
  have hmsScrBase_Q (i : ℕ) : msScrBase_Q.eval t i = msScrBase := by rw [show msScrBase_Q = addQ expSumBase_Q twoSL_Q from rfl, addQ_eval, hexpSumBase_Q, htwoSL_Q]
  have huwBase_Q (i : ℕ) : uwBase_Q.eval t i = uwBase := by rw [show uwBase_Q = addQ msScrBase_Q (mulQ twoS_Q msScr_Q) from rfl, addQ_eval, hmsScrBase_Q, mulQ_eval, htwoS_Q, hmsScr_Q]
  have hpowScrBase_Q (i : ℕ) : powScrBase_Q.eval t i = powScrBase := by rw [show powScrBase_Q = addQ uwBase_Q twoSB_Q from rfl, addQ_eval, huwBase_Q, htwoSB_Q]
  have hmulScrBase_Q (i : ℕ) : mulScrBase_Q.eval t i = mulScrBase := by rw [show mulScrBase_Q = addQ powScrBase_Q powScr_Q from rfl, addQ_eval, hpowScrBase_Q, hpowScr_Q]
  have hW_raw_Q (i : ℕ) : W_raw_Q.eval t i = W_raw := by rw [show W_raw_Q = addQ mulScrBase_Q mulScr_Q from rfl, addQ_eval, hmulScrBase_Q, hmulScr_Q]
  have hW_0 : W_raw_Q.eval t 0 = W_raw := hW_raw_Q 0
  -- Decode Step 1: `tFanX`
  obtain ⟨lFanX, hFanX_read, hdropFanX, hFanX_act⟩ := emitRangeFanout_read W_raw_Q rQ id
    (fun row => addQ xCopyBase_Q (mulQ row twoSL_Q)) (fun _ => twoSL_Q) t
    (fun row => row) (fun row => xCopyBase + row * twoSL) (fun _ => twoSL)
    hW_0 (hrQ 0) (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hxCopyBase_Q, htwoSL_Q])
    (fun _ i _ => htwoSL_Q i)
    (fun row hrow => by omega)
    (fun row hrow => by
      have h1 := Nat.mul_le_mul_right twoSL hrow; rw [Nat.succ_mul] at h1; omega)
    (fun row hrow => by omega)
    (fun j₁ j₂ h1 h2 hne => ⟨hne, by omega, by omega, fun q ⟨ha, hb, hc, hd⟩ => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h := Nat.mul_le_mul_right twoSL hlt; rw [Nat.succ_mul] at h; omega
      · have h := Nat.mul_le_mul_right twoSL hgt; rw [Nat.succ_mul] at h; omega⟩)
  clear hdropFanX
  -- Decode Step 2: `tMaskW`
  let baseQ := rb_baseQ
  let cnotCtrl := rb_cnotCtrl src
  let cnotTgt := rb_cnotTgt src
  let cnotAct := rb_cnotAct src
  have hcnotCtrl_eq (g : ℕ) : cnotCtrl g = xCopyBase + g := rfl
  have hcnotTgt_eq (g : ℕ) : cnotTgt g = msInBase + ((g % twoSL) / L) * rL + (g / twoSL) * L + (g % twoSL) % L := rfl
  have hcnotTgt_inj := rb_cnotTgt_inj src
  obtain ⟨pMaskW, hMaskW_read, hMaskW_dep, hdropMaskW, hMaskW_act⟩ :=
    emitCNOTClock_action W_raw_Q totalW_Q
      (fun g => addQ xCopyBase_Q g)
      (fun g =>
        let row := divQ g twoSL_Q
        let rem := modQ g twoSL_Q
        let site := divQ rem L_Q
        let bit := modQ rem L_Q
        addQ msInBase_Q (addQ (mulQ site rL_Q) (addQ (mulQ row L_Q) bit)))
      (fun g =>
        let row := divQ g twoSL_Q
        let rem := modQ g twoSL_Q
        let site := divQ rem L_Q
        let bit := modQ rem L_Q
        let rank := divQ site (smallQuery 2)
        let pos := addQ (mulQ rank baseQ) row
        let wVal := chooseEqQ (modQ site (smallQuery 2)) (smallQuery 0)
          (.reindex ShorResidueSource.valuationAt pos)
          (.reindex ShorResidueSource.logarithmAt pos)
        testBitQ wVal bit)
      t cnotCtrl cnotTgt cnotAct hW_0 (htotalW_Q 0)
      (fun gQ i _ => by simp only [addQ_eval, hxCopyBase_Q, hcnotCtrl_eq])
      (fun gQ i _ => by
        simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval,
          hL_Q, hrL_Q, htwoSL_Q, hmsInBase_Q, hcnotTgt_eq, Nat.add_assoc])
      (fun gQ i _ => by
        rw [testBitQ_eval]
        have hpos : (addQ (mulQ (divQ (divQ (modQ gQ twoSL_Q) L_Q) (smallQuery 2)) baseQ) (divQ gQ twoSL_Q)).eval t i =
            position t (((gQ.eval t i % twoSL) / L) / 2) (gQ.eval t i / twoSL) := by
          simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, baseQ, rb_baseQ, inputLengthQuery_eval,
            smallQuery_eval, hL_Q, htwoSL_Q, position, addressOf, pow_one]
        simp only [chooseEqQ_eval, modQ_eval, divQ_eval, smallQuery_eval, hL_Q, htwoSL_Q]
        change (((if (gQ.eval t i % twoSL) / L % 2 = 0 then
            valuationAt.eval t _ else logarithmAt.eval t _)).testBit _).toNat = _
        rw [hpos]; rfl)
      (fun g hg => by rw [hcnotCtrl_eq]; omega)
      (fun g hg => by
        have htwoSL_pos : 0 < twoSL := pos_of_lt_mul_right hg
        have hrow : g / twoSL < r := (Nat.div_lt_iff_lt_mul htwoSL_pos).mpr hg
        have hrem : g % twoSL < twoSL := Nat.mod_lt _ htwoSL_pos
        have hsite : (g % twoSL) / L < twoS := (Nat.div_lt_iff_lt_mul hL_pos).mpr hrem
        have hbit : (g % twoSL) % L < L := Nat.mod_lt _ hL_pos
        have h1 : ((g / twoSL) + 1) * L ≤ rL := Nat.mul_le_mul_right L hrow
        rw [Nat.succ_mul] at h1
        have h2 : (((g % twoSL) / L) + 1) * rL ≤ twoS * rL := Nat.mul_le_mul_right rL hsite
        rw [Nat.succ_mul] at h2
        rw [hcnotTgt_eq]; omega)
      (fun g hg => by rw [hcnotCtrl_eq, hcnotTgt_eq]; omega)
      (fun g₁ g₂ hg1 hg2 hne =>
        ⟨by simp only [hcnotCtrl_eq]; omega,
         by rw [hcnotCtrl_eq, hcnotTgt_eq]; omega,
         by rw [hcnotTgt_eq, hcnotCtrl_eq]; omega,
         fun heq => hne (hcnotTgt_inj g₁ g₂ hg1 hg2 heq)⟩)
  clear hdropMaskW
  -- Decode Step 3: `tSumVB`
  let msAddr (site j : ℕ) : ℕ :=
    if j < rL then msInBase + site * rL + j
    else if j < msData then expSumBase + site * L + (j - rL)
    else msScrBase + site * msScr + (j - msData)
  have hms_lt (site : Fin twoS) (j : Fin W_ms) : msAddr site.val j.val < W_raw := by
    dsimp only [msAddr]; split_ifs with h1 h2
    · have h := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at h; omega
    · have h := Nat.mul_le_mul_right msScr site.isLt; rw [Nat.succ_mul] at h; have := j.isLt; omega
  let eMS (site : Fin twoS) : Fin W_ms ↪ Fin W_raw :=
    ⟨fun j => ⟨msAddr site.val j.val, hms_lt site j⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp only [msAddr] at hv
      have hs1 := Nat.mul_le_mul_right rL site.isLt; rw [Nat.succ_mul] at hs1
      have hs2 := Nat.mul_le_mul_right L site.isLt; rw [Nat.succ_mul] at hs2
      have hs3 := Nat.mul_le_mul_right msScr site.isLt; rw [Nat.succ_mul] at hs3
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  have heMS_disj : ∀ s₁ s₂ : Fin twoS, s₁ ≠ s₂ → ∀ a b, eMS s₁ a ≠ eMS s₂ b := by
    intro s₁ s₂ hne a b heq
    have hv := congrArg Fin.val heq; dsimp only [Function.Embedding.coeFn_mk, eMS, msAddr] at hv
    have hs1a := Nat.mul_le_mul_right rL s₁.isLt; rw [Nat.succ_mul] at hs1a
    have hs1b := Nat.mul_le_mul_right rL s₂.isLt; rw [Nat.succ_mul] at hs1b
    have hs2a := Nat.mul_le_mul_right L s₁.isLt; rw [Nat.succ_mul] at hs2a
    have hs2b := Nat.mul_le_mul_right L s₂.isLt; rw [Nat.succ_mul] at hs2b
    have hs3a := Nat.mul_le_mul_right msScr s₁.isLt; rw [Nat.succ_mul] at hs3a
    have hs3b := Nat.mul_le_mul_right msScr s₂.isLt; rw [Nat.succ_mul] at hs3b
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hv with ha1 hb1 hb2 ha2 hb3 hb4 ha3 hb5
    · have hrel : s₁.val * rL + a.val = s₂.val * rL + b.val := by omega
      have hdiv := congrArg (· / rL) hrel
      rw [mul_add_div_right_eq ha1, mul_add_div_right_eq hb1] at hdiv
      exact hne (Fin.ext hdiv)
    · omega
    · omega
    · omega
    · have hrel : s₁.val * L + (a.val - rL) = s₂.val * L + (b.val - rL) := by omega
      have hdiv := congrArg (· / L) hrel
      rw [mul_add_div_right_eq (show a.val - rL < L by omega),
        mul_add_div_right_eq (show b.val - rL < L by omega)] at hdiv
      exact hne (Fin.ext hdiv)
    · omega
    · omega
    · omega
    · have hrel : s₁.val * msScr + (a.val - msData) = s₂.val * msScr + (b.val - msData) := by omega
      have hdiv := congrArg (· / msScr) hrel
      rw [mul_add_div_right_eq (show a.val - msData < msScr by omega),
        mul_add_div_right_eq (show b.val - msData < msScr by omega)] at hdiv
      exact hne (Fin.ext hdiv)
  obtain ⟨hSumVB_read, hdropSumVB⟩ := replicateCircuit_read_of_read twoS_Q msRL W_raw_Q rb_msPort t
    msAddr pMS eMS heMS_disj hMS_read (htwoS_Q 0) hW_0
    (fun sQ jQ i _ => by
      simp only [rb_msPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        show srcExpSumWidthQ.eval t i = L from hL_Q i,
        show rb_rL_Q.eval t i = rL from hrL_Q i,
        show rb_msData_Q.eval t i = msData from hmsData_Q i,
        show rb_msScr_Q.eval t i = msScr from hmsScr_Q i,
        show rb_msInBase_Q.eval t i = msInBase from hmsInBase_Q i,
        show rb_expSumBase_Q.eval t i = expSumBase from hexpSumBase_Q i,
        show rb_msScrBase_Q.eval t i = msScrBase from hmsScrBase_Q i, msAddr, Nat.add_assoc])
    (fun _ _ => rfl)
  clear hdropSumVB
  -- Decode Step 4: `tPowLU`
  let powAddr (j : ℕ) : ℕ :=
    if j < twoSL then expSumBase + j
    else if j < powData then uwBase + (j - twoSL)
    else if j < W_pow then powScrBase + (j - powData)
    else 0
  let ePow : Fin W_pow ↪ Fin W_raw :=
    ⟨fun j => ⟨powAddr j.val, by dsimp only [powAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp only [powAddr] at hv
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hPowLU_read, hdropPowLU⟩ := routeCircuit_read_of_read powLU W_raw_Q rb_powPort t
    powAddr pPow ePow hPow_read hW_raw_Q
    (fun jQ i => by
      simp only [rb_powPort, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        show rb_W_pow_Q.eval t i = W_pow from hW_pow_Q i,
        show rb_twoSL_Q.eval t i = twoSL from htwoSL_Q i,
        show rb_powData_Q.eval t i = powData from hpowData_Q i,
        show rb_expSumBase_Q.eval t i = expSumBase from hexpSumBase_Q i,
        show rb_uwBase_Q.eval t i = uwBase from huwBase_Q i,
        show rb_powScrBase_Q.eval t i = powScrBase from hpowScrBase_Q i, powAddr])
    (fun _ => rfl)
    (fun j => by dsimp only [powAddr]; split_ifs <;> omega)
  clear hdropPowLU
  -- Decode Step 5: `tMulLU`
  let mulAddr (j : ℕ) : ℕ :=
    if j < s * twoB then uwBase + j
    else if j < mulData then r + (j - s * twoB)
    else if j < W_mul then mulScrBase + (j - mulData)
    else 0
  let eMul : Fin W_mul ↪ Fin W_raw :=
    ⟨fun j => ⟨mulAddr j.val, by dsimp only [mulAddr]; have := j.isLt; split_ifs <;> omega⟩, by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp only [mulAddr] at hv
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  obtain ⟨hMulLU_read, hdropMulLU⟩ := routeCircuit_read_of_read mulLU W_raw_Q rb_mulPort t
    mulAddr pMul eMul hMul_read hW_raw_Q
    (fun jQ i => by
      simp only [rb_mulPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        show srcExpWidthQ.eval t i = r from hrQ i,
        show srcArmsQ.eval t i = s from hsQ i,
        show rb_twoB_Q.eval t i = twoB from htwoB_Q i,
        show rb_W_mul_Q.eval t i = W_mul from hW_mul_Q i,
        show rb_mulData_Q.eval t i = mulData from hmulData_Q i,
        show rb_uwBase_Q.eval t i = uwBase from huwBase_Q i,
        show rb_mulScrBase_Q.eval t i = mulScrBase from hmulScrBase_Q i, mulAddr])
    (fun _ => rfl)
    (fun j => by dsimp only [mulAddr]; split_ifs <;> omega)
  clear hdropMulLU
  -- Assemble `pRaw`
  let pFanX : Program (Fin W_raw) := [lFanX]
  let pSumVB := repProgram eMS heMS_disj pMS
  let pPowLU := pPow.map (Layer.rename ePow)
  let pMulLU := pMul.map (Layer.rename eMul)
  let pRaw := pFanX ++ (pMaskW ++ (pSumVB ++ (pPowLU ++ (pMulLU ++
    (pPowLU ++ (pSumVB ++ (pMaskW ++ pFanX)))))))
  have hFanX_read' : read (rb_tFanX.output t).toList = some ⟨W_raw, pFanX⟩ := hFanX_read
  have hMaskW_read' : read (rb_tMaskW.output t).toList = some ⟨W_raw, pMaskW⟩ := hMaskW_read
  have hSumVB_read' : read (rb_tSumVB.output t).toList = some ⟨W_raw, pSumVB⟩ := hSumVB_read
  have hPowLU_read' : read (rb_tPowLU.output t).toList = some ⟨W_raw, pPowLU⟩ := hPowLU_read
  have hMulLU_read' : read (rb_tMulLU.output t).toList = some ⟨W_raw, pMulLU⟩ := hMulLU_read
  have hRaw_read : read (rb_raw.output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read rb_tFanX _ t W_raw pFanX _ hFanX_read' <|
    serialGen_read rb_tMaskW _ t W_raw pMaskW _ hMaskW_read' <|
    serialGen_read rb_tSumVB _ t W_raw pSumVB _ hSumVB_read' <|
    serialGen_read rb_tPowLU _ t W_raw pPowLU _ hPowLU_read' <|
    serialGen_read rb_tMulLU _ t W_raw pMulLU _ hMulLU_read' <|
    serialGen_read rb_tPowLU _ t W_raw pPowLU _ hPowLU_read' <|
    serialGen_read rb_tSumVB _ t W_raw pSumVB _ hSumVB_read' <|
    serialGen_read rb_tMaskW rb_tFanX t W_raw pMaskW pFanX hMaskW_read' hFanX_read'
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have hd : depth pRaw = 2 * depth pMS + 2 * depth pPow + depth pMul + 4 := by
      simp only [pRaw, pFanX, pSumVB, pPowLU, pMulLU, depth, List.length_append,
        List.length_singleton, List.length_map]
      have d1 : pMaskW.length = 1 := hMaskW_dep
      have d2 : (repProgram eMS heMS_disj pMS).length = pMS.length := repProgram_depth eMS heMS_disj pMS
      omega
    have hMS' : depth pMS ≤ MainUniform.uniformDepthBound := hMS_dep
    have hPow' : depth pPow ≤ MainUniform.uniformDepthBound := hPow_dep
    have hMul' : depth pMul ≤ MainUniform.uniformDepthBound := hMul_dep
    generalize hH : MainUniform.uniformDepthBound = Hvar at hMS' hPow' hMul'
    exact le_stepDepthCap_of_linear (h := Hvar) (by omega) hH.symm
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hdropW, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read (emitResidueBank.output t).toList = some ⟨W, q⟩ := by
    rw [emitResidueBank, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg emitResidueBank q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) =
      cleanPrefix fitsRaw (φ ∘ residueBankWord src) by
    rw [hRaw_act, cleanPrefix_trans]
  exact rb_raw_semantic src W_ms W_pow W_mul W_raw fitsMS fitsPow fitsMul rfl
    pFanX pMaskW pMS pPow pMul eMS heMS_disj ePow eMul
    (fun _ _ => rfl)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, ePow, powAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    (fun j => by
      dsimp only [Function.Embedding.coeFn_mk, eMul, mulAddr]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · exact absurd j.isLt h3)
    hFanX_act hMaskW_act hMS_act hPow_act hMul_act fitsRaw φ

theorem emitResidueBank_workspace :
    ∃ C, ∀ N, emitResidueBank.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, emitResidueBank.workspaceBits_le⟩

end DepthReduction.Uniform.ShorConstDepth
