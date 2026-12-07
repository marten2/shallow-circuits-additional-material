module

public import DepthReduction.Uniform.MainUniform
public import DepthReduction.Uniform.ContractingStack
public import DepthReduction.Uniform.ShorManySumEmit
public import DepthReduction.Uniform.ShorOrdinaryZeroBodyEmit
public import DepthReduction.Uniform.ShorCleanAdderEmit
public import DepthReduction.Uniform.ArithmeticUniformWeightProbe
public import DepthReduction.Uniform.ArithmeticUniformRadixTree
public import DepthReduction.Uniform.ArithmeticUniformCarryJoin

/-! # Base-case emitters, catalytic bank wrapper, and arithmetic lemmas for `ArithmeticUniformSystem`

Provides:
1. Elementary polynomial/exponential dominance lemmas (`clog_poly_le`) and `framedInput` repacking
   transducers (`repackFramed2`, `repackFramed3`).
2. Clean-prefix semantic bridges for the three base-case circuit families (`ShorCleanAdder`,
   `ShorOrdinaryZeroBody`, `ShorManySum`) and the base-case signed-coset bank emitter
   `emitCosetBankBase`.
3. The reusable `wrapCatalyticBanks` combinator, which brackets any catalytic online circuit using
   `S` copies of `CosetBank(u_c)` with parallel preparation (`replicateCircuit`) and unpreparation
   (`InversePaddedNative.emit`), yielding a clean-prefix circuit with explicit depth and bit-length
   bounds. -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ContractingStack
open ShorWideCorrectionTape (blankLength emitUnary emitUnary_output)
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Width bounds, `clog` dominance, and `framedInput` repacking -/

/-- Any validated circuit decoded from `m.output t` has wire width strictly less than its byte
length, and strictly less than `(t.length + 2) ^ m.lengthQuery.outputDegree`. -/
theorem read_width_lt_length (m : Transducer) {t : Input} {w : ℕ} (p : Program (Fin w))
    (h : read (m.output t).toList = some ⟨w, p⟩) :
    w < (m.output t).length := by
  obtain ⟨clocks, hbytes, _⟩ := decodedWidthSource m t p h
  have hlen : (m.output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length :=
    congrArg Input.length hbytes
  rw [hlen]
  simp only [CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

theorem read_width_lt_transducer_deg (m : Transducer) {t : Input} {w : ℕ} (p : Program (Fin w))
    (h : read (m.output t).toList = some ⟨w, p⟩) :
    w < (t.length + 2) ^ m.lengthQuery.outputDegree :=
  (read_width_lt_length m p h).trans (m.lengthQuery.eval_lt t 0)

/-- For `a ≥ 2 * E`, `(a + 1) ^ E ≤ 2 * a ^ E`. -/
theorem pow_succ_le_two_mul_pow (E a : ℕ) (ha : 2 * E ≤ a) :
    (a + 1) ^ E ≤ 2 * a ^ E := by
  cases E with
  | zero => simp
  | succ E' =>
    let E := E' + 1
    have hrec : ∀ k ≤ E, (a + 1) ^ k * (2 * E - k) ≤ 2 * E * a ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hstep : (a + 1) * (2 * E - (k + 1)) ≤ a * (2 * E - k) := by
          have h1 : 2 * E - k = (2 * E - (k + 1)) + 1 := by omega
          rw [h1]
          have h2 : 2 * E - (k + 1) ≤ a := by omega
          nlinarith
        calc
          (a + 1) ^ (k + 1) * (2 * E - (k + 1))
              = (a + 1) ^ k * ((a + 1) * (2 * E - (k + 1))) := by rw [pow_succ]; ring
          _ ≤ (a + 1) ^ k * (a * (2 * E - k)) := Nat.mul_le_mul_left _ hstep
          _ = ((a + 1) ^ k * (2 * E - k)) * a := by ring
          _ ≤ (2 * E * a ^ k) * a := Nat.mul_le_mul_right a ih'
          _ = 2 * E * a ^ (k + 1) := by rw [pow_succ]; ring
    have hE := hrec E le_rfl
    have hsub : 2 * E - E = E := by omega
    rw [hsub] at hE
    have hE' : (a + 1) ^ E * E ≤ (2 * a ^ E) * E := by
      calc
        (a + 1) ^ E * E ≤ 2 * E * a ^ E := hE
        _ = (2 * a ^ E) * E := by ring
    exact Nat.le_of_mul_le_mul_right hE' (Nat.succ_pos E')

private theorem exp_base_dom (t : ℕ) (ht : 1 ≤ t) :
    (4 * t + 5) * t ≤ 2 ^ (4 * t + 4) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hpow : 2 ^ (4 * (t + 1) + 4) = 16 * 2 ^ (4 * t + 4) := by
      rw [show 4 * (t + 1) + 4 = (4 * t + 4) + 4 by omega, pow_add]
      ring
    rw [hpow]
    nlinarith

/-- For every fixed exponent `E`, `2 ^ m` dominates `(m + 4) ^ E` once `m ≥ 2 ^ (4 * max 1 E + 4)`. -/
theorem two_pow_dominates_pow (E : ℕ) :
    ∀ m : ℕ, 2 ^ (4 * max 1 E + 4) ≤ m → (m + 4) ^ E ≤ 2 ^ m := by
  let E' := max 1 E
  let m₀ := 2 ^ (4 * E' + 4)
  have hE'_ge1 : 1 ≤ E' := le_max_left 1 E
  have hE_le : E ≤ E' := le_max_right 1 E
  have hm₀_ge : 256 ≤ m₀ := by
    have : 8 ≤ 4 * E' + 4 := by omega
    exact (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) this)
  have hbase : (m₀ + 4) ^ E ≤ 2 ^ m₀ := by
    have hm4 : m₀ + 4 ≤ 2 ^ (4 * E' + 5) := by
      rw [show 4 * E' + 5 = (4 * E' + 4) + 1 by omega, pow_succ]
      change m₀ + 4 ≤ m₀ * 2
      omega
    have h1 : (m₀ + 4) ^ E ≤ (m₀ + 4) ^ E' := Nat.pow_le_pow_right (by omega) hE_le
    have h2 : (m₀ + 4) ^ E' ≤ (2 ^ (4 * E' + 5)) ^ E' := Nat.pow_le_pow_left hm4 E'
    have h3 : (2 ^ (4 * E' + 5)) ^ E' = 2 ^ ((4 * E' + 5) * E') := (pow_mul 2 _ _).symm
    have h4 : 2 ^ ((4 * E' + 5) * E') ≤ 2 ^ m₀ :=
      Nat.pow_le_pow_right (by decide) (exp_base_dom E' hE'_ge1)
    exact h1.trans (h2.trans (h3.trans_le h4))
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    have h2E : 2 * E ≤ m + 4 := by
      have hlin : 2 * E' ≤ 2 ^ (4 * E' + 4) := by
        have hdom := exp_base_dom E' hE'_ge1
        nlinarith
      have hlin' : 2 * E ≤ m₀ := (Nat.mul_le_mul_left 2 (le_max_right 1 E)).trans hlin
      exact hlin'.trans (hm.trans (Nat.le_add_right m 4))
    have hstep := pow_succ_le_two_mul_pow E (m + 4) h2E
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ, mul_comm (2 ^ m) 2]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Any polylogarithmic power `(Nat.clog 2 (u + 1) + 3) ^ E` is bounded by `u + 2` for all
`u ≥ 2 ^ (2 ^ (4 * max 1 E + 4))`. -/
theorem clog_poly_le (E u : ℕ) (hu : 2 ^ (2 ^ (4 * max 1 E + 4)) ≤ u) :
    (Nat.clog 2 (u + 1) + 3) ^ E ≤ u + 2 := by
  let m₀ := 2 ^ (4 * max 1 E + 4)
  let K := Nat.clog 2 (u + 1)
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_pow _ 2 (by decide)
  have hm₀_lt : m₀ < K :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_le_of_lt hu (Nat.lt_succ_self u))
  have hm₀_le : m₀ ≤ K - 1 := by omega
  have hK_pos : 1 ≤ K := by omega
  have hpow_lt : 2 ^ (K - 1) < u + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : K - 1 < K)
  have hdom := two_pow_dominates_pow E (K - 1) hm₀_le
  have heq : K - 1 + 4 = K + 3 := by omega
  rw [heq] at hdom
  exact hdom.trans (by omega)

/-- Empty tape right-identity for `Input.append`. -/
theorem input_append_zero (t e : Input) (he : e.length = 0) : t.append e = t := by
  apply Input.eq_of_read (by simp [Input.append, he])
  intro j
  rw [Input.read_append]
  by_cases hj : j < t.length
  · simp [hj]
  · simp [hj, Input.read, he]

/-- Pack a transducer's output into `framedChild` format (`unaryInput len ++ out`). -/
@[no_expose] def packFramedChild (m : Transducer) : Transducer :=
  (unaryTransducer m.lengthQuery).append m

theorem packFramedChild_output (m : Transducer) (t : Input) :
    (packFramedChild m).output t = framedChild (m.output t) := by
  rw [packFramedChild, Transducer.append_output, unaryTransducer_output]
  rfl

/-- Repack `(sQ, aQ)` and two child transducers into `framedInput` format (2 children). -/
@[no_expose] def repackFramed2 (sQ aQ : Query) (c0 c1 : Transducer) : Transducer :=
  (makeHeaderTransducer sQ aQ).append ((packFramedChild c0).append (packFramedChild c1))

theorem repackFramed2_output (sQ aQ : Query) (c0 c1 : Transducer) (t : Input) :
    (repackFramed2 sQ aQ c0 c1).output t =
      framedInput (sQ.eval t 0) (aQ.eval t 0) ![c0.output t, c1.output t] := by
  rw [repackFramed2, Transducer.append_output, Transducer.append_output,
    makeHeaderTransducer_output, packFramedChild_output, packFramedChild_output]
  unfold framedInput
  congr 1
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, appendInputs]
  rw [input_append_zero (framedChild (c1.output t)) _ rfl]

theorem framedInput_length_two (s a : ℕ) (x0 x1 : Input) :
    (framedInput s a ![x0, x1]).length = s + a + 4 + 2 * x0.length + 2 * x1.length := by
  rw [framedInput_length]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.sum_cons, List.sum_nil]
  omega

/-- Repack `(sQ, aQ)` and three child transducers into `framedInput` format (3 children). -/
@[no_expose] def repackFramed3 (sQ aQ : Query) (c0 c1 c2 : Transducer) : Transducer :=
  (makeHeaderTransducer sQ aQ).append
    ((packFramedChild c0).append ((packFramedChild c1).append (packFramedChild c2)))

theorem repackFramed3_output (sQ aQ : Query) (c0 c1 c2 : Transducer) (t : Input) :
    (repackFramed3 sQ aQ c0 c1 c2).output t =
      framedInput (sQ.eval t 0) (aQ.eval t 0) ![c0.output t, c1.output t, c2.output t] := by
  rw [repackFramed3, Transducer.append_output, Transducer.append_output, Transducer.append_output,
    makeHeaderTransducer_output, packFramedChild_output, packFramedChild_output, packFramedChild_output]
  unfold framedInput
  congr 1
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, appendInputs]
  rw [input_append_zero (framedChild (c2.output t)) _ rfl]

theorem framedInput_length_three (s a : ℕ) (x0 x1 x2 : Input) :
    (framedInput s a ![x0, x1, x2]).length =
      s + a + 5 + 2 * x0.length + 2 * x1.length + 2 * x2.length := by
  rw [framedInput_length]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.sum_cons, List.sum_nil]
  omega

/-! ## Section 2: Clean-prefix bridges for the three base-case primitives -/

/-- `Exact.DyadicCatalysis.wordValue` equals `wordVal` numerically. -/
theorem wordValue_toNat_eq_wordVal {n : ℕ} (f : Fin n → Bool) :
    (Exact.DyadicCatalysis.wordValue f).toNat = wordVal f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · rw [wordVal_testBit f ⟨j, hj⟩]
    have hbit := congrFun ((Exact.DyadicCatalysis.wordEquiv n).apply_symm_apply f) ⟨j, hj⟩
    change (Exact.DyadicCatalysis.wordValue f).getLsbD j = f ⟨j, hj⟩ at hbit
    rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat] at hbit
    exact hbit
  · have h1 : (Exact.DyadicCatalysis.wordValue f).toNat < 2 ^ j :=
      (Exact.DyadicCatalysis.wordValue f).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : wordVal f < 2 ^ j :=
      (wordVal_lt f).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem shorCleanAdder_flatWidth_ge (w : ℕ) : 3 * w ≤ ShorCleanAdder.flatWidth w := by
  unfold ShorCleanAdder.flatWidth; omega

theorem shorCleanAdder_flatProgram_depth (w : ℕ) :
    depth (ShorCleanAdder.flatProgram w) = 63 * w := by
  unfold ShorCleanAdder.flatProgram depth
  rw [List.length_map]
  exact ShorCleanAdder.program_depth w

/-- `ShorCleanAdder.flatProgram w` acts as `adderWord w` on `cleanPrefix`. -/
theorem shorCleanAdder_cleanPrefix (w : ℕ) (φ : Ket (Fin (3 * w))) :
    run (ShorCleanAdder.flatProgram w) (cleanPrefix (shorCleanAdder_flatWidth_ge w) φ) =
      cleanPrefix (shorCleanAdder_flatWidth_ge w) (φ ∘ adderWord w) := by
  let dataEquiv : ShorCleanAdder.Data w ≃ Fin (3 * w) :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin w))).trans finSumFinEquiv).trans
      (finCongr (by omega))
  have hrel (χ : Ket (Fin (3 * w))) :
      relabel (ShorCleanAdder.numbered w) (cleanInput (A := ShorCleanAdder.Work w) (relabel dataEquiv.symm χ)) =
        cleanPrefix (shorCleanAdder_flatWidth_ge w) χ := by
    funext x
    simp only [relabel, cleanPrefix, cleanInput, Function.comp_apply]
    have hwork_iff :
        (∀ a : ShorCleanAdder.Work w, x (ShorCleanAdder.numbered w (.inr a)) = false) ↔
        (∀ a : Fin (ShorCleanAdder.flatWidth w - 3 * w),
          x (writePrefixLayout (3 * w) (ShorCleanAdder.flatWidth w) (shorCleanAdder_flatWidth_ge w) (.inr a)) = false) := by
      rw [writePrefixClean_iff]
      constructor
      · intro h q hq
        have h' := h ⟨q.val - 3 * w, by unfold ShorCleanAdder.flatWidth at *; omega⟩
        exact (congrArg x (Fin.ext (by simp [ShorCleanAdder.numbered]; omega))).trans h'
      · intro h a
        exact h (ShorCleanAdder.numbered w (.inr a)) (by simp [ShorCleanAdder.numbered]; omega)
    by_cases hw : ∀ a : ShorCleanAdder.Work w, x (ShorCleanAdder.numbered w (.inr a)) = false
    · rw [ite_eq_left hw, ite_eq_left (hwork_iff.mp hw)]
      apply congrArg χ
      funext i
      have hinv : dataEquiv.symm i =
          if h1 : i.val < w then .inl (.inl ⟨i.val, h1⟩)
          else if h2 : i.val < 2 * w then .inl (.inr ⟨i.val - w, by omega⟩)
          else .inr ⟨i.val - 2 * w, by omega⟩ := by
        apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
        by_cases h1 : i.val < w
        · rw [dite_eq_left h1]; exact Fin.ext rfl
        · by_cases h2 : i.val < 2 * w
          · rw [dite_eq_right h1, dite_eq_left h2]; apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
          · rw [dite_eq_right h1, dite_eq_right h2]; apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
      have hleft_val := writePrefixLayout_left_val (3 * w) (ShorCleanAdder.flatWidth w)
        (shorCleanAdder_flatWidth_ge w) i
      dsimp only [Function.comp_apply]
      rw [hinv]
      by_cases h1 : i.val < w
      · rw [dite_eq_left h1]; exact congrArg x (Fin.ext (by simp [ShorCleanAdder.numbered, hleft_val]))
      · by_cases h2 : i.val < 2 * w
        · rw [dite_eq_right h1, dite_eq_left h2]
          exact congrArg x (Fin.ext (by simp [ShorCleanAdder.numbered, hleft_val]; omega))
        · rw [dite_eq_right h1, dite_eq_right h2]
          exact congrArg x (Fin.ext (by simp [ShorCleanAdder.numbered, hleft_val]; omega))
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hwork_iff.mpr h))]
  have hact : relabel dataEquiv.symm (φ ∘ adderWord w) = (relabel dataEquiv.symm φ) ∘ ShorCleanAdder.addMove := by
    funext v
    simp only [relabel, Function.comp_apply]
    apply congrArg φ
    funext i
    have hA : (Exact.DyadicCatalysis.wordValue (fun j : Fin w => v (.inl (.inl j)))).toNat =
        wordVal (wordA (v ∘ dataEquiv.symm)) := by
      rw [wordValue_toNat_eq_wordVal]
      apply congrArg wordVal; funext j
      change v (.inl (.inl j)) = v (dataEquiv.symm ⟨j.val, by omega⟩)
      congr 1; apply dataEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    have hB : (Exact.DyadicCatalysis.wordValue (fun j : Fin w => v (.inl (.inr j)))).toNat =
        wordVal (wordB (v ∘ dataEquiv.symm)) := by
      rw [wordValue_toNat_eq_wordVal]
      apply congrArg wordVal; funext j
      change v (.inl (.inr j)) = v (dataEquiv.symm ⟨w + j.val, by omega⟩)
      congr 1; apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
    by_cases h1 : i.val < w
    · have hs : dataEquiv.symm i = .inl (.inl ⟨i.val, h1⟩) := by
        apply dataEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      simp only [adderWord, show ¬ (2 * w ≤ i.val) by omega, ↓reduceIte, hs, ShorCleanAdder.addMove,
        Sum.elim_inl, Function.comp_apply]
    · by_cases h2 : i.val < 2 * w
      · have hs : dataEquiv.symm i = .inl (.inr ⟨i.val - w, by omega⟩) := by
          apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
        simp only [adderWord, show ¬ (2 * w ≤ i.val) by omega, ↓reduceIte, hs, ShorCleanAdder.addMove,
          Sum.elim_inl, Function.comp_apply]
      · have hs : dataEquiv.symm i = .inr ⟨i.val - 2 * w, by omega⟩ := by
          apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
        simp only [adderWord, show 2 * w ≤ i.val by omega, ↓reduceIte, Function.comp_apply, hs,
          ShorCleanAdder.addMove, Sum.elim_inr]
        congr 1
        have hlt : i.val - 2 * w < w := by omega
        rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add,
          Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and, hA, hB]
  rw [← hrel φ, ShorCleanAdder.flatProgram, rename_run, ShorCleanAdder.program_clean, ← hact, hrel]

theorem shorOrdinaryZero_width_ge (m : ℕ) : m + 1 ≤ ShorOrdinaryZeroReadout.width m := by
  unfold ShorOrdinaryZeroReadout.width; omega

/-- `ShorOrdinaryZeroBody.program m` acts as `zeroTestWord m` on `cleanPrefix`. -/
theorem shorOrdinaryZero_cleanPrefix (m : ℕ) (φ : Ket (Fin (m + 1))) :
    run (ShorOrdinaryZeroBody.program m) (cleanPrefix (shorOrdinaryZero_width_ge m) φ) =
      cleanPrefix (shorOrdinaryZero_width_ge m) (φ ∘ zeroTestWord m) := by
  let logEquiv : Exact.SmallArithmetic.Logical m ≃ Fin (m + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) finOneEquiv.symm).trans finSumFinEquiv
  have hrel (χ : Ket (Fin (m + 1))) :
      relabel (ShorOrdinaryZeroReadout.layout m)
        (cleanInput (A := Fin (ShorOrdinaryZeroReadout.workWidth m)) (relabel logEquiv.symm χ)) =
        cleanPrefix (shorOrdinaryZero_width_ge m) χ := by
    funext x
    simp only [relabel, cleanPrefix, cleanInput, Function.comp_apply]
    have hwork_iff :
        (∀ a : Fin (ShorOrdinaryZeroReadout.workWidth m),
          x (ShorOrdinaryZeroReadout.layout m (.inr a)) = false) ↔
        (∀ a : Fin (ShorOrdinaryZeroReadout.width m - (m + 1)),
          x (writePrefixLayout (m + 1) (ShorOrdinaryZeroReadout.width m)
            (shorOrdinaryZero_width_ge m) (.inr a)) = false) := by
      rw [writePrefixClean_iff]
      constructor
      · intro h q hq
        have h' := h ⟨q.val - (m + 1), by unfold ShorOrdinaryZeroReadout.width at *; omega⟩
        exact (congrArg x (Fin.ext (by rw [ShorOrdinaryZeroReadout.layout_work]; dsimp; omega))).trans h'
      · intro h a
        exact h (ShorOrdinaryZeroReadout.layout m (.inr a))
          (by rw [ShorOrdinaryZeroReadout.layout_work]; omega)
    by_cases hw : ∀ a : Fin (ShorOrdinaryZeroReadout.workWidth m),
        x (ShorOrdinaryZeroReadout.layout m (.inr a)) = false
    · rw [ite_eq_left hw, ite_eq_left (hwork_iff.mp hw)]
      apply congrArg χ
      funext i
      have hleft_val := writePrefixLayout_left_val (m + 1) (ShorOrdinaryZeroReadout.width m)
        (shorOrdinaryZero_width_ge m) i
      dsimp only [Function.comp_apply]
      by_cases hi : i.val < m
      · have hs : logEquiv.symm i = .inl ⟨i.val, hi⟩ := by
          apply logEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
        rw [hs]
        exact congrArg x (Fin.ext (by rw [ShorOrdinaryZeroReadout.layout_data, hleft_val]))
      · have hs : logEquiv.symm i = .inr () := by
          apply logEquiv.injective; rw [Equiv.apply_symm_apply]
          apply Fin.ext; change i.val = m + 0; omega
        rw [hs]
        exact congrArg x (Fin.ext (by rw [ShorOrdinaryZeroReadout.layout_target, hleft_val]; omega))
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hwork_iff.mpr h))]
  have hact : relabel logEquiv.symm (φ ∘ zeroTestWord m) =
      Exact.SmallArithmetic.zeroTest (relabel logEquiv.symm φ) := by
    funext v
    simp only [relabel, Exact.SmallArithmetic.zeroTest, Function.comp_apply]
    apply congrArg φ
    funext i
    by_cases hi : i.val < m
    · have hs : logEquiv.symm i = .inl ⟨i.val, hi⟩ := by
        apply logEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [zeroTestWord, Function.update_of_ne hne, Function.comp_apply, hs,
        Exact.SmallArithmetic.zeroWord, Exact.SmallArithmetic.toggleWord, Sum.elim_inl]
    · have him : i.val = m := by omega
      have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      subst hieq
      have hs : logEquiv.symm ⟨m, Nat.lt_succ_self m⟩ = .inr () := by
        apply logEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; change m = m + 0; omega
      simp only [zeroTestWord, Function.update_self, Function.comp_apply, hs,
        Exact.SmallArithmetic.zeroWord, Exact.SmallArithmetic.toggleWord, Sum.elim_inr]
      congr 1
      have hiff : (∀ j : Fin m, (v ∘ logEquiv.symm) ⟨j.val, by omega⟩ = false) ↔
          (∀ j : Fin m, v (.inl j) = false) := by
        constructor <;> intro h j
        · have hj := h j
          have hsj : logEquiv.symm ⟨j.val, by omega⟩ = .inl j := by
            apply logEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
          simpa only [Function.comp_apply, hsj] using hj
        · have hsj : logEquiv.symm ⟨j.val, by omega⟩ = .inl j := by
            apply logEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
          simpa only [Function.comp_apply, hsj] using h j
      exact decide_eq_decide.mpr hiff
  rw [← hrel φ, ShorOrdinaryZeroBody.program_exact, ← hact, hrel]

theorem shorManySum_width_ge (u K : ℕ) : u * K + K ≤ ShorManySum.width u K := by
  unfold ShorManySum.width; omega

theorem shorManySum_flatProgram_depth (u K : ℕ) :
    depth (ShorManySum.flatProgram u K) = 126 * u * K + 1 := by
  unfold ShorManySum.flatProgram depth
  rw [List.length_map]
  exact ShorManySum.program_depth u K

/-- `ShorManySum.flatProgram u K` acts as `sumTreeWord u K` on `cleanPrefix`. -/
theorem shorManySum_cleanPrefix (u K : ℕ) (φ : Ket (Fin (u * K + K))) :
    run (ShorManySum.flatProgram u K) (cleanPrefix (shorManySum_width_ge u K) φ) =
      cleanPrefix (shorManySum_width_ge u K) (φ ∘ sumTreeWord u K) := by
  let dataEquiv : ShorManySum.Data u K ≃ Fin (u * K + K) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin K))).trans finSumFinEquiv
  have hchart_inl (d : ShorManySum.Data u K) :
      (ShorManySum.chart u K (.inl d)).val = (dataEquiv d).val := rfl
  have hchart_inr (a : ShorManySum.Scratch u K) :
      u * K + K ≤ (ShorManySum.chart u K (.inr a)).val := by
    simp [ShorManySum.chart]
  have hrel (χ : Ket (Fin (u * K + K))) :
      relabel (ShorManySum.chart u K)
        (cleanInput (A := ShorManySum.Scratch u K) (relabel dataEquiv.symm χ)) =
        cleanPrefix (shorManySum_width_ge u K) χ := by
    funext x
    simp only [relabel, cleanPrefix, cleanInput, Function.comp_apply]
    have hwork_iff :
        (∀ a : ShorManySum.Scratch u K, x (ShorManySum.chart u K (.inr a)) = false) ↔
        (∀ a : Fin (ShorManySum.width u K - (u * K + K)),
          x (writePrefixLayout (u * K + K) (ShorManySum.width u K)
            (shorManySum_width_ge u K) (.inr a)) = false) := by
      rw [writePrefixClean_iff]
      constructor
      · intro h q hq
        obtain ⟨w, hw⟩ := (ShorManySum.chart u K).surjective q
        rcases w with d | a
        · have hd := (dataEquiv d).isLt
          have : q.val = (dataEquiv d).val := by rw [← hw]; exact hchart_inl d
          omega
        · rw [← hw]; exact h a
      · intro h a
        exact h (ShorManySum.chart u K (.inr a)) (hchart_inr a)
    by_cases hw : ∀ a : ShorManySum.Scratch u K, x (ShorManySum.chart u K (.inr a)) = false
    · rw [ite_eq_left hw, ite_eq_left (hwork_iff.mp hw)]
      apply congrArg χ
      funext i
      have hleft_val := writePrefixLayout_left_val (u * K + K) (ShorManySum.width u K)
        (shorManySum_width_ge u K) i
      apply congrArg x
      apply Fin.ext
      rw [hchart_inl, Equiv.apply_symm_apply, hleft_val]
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hwork_iff.mpr h))]
  have hact : relabel dataEquiv.symm (φ ∘ sumTreeWord u K) =
      (relabel dataEquiv.symm φ) ∘ ShorManySum.move := by
    funext v
    simp only [relabel, Function.comp_apply]
    apply congrArg φ
    funext i
    by_cases hi : u * K ≤ i.val
    · have hs : dataEquiv.symm i = .inr ⟨i.val - u * K, by omega⟩ := by
        apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [dataEquiv, finSumFinEquiv]; omega
      simp only [sumTreeWord, hi, ↓reduceDIte, Function.comp_apply, hs, ShorManySum.move, Sum.elim_inr,
        Exact.CatalyticQFT.manySumFunction]
      congr 1
      change (∑ r : Fin u, wordVal (fun j : Fin K =>
          v (dataEquiv.symm ⟨r.val * K + j.val, _⟩))).testBit (i.val - u * K) =
        (∑ r : Fin u, (Exact.DyadicCatalysis.wordValue (fun j : Fin K => v (.inl (r, j)))).toNat).testBit
          (i.val - u * K)
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [wordValue_toNat_eq_wordVal]
      apply congrArg wordVal
      funext j
      congr 1
      apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change r.val * K + j.val = (finProdFinEquiv (r, j)).val
      exact (finProdFinEquiv_val r j).symm
    · have hKpos : 0 < K := repRow_nonempty (by omega : i.val < u * K)
      have hdiv : i.val / K < u := (Nat.div_lt_iff_lt_mul hKpos).mpr (by omega)
      have hmod : i.val % K < K := Nat.mod_lt _ hKpos
      have hs : dataEquiv.symm i = .inl (⟨i.val / K, hdiv⟩, ⟨i.val % K, hmod⟩) := by
        apply dataEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change i.val = (finProdFinEquiv (⟨i.val / K, hdiv⟩, ⟨i.val % K, hmod⟩)).val
        rw [finProdFinEquiv_val]; dsimp; exact (Nat.div_add_mod' i.val K).symm
      simp only [sumTreeWord, hi, ↓reduceDIte, hs, ShorManySum.move, Sum.elim_inl, Function.comp_apply]
  rw [← hrel φ, ShorManySum.flatProgram_clean, ← hact, hrel]

/-- Width-padded program (`Fin.castLEEmb`) preserves `cleanPrefix`. -/
theorem run_pad_cleanPrefix {W W_tot : ℕ} (hW : W ≤ W_tot) (p : Program (Fin W)) (ψ : Ket (Fin W)) :
    run (p.map (Layer.rename (Fin.castLEEmb hW))) (cleanPrefix hW ψ) = cleanPrefix hW (run p ψ) := by
  let lay := writePrefixLayout W W_tot hW
  have hlayer (l : Layer (Fin W)) :
      parallelLayer l (idle : Layer (Fin (W_tot - W))) = Layer.rename Function.Embedding.inl l := by
    cases l; simp [parallelLayer, idle, Layer.rename]
  have hpar : parallel p ([] : Program (Fin (W_tot - W))) = p.map (Layer.rename Function.Embedding.inl) := by
    cases p with
    | nil => rfl
    | cons l ps => simp only [parallel, List.map_cons, hlayer]
  have hren : p.map (Layer.rename (Fin.castLEEmb hW)) =
      (parallel p ([] : Program (Fin (W_tot - W)))).map (Layer.rename lay.toEmbedding) := by
    rw [hpar, Manuscript.Pair.map_rename_rename]
    congr 1
  rw [hren, cleanPrefix, rename_run, clean_tensor, parallel_run, run_nil, ← clean_tensor]

/-! ## Section 3: Base-case signed-coset bank emitter `emitCosetBankBase` -/

/-- Total width of `emitCosetBankBase u`. -/
def cosetBankBaseWidth (u : ℕ) : ℕ :=
  let K := Nat.clog 2 (u + 1)
  let msScr := ShorManySum.width u K - (u * K + K)
  let subStride := 2 * K + (ShorCleanAdder.flatWidth K - 3 * K)
  cosetBankWidth u + K * K + K * msScr + K * subStride

theorem cosetBankWidth_le_base (u : ℕ) : cosetBankWidth u ≤ cosetBankBaseWidth u := by
  unfold cosetBankBaseWidth; dsimp only; omega

/-- Naive sequential signed-coset bank preparation for base-case scales `u < N₀`:
uses `emitCosetSeed`, `K` parallel `ShorManySum` circuits (`depth = 126 * u * K + 1`),
and `emitInPlaceSubModPow2Bank` with `ShorCleanAdder` (`depth = 252 * K + 29`).
Total depth: `252 * u * K + 252 * K + 34`. -/
@[no_expose] def emitCosetBankBase (uQ : Query) : Transducer :=
  let u := constQ uQ
  let K := clog2SuccQ u
  let u1 := addQ u (smallQuery 1)
  let cbW := mulQ (mulQ K u1) K
  let tailSumBase := cbW
  let msScrBase := addQ tailSumBase (mulQ K K)
  let msTrans := ShorManySum.emit u K
  let msDataW := addQ (mulQ u K) K
  let msScr := subQ (constQ (declaredCircuitWidth msTrans)) msDataW
  let subScrBase := addQ msScrBase (mulQ K msScr)
  let addK := ShorCleanAdder.emitWidth.comp (blankLength K)
  let subStride := addQ (mulQ (smallQuery 2) K)
    (subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K))
  let W := addQ subScrBase (mulQ K subStride)
  let seed := padCircuitWidth (emitCosetSeed uQ) W
  let msPort (k j : Query) : Query :=
    let uK := mulQ u K
    chooseLtQ j uK
      (addQ (mulQ (addQ (mulQ k u1) (smallQuery 1)) K) j)
      (chooseLtQ j msDataW
        (addQ tailSumBase (addQ (mulQ k K) (subQ j uK)))
        (addQ msScrBase (addQ (mulQ k msScr) (subQ j msDataW))))
  let repSum := replicateCircuit K msTrans W msPort
  let subBank := emitInPlaceSubModPow2Bank W K K subScrBase addK
    (fun k => addQ tailSumBase (mulQ k K))
    (fun k => mulQ (mulQ k u1) K)
    id
  serialGen seed (serialGen repSum (serialGen subBank repSum))

theorem emitCosetBankBase_read (uQ : Query) (t : Input) {u : ℕ} (hu : uQ.eval t 0 = u) :
    let W := cosetBankBaseWidth u
    let K := Nat.clog 2 (u + 1)
    ∃ p : Program (Fin W),
      read ((emitCosetBankBase uQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 252 * u * K + 252 * K + 34 ∧
      run p (basis fun _ => false) = cleanPrefix (cosetBankWidth_le_base u) (cosetBankKet u) := by
  intro W K
  let cbW := cosetBankWidth u
  let tailSumBase := cbW
  let msW := ShorManySum.width u K
  let msDataW := u * K + K
  let msScr := msW - msDataW
  let msScrBase := tailSumBase + K * K
  let subScrBase := msScrBase + K * msScr
  let addW := ShorCleanAdder.flatWidth K
  let subStride := 2 * K + (addW - 3 * K)
  have hW_eq : W = subScrBase + K * subStride := rfl
  have hcbW_eq : cbW = K * (u + 1) * K := rfl
  -- Named queries matching `emitCosetBankBase`
  let u_Q := constQ uQ
  let K_Q := clog2SuccQ u_Q
  let u1_Q := addQ u_Q (smallQuery 1)
  let cbW_Q := mulQ (mulQ K_Q u1_Q) K_Q
  let tailSumBase_Q := cbW_Q
  let msScrBase_Q := addQ tailSumBase_Q (mulQ K_Q K_Q)
  let msTrans := ShorManySum.emit u_Q K_Q
  let msDataW_Q := addQ (mulQ u_Q K_Q) K_Q
  let msScr_Q := subQ (constQ (declaredCircuitWidth msTrans)) msDataW_Q
  let subScrBase_Q := addQ msScrBase_Q (mulQ K_Q msScr_Q)
  let addK := ShorCleanAdder.emitWidth.comp (blankLength K_Q)
  let subStride_Q := addQ (mulQ (smallQuery 2) K_Q)
    (subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K_Q))
  let W_Q := addQ subScrBase_Q (mulQ K_Q subStride_Q)
  have hU_e (i : ℕ) : u_Q.eval t i = u := by rw [constQ_eval, hu]
  have hK_e (i : ℕ) : K_Q.eval t i = K := by rw [clog2SuccQ_eval, hU_e 0]
  have hMS_read : read (msTrans.output t).toList = some ⟨msW, ShorManySum.flatProgram u K⟩ := by
    have h := ShorManySum.emit_read u_Q K_Q t
    rwa [hU_e 0, hK_e 0] at h
  obtain ⟨clMS, hbytesMS, _⟩ := decodedWidthSource msTrans t _ hMS_read
  have hWms : (declaredCircuitWidth msTrans).eval t 0 = msW :=
    declaredCircuitWidth_coded msTrans t ⟨msW, clMS⟩ hbytesMS 0
  have hAdd_read : read (addK.output t).toList = some ⟨addW, ShorCleanAdder.flatProgram K⟩ := by
    rw [show addK = ShorCleanAdder.emitWidth.comp (blankLength K_Q) from rfl, Transducer.comp_output]
    have hlen : ((blankLength K_Q).output t).length = K := by
      change K_Q.eval t 0 = K; exact hK_e 0
    have h := ShorCleanAdder.emitWidth_read ((blankLength K_Q).output t)
    rwa [hlen] at h
  obtain ⟨clAdd, hbytesAdd, _⟩ := decodedWidthSource addK t _ hAdd_read
  have hWadd : (declaredCircuitWidth addK).eval t 0 = addW :=
    declaredCircuitWidth_coded addK t ⟨addW, clAdd⟩ hbytesAdd 0
  have hW_e (i : ℕ) : W_Q.eval t i = W := by
    simp only [W_Q, subScrBase_Q, msScrBase_Q, tailSumBase_Q, cbW_Q, u1_Q, msScr_Q, msDataW_Q,
      subStride_Q, addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval,
      hU_e, hK_e, hWms, hWadd]
    exact hW_eq.symm
  -- 1. Seed stage
  obtain ⟨pSeed0, hSeed0_read, hSeed0_dep, _, hSeed0_act⟩ := emitCosetSeed_read uQ t hu
  have ⟨hSeed_read, _⟩ := padCircuitWidth_read_and_length (emitCosetSeed uQ) W_Q t pSeed0
    (cosetBankWidth_le_base u) hSeed0_read (hW_e 0)
  let pSeed := pSeed0.map (Layer.rename (Fin.castLEEmb (cosetBankWidth_le_base u)))
  have hpSeed_dep : depth pSeed = 3 := by unfold pSeed depth; rw [List.length_map]; exact hSeed0_dep
  -- 2. Replicated `ShorManySum` stage
  let msAddr (k j : ℕ) : ℕ :=
    if j < u * K then (k * (u + 1) + 1) * K + j
    else if j < msDataW then tailSumBase + (k * K + (j - u * K))
    else msScrBase + (k * msScr + (j - msDataW))
  have hmsAddr_lt (k : Fin K) (j : Fin msW) : msAddr k.val j.val < W := by
    have hk : k.val < K := k.isLt
    have hj : j.val < msW := j.isLt
    dsimp [msAddr]
    split_ifs with h1 h2
    · have : (k.val * (u + 1) + 1) * K + u * K = (k.val + 1) * ((u + 1) * K) := by ring
      have : (k.val + 1) * ((u + 1) * K) ≤ K * ((u + 1) * K) := Nat.mul_le_mul_right _ hk
      have : K * ((u + 1) * K) = cbW := by rw [hcbW_eq]; ring
      omega
    · have : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K hk
      have : k.val * K + (j.val - u * K) < (k.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    · have : (k.val + 1) * msScr ≤ K * msScr := Nat.mul_le_mul_right msScr hk
      have : k.val * msScr + (j.val - msDataW) < (k.val + 1) * msScr := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
  have hmsAddr_inj (k₁ k₂ : Fin K) (j₁ j₂ : Fin msW) (heq : msAddr k₁.val j₁.val = msAddr k₂.val j₂.val) :
      k₁ = k₂ ∧ j₁ = j₂ := by
    have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k₁.isLt
    have hband (k : Fin K) (j : Fin msW) :
        (j.val < u * K → k.val * ((u + 1) * K) + K ≤ msAddr k.val j.val ∧ msAddr k.val j.val < (k.val + 1) * ((u + 1) * K) ∧ msAddr k.val j.val < cbW) ∧
        (u * K ≤ j.val ∧ j.val < msDataW → tailSumBase + k.val * K ≤ msAddr k.val j.val ∧ msAddr k.val j.val < tailSumBase + (k.val + 1) * K ∧ msAddr k.val j.val < msScrBase) ∧
        (msDataW ≤ j.val → msScrBase + k.val * msScr ≤ msAddr k.val j.val ∧ msAddr k.val j.val < msScrBase + (k.val + 1) * msScr) := by
      refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
      · have hmul : (k.val * (u + 1) + 1) * K = k.val * ((u + 1) * K) + K := by ring
        have hstep : k.val * ((u + 1) * K) + K + u * K = (k.val + 1) * ((u + 1) * K) := by ring
        have hcb : (k.val + 1) * ((u + 1) * K) ≤ cbW := by
          rw [hcbW_eq, show K * (u + 1) * K = K * ((u + 1) * K) by ring]
          exact Nat.mul_le_mul_right _ k.isLt
        dsimp [msAddr]; rw [ite_eq_left h1]; omega
      · have hnot : ¬ j.val < u * K := by omega
        have hlt : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
        dsimp [msAddr]; rw [ite_eq_right hnot, ite_eq_left h2]
        have : (k.val + 1) * K = k.val * K + K := by ring
        omega
      · have hnot1 : ¬ j.val < u * K := by omega
        have hnot2 : ¬ j.val < msDataW := by omega
        dsimp [msAddr]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
        have : (k.val + 1) * msScr = k.val * msScr + msScr := by ring
        have := j.isLt
        omega
    by_cases h1 : j₁.val < u * K
    · have b1 := (hband k₁ j₁).1 h1
      by_cases h2 : j₂.val < u * K
      · have b2 := (hband k₂ j₂).1 h2
        have hk : k₁ = k₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · have : (k₁.val + 1) * ((u + 1) * K) ≤ k₂.val * ((u + 1) * K) := Nat.mul_le_mul_right _ hlt
            omega
          · have : (k₂.val + 1) * ((u + 1) * K) ≤ k₁.val * ((u + 1) * K) := Nat.mul_le_mul_right _ hgt
            omega
        subst hk
        dsimp [msAddr] at heq; rw [ite_eq_left h1, ite_eq_left h2] at heq
        exact ⟨rfl, Fin.ext (by omega)⟩
      · by_cases h2' : j₂.val < msDataW
        · have b2 := (hband k₂ j₂).2.1 ⟨by omega, h2'⟩; omega
        · have b2 := (hband k₂ j₂).2.2 (by omega); omega
    · by_cases h1' : j₁.val < msDataW
      · have b1 := (hband k₁ j₁).2.1 ⟨by omega, h1'⟩
        by_cases h2 : j₂.val < u * K
        · have b2 := (hband k₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < msDataW
          · have b2 := (hband k₂ j₂).2.1 ⟨by omega, h2'⟩
            have hk : k₁ = k₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (k₁.val + 1) * K ≤ k₂.val * K := Nat.mul_le_mul_right K hlt; omega
              · have : (k₂.val + 1) * K ≤ k₁.val * K := Nat.mul_le_mul_right K hgt; omega
            subst hk
            dsimp [msAddr] at heq; rw [ite_eq_right h1, ite_eq_left h1', ite_eq_right h2, ite_eq_left h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
          · have b2 := (hband k₂ j₂).2.2 (by omega); omega
      · have b1 := (hband k₁ j₁).2.2 (by omega)
        by_cases h2 : j₂.val < u * K
        · have b2 := (hband k₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < msDataW
          · have b2 := (hband k₂ j₂).2.1 ⟨by omega, h2'⟩; omega
          · have b2 := (hband k₂ j₂).2.2 (by omega)
            have hk : k₁ = k₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (k₁.val + 1) * msScr ≤ k₂.val * msScr := Nat.mul_le_mul_right msScr hlt; omega
              · have : (k₂.val + 1) * msScr ≤ k₁.val * msScr := Nat.mul_le_mul_right msScr hgt; omega
            subst hk
            dsimp [msAddr] at heq; rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
  let eMS : Fin K → (Fin msW ↪ Fin W) := fun k =>
    ⟨fun j => ⟨msAddr k.val j.val, hmsAddr_lt k j⟩,
     fun j₁ j₂ h => (hmsAddr_inj k k j₁ j₂ (congrArg Fin.val h)).2⟩
  have heMS_disj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ a b, eMS k₁ a ≠ eMS k₂ b :=
    fun k₁ k₂ hne a b heq => hne (hmsAddr_inj k₁ k₂ a b (congrArg Fin.val heq)).1
  have ⟨hRep_read, _⟩ := replicateCircuit_read_of_read K_Q msTrans W_Q
    (fun k j => chooseLtQ j (mulQ u_Q K_Q)
      (addQ (mulQ (addQ (mulQ k u1_Q) (smallQuery 1)) K_Q) j)
      (chooseLtQ j msDataW_Q
        (addQ tailSumBase_Q (addQ (mulQ k K_Q) (subQ j (mulQ u_Q K_Q))))
        (addQ msScrBase_Q (addQ (mulQ k msScr_Q) (subQ j msDataW_Q)))))
    t msAddr (ShorManySum.flatProgram u K) eMS heMS_disj hMS_read (hK_e 0) (hW_e 0)
    (fun kQ jQ i _ => by
      simp only [chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval,
        u1_Q, msDataW_Q, tailSumBase_Q, cbW_Q, msScrBase_Q, msScr_Q, hU_e, hK_e, hWms]
      rfl)
    (fun k j => rfl)
  let pRep := repProgram eMS heMS_disj (ShorManySum.flatProgram u K)
  have hpRep_dep : depth pRep = 126 * u * K + 1 := by
    rw [repProgram_depth, shorManySum_flatProgram_depth]
  -- 3. `emitInPlaceSubModPow2Bank` stage
  let dBaseFn (k : ℕ) : ℕ := tailSumBase + k * K
  let tBaseFn (k : ℕ) : ℕ := k * (u + 1) * K
  have hdB : ∀ k < K, dBaseFn k + K ≤ subScrBase := by
    intro k hk
    have : (k + 1) * K ≤ K * K := Nat.mul_le_mul_right K hk
    dsimp [dBaseFn]; rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hslice_le (k : ℕ) (hk : k < K) : (k + 1) * ((u + 1) * K) ≤ cbW := by
    rw [hcbW_eq, show K * (u + 1) * K = K * ((u + 1) * K) by ring]
    exact Nat.mul_le_mul_right _ hk
  have hrow_lt (k row b' : ℕ) (hr : row < u + 1) (hb' : b' < K) :
      (k * (u + 1) + row) * K + b' < (k + 1) * ((u + 1) * K) :=
    calc (k * (u + 1) + row) * K + b'
        < (k * (u + 1) + row) * K + K := Nat.add_lt_add_left hb' _
      _ = (k * (u + 1) + (row + 1)) * K := by ring
      _ ≤ (k * (u + 1) + (u + 1)) * K := Nat.mul_le_mul_right K (by omega)
      _ = (k + 1) * ((u + 1) * K) := by ring
  have htail_lt_slice (k i j : ℕ) (hi : i < u) (hj : j < K) :
      (k * (u + 1) + 1) * K + (i * K + j) < (k + 1) * ((u + 1) * K) := by
    rw [show (k * (u + 1) + 1) * K + (i * K + j) = (k * (u + 1) + (i + 1)) * K + j by ring]
    exact hrow_lt k (i + 1) j (by omega) hj
  have ht_lt_slice (k b' : ℕ) (hb' : b' < K) : tBaseFn k + b' < (k + 1) * ((u + 1) * K) := by
    have h0 := hrow_lt k 0 b' (Nat.succ_pos u) hb'
    simpa only [tBaseFn, Nat.add_zero] using h0
  have ht_lt_row (k row b' : ℕ) (hr : 1 ≤ row) (hb' : b' < K) :
      k * (u + 1) * K + b' < (k * (u + 1) + row) * K :=
    calc k * (u + 1) * K + b'
        < k * (u + 1) * K + K := Nat.add_lt_add_left hb' _
      _ = (k * (u + 1) + 1) * K := by ring
      _ ≤ (k * (u + 1) + row) * K := Nat.mul_le_mul_right K (by omega)
  have htB : ∀ k < K, tBaseFn k + K ≤ subScrBase := by
    intro k hk
    have h1 := hslice_le k hk
    have hstep : k * (u + 1) * K + K ≤ (k + 1) * ((u + 1) * K) :=
      calc k * (u + 1) * K + K = (k * (u + 1) + 1) * K := by ring
        _ ≤ (k * (u + 1) + (u + 1)) * K := Nat.mul_le_mul_right K (by omega)
        _ = (k + 1) * ((u + 1) * K) := by ring
    dsimp [tBaseFn]; omega
  have hdt_disj : ∀ k < K, ∀ b₁ < K, ∀ b₂ < K, dBaseFn k + b₁ ≠ tBaseFn k + b₂ := by
    intro k hk b₁ _ b₂ hb₂
    have h1 := hslice_le k hk
    have h2 := ht_lt_slice k b₂ hb₂
    dsimp [dBaseFn]; omega
  have hsite_disj : ∀ k₁ k₂, k₁ < K → k₂ < K → k₁ ≠ k₂ → ∀ b₁ < K, ∀ b₂ < K,
      dBaseFn k₁ + b₁ ≠ dBaseFn k₂ + b₂ ∧ dBaseFn k₁ + b₁ ≠ tBaseFn k₂ + b₂ ∧
      tBaseFn k₁ + b₁ ≠ dBaseFn k₂ + b₂ ∧ tBaseFn k₁ + b₁ ≠ tBaseFn k₂ + b₂ := by
    intro k₁ k₂ hk₁ hk₂ hne b₁ hb₁ b₂ hb₂
    have ht_lt (k : ℕ) (hk : k < K) (b : ℕ) (hb : b < K) : tBaseFn k + b < cbW :=
      (ht_lt_slice k b hb).trans_le (hslice_le k hk)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ + 1) * K ≤ k₂ * K := Nat.mul_le_mul_right K hlt
        dsimp [dBaseFn]; rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (k₂ + 1) * K ≤ k₁ * K := Nat.mul_le_mul_right K hgt
        dsimp [dBaseFn]; rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := ht_lt k₂ hk₂ b₂ hb₂; dsimp [dBaseFn]; omega
    · have := ht_lt k₁ hk₁ b₁ hb₁; dsimp [dBaseFn]; omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := ht_lt_slice k₁ b₁ hb₁
        have h2 : (k₁ + 1) * ((u + 1) * K) ≤ tBaseFn k₂ := by
          dsimp [tBaseFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hlt
        omega
      · have h1 := ht_lt_slice k₂ b₂ hb₂
        have h2 : (k₂ + 1) * ((u + 1) * K) ≤ tBaseFn k₁ := by
          dsimp [tBaseFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hgt
        omega
  obtain ⟨pSub, hSub_read, hpSub_dep, _, hpSub_act⟩ := emitInPlaceSubModPow2Bank_read
    W_Q K_Q K_Q subScrBase_Q addK
    (fun k => addQ tailSumBase_Q (mulQ k K_Q))
    (fun k => mulQ (mulQ k u1_Q) K_Q)
    id t (scratchBase := subScrBase) (shorCleanAdder_flatWidth_ge K) (ShorCleanAdder.flatProgram K)
    dBaseFn tBaseFn id (hW_e 0) (hK_e 0) (hK_e 0)
    (by simp only [subScrBase_Q, msScrBase_Q, tailSumBase_Q, cbW_Q, u1_Q, msScr_Q, msDataW_Q,
          addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hU_e, hK_e, hWms]; rfl)
    hAdd_read (shorCleanAdder_cleanPrefix K)
    (fun sQ i _ => by simp only [addQ_eval, mulQ_eval, tailSumBase_Q, cbW_Q, u1_Q, smallQuery_eval, hU_e, hK_e]; rfl)
    (fun sQ i _ => by simp only [mulQ_eval, u1_Q, addQ_eval, smallQuery_eval, hU_e, hK_e]; rfl)
    (fun _ _ _ => rfl)
    hdB htB (by rw [hW_eq]) (fun k hk => hk) hdt_disj hsite_disj
  -- 4. Compose `p = pSeed ++ (pRep ++ (pSub ++ pRep))`
  let p := pSeed ++ (pRep ++ (pSub ++ pRep))
  have hRead_p : read ((emitCosetBankBase uQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hSeed_read
      (serialGen_read _ _ t W _ _ hRep_read (serialGen_read _ _ t W _ _ hSub_read hRep_read))
  have hp_dep : depth p = 252 * u * K + 252 * K + 34 := by
    change depth (pSeed ++ (pRep ++ (pSub ++ pRep))) = _
    simp only [depth, List.length_append]
    change depth pSeed + (depth pRep + (depth pSub + depth pRep)) = _
    rw [hpSeed_dep, hpRep_dep, hpSub_dep, shorCleanAdder_flatProgram_depth]
    ring
  refine ⟨p, hRead_p, hp_dep, ?_⟩
  have hcb_le_W : cbW ≤ W := cosetBankWidth_le_base u
  -- 5. Exact semantics: `seed` -> `repSum` -> `subBank` -> `repSum` = `cleanPrefix (cosetBankKet u)`
  have hSeed_ket : run pSeed (basis fun _ : Fin W => false) =
      cleanPrefix (cosetBankWidth_le_base u) (cosetBankSeedKet u) := by
    have h0 : (basis (fun _ : Fin W => false) : Ket (Fin W)) =
        cleanPrefix (cosetBankWidth_le_base u) (basis fun _ : Fin cbW => false) := by
      funext x; simp only [basis, cleanPrefix, relabel, cleanInput, Function.comp_apply]
      by_cases hx : x = fun _ => false
      · subst hx; simp [Function.comp_def]; rfl
      · rw [ite_eq_right hx]
        by_cases hc : ∀ q : Fin W, cbW ≤ q.val → x q = false
        · rw [ite_eq_left ((writePrefixClean_iff (cosetBankWidth_le_base u) x).mpr hc)]
          have hne : (x ∘ ⇑(writePrefixLayout cbW W (cosetBankWidth_le_base u))) ∘ Sum.inl ≠
              fun _ => false := by
            intro heq; apply hx; funext q
            by_cases hq : q.val < cbW
            · have hq' := congrFun heq ⟨q.val, hq⟩
              have hval := writePrefixLayout_left_val cbW W (cosetBankWidth_le_base u) ⟨q.val, hq⟩
              exact (congrArg x (Fin.ext hval.symm)).trans hq'
            · exact hc q (by omega)
          rw [ite_eq_right hne]
        · rw [ite_eq_right (fun h => hc ((writePrefixClean_iff (cosetBankWidth_le_base u) x).mp h))]
    rw [h0, run_pad_cleanPrefix (cosetBankWidth_le_base u) pSeed0, hSeed0_act]
  -- Evaluate `p = pSeed ++ (pRep ++ (pSub ++ pRep))`
  simp only [p, run_append]
  rw [hSeed_ket]
  -- Apply `run_repProgram_cleanPrefix_perm` for `pRep`
  have hRep_act := fun ψ hψ =>
    run_repProgram_cleanPrefix_perm (shorManySum_width_ge u K) eMS heMS_disj
      (ShorManySum.flatProgram u K) (sumTreeWord u K) (shorManySum_cleanPrefix u K) ψ hψ
  let fRep := repPlacedInvolutive (shorManySum_width_ge u K) eMS (sumTreeWord u K)
  have hfRep_at_tail (x : Fin W → Bool) (k : Fin K) (b : Fin K) :
      fRep x ⟨tailSumBase + k.val * K + b.val, by
        have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
        rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ =
      xor (x ⟨tailSumBase + k.val * K + b.val, by
        have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
        rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩)
        ((∑ i : Fin u, wordVal (fun j : Fin K =>
          x ⟨(k.val * (u + 1) + 1) * K + (i.val * K + j.val),
            ((htail_lt_slice k.val i.val j.val i.isLt j.isLt).trans_le (hslice_le k.val k.isLt)).trans_le hcb_le_W⟩)).testBit b.val) := by
    have hq_eq : eMS k ⟨u * K + b.val, by unfold msW ShorManySum.width; omega⟩ =
        ⟨tailSumBase + k.val * K + b.val, by
          have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
          rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ := by
      apply Fin.ext; dsimp [eMS, msAddr]
      rw [ite_eq_right (by omega), ite_eq_left (by omega : u * K + b.val < msDataW)]
      omega
    dsimp only [fRep]
    rw [← hq_eq, repPlacedInvolutive_at_data (shorManySum_width_ge u K) eMS heMS_disj _ x k ⟨u * K + b.val, by omega⟩]
    simp only [sumTreeWord, show u * K ≤ u * K + b.val by omega, ↓reduceDIte,
      show u * K + b.val - u * K = b.val by omega]
    rw [hq_eq]
    apply congrArg (xor _)
    apply congrArg (fun n : ℕ => n.testBit b.val)
    apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext j
    apply congrArg x; apply Fin.ext
    dsimp [eMS, msAddr]
    have hi : (i.val + 1) * K ≤ u * K := Nat.mul_le_mul_right K i.isLt
    have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [ite_eq_left (by omega)]
  have hfRep_outside_tail (x : Fin W → Bool) (q : Fin W)
      (hq : ¬ (tailSumBase ≤ q.val ∧ q.val < tailSumBase + K * K)) :
      fRep x q = x q := by
    by_cases hmem : ∃ (k : Fin K) (j : Fin msW), eMS k j = q
    · obtain ⟨k, j, rfl⟩ := hmem
      by_cases hj : j.val < msDataW
      · dsimp only [fRep]
        have hj_eq : eMS k j = eMS k ⟨j.val, hj.trans_le (shorManySum_width_ge u K)⟩ := rfl
        rw [hj_eq, repPlacedInvolutive_at_data (shorManySum_width_ge u K) eMS heMS_disj _ x k ⟨j.val, hj⟩]
        by_cases hju : j.val < u * K
        · simp only [sumTreeWord, show ¬ u * K ≤ j.val by omega, ↓reduceDIte]; rfl
        · exfalso; apply hq
          have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
          dsimp [eMS, msAddr]; rw [ite_eq_right hju, ite_eq_left hj]
          rw [Nat.add_mul, Nat.one_mul] at hk; omega
      · -- Scratch wire of `eMS`
        have hout : ¬ ∃ (k' : Fin K) (j' : Fin msDataW), eMS k' ⟨j'.val, j'.isLt.trans_le (shorManySum_width_ge u K)⟩ = eMS k j := by
          rintro ⟨k', j', heq⟩
          have ⟨_, hj'⟩ := hmsAddr_inj k' k ⟨j'.val, _⟩ j (congrArg Fin.val heq)
          have := congrArg Fin.val hj'; dsimp at this; omega
        exact repPlacedInvolutive_outside _ eMS _ x (eMS k j) (fun k' j' h => hout ⟨k', j', h⟩)
    · exact repPlacedInvolutive_outside _ eMS _ x q (fun k' j' h => hmem ⟨k', ⟨j'.val, j'.isLt.trans_le (shorManySum_width_ge u K)⟩, h⟩)
  have hclean_ms1 : ∀ x : Fin W → Bool,
      (∃ (k : Fin K) (j : Fin msW), msDataW ≤ j.val ∧ x (eMS k j) = true) →
      cleanPrefix (cosetBankWidth_le_base u) (cosetBankSeedKet u) x = 0 := by
    intro x ⟨k, j, hj, hxt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
    have hge : cbW ≤ (eMS k j).val := by
      dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hno : ¬ ∀ q : Fin W, cbW ≤ q.val → x q = false := by
      intro h; have := h (eMS k j) hge; rw [hxt] at this; cases this
    rw [ite_eq_right (fun h => hno ((writePrefixClean_iff (cosetBankWidth_le_base u) x).mp h))]
  rw [hRep_act _ hclean_ms1]
  have hclean_sub : ∀ x : Fin W → Bool,
      ((∃ q : Fin W, subScrBase ≤ q.val ∧ q.val < subScrBase + K * subStride ∧ x q = true) ∨
       (∃ (k : Fin K) (b : Fin K), k.val < b.val ∧
         x ⟨tBaseFn k.val + b.val, by have := htB k.val k.isLt; omega⟩ = true)) →
      (cleanPrefix (cosetBankWidth_le_base u) (cosetBankSeedKet u) ∘ fRep) x = 0 := by
    intro x hdirty
    dsimp only [Function.comp_apply]
    rcases hdirty with ⟨q, hq1, _, hxq⟩ | ⟨k, b, hkb, hxq⟩
    · simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
      have hf : fRep x q = x q := hfRep_outside_tail x q (by omega)
      have hno : ¬ ∀ q' : Fin W, cbW ≤ q'.val → fRep x q' = false := by
        intro h; have := h q (by omega); rw [hf, hxq] at this; cases this
      rw [ite_eq_right (fun h => hno ((writePrefixClean_iff (cosetBankWidth_le_base u) (fRep x)).mp h))]
    · simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
      by_cases hc : ∀ q' : Fin W, cbW ≤ q'.val → fRep x q' = false
      · rw [ite_eq_left ((writePrefixClean_iff (cosetBankWidth_le_base u) (fRep x)).mpr hc)]
        -- On coset `k`, row `0`, bit `b > k`, `cosetBankSeedKet u` vanishes!
        unfold cosetBankSeedKet
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        unfold ShorCountingSeed.paddedSeed
        have hrow_ne : tBaseFn k.val + b.val < cbW :=
          (ht_lt_slice k.val b.val b.isLt).trans_le (hslice_le k.val k.isLt)
        have hf : fRep x ⟨tBaseFn k.val + b.val, by have := htB k.val k.isLt; omega⟩ = true := by
          rw [hfRep_outside_tail x _ (by dsimp only; omega)]; exact hxq
        refine ite_eq_right fun h => ?_
        have h0 := h ⟨0, Nat.succ_pos u⟩ b hkb
        have hval : (writePrefixLayout cbW W (cosetBankWidth_le_base u)
            (.inl (cosetBankEquiv u (k, ⟨0, Nat.succ_pos u⟩, b)))).val = tBaseFn k.val + b.val := by
          rw [writePrefixLayout_left_val, cosetBankEquiv_val]; dsimp [tBaseFn]
        have heq_f : fRep x (writePrefixLayout cbW W (cosetBankWidth_le_base u)
            (.inl (cosetBankEquiv u (k, ⟨0, Nat.succ_pos u⟩, b)))) =
            fRep x ⟨tBaseFn k.val + b.val, by have := htB k.val k.isLt; omega⟩ :=
          congrArg (fRep x) (Fin.ext hval)
        dsimp only [Function.comp_apply] at h0
        rw [heq_f, hf] at h0; cases h0
      · rw [ite_eq_right (fun h => hc ((writePrefixClean_iff (cosetBankWidth_le_base u) (fRep x)).mp h))]
  rw [hpSub_act _ hclean_sub]
  let hdBW : ∀ s < K, dBaseFn s + K ≤ W := fun s hs => (hdB s hs).trans (by omega)
  let htBW : ∀ s < K, tBaseFn s + K ≤ W := fun s hs => (htB s hs).trans (by omega)
  let fSub := modPow2BankSubInv dBaseFn tBaseFn id hdBW htBW (fun _ hk => hk)
  have hfSub_outside (x : Fin W → Bool) (q : Fin W) (hq : cbW ≤ q.val) : fSub x q = x q := by
    unfold fSub modPow2BankSubInv
    have hno : ¬ ∃ (s : Fin K) (b : Fin K), b.val ≤ id s.val ∧ tBaseFn s.val + b.val = q.val := by
      rintro ⟨s, b, _, heq⟩
      have hlt : tBaseFn s.val + b.val < cbW :=
        (ht_lt_slice s.val b.val b.isLt).trans_le (hslice_le s.val s.isLt)
      omega
    rw [dite_eq_right hno]
  have hclean_ms2 : ∀ x : Fin W → Bool,
      (∃ (k : Fin K) (j : Fin msW), msDataW ≤ j.val ∧ x (eMS k j) = true) →
      ((cleanPrefix (cosetBankWidth_le_base u) (cosetBankSeedKet u) ∘ fRep) ∘ fSub) x = 0 := by
    intro x ⟨k, j, hj, hxt⟩
    have hge : cbW ≤ (eMS k j).val := by
      dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hge_ms : msScrBase ≤ (eMS k j).val := by
      dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
    have hno : ¬ ∀ q' : Fin W, cbW ≤ q'.val → fRep (fSub x) q' = false := by
      intro h
      have h0 := h (eMS k j) hge
      rw [hfRep_outside_tail _ _ (by omega), hfSub_outside _ _ hge, hxt] at h0
      cases h0
    rw [ite_eq_right (fun h => hno ((writePrefixClean_iff (cosetBankWidth_le_base u) (fRep (fSub x))).mp h))]
  rw [hRep_act _ hclean_ms2]
  -- Pointwise equality on every `x : Fin W → Bool`!
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  let y := fRep x
  let z := fSub y
  let w := fRep z
  -- Check that `w` is clean on `[cbW, W)` iff `x` is clean on `[cbW, W)`!
  have hcb_iff : (∀ q : Fin W, cbW ≤ q.val → w q = false) ↔ (∀ q : Fin W, cbW ≤ q.val → x q = false) := by
    have htail_same (k : Fin K) (i : Fin u) (j : Fin K) :
        z ⟨(k.val * (u + 1) + 1) * K + (i.val * K + j.val),
            ((htail_lt_slice k.val i.val j.val i.isLt j.isLt).trans_le (hslice_le k.val k.isLt)).trans_le hcb_le_W⟩ =
        x ⟨(k.val * (u + 1) + 1) * K + (i.val * K + j.val),
            ((htail_lt_slice k.val i.val j.val i.isLt j.isLt).trans_le (hslice_le k.val k.isLt)).trans_le hcb_le_W⟩ := by
      have hnoSub : ¬ ∃ (s : Fin K) (b : Fin K), b.val ≤ s.val ∧
          tBaseFn s.val + b.val = (k.val * (u + 1) + 1) * K + (i.val * K + j.val) := by
        rintro ⟨s, b, _, heq⟩
        by_cases hsk : s.val = k.val
        · have hlt := ht_lt_row k.val 1 b.val le_rfl b.isLt
          dsimp [tBaseFn] at heq; rw [hsk] at heq; omega
        · rcases lt_or_gt_of_ne hsk with hlt | hgt
          · have h1 := ht_lt_slice s.val b.val b.isLt
            have h2 : (s.val + 1) * ((u + 1) * K) ≤ (k.val * (u + 1) + 1) * K :=
              calc (s.val + 1) * ((u + 1) * K) ≤ k.val * ((u + 1) * K) := Nat.mul_le_mul_right _ hlt
                _ = k.val * (u + 1) * K := by ring
                _ ≤ (k.val * (u + 1) + 1) * K := Nat.mul_le_mul_right K (by omega)
            omega
          · have h1 := htail_lt_slice k.val i.val j.val i.isLt j.isLt
            have h2 : (k.val + 1) * ((u + 1) * K) ≤ tBaseFn s.val := by
              dsimp [tBaseFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hgt
            omega
      dsimp [z, fSub, modPow2BankSubInv]
      rw [dite_eq_right hnoSub]
      have hlt_cb : (k.val * (u + 1) + 1) * K + (i.val * K + j.val) < cbW :=
        (htail_lt_slice k.val i.val j.val i.isLt j.isLt).trans_le (hslice_le k.val k.isLt)
      exact hfRep_outside_tail x _ (by dsimp only; omega)
    have hge_eq (q : Fin W) (hq : cbW ≤ q.val) : w q = x q := by
      by_cases htail : tailSumBase ≤ q.val ∧ q.val < tailSumBase + K * K
      · have hKpos : 0 < K := repRow_nonempty (by omega : q.val - tailSumBase < K * K)
        let k : Fin K := ⟨(q.val - tailSumBase) / K, (Nat.div_lt_iff_lt_mul hKpos).mpr (by omega)⟩
        let b : Fin K := ⟨(q.val - tailSumBase) % K, Nat.mod_lt _ hKpos⟩
        have hq_fin : q = ⟨tailSumBase + k.val * K + b.val, by
            have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
            rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ := by
          apply Fin.ext; dsimp [k, b]
          have hdm := Nat.div_add_mod' (q.val - tailSumBase) K
          omega
        rw [hq_fin]
        dsimp [w]
        rw [hfRep_at_tail z k b]
        have hz_eq : z ⟨tailSumBase + k.val * K + b.val, by
            have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
            rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ =
            y ⟨tailSumBase + k.val * K + b.val, by
            have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
            rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ :=
          hfSub_outside y _ (by dsimp only; omega)
        rw [hz_eq]
        dsimp [y]
        rw [hfRep_at_tail x k b]
        have h_ix : ∀ (i : Fin u) (j : Fin K), (k.val * (u + 1) + 1) * K + (i.val * K + j.val) < W :=
          fun i j => ((htail_lt_slice k.val i.val j.val i.isLt j.isLt).trans_le (hslice_le k.val k.isLt)).trans_le hcb_le_W
        have hsum_eq : (∑ i : Fin u, wordVal (fun j : Fin K => z ⟨(k.val * (u + 1) + 1) * K + (i.val * K + j.val), h_ix i j⟩)) =
            ∑ i : Fin u, wordVal (fun j : Fin K => x ⟨(k.val * (u + 1) + 1) * K + (i.val * K + j.val), h_ix i j⟩) := by
          apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext j; exact htail_same k i j
        rw [hsum_eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · dsimp [w, z, y]; rw [hfRep_outside_tail _ q htail, hfSub_outside _ q hq, hfRep_outside_tail x q htail]
    constructor <;> intro h q hq
    · rw [← hge_eq q hq]; exact h q hq
    · rw [hge_eq q hq]; exact h q hq
  by_cases hxc : ∀ q : Fin W, cbW ≤ q.val → x q = false
  · rw [ite_eq_left ((writePrefixClean_iff (cosetBankWidth_le_base u) w).mpr (hcb_iff.mpr hxc)),
      ite_eq_left ((writePrefixClean_iff (cosetBankWidth_le_base u) x).mpr hxc)]
    -- Now compare `cosetBankSeedKet u (w ∘ lay.inl)` with `cosetBankKet u (x ∘ lay.inl)` via `cosetBankSeedKet_add_tail_eq`!
    let xC : Fin cbW → Bool := (x ∘ writePrefixLayout cbW W (cosetBankWidth_le_base u)) ∘ Sum.inl
    rw [← cosetBankSeedKet_add_tail_eq u xC]
    apply congrArg (cosetBankSeedKet u)
    funext q
    obtain ⟨⟨k, row, b⟩, rfl⟩ := (cosetBankEquiv u).surjective q
    have hq_val : (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))).val =
        (k.val * (u + 1) + row.val) * K + b.val := by
      rw [writePrefixLayout_left_val, cosetBankEquiv_val]
    have hq_lt_cb : (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))).val < cbW := by
      rw [writePrefixLayout_left_val]; exact (cosetBankEquiv u (k, row, b)).isLt
    have hw_eq_z : w (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))) =
        z (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))) :=
      hfRep_outside_tail z _ (by omega)
    dsimp only [Function.comp_apply]
    change w _ = _
    rw [hw_eq_z]
    by_cases hrow0 : row.val = 0
    · by_cases hbk : b.val ≤ k.val
      · have hq_eq_tb : tBaseFn k.val + b.val =
            (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))).val := by
          rw [hq_val, hrow0]; dsimp [tBaseFn]
        dsimp only [z, fSub]
        have ht_inj : ∀ {s₁ s₂ : Fin K} {b₁ b₂ : Fin K},
            tBaseFn s₁.val + b₁.val = tBaseFn s₂.val + b₂.val → s₁ = s₂ ∧ b₁ = b₂ := by
          intro s₁ s₂ b₁ b₂ heq
          have hs : s₁ = s₂ := by
            by_contra hne
            exact (hsite_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e))
              b₁.val b₁.isLt b₂.val b₂.isLt).2.2.2 heq
          subst hs; exact ⟨rfl, Fin.ext (by omega)⟩
        rw [modPow2BankSubInv_at dBaseFn tBaseFn id hdBW htBW (fun _ hk => hk)
          ht_inj y k b hbk _ hq_eq_tb]
        simp only [Equiv.symm_apply_apply, hrow0, hbk, and_self, ite_true]
        -- Check `dWord` of `y` at `k` equals `∑_{r : Fin u} tail(k, r)` mod `2^(k+1)`, and `tWord` of `y` = `row0` of `xC`!
        have htail_d : wordVal (fun j : Fin (k.val + 1) =>
            y ⟨dBaseFn k.val + j.val, by have := hdBW k.val k.isLt; omega⟩) =
            (∑ r : Fin u, wordVal (fun j : Fin (k.val + 1) =>
              xC (cosetBankEquiv u (k, ⟨r.val + 1, by omega⟩, ⟨j.val, by omega⟩)))) % 2 ^ (k.val + 1) := by
          apply Nat.eq_of_testBit_eq; intro m
          by_cases hm : m < k.val + 1
          · rw [wordVal_testBit _ ⟨m, hm⟩, Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]
            dsimp [y, dBaseFn]
            have hfin_d : (⟨tailSumBase + k.val * K + m, by have := hdBW k.val k.isLt; dsimp [dBaseFn] at this; omega⟩ : Fin W) =
                ⟨tailSumBase + k.val * K + (⟨m, by omega⟩ : Fin K).val, by
                  have hk : (k.val + 1) * K ≤ K * K := Nat.mul_le_mul_right K k.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hk; omega⟩ := rfl
            rw [hfin_d, hfRep_at_tail x k ⟨m, by omega⟩,
              hxc _ (by omega : cbW ≤ tailSumBase + k.val * K + m), Bool.false_xor]
            -- Truncate each summand from `K` bits to `k.val + 1` bits mod `2^(k.val+1)`!
            have h_ix' : ∀ (r : Fin u) (j : Fin K), (k.val * (u + 1) + 1) * K + (r.val * K + j.val) < W :=
              fun r j => ((htail_lt_slice k.val r.val j.val r.isLt j.isLt).trans_le (hslice_le k.val k.isLt)).trans_le hcb_le_W
            have hmod_sum :
                (∑ r : Fin u, wordVal (fun j : Fin K => x ⟨(k.val * (u + 1) + 1) * K + (r.val * K + j.val), h_ix' r j⟩)) % 2 ^ (k.val + 1) =
                (∑ r : Fin u, wordVal (fun j : Fin (k.val + 1) =>
                  xC (cosetBankEquiv u (k, ⟨r.val + 1, by omega⟩, ⟨j.val, by omega⟩)))) % 2 ^ (k.val + 1) := by
              rw [Finset.sum_nat_mod]
              apply congrArg (· % 2 ^ (k.val + 1)); apply Finset.sum_congr rfl; intro r _
              rw [← wordVal_mod_pow2 (show k.val + 1 ≤ K from k.isLt)]
              apply congrArg wordVal; funext j
              dsimp only [xC, Function.comp_apply]; apply congrArg x; apply Fin.ext
              rw [writePrefixLayout_left_val, cosetBankEquiv_val]; dsimp only
              rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_assoc, Nat.add_comm 1 r.val]
            have h1 := Nat.testBit_mod_two_pow
              (∑ r : Fin u, wordVal (fun j : Fin K => x ⟨(k.val * (u + 1) + 1) * K + (r.val * K + j.val), h_ix' r j⟩)) (k.val + 1) m
            have h2 := Nat.testBit_mod_two_pow
              (∑ r : Fin u, wordVal (fun j : Fin (k.val + 1) =>
                xC (cosetBankEquiv u (k, ⟨r.val + 1, by omega⟩, ⟨j.val, by omega⟩)))) (k.val + 1) m
            simp only [hm, decide_true, Bool.true_and] at h1 h2
            rw [← h1, hmod_sum, h2]
          · have h1 : wordVal (fun j : Fin (k.val + 1) => y ⟨dBaseFn k.val + j.val, by have := hdBW k.val k.isLt; omega⟩) < 2 ^ m :=
              (wordVal_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
            have h2 : (∑ r : Fin u, wordVal (fun j : Fin (k.val + 1) =>
                xC (cosetBankEquiv u (k, ⟨r.val + 1, by omega⟩, ⟨j.val, by omega⟩)))) % 2 ^ (k.val + 1) < 2 ^ m :=
              (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
        have hrow0_eq : (fun j : Fin (k.val + 1) => y ⟨tBaseFn k.val + j.val, by have := htBW k.val k.isLt; omega⟩) =
            (fun j : Fin (k.val + 1) => xC (cosetBankEquiv u (k, ⟨0, Nat.succ_pos u⟩, ⟨j.val, by omega⟩))) := by
          funext j
          dsimp only [y, xC, Function.comp_apply]
          have hlt_cb : tBaseFn k.val + j.val < cbW :=
            (ht_lt_slice k.val j.val (j.isLt.trans_le k.isLt)).trans_le (hslice_le k.val k.isLt)
          rw [hfRep_outside_tail x _ (by dsimp only; omega)]
          apply congrArg x; apply Fin.ext
          rw [writePrefixLayout_left_val, cosetBankEquiv_val]; simp only [tBaseFn, Nat.add_zero]; rfl
        dsimp only [id]
        rw [hrow0_eq, htail_d]
        have h0_eq : (⟨0, Nat.succ_pos u⟩ : Fin (u + 1)) = 0 := Fin.ext rfl
        have hsucc_eq : ∀ r : Fin u, (⟨r.val + 1, by omega⟩ : Fin (u + 1)) = r.succ := fun _ => Fin.ext rfl
        simp only [h0_eq, hsucc_eq]
        have htb_mod : ∀ (a a' c c' n i : ℕ), a = a' → c = c' → i < n →
            (a + c % 2 ^ n).testBit i = (a' + c').testBit i := by
          intro a a' c c' n i ha hc hi; subst ha; subst hc
          have h1 := Nat.testBit_mod_two_pow (a + c % 2 ^ n) n i
          have h2 := Nat.testBit_mod_two_pow (a + c) n i
          simp only [hi, decide_true, Bool.true_and] at h1 h2
          rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2]
        have h_wordVal_eq : ∀ {w₁ w₂ : ℕ} (hw : w₁ = w₂) (f : Fin w₁ → Bool) (g : Fin w₂ → Bool),
            (∀ (i : ℕ) (h₁ : i < w₁) (h₂ : i < w₂), f ⟨i, h₁⟩ = g ⟨i, h₂⟩) →
            wordVal f = wordVal g := by
          intro w₁ w₂ hw f g hfg; subst hw; apply congrArg wordVal; funext ⟨i, hi⟩; exact hfg i hi hi
        apply htb_mod _ _ _ _ (k.val + 1) b.val
        · exact h_wordVal_eq (by simp only [Equiv.symm_apply_apply]) _ _ (fun i _ _ =>
            congrArg (fun p => xC (cosetBankEquiv u p))
              (Prod.ext (by simp only [Equiv.symm_apply_apply]) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))))
        · apply Finset.sum_congr rfl; intro r _
          exact h_wordVal_eq (by simp only [Equiv.symm_apply_apply]) _ _ (fun i _ _ =>
            congrArg (fun p => xC (cosetBankEquiv u p))
              (Prod.ext (by simp only [Equiv.symm_apply_apply]) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))))
        · omega
      · -- `row = 0`, `b > k`: `fSub` doesn't touch it
        have hnoSub : ¬ ∃ (s : Fin K) (b' : Fin K), b'.val ≤ id s.val ∧
            tBaseFn s.val + b'.val = (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))).val := by
          rintro ⟨s, b', hb's, heq⟩
          rw [hq_val, hrow0] at heq
          have heq' : tBaseFn s.val + b'.val = tBaseFn k.val + b.val := by dsimp [tBaseFn] at *; omega
          have hsk : s = k := by
            by_contra hne
            exact (hsite_disj s.val k.val s.isLt k.isLt (fun e => hne (Fin.ext e)) b'.val b'.isLt b.val b.isLt).2.2.2 heq'
          subst hsk; dsimp [id] at hb's; omega
        dsimp only [z, fSub]; unfold modPow2BankSubInv
        rw [dite_eq_right hnoSub]
        dsimp only [y]
        rw [hfRep_outside_tail x _ (by omega)]
        simp only [Equiv.symm_apply_apply, hrow0, hbk, and_false, ite_false, xC, Function.comp_apply]
    · -- `row > 0`: `fSub` doesn't touch it
      have hnoSub : ¬ ∃ (s : Fin K) (b' : Fin K), b'.val ≤ id s.val ∧
          tBaseFn s.val + b'.val = (writePrefixLayout cbW W (cosetBankWidth_le_base u) (.inl (cosetBankEquiv u (k, row, b)))).val := by
        rintro ⟨s, b', _, heq⟩
        rw [hq_val] at heq
        by_cases hsk : s.val = k.val
        · have hlt := ht_lt_row k.val row.val b'.val (by omega) b'.isLt
          dsimp [tBaseFn] at heq; rw [hsk] at heq; omega
        · rcases lt_or_gt_of_ne hsk with hlt | hgt
          · have h1 := ht_lt_slice s.val b'.val b'.isLt
            have h2 : (s.val + 1) * ((u + 1) * K) ≤ (k.val * (u + 1) + row.val) * K :=
              calc (s.val + 1) * ((u + 1) * K) ≤ k.val * ((u + 1) * K) := Nat.mul_le_mul_right _ hlt
                _ = k.val * (u + 1) * K := by ring
                _ ≤ (k.val * (u + 1) + row.val) * K := Nat.mul_le_mul_right K (by omega)
            omega
          · have h1 := hrow_lt k.val row.val b.val row.isLt b.isLt
            have h2 : (k.val + 1) * ((u + 1) * K) ≤ tBaseFn s.val := by
              dsimp [tBaseFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hgt
            omega
      dsimp only [z, fSub]; unfold modPow2BankSubInv
      rw [dite_eq_right hnoSub]
      dsimp only [y]
      rw [hfRep_outside_tail x _ (by omega)]
      simp only [Equiv.symm_apply_apply, hrow0, false_and, ite_false, xC, Function.comp_apply]
  · rw [ite_eq_right (fun h => hxc (hcb_iff.mp ((writePrefixClean_iff (cosetBankWidth_le_base u) w).mp h))),
      ite_eq_right (fun h => hxc ((writePrefixClean_iff (cosetBankWidth_le_base u) x).mp h))]

/-! ## Section 4: Master Catalytic Bank Wrapper `wrapCatalyticBanks` -/

/-- Extending `catalyticInputKet` by extra `|0⟩` scratch wires via `cleanPrefix` produces
`catalyticInputKet` on the wider wire space. -/
theorem catalyticInputKet_cleanPrefix {u_c S dataW W W_tot : ℕ}
    (hlog : dataW + S * cosetBankWidth u_c ≤ W) (hW : W ≤ W_tot) (φ : Ket (Fin dataW)) :
    cleanPrefix hW (catalyticInputKet u_c S dataW W hlog φ) =
      catalyticInputKet u_c S dataW W_tot (hlog.trans hW) φ := by
  funext x
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, catalyticInputKet, writePrefixClean_iff]
  have hiff :
      ((∀ q : Fin W_tot, W ≤ q.val → x q = false) ∧
       (∀ q : Fin W, dataW + S * cosetBankWidth u_c ≤ q.val →
          x (writePrefixLayout W W_tot hW (.inl q)) = false)) ↔
      (∀ q : Fin W_tot, dataW + S * cosetBankWidth u_c ≤ q.val → x q = false) := by
    constructor
    · rintro ⟨hhi, hlo⟩ q hq
      by_cases hqW : q.val < W
      · have hval := writePrefixLayout_left_val W W_tot hW ⟨q.val, hqW⟩
        exact (congrArg x (Fin.ext hval.symm)).trans (hlo ⟨q.val, hqW⟩ hq)
      · exact hhi q (by omega)
    · intro hall
      refine ⟨fun q hq => hall q (by omega), fun q hq => ?_⟩
      have hval := writePrefixLayout_left_val W W_tot hW q
      exact hall _ (by rw [hval]; exact hq)
  by_cases h1 : ∀ q : Fin W_tot, W ≤ q.val → x q = false
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ q : Fin W, dataW + S * cosetBankWidth u_c ≤ q.val →
        x (writePrefixLayout W W_tot hW (.inl q)) = false
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
      refine congrArg₂ (· * ·) ?_ ?_
      · apply congrArg φ; funext i; apply congrArg x; apply Fin.ext
        exact writePrefixLayout_left_val W W_tot hW ⟨i.val, i.isLt.trans_le (by omega)⟩
      · apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet u_c); funext j
        apply congrArg x; apply Fin.ext
        exact writePrefixLayout_left_val W W_tot hW ⟨dataW + s.val * cosetBankWidth u_c + j.val, _⟩
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1)]

/-- Bridge between `weightBatchInputKet` (with `Fin u ⊕ Fin M`) and `catalyticInputKet`
(with `Fin (u + M)`). -/
theorem catalyticInputKet_eq_weightBatchInputKet {u M W : ℕ}
    (hfit : weightBatchLogical u M ≤ W) (φ : Ket (Fin (u + M))) :
    catalyticInputKet u M (u + M) W hfit φ =
      weightBatchInputKet hfit (relabel finSumFinEquiv.symm φ) := by
  have hfit' : u + M + M * cosetBankWidth u ≤ W := hfit
  change catalyticInputKet u M (u + M) W hfit' φ = _
  funext x
  unfold catalyticInputKet weightBatchInputKet
  change (if ∀ q : Fin W, u + M + M * cosetBankWidth u ≤ q.val → x q = false then _ else 0) =
    if ∀ q : Fin W, u + M + M * cosetBankWidth u ≤ q.val → x q = false then _ else 0
  by_cases hc : ∀ q : Fin W, u + M + M * cosetBankWidth u ≤ q.val → x q = false
  · rw [ite_eq_left hc, ite_eq_left hc]
    congr 1
    simp only [relabel]
    apply congrArg φ
    funext i
    dsimp only [Function.comp_apply]
    by_cases hi : i.val < u
    · have hs : finSumFinEquiv.symm i = .inl ⟨i.val, hi⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
      rw [hs]; rfl
    · have hs : finSumFinEquiv.symm i = .inr ⟨i.val - u, by omega⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; simp [finSumFinEquiv]; omega
      rw [hs]; exact congrArg x (Fin.ext (by dsimp; omega))
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- For `M = 1` and target weight `0`, `weightBatchXor (fun _ => 0)` conjugated by `finSumFinEquiv`
is identically `zeroTestWord m`. -/
theorem weightBatchXor_zero_eq_zeroTestWord (m : ℕ) (φ : Ket (Fin (m + 1))) :
    relabel finSumFinEquiv.symm (φ ∘ zeroTestWord m) =
      (relabel finSumFinEquiv.symm φ) ∘ weightBatchXor (u := m) (M := 1) (fun _ => 0) := by
  funext v
  simp only [relabel, Function.comp_apply]
  apply congrArg φ
  funext i
  by_cases hi : i.val < m
  · have hs : finSumFinEquiv.symm i = .inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [zeroTestWord, Function.update_of_ne hne, Function.comp_apply, hs, weightBatchXor,
      Sum.elim_inl]
  · have him : i.val = m := by omega
    have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
    subst hieq
    have hs : (finSumFinEquiv (m := m) (n := 1)).symm ⟨m, Nat.lt_succ_self m⟩ = .inr ⟨0, Nat.zero_lt_one⟩ := by
      apply (finSumFinEquiv (m := m) (n := 1)).injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]
    simp only [zeroTestWord, Function.update_self, Function.comp_apply, hs, weightBatchXor,
      Sum.elim_inr]
    congr 1
    have hiff : (∀ j : Fin m, (v ∘ finSumFinEquiv.symm) ⟨j.val, by omega⟩ = false) ↔
        Exact.WeightProbe.weight (v ∘ Sum.inl) = 0 := by
      rw [Exact.WeightProbe.weight, Finset.sum_eq_zero_iff]
      constructor <;> intro h j
      · intro _
        have hj := h j
        have hsj : (finSumFinEquiv (m := m) (n := 1)).symm ⟨j.val, by omega⟩ = .inl j := by
          apply (finSumFinEquiv (m := m) (n := 1)).injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
        simp only [Function.comp_apply, hsj] at hj
        simp [hj]
      · have hj := h j (Finset.mem_univ j)
        have hsj : (finSumFinEquiv (m := m) (n := 1)).symm ⟨j.val, by omega⟩ = .inl j := by
          apply (finSumFinEquiv (m := m) (n := 1)).injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
        simp only [Function.comp_apply, hsj]
        cases hv : v (.inl j)
        · rfl
        · simp [hv] at hj
    exact decide_eq_decide.mpr hiff

/-- Universal catalytic bank wrapper: brackets `onlineM` with `S` parallel copies of `bankM`
(preparing `cosetBankKet u_c` on `[dataW, dataW + S * cosetBankWidth u_c)`) and `S` parallel copies
of `InversePaddedNative.emit bankM` (unpreparing them back to `|0⟩`).
Depth: `depth(onlineM) + 5 * depth(bankM)`. -/
@[no_expose] def wrapCatalyticBanks (u_cQ S_Q dataWQ : Query)
    (bankM onlineM : Transducer) : Transducer :=
  let u_c := constQ u_cQ
  let S := constQ S_Q
  let dataW := constQ dataWQ
  let K_c := clog2SuccQ u_c
  let bankW := mulQ (mulQ K_c (addQ u_c (smallQuery 1))) K_c
  let W_on := constQ (declaredCircuitWidth onlineM)
  let W_bank := constQ (declaredCircuitWidth bankM)
  let bankWork := subQ W_bank bankW
  let W_tot := addQ W_on (mulQ S bankWork)
  let port (s j : Query) : Query :=
    chooseLtQ j bankW
      (addQ dataW (addQ (mulQ s bankW) j))
      (addQ W_on (addQ (mulQ s bankWork) (subQ j bankW)))
  let bankInv := InversePaddedNative.emit bankM (declaredCircuitWidth bankM)
  let tPrep := replicateCircuit S bankM W_tot port
  let tMid := padCircuitWidth onlineM W_tot
  let tUnprep := replicateCircuit S bankInv W_tot port
  serialGen tPrep (serialGen tMid tUnprep)

theorem wrapCatalyticBanks_read (u_cQ S_Q dataWQ : Query) (bankM onlineM : Transducer) (t : Input)
    {u_c S dataW W_bank W_on : ℕ}
    (hbank_fit : cosetBankWidth u_c ≤ W_bank)
    (hlog_fit : dataW + S * cosetBankWidth u_c ≤ W_on)
    (pBank : Program (Fin W_bank)) (pOn : Program (Fin W_on))
    (hu_c : u_cQ.eval t 0 = u_c) (hS : S_Q.eval t 0 = S) (hdataW : dataWQ.eval t 0 = dataW)
    (hBank_read : read (bankM.output t).toList = some ⟨W_bank, pBank⟩)
    (hBank_act : run pBank (basis fun _ => false) = cleanPrefix hbank_fit (cosetBankKet u_c))
    (hOn_read : read (onlineM.output t).toList = some ⟨W_on, pOn⟩) :
    let W_tot := W_on + S * (W_bank - cosetBankWidth u_c)
    ∃ p : Program (Fin W_tot),
      read ((wrapCatalyticBanks u_cQ S_Q dataWQ bankM onlineM).output t).toList = some ⟨W_tot, p⟩ ∧
      depth p = depth pOn + 5 * depth pBank ∧
      ((wrapCatalyticBanks u_cQ S_Q dataWQ bankM onlineM).output t).length ≤
        2 * (W_tot + 2) + (onlineM.output t).length + W_tot + 1 +
        (S + 1) * ((bankM.output t).length + 1) * (W_tot + (bankM.output t).length + 1) +
        (S + 1) * (16 * ((bankM.output t).length + 1) + 1) *
          (W_tot + 16 * ((bankM.output t).length + 1) + 1) ∧
      ∀ (φ φ' : Ket (Fin dataW)),
        run pOn (catalyticInputKet u_c S dataW W_on hlog_fit φ) =
          catalyticInputKet u_c S dataW W_on hlog_fit φ' →
        run p (cleanPrefix (show dataW ≤ W_tot by omega) φ) =
          cleanPrefix (show dataW ≤ W_tot by omega) φ' := by
  intro W_tot
  let bankW := cosetBankWidth u_c
  let bankWork := W_bank - bankW
  have hbankW_eq : bankW = cosetBankWidth u_c := rfl
  have hSbw : S * bankW = S * cosetBankWidth u_c := rfl
  have hbankWork_eq : bankWork = W_bank - bankW := rfl
  have hWtot_eq : W_tot = W_on + S * bankWork := rfl
  have hlog_fit' : dataW + S * bankW ≤ W_on := hlog_fit
  have hbank_fit' : bankW ≤ W_bank := hbank_fit
  have hWtot_ge_on : W_on ≤ W_tot := by omega
  have hWtot_ge_data : dataW ≤ W_tot := by omega
  obtain ⟨clBank, hbytesBank, _⟩ := decodedWidthSource bankM t pBank hBank_read
  have hWbank : (declaredCircuitWidth bankM).eval t 0 = W_bank :=
    declaredCircuitWidth_coded bankM t ⟨W_bank, clBank⟩ hbytesBank 0
  obtain ⟨clOn, hbytesOn, _⟩ := decodedWidthSource onlineM t pOn hOn_read
  have hWon : (declaredCircuitWidth onlineM).eval t 0 = W_on :=
    declaredCircuitWidth_coded onlineM t ⟨W_on, clOn⟩ hbytesOn 0
  let u_c' := constQ u_cQ
  let S' := constQ S_Q
  let dataW' := constQ dataWQ
  let K_c' := clog2SuccQ u_c'
  let bankW' := mulQ (mulQ K_c' (addQ u_c' (smallQuery 1))) K_c'
  let W_on' := constQ (declaredCircuitWidth onlineM)
  let W_bank' := constQ (declaredCircuitWidth bankM)
  let bankWork' := subQ W_bank' bankW'
  let W_tot' := addQ W_on' (mulQ S' bankWork')
  let portQ (s j : Query) : Query :=
    chooseLtQ j bankW'
      (addQ dataW' (addQ (mulQ s bankW') j))
      (addQ W_on' (addQ (mulQ s bankWork') (subQ j bankW')))
  let bankInv := InversePaddedNative.emit bankM (declaredCircuitWidth bankM)
  have hQ_eval (i : ℕ) :
      u_c'.eval t i = u_c ∧ S'.eval t i = S ∧ dataW'.eval t i = dataW ∧
      bankW'.eval t i = bankW ∧ W_on'.eval t i = W_on ∧ W_bank'.eval t i = W_bank ∧
      bankWork'.eval t i = bankWork ∧ W_tot'.eval t i = W_tot := by
    have hu : u_c'.eval t i = u_c := by rw [constQ_eval, hu_c]
    have hK : K_c'.eval t i = Nat.clog 2 (u_c + 1) := by rw [clog2SuccQ_eval, constQ_eval, hu_c]
    have hSe : S'.eval t i = S := by rw [constQ_eval, hS]
    have hDe : dataW'.eval t i = dataW := by rw [constQ_eval, hdataW]
    have hOe : W_on'.eval t i = W_on := by rw [constQ_eval, hWon]
    have hBe : W_bank'.eval t i = W_bank := by rw [constQ_eval, hWbank]
    have hBWe : bankW'.eval t i = bankW := by
      simp only [bankW', mulQ_eval, addQ_eval, smallQuery_eval, hK, hu]; rfl
    have hBWke : bankWork'.eval t i = bankWork := by
      simp only [bankWork', subQ_eval, hBe, hBWe]; rfl
    have hWte : W_tot'.eval t i = W_tot := by
      simp only [W_tot', addQ_eval, mulQ_eval, hOe, hSe, hBWke]; rfl
    exact ⟨hu, hSe, hDe, hBWe, hOe, hBe, hBWke, hWte⟩
  let addr (s j : ℕ) : ℕ :=
    if j < bankW then dataW + (s * bankW + j)
    else W_on + (s * bankWork + (j - bankW))
  have haddr_lt (s : Fin S) (j : Fin W_bank) : addr s.val j.val < W_tot := by
    dsimp [addr]
    split_ifs with h1
    · have hs : (s.val + 1) * bankW ≤ S * bankW := Nat.mul_le_mul_right bankW s.isLt
      rw [Nat.add_mul, Nat.one_mul] at hs; omega
    · have hs : (s.val + 1) * bankWork ≤ S * bankWork := Nat.mul_le_mul_right bankWork s.isLt
      have hj : j.val < W_bank := j.isLt
      rw [Nat.add_mul, Nat.one_mul] at hs; omega
  have haddr_inj (s₁ s₂ : Fin S) (j₁ j₂ : Fin W_bank) (heq : addr s₁.val j₁.val = addr s₂.val j₂.val) :
      s₁ = s₂ ∧ j₁ = j₂ := by
    by_cases h1 : j₁.val < bankW
    · have hb1 : dataW + s₁.val * bankW ≤ addr s₁.val j₁.val ∧
          addr s₁.val j₁.val < dataW + (s₁.val + 1) * bankW ∧ addr s₁.val j₁.val < W_on := by
        have hs : (s₁.val + 1) * bankW ≤ S * bankW := Nat.mul_le_mul_right bankW s₁.isLt
        dsimp [addr]; rw [ite_eq_left h1]; rw [Nat.add_mul, Nat.one_mul] at hs ⊢; omega
      by_cases h2 : j₂.val < bankW
      · have hb2 : dataW + s₂.val * bankW ≤ addr s₂.val j₂.val ∧
            addr s₂.val j₂.val < dataW + (s₂.val + 1) * bankW := by
          dsimp [addr]; rw [ite_eq_left h2]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hs : s₁ = s₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · have : (s₁.val + 1) * bankW ≤ s₂.val * bankW := Nat.mul_le_mul_right bankW hlt; omega
          · have : (s₂.val + 1) * bankW ≤ s₁.val * bankW := Nat.mul_le_mul_right bankW hgt; omega
        subst hs
        dsimp [addr] at heq; rw [ite_eq_left h1, ite_eq_left h2] at heq
        exact ⟨rfl, Fin.ext (by omega)⟩
      · have hs : (s₁.val + 1) * bankW ≤ S * bankW := Nat.mul_le_mul_right bankW s₁.isLt
        rw [Nat.add_mul, Nat.one_mul] at hs
        dsimp [addr] at heq; rw [ite_eq_left h1, ite_eq_right h2] at heq; omega
    · by_cases h2 : j₂.val < bankW
      · have hs : (s₂.val + 1) * bankW ≤ S * bankW := Nat.mul_le_mul_right bankW s₂.isLt
        dsimp [addr] at heq; rw [ite_eq_right h1, ite_eq_left h2] at heq
        rw [Nat.add_mul, Nat.one_mul] at hs; omega
      · have hb1 : W_on + s₁.val * bankWork ≤ addr s₁.val j₁.val ∧
            addr s₁.val j₁.val < W_on + (s₁.val + 1) * bankWork := by
          have hj := j₁.isLt; dsimp [addr]; rw [ite_eq_right h1]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hb2 : W_on + s₂.val * bankWork ≤ addr s₂.val j₂.val ∧
            addr s₂.val j₂.val < W_on + (s₂.val + 1) * bankWork := by
          have hj := j₂.isLt; dsimp [addr]; rw [ite_eq_right h2]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hs : s₁ = s₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · have : (s₁.val + 1) * bankWork ≤ s₂.val * bankWork := Nat.mul_le_mul_right bankWork hlt; omega
          · have : (s₂.val + 1) * bankWork ≤ s₁.val * bankWork := Nat.mul_le_mul_right bankWork hgt; omega
        subst hs
        dsimp [addr] at heq; rw [ite_eq_right h1, ite_eq_right h2] at heq
        exact ⟨rfl, Fin.ext (by omega)⟩
  let e : Fin S → (Fin W_bank ↪ Fin W_tot) := fun s =>
    ⟨fun j => ⟨addr s.val j.val, haddr_lt s j⟩,
     fun j₁ j₂ h => (haddr_inj s s j₁ j₂ (congrArg Fin.val h)).2⟩
  have he_disj : ∀ s₁ s₂ : Fin S, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b :=
    fun s₁ s₂ hne a b heq => hne (haddr_inj s₁ s₂ a b (congrArg Fin.val heq)).1
  have hport_eval : ∀ (sQ jQ : Query) (i : ℕ), sQ.eval t i < S →
      (portQ sQ jQ).eval t i = addr (sQ.eval t i) (jQ.eval t i) := by
    intro sQ jQ i _
    have hq := hQ_eval i
    simp only [portQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, hq.2.2.1, hq.2.2.2.1,
      hq.2.2.2.2.1, hq.2.2.2.2.2.2.1]
    rfl
  -- Read & length of `tPrep`, `tMid`, `tUnprep`
  have ⟨hPrep_read, hPrep_len⟩ := replicateCircuit_read_of_read S' bankM W_tot' portQ t addr pBank e
    he_disj hBank_read (hQ_eval 0).2.1 (hQ_eval 0).2.2.2.2.2.2.2 hport_eval (fun _ _ => rfl)
  have ⟨hMid_read, hMid_len⟩ := padCircuitWidth_read_and_length onlineM W_tot' t pOn hWtot_ge_on
    hOn_read (hQ_eval 0).2.2.2.2.2.2.2
  have hBankInv_read : read (bankInv.output t).toList = some ⟨W_bank, InversePaddedNative.program pBank⟩ :=
    InversePaddedNative.emit_read_of_read bankM t pBank hBank_read
  have hBankInv_len : (bankInv.output t).length ≤ 16 * ((bankM.output t).length + 1) :=
    inverseEmit_bits_length_le bankM t pBank hBank_read
  have ⟨hUnprep_read, hUnprep_len0⟩ := replicateCircuit_read_of_read S' bankInv W_tot' portQ t addr
    (InversePaddedNative.program pBank) e he_disj hBankInv_read (hQ_eval 0).2.1
    (hQ_eval 0).2.2.2.2.2.2.2 hport_eval (fun _ _ => rfl)
  have hUnprep_len :
      ((replicateCircuit S' bankInv W_tot' portQ).output t).length ≤
        W_tot + 2 + (S + 1) * (16 * ((bankM.output t).length + 1) + 1) *
          (W_tot + 16 * ((bankM.output t).length + 1) + 1) := by
    have hmul : (S + 1) * ((bankInv.output t).length + 1) * (W_tot + (bankInv.output t).length + 1) ≤
        (S + 1) * (16 * ((bankM.output t).length + 1) + 1) *
          (W_tot + 16 * ((bankM.output t).length + 1) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (S + 1) (by omega)) (by omega)
    omega
  let pPrep := repProgram e he_disj pBank
  let pMid := pOn.map (Layer.rename (Fin.castLEEmb hWtot_ge_on))
  let pUnprep := repProgram e he_disj (InversePaddedNative.program pBank)
  let p := pPrep ++ (pMid ++ pUnprep)
  have hRead_p : read ((wrapCatalyticBanks u_cQ S_Q dataWQ bankM onlineM).output t).toList =
      some ⟨W_tot, p⟩ :=
    serialGen_read _ _ t W_tot _ _ hPrep_read (serialGen_read _ _ t W_tot _ _ hMid_read hUnprep_read)
  have hp_dep : depth p = depth pOn + 5 * depth pBank := by
    have hd_app : ∀ (a b : Program (Fin W_tot)), depth (a ++ b) = depth a + depth b :=
      fun _ _ => List.length_append
    have d1 : depth pPrep = depth pBank := repProgram_depth e he_disj pBank
    have d2 : depth pMid = depth pOn := by simp [pMid, depth]
    have d3 : depth pUnprep = 4 * depth pBank := by
      rw [show pUnprep = repProgram e he_disj (InversePaddedNative.program pBank) from rfl,
        repProgram_depth, InversePaddedNative.program_depth]
    rw [show p = pPrep ++ (pMid ++ pUnprep) from rfl, hd_app, hd_app, d1, d2, d3]
    omega
  have hp_len :
      ((wrapCatalyticBanks u_cQ S_Q dataWQ bankM onlineM).output t).length ≤
        2 * (W_tot + 2) + (onlineM.output t).length + W_tot + 1 +
        (S + 1) * ((bankM.output t).length + 1) * (W_tot + (bankM.output t).length + 1) +
        (S + 1) * (16 * ((bankM.output t).length + 1) + 1) *
          (W_tot + 16 * ((bankM.output t).length + 1) + 1) := by
    have l1 := serialGen_bits_length_le _ _ t _ _ hMid_read hUnprep_read
    have l2 := serialGen_bits_length_le _ _ t _ _ hPrep_read
      (serialGen_read _ _ t W_tot _ _ hMid_read hUnprep_read)
    change ((serialGen (replicateCircuit S' bankM W_tot' portQ)
      (serialGen (padCircuitWidth onlineM W_tot') (replicateCircuit S' bankInv W_tot' portQ))).output t).length ≤ _
    omega
  refine ⟨p, hRead_p, hp_dep, hp_len, fun φ φ' hOn_act => ?_⟩
  -- Key identity: `run_repProgram_cleanPrefix_prep` turns `cleanPrefix hWtot_ge_data χ` into `catalyticInputKet`!
  have hzeroIn (χ : Ket (Fin dataW)) :
      ∀ x : Fin W_tot → Bool, (∃ (s : Fin S) (j : Fin W_bank), x (e s j) = true) →
        cleanPrefix hWtot_ge_data χ x = 0 := by
    intro x ⟨s, j, hxt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
    have hge : dataW ≤ (e s j).val := by
      dsimp [e, addr]; split_ifs <;> omega
    have hno : ¬ ∀ q : Fin W_tot, dataW ≤ q.val → x q = false := by
      intro h; have := h (e s j) hge; rw [hxt] at this; cases this
    rw [ite_eq_right (fun h => hno ((writePrefixClean_iff hWtot_ge_data x).mp h))]
  have hprep_eq (χ : Ket (Fin dataW)) :
      (fun x : Fin W_tot → Bool =>
        (∏ s : Fin S, cleanPrefix hbank_fit (cosetBankKet u_c) (x ∘ e s)) *
          cleanPrefix hWtot_ge_data χ
            (fun q => if ∃ s : Fin S, q ∈ Set.range (e s) then false else x q)) =
      catalyticInputKet u_c S dataW W_tot (hlog_fit.trans hWtot_ge_on) χ := by
    funext x
    by_cases hclean : ∀ q : Fin W_tot, dataW + S * cosetBankWidth u_c ≤ q.val → x q = false
    · -- All wires `≥ dataW + S * bankW` are 0: every `e s` has clean scratch, and the masked `x` is clean on `[dataW, W_tot)`.
      have hbank_clean (s : Fin S) :
          cleanPrefix hbank_fit (cosetBankKet u_c) (x ∘ e s) =
            cosetBankKet u_c (fun j : Fin (cosetBankWidth u_c) =>
              x ⟨dataW + s.val * cosetBankWidth u_c + j.val, by
                have hs : (s.val + 1) * cosetBankWidth u_c ≤ S * cosetBankWidth u_c :=
                  Nat.mul_le_mul_right (cosetBankWidth u_c) s.isLt
                have hj : j.val < cosetBankWidth u_c := j.isLt
                rw [Nat.add_mul, Nat.one_mul] at hs; omega⟩) := by
        simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
        have hw0 : ∀ j : Fin W_bank, cosetBankWidth u_c ≤ j.val → x (e s j) = false := by
          intro j hj
          have hge : dataW + S * cosetBankWidth u_c ≤ (e s j).val := by
            dsimp [e, addr]; rw [ite_eq_right (by omega)]; omega
          exact hclean (e s j) hge
        rw [ite_eq_left ((writePrefixClean_iff hbank_fit (fun j => x (e s j))).mpr hw0)]
        apply congrArg (cosetBankKet u_c); funext j
        apply congrArg x; apply Fin.ext
        dsimp [e, addr]
        rw [ite_eq_left (show j.val < bankW from j.isLt)]
        dsimp only [bankW]; omega
      have hmask_clean :
          cleanPrefix hWtot_ge_data χ
            (fun q => if ∃ s : Fin S, q ∈ Set.range (e s) then false else x q) =
          χ (fun i : Fin dataW => x ⟨i.val, i.isLt.trans_le hWtot_ge_data⟩) := by
        simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
        have hm0 : ∀ q : Fin W_tot, dataW ≤ q.val →
            (if ∃ s : Fin S, q ∈ Set.range (e s) then false else x q) = false := by
          intro q hq
          by_cases hq_bank : q.val < dataW + S * bankW
          · have hbank_pos : 0 < bankW := by
              by_contra h0; have hb0 : bankW = 0 := by omega
              rw [hb0, Nat.mul_zero, Nat.add_zero] at hq_bank; omega
            let s : Fin S := ⟨(q.val - dataW) / bankW, (Nat.div_lt_iff_lt_mul hbank_pos).mpr (by omega)⟩
            let j : Fin W_bank := ⟨(q.val - dataW) % bankW, (Nat.mod_lt _ hbank_pos).trans_le hbank_fit'⟩
            have hmem : ∃ s' : Fin S, q ∈ Set.range (e s') :=
              ⟨s, j, Fin.ext (by
                dsimp [e, addr, s, j]
                rw [ite_eq_left (Nat.mod_lt _ hbank_pos)]
                have hdm := Nat.div_add_mod' (q.val - dataW) bankW
                omega)⟩
            rw [ite_eq_left hmem]
          · split_ifs
            · rfl
            · exact hclean q (by omega)
        rw [ite_eq_left ((writePrefixClean_iff hWtot_ge_data
          (fun q => if ∃ s : Fin S, q ∈ Set.range (e s) then false else x q)).mpr hm0)]
        apply congrArg χ; funext i
        have hval := writePrefixLayout_left_val dataW W_tot hWtot_ge_data i
        have hno : ¬ ∃ s : Fin S, writePrefixLayout dataW W_tot hWtot_ge_data (.inl i) ∈ Set.range (e s) := by
          rintro ⟨s, j, heq⟩
          have hv := congrArg Fin.val heq
          rw [hval] at hv
          dsimp [e, addr] at hv
          split_ifs at hv <;> omega
        dsimp only [Function.comp_apply]
        rw [ite_eq_right hno]
        exact congrArg x (Fin.ext hval)
      rw [hmask_clean, Finset.prod_congr rfl (fun s _ => hbank_clean s)]
      unfold catalyticInputKet
      rw [ite_eq_left hclean]
      ring
    · -- Some wire `q ≥ dataW + S * bankW` is `true`!
      unfold catalyticInputKet
      rw [ite_eq_right hclean]
      have hex : ∃ q : Fin W_tot, dataW + S * cosetBankWidth u_c ≤ q.val ∧ x q = true := by
        by_contra hall; apply hclean; intro q hq
        cases hxq : x q
        · rfl
        · exact (hall ⟨q, hq, hxq⟩).elim
      obtain ⟨q, hq_ge, hxq⟩ := hex
      by_cases hq_on : q.val < W_on
      · -- `q ∈ [dataW + S * bankW, W_on)`: not in any `Set.range (e s)`, so `cleanPrefix hWtot_ge_data` vanishes!
        have hno : ¬ ∃ s : Fin S, q ∈ Set.range (e s) := by
          rintro ⟨s, j, heq⟩
          have hv := congrArg Fin.val heq
          dsimp [e, addr] at hv
          split_ifs at hv with hj
          · have hs : (s.val + 1) * bankW ≤ S * bankW := Nat.mul_le_mul_right bankW s.isLt
            rw [Nat.add_mul, Nat.one_mul] at hs; omega
          · omega
        have hcp0 : cleanPrefix hWtot_ge_data χ
            (fun q' => if ∃ s : Fin S, q' ∈ Set.range (e s) then false else x q') = 0 := by
          simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
          have hnot_c : ¬ ∀ q' : Fin W_tot, dataW ≤ q'.val →
              (if ∃ s : Fin S, q' ∈ Set.range (e s) then false else x q') = false := by
            intro h; have h0 := h q (by omega); rw [ite_eq_right hno, hxq] at h0; cases h0
          rw [ite_eq_right (fun h => hnot_c ((writePrefixClean_iff hWtot_ge_data
            (fun q' => if ∃ s : Fin S, q' ∈ Set.range (e s) then false else x q')).mp h))]
        rw [hcp0, mul_zero]
      · -- `q ∈ [W_on, W_tot)`: lies in `e s j` with `j ≥ bankW`, so factor `s` vanishes!
        have hbw_pos : 0 < bankWork := by
          by_contra h0; have hbw0 : bankWork = 0 := by omega
          have hqlt : q.val < W_on + S * bankWork := q.isLt
          rw [hbw0, Nat.mul_zero, Nat.add_zero] at hqlt; omega
        have hq_sub : q.val - W_on < S * bankWork := by have := q.isLt; omega
        let s : Fin S := ⟨(q.val - W_on) / bankWork, (Nat.div_lt_iff_lt_mul hbw_pos).mpr hq_sub⟩
        let j : Fin W_bank := ⟨bankW + (q.val - W_on) % bankWork, by have := Nat.mod_lt (q.val - W_on) hbw_pos; omega⟩
        have heq_q : e s j = q := by
          apply Fin.ext; dsimp [e, addr, s, j]
          rw [ite_eq_right (by omega : ¬ bankW + (q.val - W_on) % bankWork < bankW)]
          have hdm := Nat.div_add_mod' (q.val - W_on) bankWork
          omega
        have hprod0 : (∏ s' : Fin S, cleanPrefix hbank_fit (cosetBankKet u_c) (x ∘ e s')) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ s)
          simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
          have hnot : ¬ ∀ j' : Fin W_bank, cosetBankWidth u_c ≤ j'.val → x (e s j') = false := by
            intro h; have h0 := h j (by dsimp [j]; omega); rw [heq_q, hxq] at h0; cases h0
          rw [ite_eq_right (fun h => hnot ((writePrefixClean_iff hbank_fit (fun j => x (e s j))).mp h))]
        rw [hprod0, zero_mul]
  simp only [p, run_append]
  rw [run_repProgram_cleanPrefix_prep hbank_fit e he_disj pBank (cosetBankKet u_c) hBank_act _ (hzeroIn φ),
    hprep_eq φ, ← catalyticInputKet_cleanPrefix hlog_fit hWtot_ge_on φ,
    run_pad_cleanPrefix hWtot_ge_on pOn, hOn_act,
    catalyticInputKet_cleanPrefix hlog_fit hWtot_ge_on φ', ← hprep_eq φ',
    run_repProgram_cleanPrefix_unprep hbank_fit e he_disj pBank (cosetBankKet u_c) hBank_act _ (hzeroIn φ')]

end DepthReduction.Uniform.ArithmeticUniform
