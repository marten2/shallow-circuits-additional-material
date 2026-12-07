module

public import DepthReduction.Uniform.ArithmeticUniformInPlace
public import DepthReduction.Uniform.ShorCarryLookaheadJoin
public import DepthReduction.Uniform.ShorCarryLookaheadFlags
public import DepthReduction.Uniform.ShorCarryLookaheadLocalAction
public import DepthReduction.Uniform.ShorCarryLookaheadReadoutAction

/-! # Constant-Depth Carry-Lookahead XOR Adder from a Single `(w + 1)`-Bit Zero Test

Wraps `ShorCarryLookahead.{emitFlags, emitFactors, emitAddReadout}` around `w * w` parallel
copies of a supplied clean `(w + 1)`-bit all-zero XOR test `ztW1` to produce a clean `w`-bit
modular XOR adder (`adderWord w`) in depth `≤ 2 * depth(ztW1) + 54` with literal phase `+1`
and zero extra circularity.

Serves Tag 2 (`Add(w)`) in the 3-tag contracting system.
-/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ShorWideCorrectionTape (blankLength)
open ShorCarryLookahead
  (joinWidth termBase factorWidth inputWidth readoutWidth
   joinedFlagPorts factorPorts readoutPorts
   flagProgram flagMove flagMove_at flagChart flagChart_value flagSiteMove flagProgram_basis
   flagProgram_depth flagClockCount
   factorProgram factorProgram_action factorProgram_all factorOrigin factorChart factorAddress
   factorAddress_lt factorVal
   addReadoutProgram addReadoutProgram_action addReadoutWord addReadoutProgram_depth
   addReadoutCode addReadoutCode_decode
   readoutChart readoutWord readout_sum_bit readoutAddress
   emitFlags emitFlags_output emitFactors emitFactors_output
   emitAddReadout emitAddReadout_output)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Lifting `flagProgram_basis` to arbitrary kets & involution lemmas -/

private theorem flagSiteMove_involutive : Function.Involutive flagSiteMove := by
  intro x; funext k
  fin_cases k <;> simp [flagSiteMove, Bool.xor_assoc]

private theorem flagMove_involutive (n : ℕ) : Function.Involutive (flagMove n) := by
  intro x; funext q
  obtain ⟨⟨j, k⟩, rfl⟩ := (flagChart n).surjective q
  rw [flagMove_at]
  have hslice : (fun m : Fin 5 => flagMove n x (flagChart n (j, m))) =
      flagSiteMove (fun m : Fin 5 => x (flagChart n (j, m))) :=
    funext fun m => flagMove_at n x j m
  rw [hslice, flagSiteMove_involutive]

private theorem flagProgram_action (n : ℕ) (ψ : Ket (Fin (5 * n))) :
    run (flagProgram n) ψ = ψ ∘ flagMove n := by
  classical
  have hsum : ψ = ∑ x, ψ x • basis x := by
    funext y; simp [basis, Finset.sum_apply, mul_ite]
  funext y
  change run (flagProgram n) ψ y = ψ (flagMove n y)
  rw [← linearRun_apply]
  conv_lhs => rw [hsum, map_sum]
  simp only [Finset.sum_apply, map_smul, linearRun_apply, flagProgram_basis, Pi.smul_apply, smul_eq_mul]
  have hcomm (x : Fin (5 * n) → Bool) : y = flagMove n x ↔ flagMove n y = x :=
    ⟨fun h => by rw [h, flagMove_involutive], fun h => by rw [← h, flagMove_involutive]⟩
  simp [basis, hcomm, mul_ite]

/-- Basis permutation of `factorProgram n` on `Fin (inputWidth n + factorWidth n)`. -/
private def factorCopyWord (n : ℕ) (x : Fin (inputWidth n + factorWidth n) → Bool) :
    Fin (inputWidth n + factorWidth n) → Bool :=
  fun q => Scatter.copyWord (factorOrigin n) (x ∘ finSumFinEquiv) (finSumFinEquiv.symm q)

private theorem factorCopyWord_involutive (n : ℕ) : Function.Involutive (factorCopyWord n) := by
  intro x; funext q
  unfold factorCopyWord
  have hcomp : (fun p => Scatter.copyWord (factorOrigin n) (x ∘ finSumFinEquiv)
      (finSumFinEquiv.symm (finSumFinEquiv p))) = Scatter.copyWord (factorOrigin n) (x ∘ finSumFinEquiv) := by
    funext p; rw [Equiv.symm_apply_apply]
  rw [show (fun q => Scatter.copyWord (factorOrigin n) (x ∘ finSumFinEquiv) (finSumFinEquiv.symm q)) ∘
      finSumFinEquiv = Scatter.copyWord (factorOrigin n) (x ∘ finSumFinEquiv) from hcomp]
  have hq_eq : finSumFinEquiv (finSumFinEquiv.symm q) = q := Equiv.apply_symm_apply _ _
  rcases h : finSumFinEquiv.symm q with a | b
  · rw [h] at hq_eq
    simp only [Scatter.copyWord, Sum.elim_inl, Function.comp_apply]
    exact congrArg x hq_eq
  · rw [h] at hq_eq
    cases hsrc : factorOrigin n b with
    | none =>
      simp only [Scatter.copyWord, Sum.elim_inr, Sum.elim_inl, hsrc, Option.map_none,
        Option.getD_none, Function.comp_apply, Bool.xor_false]
      exact congrArg x hq_eq
    | some a =>
      simp only [Scatter.copyWord, Sum.elim_inr, Sum.elim_inl, hsrc, Option.map_some,
        Option.getD_some, Function.comp_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact congrArg x hq_eq

private theorem factorProgram_action_fin (n : ℕ) (ψ : Ket (Fin (inputWidth n + factorWidth n))) :
    run (factorProgram n) ψ = ψ ∘ factorCopyWord n := by
  have hrel : ψ = relabel finSumFinEquiv (relabel finSumFinEquiv.symm ψ) := by
    funext x; simp only [relabel]
    exact congrArg ψ (funext fun q => congrArg x (Equiv.apply_symm_apply finSumFinEquiv q).symm)
  conv_lhs => rw [hrel]
  rw [factorProgram_action]
  funext x
  simp [relabel, Function.comp_def]; rfl

/-! ## Section 2: Width, fixed-degree constant, and transducer `emitCarryLookaheadFromZT` -/

/-- Total width of the carry-lookahead adder built from a `(w + 1)`-bit zero test of width `W_zt`. -/
def carryJoinWidth (w W_zt : ℕ) : ℕ :=
  joinWidth w (w * w * (W_zt - (w + 2)))

theorem carryJoinWidth_ge (w W_zt : ℕ) : 3 * w ≤ carryJoinWidth w W_zt := by
  unfold carryJoinWidth joinWidth termBase; omega

/-- Fixed polynomial degree dominating `emitFlags`, `emitFactors`, and `emitAddReadout`. -/
def carryFixedDeg : ℕ :=
  max emitFlags.lengthQuery.outputDegree
    (max emitFactors.lengthQuery.outputDegree emitAddReadout.lengthQuery.outputDegree)

/-- Build a clean `w`-bit modular XOR adder (`adderWord w`) from a clean `(w + 1)`-bit all-zero
XOR test `ztW1` in depth `≤ 2 * depth(ztW1) + 54`. -/
@[no_expose] def emitCarryLookaheadFromZT (wQ : Query) (ztW1 : Transducer) : Transducer :=
  let w := constQ wQ
  let w2 := mulQ w w
  let w1 := addQ w (smallQuery 1)
  let w2_w1 := mulQ w2 w1
  let W_zt := constQ (declaredCircuitWidth ztW1)
  let ztWork := subQ W_zt (addQ w (smallQuery 2))
  let termB := addQ (addQ (mulQ (smallQuery 5) w) (smallQuery 2)) w2_w1
  let scratchB := addQ termB w2
  let W := addQ scratchB (mulQ w2 ztWork)
  let blankW := blankLength w
  let tFlags := routeCircuit (emitFlags.comp blankW) W (clampWireQ W id)
  let tPad := emitMaskXIndexed W (smallQuery 1)
    (fun _ => addQ (mulQ (smallQuery 5) w) (smallQuery 1)) (fun _ => smallQuery 1)
  let tFactors := routeCircuit (emitFactors.comp blankW) W
    (clampWireQ W (fun q => addQ (mulQ (smallQuery 3) w) q))
  let tMaskFac := emitMaskXIndexed W w2_w1
    (fun g => addQ (addQ (mulQ (smallQuery 5) w) (smallQuery 2)) g) (fun _ => smallQuery 1)
  let portZT (r j : Query) : Query :=
    chooseLtQ j w1 (addQ (addQ (mulQ (smallQuery 5) w) (smallQuery 2)) (addQ (mulQ r w1) j))
      (chooseEqQ j w1 (addQ termB r)
        (addQ scratchB (addQ (mulQ r ztWork) (subQ j (addQ w (smallQuery 2))))))
  let tRepZT := replicateCircuit w2 ztW1 W portZT
  let tConj := serialGen tMaskFac (serialGen tRepZT tMaskFac)
  let endTerms := addQ w w2
  let readoutAt (q : Query) : Query :=
    chooseLtQ q w (addQ (mulQ (smallQuery 4) w) q)
      (chooseLtQ q endTerms (addQ termB (subQ q w))
        (addQ (mulQ (smallQuery 2) w) (subQ q endTerms)))
  let tReadout := routeCircuit (emitAddReadout.comp blankW) W (clampWireQ W readoutAt)
  serialGen tFlags <|
  serialGen tPad <|
  serialGen tFactors <|
  serialGen tConj <|
  serialGen tReadout <|
  serialGen tConj <|
  serialGen tFactors <|
  serialGen tPad tFlags

/-! ## Section 3: Exact semantics, depth (`≤ 2 * depth pZT + 54`), and bit-length bound -/

theorem emitCarryLookaheadFromZT_read (wQ : Query) (ztW1 : Transducer) (t : Input)
    {w W_zt : ℕ} (fitsZT : w + 2 ≤ W_zt) (pZT : Program (Fin W_zt))
    (hw : wQ.eval t 0 = w)
    (hZT_read : read (ztW1.output t).toList = some ⟨W_zt, pZT⟩)
    (hZT_act : ∀ φ : Ket (Fin (w + 2)),
      run pZT (cleanPrefix fitsZT φ) = cleanPrefix fitsZT (φ ∘ zeroTestWord (w + 1))) :
    let W := carryJoinWidth w W_zt
    let Lf := (w + 2) ^ carryFixedDeg
    ∃ p : Program (Fin W),
      read ((emitCarryLookaheadFromZT wQ ztW1).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ 2 * depth pZT + 54 ∧
      ((emitCarryLookaheadFromZT wQ ztW1).output t).length ≤
        5 * (W + 2 + Lf * (W + Lf + 1)) +
        2 * (W + 2 + (w * w + 1) * ((ztW1.output t).length + 1) * (W + (ztW1.output t).length + 1)) +
        8 * (W + 4 + (W + 8)) +
        16 * (W + 4 + (w * w * (w + 1)) * (W + 8)) ∧
      ∀ φ : Ket (Fin (3 * w)),
        run p (cleanPrefix (carryJoinWidth_ge w W_zt) φ) =
          cleanPrefix (carryJoinWidth_ge w W_zt) (φ ∘ adderWord w) := by
  intro W Lf
  obtain ⟨clZT, hbytesZT, _⟩ := decodedWidthSource ztW1 t pZT hZT_read
  have hWzt : (declaredCircuitWidth ztW1).eval t 0 = W_zt :=
    declaredCircuitWidth_coded ztW1 t ⟨W_zt, clZT⟩ hbytesZT 0
  let ztWork := W_zt - (w + 2)
  let s := w * w * ztWork
  have hW_eq : W = joinWidth w s := rfl
  let w_Q := constQ wQ
  let w2_Q := mulQ w_Q w_Q
  let w1_Q := addQ w_Q (smallQuery 1)
  let w2_w1_Q := mulQ w2_Q w1_Q
  let W_zt_Q := constQ (declaredCircuitWidth ztW1)
  let ztWork_Q := subQ W_zt_Q (addQ w_Q (smallQuery 2))
  let termB_Q := addQ (addQ (mulQ (smallQuery 5) w_Q) (smallQuery 2)) w2_w1_Q
  let scratchB_Q := addQ termB_Q w2_Q
  let W_Q := addQ scratchB_Q (mulQ w2_Q ztWork_Q)
  let blankW := blankLength w_Q
  have hQ (i : ℕ) :
      w_Q.eval t i = w ∧ w2_Q.eval t i = w * w ∧ w1_Q.eval t i = w + 1 ∧
      w2_w1_Q.eval t i = factorWidth w ∧ ztWork_Q.eval t i = ztWork ∧
      termB_Q.eval t i = termBase w ∧ scratchB_Q.eval t i = termBase w + w * w ∧
      W_Q.eval t i = W := by
    have hw_i : w_Q.eval t i = w := by rw [show w_Q = constQ wQ from rfl, constQ_eval, hw]
    have hWzt_i : W_zt_Q.eval t i = W_zt := by
      rw [show W_zt_Q = constQ (declaredCircuitWidth ztW1) from rfl, constQ_eval, hWzt]
    refine ⟨hw_i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [w2_Q, w1_Q, w2_w1_Q, ztWork_Q, termB_Q, scratchB_Q, W_Q,
      addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hw_i, hWzt_i,
      factorWidth, termBase, W, carryJoinWidth, joinWidth, ztWork, s]
    all_goals rfl
  have hblank_len : (blankW.output t).length = w := (hQ 0).1
  -- Output length bounds for `emitFlags`, `emitFactors`, `emitAddReadout` on `blankW.output t`
  have hdeg_f : emitFlags.lengthQuery.outputDegree ≤ carryFixedDeg := le_max_left _ _
  have hdeg_fac : emitFactors.lengthQuery.outputDegree ≤ carryFixedDeg :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hdeg_rd : emitAddReadout.lengthQuery.outputDegree ≤ carryFixedDeg :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hLen_flags : ((emitFlags.comp blankW).output t).length ≤ Lf := by
    rw [Transducer.comp_output]
    have hlt := emitFlags.lengthQuery.eval_lt (blankW.output t) 0
    rw [hblank_len] at hlt
    exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hdeg_f)
  have hLen_factors : ((emitFactors.comp blankW).output t).length ≤ Lf := by
    rw [Transducer.comp_output]
    have hlt := emitFactors.lengthQuery.eval_lt (blankW.output t) 0
    rw [hblank_len] at hlt
    exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hdeg_fac)
  have hLen_readout : ((emitAddReadout.comp blankW).output t).length ≤ Lf := by
    rw [Transducer.comp_output]
    have hlt := emitAddReadout.lengthQuery.eval_lt (blankW.output t) 0
    rw [hblank_len] at hlt
    exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hdeg_rd)
  -- Read the 3 fixed CarryLookahead sub-transducers on `blankW.output t`
  have hFlags_raw : read ((emitFlags.comp blankW).output t).toList = some ⟨5 * w, flagProgram w⟩ := by
    rw [Transducer.comp_output, emitFlags_output, ShorCarryLookahead.flagCode_encode, hblank_len,
      Input.toList_ofList, read_encode_bits]
  have hFactors_raw : read ((emitFactors.comp blankW).output t).toList =
      some ⟨inputWidth w + factorWidth w, factorProgram w⟩ := by
    rw [Transducer.comp_output, emitFactors_output, hblank_len, Input.toList_ofList, read_encode_bits]
  have hReadout_raw : read ((emitAddReadout.comp blankW).output t).toList =
      some ⟨readoutWidth w, addReadoutProgram w⟩ := by
    rw [Transducer.comp_output, emitAddReadout_output, hblank_len, Input.toList_ofList, read_bits,
      addReadoutCode_decode]; rfl
  -- 1. `tFlags`
  let addrFlags (j : ℕ) : ℕ := if j < W then j else 0
  obtain ⟨hFlags_read, hFlags_len⟩ := routeCircuit_read_of_read (emitFlags.comp blankW) W_Q
    (clampWireQ W_Q id) t addrFlags (flagProgram w) (joinedFlagPorts w s) hFlags_raw
    (fun i => (hQ i).2.2.2.2.2.2.2)
    (fun q i => by simp [clampWireQ, chooseLtQ_eval, smallQuery_eval, (hQ i).2.2.2.2.2.2.2, addrFlags])
    (fun j => by
      have hlt : j.val < W := (joinedFlagPorts w s j).isLt
      simp [addrFlags, hlt, joinedFlagPorts])
    (fun j => by unfold addrFlags; split <;> omega)
  -- 2. `tPad`
  let padW_Q (_ : Query) : Query := addQ (mulQ (smallQuery 5) w_Q) (smallQuery 1)
  obtain ⟨pPad, hpPad_read, hpPad_dep, hpPad_len, hpPad_act⟩ :=
    emitMaskXIndexed_read W_Q (smallQuery 1) padW_Q (fun _ => smallQuery 1) t (m := 1)
      (fun _ => 5 * w + 1) (fun _ => true)
      (hQ 0).2.2.2.2.2.2.2 (smallQuery_eval 1 t 0)
      (fun _ i _ => by simp [padW_Q, addQ_eval, mulQ_eval, smallQuery_eval, (hQ i).1])
      (fun _ i _ => smallQuery_eval 1 t i)
      (fun _ _ => by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega)
      (fun j₁ j₂ h1 h2 _ => by omega)
  -- 3. `tFactors`
  let facMap_Q (q : Query) : Query := addQ (mulQ (smallQuery 3) w_Q) q
  let addrFac (j : ℕ) : ℕ := if 3 * w + j < W then 3 * w + j else 0
  obtain ⟨hFac_read, hFac_len⟩ := routeCircuit_read_of_read (emitFactors.comp blankW) W_Q
    (clampWireQ W_Q facMap_Q) t addrFac (factorProgram w) (factorPorts w s) hFactors_raw
    (fun i => (hQ i).2.2.2.2.2.2.2)
    (fun q i => by simp [clampWireQ, facMap_Q, chooseLtQ_eval, addQ_eval, mulQ_eval, smallQuery_eval,
      (hQ i).1, (hQ i).2.2.2.2.2.2.2, addrFac])
    (fun j => by
      have hlt : 3 * w + j.val < W := (factorPorts w s j).isLt
      simp [addrFac, hlt, factorPorts])
    (fun j => by unfold addrFac; split <;> omega)
  -- 4. `tMaskFac`
  let maskFacW_Q (g : Query) : Query := addQ (addQ (mulQ (smallQuery 5) w_Q) (smallQuery 2)) g
  obtain ⟨pMaskFac, hpMaskFac_read, hpMaskFac_dep, hpMaskFac_len, hpMaskFac_act⟩ :=
    emitMaskXIndexed_read W_Q w2_w1_Q maskFacW_Q (fun _ => smallQuery 1) t (m := factorWidth w)
      (fun g => 5 * w + 2 + g) (fun _ => true)
      (hQ 0).2.2.2.2.2.2.2 (hQ 0).2.2.2.1
      (fun gQ i _ => by simp [maskFacW_Q, addQ_eval, mulQ_eval, smallQuery_eval, (hQ i).1])
      (fun _ i _ => smallQuery_eval 1 t i)
      (fun g hg => by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega)
      (fun j₁ j₂ _ _ heq => by omega)
  -- 5. `tRepZT`
  let portZT_Q (r j : Query) : Query :=
    chooseLtQ j w1_Q (addQ (addQ (mulQ (smallQuery 5) w_Q) (smallQuery 2)) (addQ (mulQ r w1_Q) j))
      (chooseEqQ j w1_Q (addQ termB_Q r)
        (addQ scratchB_Q (addQ (mulQ r ztWork_Q) (subQ j (addQ w_Q (smallQuery 2))))))
  let addrZT (r j : ℕ) : ℕ :=
    if j < w + 1 then 5 * w + 2 + (r * (w + 1) + j)
    else if j = w + 1 then termBase w + r
    else termBase w + w * w + (r * ztWork + (j - (w + 2)))
  have haddrZT_lt (r : Fin (w * w)) (j : Fin W_zt) : addrZT r.val j.val < W := by
    have h1 : r.val * (w + 1) + (w + 1) ≤ w * w * (w + 1) := by
      have := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at this; exact this
    have h2 : r.val * ztWork + ztWork ≤ w * w * ztWork := by
      have := Nat.mul_le_mul_right ztWork r.isLt; rw [Nat.succ_mul] at this; exact this
    have hW_eq : W = termBase w + w * w + w * w * ztWork := rfl
    have htb_eq : termBase w = 5 * w + 2 + w * w * (w + 1) := rfl
    rw [hW_eq]
    unfold addrZT
    by_cases hlt : j.val < w + 1
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]
      by_cases heq : j.val = w + 1
      · rw [ite_eq_left heq]; have := r.isLt; omega
      · rw [ite_eq_right heq]; have := j.isLt; dsimp [ztWork] at h2 ⊢; omega
  let eZT (r : Fin (w * w)) : Fin W_zt ↪ Fin W :=
    ⟨fun j => ⟨addrZT r.val j.val, haddrZT_lt r j⟩, by
      intro a b hab
      have h : addrZT r.val a.val = addrZT r.val b.val := congrArg Fin.val hab
      have h1 : r.val * (w + 1) + (w + 1) ≤ w * w * (w + 1) := by
        have := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at this; exact this
      have htb_eq : termBase w = 5 * w + 2 + w * w * (w + 1) := rfl
      have hr : r.val < w * w := r.isLt
      unfold addrZT at h
      by_cases ha1 : a.val < w + 1
      · rw [ite_eq_left ha1] at h
        by_cases hb1 : b.val < w + 1
        · rw [ite_eq_left hb1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = w + 1
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h; omega
      · rw [ite_eq_right ha1] at h
        by_cases ha2 : a.val = w + 1
        · rw [ite_eq_left ha2] at h
          by_cases hb1 : b.val < w + 1
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b.val = w + 1
            · exact Fin.ext (by omega)
            · rw [ite_eq_right hb2] at h; omega
        · rw [ite_eq_right ha2] at h
          by_cases hb1 : b.val < w + 1
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b.val = w + 1
            · rw [ite_eq_left hb2] at h; omega
            · rw [ite_eq_right hb2] at h; exact Fin.ext (by omega)⟩
  have heZT_val (r : Fin (w * w)) (j : Fin W_zt) : (eZT r j).val = addrZT r.val j.val := rfl
  have heZT_disj : ∀ r₁ r₂ : Fin (w * w), r₁ ≠ r₂ → ∀ a b, eZT r₁ a ≠ eZT r₂ b := by
    intro r₁ r₂ hne a b hab
    have h : addrZT r₁.val a.val = addrZT r₂.val b.val := congrArg Fin.val hab
    have h1 : r₁.val * (w + 1) + (w + 1) ≤ w * w * (w + 1) := by
      have := Nat.mul_le_mul_right (w + 1) r₁.isLt; rw [Nat.succ_mul] at this; exact this
    have h2 : r₂.val * (w + 1) + (w + 1) ≤ w * w * (w + 1) := by
      have := Nat.mul_le_mul_right (w + 1) r₂.isLt; rw [Nat.succ_mul] at this; exact this
    have htb_eq : termBase w = 5 * w + 2 + w * w * (w + 1) := rfl
    have hr1 : r₁.val < w * w := r₁.isLt; have hr2 : r₂.val < w * w := r₂.isLt
    unfold addrZT at h
    by_cases ha1 : a.val < w + 1
    · rw [ite_eq_left ha1] at h
      by_cases hb1 : b.val < w + 1
      · rw [ite_eq_left hb1] at h
        rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
        · have := Nat.mul_le_mul_right (w + 1) hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right (w + 1) hgt; rw [Nat.succ_mul] at this; omega
      · rw [ite_eq_right hb1] at h
        by_cases hb2 : b.val = w + 1
        · rw [ite_eq_left hb2] at h; omega
        · rw [ite_eq_right hb2] at h; omega
    · rw [ite_eq_right ha1] at h
      by_cases ha2 : a.val = w + 1
      · rw [ite_eq_left ha2] at h
        by_cases hb1 : b.val < w + 1
        · rw [ite_eq_left hb1] at h; omega
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = w + 1
          · rw [ite_eq_left hb2] at h; exact hne (Fin.ext (by omega))
          · rw [ite_eq_right hb2] at h; omega
      · rw [ite_eq_right ha2] at h
        by_cases hb1 : b.val < w + 1
        · rw [ite_eq_left hb1] at h; omega
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = w + 1
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h
            have ha_lt : a.val - (w + 2) < ztWork := by have := a.isLt; dsimp [ztWork]; omega
            have hb_lt : b.val - (w + 2) < ztWork := by have := b.isLt; dsimp [ztWork]; omega
            rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
            · have := Nat.mul_le_mul_right ztWork hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right ztWork hgt; rw [Nat.succ_mul] at this; omega
  obtain ⟨hRepZT_read, hRepZT_len⟩ := replicateCircuit_read_of_read w2_Q ztW1 W_Q portZT_Q t
    addrZT pZT eZT heZT_disj hZT_read (hQ 0).2.1 (hQ 0).2.2.2.2.2.2.2
    (fun rQ jQ i _ => by
      simp only [portZT_Q, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, (hQ i).1, (hQ i).2.2.1, (hQ i).2.2.2.2.1, (hQ i).2.2.2.2.2.1,
        (hQ i).2.2.2.2.2.2.1, addrZT])
    (fun _ _ => rfl)
  -- 6. `tReadout`
  let endTerms_Q := addQ w_Q w2_Q
  let readoutAt_Q (q : Query) : Query :=
    chooseLtQ q w_Q (addQ (mulQ (smallQuery 4) w_Q) q)
      (chooseLtQ q endTerms_Q (addQ termB_Q (subQ q w_Q))
        (addQ (mulQ (smallQuery 2) w_Q) (subQ q endTerms_Q)))
  let addrRd (j : ℕ) : ℕ := if readoutAddress w j < W then readoutAddress w j else 0
  obtain ⟨hRd_read, hRd_len⟩ := routeCircuit_read_of_read (emitAddReadout.comp blankW) W_Q
    (clampWireQ W_Q readoutAt_Q) t addrRd (addReadoutProgram w) (readoutPorts w s) hReadout_raw
    (fun i => (hQ i).2.2.2.2.2.2.2)
    (fun q i => by
      simp only [clampWireQ, readoutAt_Q, endTerms_Q, chooseLtQ_eval, addQ_eval, subQ_eval,
        mulQ_eval, smallQuery_eval, (hQ i).1, (hQ i).2.1, (hQ i).2.2.2.2.2.1,
        (hQ i).2.2.2.2.2.2.2, addrRd, readoutAddress])
    (fun j => by
      have hlt : readoutAddress w j.val < W := (readoutPorts w s j).isLt
      simp [addrRd, hlt, readoutPorts])
    (fun j => by unfold addrRd; split <;> omega)
  -- Assemble the full 9-stage program!
  let pFlags : Program (Fin W) := (flagProgram w).map (Layer.rename (joinedFlagPorts w s))
  let pFac : Program (Fin W) := (factorProgram w).map (Layer.rename (factorPorts w s))
  let pRepZT : Program (Fin W) := repProgram eZT heZT_disj pZT
  let pConj : Program (Fin W) := pMaskFac ++ (pRepZT ++ pMaskFac)
  let pRd : Program (Fin W) := (addReadoutProgram w).map (Layer.rename (readoutPorts w s))
  let p : Program (Fin W) :=
    pFlags ++ (pPad ++ (pFac ++ (pConj ++ (pRd ++ (pConj ++ (pFac ++ (pPad ++ pFlags)))))))
  let tFlags := routeCircuit (emitFlags.comp blankW) W_Q (clampWireQ W_Q id)
  let tPad := emitMaskXIndexed W_Q (smallQuery 1) padW_Q (fun _ => smallQuery 1)
  let tFac := routeCircuit (emitFactors.comp blankW) W_Q (clampWireQ W_Q facMap_Q)
  let tMaskFac := emitMaskXIndexed W_Q w2_w1_Q maskFacW_Q (fun _ => smallQuery 1)
  let tRepZT := replicateCircuit w2_Q ztW1 W_Q portZT_Q
  let tConj := serialGen tMaskFac (serialGen tRepZT tMaskFac)
  let tRd := routeCircuit (emitAddReadout.comp blankW) W_Q (clampWireQ W_Q readoutAt_Q)
  have hConj_read : read (tConj.output t).toList = some ⟨W, pConj⟩ :=
    serialGen_read _ _ t W _ _ hpMaskFac_read (serialGen_read _ _ t W _ _ hRepZT_read hpMaskFac_read)
  have hRead_p : read ((emitCarryLookaheadFromZT wQ ztW1).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hFlags_read <|
    serialGen_read _ _ t W _ _ hpPad_read <|
    serialGen_read _ _ t W _ _ hFac_read <|
    serialGen_read _ _ t W _ _ hConj_read <|
    serialGen_read _ _ t W _ _ hRd_read <|
    serialGen_read _ _ t W _ _ hConj_read <|
    serialGen_read _ _ t W _ _ hFac_read <|
    serialGen_read _ _ t W _ _ hpPad_read hFlags_read
  have hp_dep : depth p ≤ 2 * depth pZT + 54 := by
    have df : (flagProgram w).length ≤ 12 := by
      have := flagProgram_depth w
      change (flagProgram w).length = flagClockCount w at this
      unfold flagClockCount at this; split at this <;> omega
    have dfac : (factorProgram w).length = 1 := rfl
    have drd : (addReadoutProgram w).length = 4 := addReadoutProgram_depth w
    have dpad : pPad.length = 4 := hpPad_dep
    have dmf : pMaskFac.length = 4 := hpMaskFac_dep
    have drzt : pRepZT.length = pZT.length := repProgram_depth eZT heZT_disj pZT
    simp only [p, pFlags, pFac, pConj, pRd, depth, List.length_append, List.length_map]
    omega
  have hp_len : ((emitCarryLookaheadFromZT wQ ztW1).output t).length ≤
      5 * (W + 2 + Lf * (W + Lf + 1)) +
      2 * (W + 2 + (w * w + 1) * ((ztW1.output t).length + 1) * (W + (ztW1.output t).length + 1)) +
      8 * (W + 4 + (W + 8)) +
      16 * (W + 4 + (w * w * (w + 1)) * (W + 8)) := by
    have hfl_b : (tFlags.output t).length ≤ W + 2 + Lf * (W + Lf + 1) := by
      have hmul : ((emitFlags.comp blankW).output t).length * (W + ((emitFlags.comp blankW).output t).length + 1) ≤
          Lf * (W + Lf + 1) := Nat.mul_le_mul hLen_flags (by omega)
      have hfl : (tFlags.output t).length ≤ W + 2 + ((emitFlags.comp blankW).output t).length *
          (W + ((emitFlags.comp blankW).output t).length + 1) := hFlags_len
      omega
    have hfac_b : (tFac.output t).length ≤ W + 2 + Lf * (W + Lf + 1) := by
      have hmul : ((emitFactors.comp blankW).output t).length * (W + ((emitFactors.comp blankW).output t).length + 1) ≤
          Lf * (W + Lf + 1) := Nat.mul_le_mul hLen_factors (by omega)
      have hfc : (tFac.output t).length ≤ W + 2 + ((emitFactors.comp blankW).output t).length *
          (W + ((emitFactors.comp blankW).output t).length + 1) := hFac_len
      omega
    have hrd_b : (tRd.output t).length ≤ W + 2 + Lf * (W + Lf + 1) := by
      have hmul : ((emitAddReadout.comp blankW).output t).length * (W + ((emitAddReadout.comp blankW).output t).length + 1) ≤
          Lf * (W + Lf + 1) := Nat.mul_le_mul hLen_readout (by omega)
      have hrd : (tRd.output t).length ≤ W + 2 + ((emitAddReadout.comp blankW).output t).length *
          (W + ((emitAddReadout.comp blankW).output t).length + 1) := hRd_len
      omega
    have hpad_b : (tPad.output t).length ≤ 4 * (W + 4 + (W + 8)) := by
      have h1 : 1 * (W + 8) = W + 8 := Nat.one_mul _
      exact hpPad_len.trans (by omega)
    have hmf_b : (tMaskFac.output t).length ≤ 4 * (W + 4 + (w * w * (w + 1)) * (W + 8)) := by
      dsimp [factorWidth] at hpMaskFac_len
      exact hpMaskFac_len
    have hrzt_b : (tRepZT.output t).length ≤
        W + 2 + (w * w + 1) * ((ztW1.output t).length + 1) * (W + (ztW1.output t).length + 1) :=
      hRepZT_len
    have hconj_1 : ((serialGen tRepZT tMaskFac).output t).length ≤
        (tRepZT.output t).length + (tMaskFac.output t).length :=
      serialGen_bits_length_le tRepZT tMaskFac t _ _ hRepZT_read hpMaskFac_read
    have hconj_l : (tConj.output t).length ≤
        (tMaskFac.output t).length + ((serialGen tRepZT tMaskFac).output t).length :=
      serialGen_bits_length_le tMaskFac (serialGen tRepZT tMaskFac) t _ _ hpMaskFac_read
        (serialGen_read _ _ t W _ _ hRepZT_read hpMaskFac_read)
    have hr8 := serialGen_read tPad tFlags t W _ _ hpPad_read hFlags_read
    have hr7 := serialGen_read tFac _ t W _ _ hFac_read hr8
    have hr6 := serialGen_read tConj _ t W _ _ hConj_read hr7
    have hr5 := serialGen_read tRd _ t W _ _ hRd_read hr6
    have hr4 := serialGen_read tConj _ t W _ _ hConj_read hr5
    have hr3 := serialGen_read tFac _ t W _ _ hFac_read hr4
    have hr2 := serialGen_read tPad _ t W _ _ hpPad_read hr3
    have l8 := serialGen_bits_length_le tPad tFlags t _ _ hpPad_read hFlags_read
    have l7 := serialGen_bits_length_le tFac _ t _ _ hFac_read hr8
    have l6 := serialGen_bits_length_le tConj _ t _ _ hConj_read hr7
    have l5 := serialGen_bits_length_le tRd _ t _ _ hRd_read hr6
    have l4 := serialGen_bits_length_le tConj _ t _ _ hConj_read hr5
    have l3 := serialGen_bits_length_le tFac _ t _ _ hFac_read hr4
    have l2 := serialGen_bits_length_le tPad _ t _ _ hpPad_read hr3
    have l1 := serialGen_bits_length_le tFlags _ t _ _ hFlags_read hr2
    change ((serialGen tFlags (serialGen tPad (serialGen tFac (serialGen tConj
      (serialGen tRd (serialGen tConj (serialGen tFac (serialGen tPad tFlags)))))))).output t).length ≤ _
    omega
  refine ⟨p, hRead_p, hp_dep, hp_len, fun φ => ?_⟩
  -- Define exact basis involutions for each of the 5 stages on `Fin W → Bool`!
  let fFlags : (Fin W → Bool) → (Fin W → Bool) :=
    placedInvolutive (le_refl (5 * w)) (joinedFlagPorts w s) (flagMove w)
  let fPad (x : Fin W → Bool) : Fin W → Bool :=
    fun q => if q.val = 5 * w + 1 then !(x q) else x q
  let fFac : (Fin W → Bool) → (Fin W → Bool) :=
    placedInvolutive (le_refl (inputWidth w + factorWidth w)) (factorPorts w s) (factorCopyWord w)
  let fConj (x : Fin W → Bool) : Fin W → Bool :=
    fun q =>
      if h : termBase w ≤ q.val ∧ q.val < termBase w + w * w then
        let r := q.val - termBase w
        xor (x q) (decide (∀ k : Fin (w + 1), x ⟨5 * w + 2 + (r * (w + 1) + k.val), by
          have h1 : (r + 1) * (w + 1) ≤ w * w * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; have := k.isLt
          dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ = true))
      else x q
  let fRd : (Fin W → Bool) → (Fin W → Bool) :=
    placedInvolutive (le_refl (readoutWidth w)) (readoutPorts w s) (addReadoutWord w)
  have hcp_refl {m : ℕ} (ψ : Ket (Fin m)) : cleanPrefix (le_refl m) ψ = ψ := by
    funext x
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
    rw [ite_eq_left (fun a => Fin.elim0 (Nat.sub_self m ▸ a))]
    exact congrArg ψ (funext fun i => congrArg x (Fin.ext (writePrefixLayout_left_val m m (le_refl m) i)))
  -- Action of each stage on arbitrary kets (and on scratch-clean kets for `pConj`)
  have hFlags_act (ξ : Ket (Fin W)) : run pFlags ξ = ξ ∘ fFlags := by
    apply placed_cleanPrefix_perm (le_refl (5 * w)) (joinedFlagPorts w s) (flagProgram w) (flagMove w)
      (fun ψ => by
        rw [hcp_refl, hcp_refl]
        exact flagProgram_action w ψ)
      ξ (fun _ ⟨j, hj, _⟩ => by omega)
  have hPad_act (ξ : Ket (Fin W)) : run pPad ξ = ξ ∘ fPad := by
    rw [hpPad_act]; funext x
    exact congrArg ξ (funext fun q => by
      dsimp [fPad]
      by_cases hq : q.val = 5 * w + 1
      · have hex : ∃ j : Fin 1, true = true ∧ 5 * w + 1 = q.val := ⟨0, rfl, hq.symm⟩
        rw [ite_eq_left hex, ite_eq_left hq]
      · have hno : ¬ ∃ j : Fin 1, true = true ∧ 5 * w + 1 = q.val := fun ⟨_, _, h⟩ => hq h.symm
        rw [ite_eq_right hno, ite_eq_right hq])
  have hFac_act (ξ : Ket (Fin W)) : run pFac ξ = ξ ∘ fFac := by
    apply placed_cleanPrefix_perm (le_refl _) (factorPorts w s) (factorProgram w) (factorCopyWord w)
      (fun ψ => by
        rw [hcp_refl, hcp_refl]
        exact factorProgram_action_fin w ψ)
      ξ (fun _ ⟨j, hj, _⟩ => by omega)
  have hRd_act (ξ : Ket (Fin W)) : run pRd ξ = ξ ∘ fRd := by
    apply placed_cleanPrefix_perm (le_refl _) (readoutPorts w s) (addReadoutProgram w) (addReadoutWord w)
      (fun ψ => by
        rw [hcp_refl, hcp_refl]
        exact addReadoutProgram_action w ψ)
      ξ (fun _ ⟨j, hj, _⟩ => by omega)
  have hConj_act (ξ : Ket (Fin W))
      (hclean : ∀ x : Fin W → Bool,
        (∃ q : Fin W, termBase w + w * w ≤ q.val ∧ x q = true) → ξ x = 0) :
      run pConj ξ = ξ ∘ fConj := by
    let fMF (x : Fin W → Bool) : Fin W → Bool :=
      fun q => if 5 * w + 2 ≤ q.val ∧ q.val < termBase w then !(x q) else x q
    have hMF_eq (η : Ket (Fin W)) : run pMaskFac η = η ∘ fMF := by
      rw [hpMaskFac_act]; funext x
      exact congrArg η (funext fun q => by
        dsimp [fMF]
        by_cases hq : 5 * w + 2 ≤ q.val ∧ q.val < termBase w
        · have hex : ∃ j : Fin (factorWidth w), true = true ∧ 5 * w + 2 + j.val = q.val :=
            ⟨⟨q.val - (5 * w + 2), by dsimp [termBase] at hq; omega⟩, rfl, by dsimp; omega⟩
          rw [ite_eq_left hex, ite_eq_left hq]
        · have hno : ¬ ∃ j : Fin (factorWidth w), true = true ∧ 5 * w + 2 + j.val = q.val := by
            rintro ⟨j, _, heq⟩; dsimp [termBase] at hq; omega
          rw [ite_eq_right hno, ite_eq_right hq])
    have hclean_MF : ∀ x : Fin W → Bool,
        (∃ (r : Fin (w * w)) (j : Fin W_zt), w + 2 ≤ j.val ∧ x (eZT r j) = true) →
        (ξ ∘ fMF) x = 0 := by
      intro x ⟨r, j, hj, hxt⟩
      have he_ge : termBase w + w * w ≤ (eZT r j).val := by
        rw [heZT_val]; unfold addrZT
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      exact hclean (fMF x) ⟨eZT r j, he_ge, by
        dsimp [fMF]; rw [ite_eq_right (by omega)]; exact hxt⟩
    simp only [pConj, run_append]
    rw [hMF_eq ξ, run_repProgram_cleanPrefix_perm fitsZT eZT heZT_disj pZT (zeroTestWord (w + 1)) hZT_act _ hclean_MF,
      hMF_eq]
    funext x; dsimp only [Function.comp_apply]
    exact congrArg ξ (funext fun q => by
      by_cases hT : termBase w ≤ q.val ∧ q.val < termBase w + w * w
      · let r : Fin (w * w) := ⟨q.val - termBase w, by omega⟩
        have hq_e : eZT r ⟨w + 1, by omega⟩ = q := by
          apply Fin.ext; rw [heZT_val]; unfold addrZT
          change (if w + 1 < w + 1 then _ else if w + 1 = w + 1 then termBase w + r.val else _) = q.val
          rw [ite_eq_right (lt_irrefl (w + 1)), ite_eq_left rfl]; dsimp [r]; omega
        have hstep_at : repPlacedInvolutive fitsZT eZT (zeroTestWord (w + 1)) (fMF x) q =
            xor (x q) (decide (∀ k : Fin (w + 1), fMF x (eZT r ⟨k.val, by omega⟩) = false)) := by
          conv_lhs => rw [← hq_e]
          rw [repPlacedInvolutive_at_data fitsZT eZT heZT_disj (zeroTestWord (w + 1)) (fMF x) r ⟨w + 1, by omega⟩]
          simp only [zeroTestWord, Function.update_self, hq_e,
            fMF, show ¬ (5 * w + 2 ≤ q.val ∧ q.val < termBase w) by omega, ↓reduceIte]
        dsimp [fMF, fConj]
        rw [ite_eq_right (by omega), dite_eq_left hT, hstep_at]
        apply congrArg (xor (x q)); apply decide_eq_decide.mpr
        constructor <;> intro hall k
        · have hk := hall k
          have h1 : 5 * w + 2 ≤ (eZT r ⟨k.val, by omega⟩).val ∧ (eZT r ⟨k.val, by omega⟩).val < termBase w := by
            have hmul := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at hmul
            have hk_lt := k.isLt
            rw [heZT_val]; unfold addrZT; rw [ite_eq_left hk_lt]; dsimp [termBase, factorWidth]; omega
          dsimp only [fMF] at hk; rw [ite_eq_left h1] at hk
          have hq_k : eZT r ⟨k.val, by omega⟩ = ⟨5 * w + 2 + (r.val * (w + 1) + k.val), by
              have hmul := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at hmul
              have hk_lt := k.isLt
              dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ :=
            Fin.ext (by rw [heZT_val]; unfold addrZT; rw [ite_eq_left k.isLt])
          rw [hq_k] at hk
          cases h : x ⟨5 * w + 2 + (r.val * (w + 1) + k.val), _⟩
          · rw [h] at hk; cases hk
          · rfl
        · have h1 : 5 * w + 2 ≤ (eZT r ⟨k.val, by omega⟩).val ∧ (eZT r ⟨k.val, by omega⟩).val < termBase w := by
            have hmul := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at hmul
            have hk_lt := k.isLt
            rw [heZT_val]; unfold addrZT; rw [ite_eq_left hk_lt]; dsimp [termBase, factorWidth]; omega
          dsimp only [fMF]; rw [ite_eq_left h1]
          have hq_k : eZT r ⟨k.val, by omega⟩ = ⟨5 * w + 2 + (r.val * (w + 1) + k.val), by
              have hmul := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at hmul
              have hk_lt := k.isLt
              dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ :=
            Fin.ext (by rw [heZT_val]; unfold addrZT; rw [ite_eq_left k.isLt])
          rw [hq_k, hall k]; rfl
      · dsimp [fConj]; rw [dite_eq_right hT]
        have hstep_unch : repPlacedInvolutive fitsZT eZT (zeroTestWord (w + 1)) (fMF x) q = fMF x q := by
          by_cases hex : ∃ (r : Fin (w * w)) (i : Fin (w + 2)), eZT r ⟨i.val, i.isLt.trans_le fitsZT⟩ = q
          · obtain ⟨r, i, rfl⟩ := hex
            rw [repPlacedInvolutive_at_data fitsZT eZT heZT_disj (zeroTestWord (w + 1)) (fMF x) r i]
            have hi : i.val < w + 1 := by
              by_contra hge
              have hieq : i.val = w + 1 := by omega
              apply hT
              rw [heZT_val]; unfold addrZT
              rw [ite_eq_right (by omega), ite_eq_left hieq]
              exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
            have hne_i : i ≠ ⟨w + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [zeroTestWord, Function.update_of_ne hne_i]
          · exact repPlacedInvolutive_outside fitsZT eZT (zeroTestWord (w + 1)) (fMF x) q
              (fun r i h => hex ⟨r, i, h⟩)
        dsimp [fMF]
        by_cases hF : 5 * w + 2 ≤ q.val ∧ q.val < termBase w
        · rw [ite_eq_left hF, hstep_unch]; dsimp [fMF]; rw [ite_eq_left hF, Bool.not_not]
        · rw [ite_eq_right hF, hstep_unch]; dsimp [fMF]; rw [ite_eq_right hF])
  -- Cleanliness preservation for `fFlags, fPad, fFac, fConj, fRd` on `[termBase w + w * w, W)`:
  have hFlags_hi (x : Fin W → Bool) (q : Fin W) (hq : 5 * w ≤ q.val) : fFlags x q = x q := by
    apply placedInvolutive_outside
    rintro ⟨j, hj⟩; have h1 : j.val = q.val := congrArg Fin.val hj; have := j.isLt; omega
  have hPad_hi (x : Fin W → Bool) (q : Fin W) (hq : 5 * w + 2 ≤ q.val) : fPad x q = x q := by
    dsimp [fPad]; exact ite_eq_right (by omega)
  have hFac_hi (x : Fin W → Bool) (q : Fin W) (hq : termBase w ≤ q.val) : fFac x q = x q := by
    apply placedInvolutive_outside
    rintro ⟨j, hj⟩; have h1 : 3 * w + j.val = q.val := congrArg Fin.val hj; have := j.isLt
    dsimp [inputWidth, factorWidth, termBase] at *; omega
  have hConj_hi (x : Fin W → Bool) (q : Fin W) (hq : termBase w + w * w ≤ q.val) : fConj x q = x q := by
    dsimp [fConj]; exact dite_eq_right (by omega)
  have hRd_hi (x : Fin W → Bool) (q : Fin W) (hq : termBase w + w * w ≤ q.val) : fRd x q = x q := by
    apply placedInvolutive_outside
    rintro ⟨j, hj⟩; have h1 : readoutAddress w j.val = q.val := congrArg Fin.val hj; have := j.isLt
    unfold readoutAddress at h1; dsimp [readoutWidth, termBase] at *
    by_cases hlt1 : j.val < w
    · rw [ite_eq_left hlt1] at h1; omega
    · rw [ite_eq_right hlt1] at h1
      by_cases hlt2 : j.val < w + w * w
      · rw [ite_eq_left hlt2] at h1; omega
      · rw [ite_eq_right hlt2] at h1; omega
  -- Cleanliness of intermediate kets on `[termBase w + w * w, W)`
  have hclean0 : ∀ x : Fin W → Bool, (∃ q : Fin W, termBase w + w * w ≤ q.val ∧ x q = true) →
      cleanPrefix (carryJoinWidth_ge w W_zt) φ x = 0 := by
    intro x ⟨q, hq, hxt⟩
    have hnot : ¬ ∀ a : Fin (W - 3 * w), x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inr a)) = false := by
      intro hall
      have hq3 : 3 * w ≤ q.val := by dsimp [termBase] at hq; omega
      have := (writePrefixClean_iff (carryJoinWidth_ge w W_zt) x).mp hall q hq3
      rw [hxt] at this; cases this
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
    rw [ite_eq_right hnot]
  have hpres_clean (g : (Fin W → Bool) → (Fin W → Bool))
      (hhi : ∀ x q, termBase w + w * w ≤ q.val → g x q = x q)
      (ξ : Ket (Fin W)) (hξ : ∀ x, (∃ q : Fin W, termBase w + w * w ≤ q.val ∧ x q = true) → ξ x = 0) :
      ∀ x, (∃ q : Fin W, termBase w + w * w ≤ q.val ∧ x q = true) → (ξ ∘ g) x = 0 := by
    intro x ⟨q, hq, hxt⟩; exact hξ (g x) ⟨q, hq, by rw [hhi x q hq]; exact hxt⟩
  have hclean_1 := hpres_clean fFlags (fun x q hq => hFlags_hi x q (by dsimp [termBase] at hq; omega)) _ hclean0
  have hclean_2 := hpres_clean fPad (fun x q hq => hPad_hi x q (by dsimp [termBase] at hq; omega)) _ hclean_1
  have hclean_3 := hpres_clean fFac (fun x q hq => hFac_hi x q (by omega)) _ hclean_2
  have hclean_4 := hpres_clean fConj hConj_hi _ hclean_3
  have hclean_5 := hpres_clean fRd hRd_hi _ hclean_4
  -- Run all 9 stages!
  simp only [p, run_append]
  rw [hFlags_act (cleanPrefix _ φ), hPad_act (cleanPrefix _ φ ∘ fFlags),
    hFac_act ((cleanPrefix _ φ ∘ fFlags) ∘ fPad), hConj_act _ hclean_3, hRd_act,
    hConj_act _ hclean_5, hFac_act, hPad_act, hFlags_act]
  -- Now prove the 9-stage basis bijection agrees with `adderWord w` on clean-prefix inputs!
  -- Crucial structural fact: `fFlags, fPad, fFac, fConj` are ALL involutions that NEVER touch or read `[2*w, 3*w)`!
  have hfFlags_at (x : Fin W → Bool) (j : Fin (5 * w)) :
      fFlags x (joinedFlagPorts w s j) = flagMove w (fun k => x (joinedFlagPorts w s k)) j :=
    placedInvolutive_at_data (le_refl (5 * w)) (joinedFlagPorts w s) (flagMove w) x j
  have hfFac_at (x : Fin W → Bool) (j : Fin (inputWidth w + factorWidth w)) :
      fFac x (factorPorts w s j) = factorCopyWord w (fun k => x (factorPorts w s k)) j :=
    placedInvolutive_at_data (le_refl _) (factorPorts w s) (factorCopyWord w) x j
  have hfFac_out (x : Fin W → Bool) (q : Fin W) (hno : q ∉ Set.range (factorPorts w s)) :
      fFac x q = x q :=
    placedInvolutive_outside (le_refl _) (factorPorts w s) (factorCopyWord w) x q hno
  have hfRd_at (x : Fin W → Bool) (j : Fin (readoutWidth w)) :
      fRd x (readoutPorts w s j) = addReadoutWord w (fun k => x (readoutPorts w s k)) j :=
    placedInvolutive_at_data (le_refl _) (readoutPorts w s) (addReadoutWord w) x j
  have hFlags_inv : Function.Involutive fFlags := by
    intro x; funext q
    by_cases h : q.val < 5 * w
    · have hq : joinedFlagPorts w s ⟨q.val, h⟩ = q := Fin.ext rfl
      rw [← hq, hfFlags_at]
      have harg : (fun j : Fin (5 * w) => fFlags x (joinedFlagPorts w s j)) =
          flagMove w (fun j => x (joinedFlagPorts w s j)) :=
        funext fun j => hfFlags_at x j
      rw [harg, flagMove_involutive]
    · rw [hFlags_hi _ q (by omega), hFlags_hi x q (by omega)]
  have hPad_inv : Function.Involutive fPad := by
    intro x; funext q; dsimp [fPad]; by_cases h : q.val = 5 * w + 1 <;> simp [h]
  have hFac_inv : Function.Involutive fFac := by
    intro x; funext q
    by_cases h : 3 * w ≤ q.val ∧ q.val < termBase w
    · have hq : factorPorts w s ⟨q.val - 3 * w, by dsimp [inputWidth, termBase] at *; omega⟩ = q :=
        Fin.ext (by dsimp [factorPorts]; omega)
      rw [← hq, hfFac_at]
      have harg : (fun j : Fin (inputWidth w + factorWidth w) => fFac x (factorPorts w s j)) =
          factorCopyWord w (fun j => x (factorPorts w s j)) :=
        funext fun j => hfFac_at x j
      rw [harg, factorCopyWord_involutive]
    · have hno : q ∉ Set.range (factorPorts w s) := by
        rintro ⟨j, rfl⟩; dsimp [factorPorts, inputWidth, termBase] at h; omega
      rw [hfFac_out _ q hno, hfFac_out x q hno]
  have hConj_inv : Function.Involutive fConj := by
    intro x; funext q
    by_cases h : termBase w ≤ q.val ∧ q.val < termBase w + w * w
    · rcases h with ⟨hlo, hhi⟩
      have hT : termBase w ≤ q.val ∧ q.val < termBase w + w * w := ⟨hlo, hhi⟩
      dsimp only [fConj]; rw [dite_eq_left hT, dite_eq_left hT]
      have hfac_eq (k : Fin (w + 1)) :
          fConj x ⟨5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val), by
            have hqsub : q.val - termBase w < w * w := Nat.sub_lt_left_of_lt_add hlo (by omega)
            have h1 := Nat.mul_le_mul_right (w + 1) hqsub; rw [Nat.succ_mul] at h1
            have hlt_tb : 5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val) < termBase w :=
              Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) h1) (5 * w + 2)
            exact Nat.lt_of_lt_of_le hlt_tb (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ =
          x ⟨5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val), by
            have hqsub : q.val - termBase w < w * w := Nat.sub_lt_left_of_lt_add hlo (by omega)
            have h1 := Nat.mul_le_mul_right (w + 1) hqsub; rw [Nat.succ_mul] at h1
            have hlt_tb : 5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val) < termBase w :=
              Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) h1) (5 * w + 2)
            exact Nat.lt_of_lt_of_le hlt_tb (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ := by
        dsimp only [fConj]
        have hqsub : q.val - termBase w < w * w := Nat.sub_lt_left_of_lt_add hlo (by omega)
        have h1 := Nat.mul_le_mul_right (w + 1) hqsub; rw [Nat.succ_mul] at h1
        have hlt_tb : 5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val) < termBase w :=
          Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) h1) (5 * w + 2)
        exact dite_eq_right (fun h' => Nat.not_lt.mpr h'.1 hlt_tb)
      have hdec : decide (∀ k : Fin (w + 1), fConj x ⟨5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val), _⟩ = true) =
          decide (∀ k : Fin (w + 1), x ⟨5 * w + 2 + ((q.val - termBase w) * (w + 1) + k.val), _⟩ = true) :=
        decide_eq_decide.mpr (forall_congr' fun k => by rw [hfac_eq k])
      rw [hdec, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [fConj]; rw [dite_eq_right h, dite_eq_right h]
  -- Define `U = fConj ∘ fFac ∘ fPad ∘ fFlags` and show `U` never reads or modifies `[2*w, 3*w)`!
  let U (x : Fin W → Bool) : Fin W → Bool := fConj (fFac (fPad (fFlags x)))
  let Uinv (x : Fin W → Bool) : Fin W → Bool := fFlags (fPad (fFac (fConj x)))
  have hU_inv (x : Fin W → Bool) : Uinv (U x) = x := by
    dsimp [U, Uinv]; rw [hConj_inv, hFac_inv, hPad_inv, hFlags_inv]
  have hFlags_indep (x y : Fin W → Bool) (hxy : ∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → x q = y q) :
      (∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → fFlags x q = fFlags y q) ∧
      (∀ q : Fin W, 2 * w ≤ q.val ∧ q.val < 3 * w → fFlags x q = x q) := by
    constructor
    · intro q hq
      by_cases h5 : q.val < 5 * w
      · have hq' : joinedFlagPorts w s ⟨q.val, h5⟩ = q := Fin.ext rfl
        rw [← hq', hfFlags_at, hfFlags_at]
        obtain ⟨⟨j, k⟩, hjk⟩ := (flagChart w).surjective ⟨q.val, h5⟩
        rw [← hjk, flagMove_at, flagMove_at]
        have hk2 : k ≠ 2 := by
          intro heq; subst heq
          have hv := flagChart_value w j 2; rw [hjk] at hv; dsimp at hv; omega
        have hch (m : Fin 5) (hm : m ≠ 2) : x (joinedFlagPorts w s (flagChart w (j, m))) =
            y (joinedFlagPorts w s (flagChart w (j, m))) := by
          apply hxy; have hv := flagChart_value w j m; dsimp [joinedFlagPorts]
          fin_cases m <;> simp at hm hv ⊢ <;> omega
        fin_cases k <;> simp [flagSiteMove, hch 0 (by decide), hch 1 (by decide),
          hch 3 (by decide), hch 4 (by decide)] at hk2 ⊢
      · rw [hFlags_hi x q (by omega), hFlags_hi y q (by omega), hxy q hq]
    · intro q hq
      have h5 : q.val < 5 * w := by omega
      have hq' : joinedFlagPorts w s ⟨q.val, h5⟩ = q := Fin.ext rfl
      rw [← hq', hfFlags_at]
      have hchart : flagChart w (⟨q.val - 2 * w, by omega⟩, 2) = ⟨q.val, h5⟩ :=
        Fin.ext (by rw [flagChart_value]; dsimp; omega)
      rw [← hchart, flagMove_at]
      simp [flagSiteMove, hchart, hq']
  have hPad_indep (x y : Fin W → Bool) (hxy : ∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → x q = y q) :
      (∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → fPad x q = fPad y q) ∧
      (∀ q : Fin W, 2 * w ≤ q.val ∧ q.val < 3 * w → fPad x q = x q) := by
    refine ⟨fun q hq => by dsimp [fPad]; rw [hxy q hq], fun q hq => by dsimp [fPad]; exact ite_eq_right (by omega)⟩
  have hFac_indep (x y : Fin W → Bool) (hxy : ∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → x q = y q) :
      (∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → fFac x q = fFac y q) ∧
      (∀ q : Fin W, 2 * w ≤ q.val ∧ q.val < 3 * w → fFac x q = x q) := by
    have hslice : (fun j : Fin (inputWidth w + factorWidth w) => x (factorPorts w s j)) =
        (fun j : Fin (inputWidth w + factorWidth w) => y (factorPorts w s j)) :=
      funext fun j => hxy _ (by dsimp [factorPorts]; omega)
    constructor
    · intro q hq
      by_cases hR : ∃ j : Fin (inputWidth w + factorWidth w), factorPorts w s j = q
      · obtain ⟨j, rfl⟩ := hR
        rw [hfFac_at, hfFac_at, hslice]
      · have hno : q ∉ Set.range (factorPorts w s) := fun ⟨j, hj⟩ => hR ⟨j, hj⟩
        rw [hfFac_out x q hno, hfFac_out y q hno, hxy q hq]
    · intro q hq
      have hno : q ∉ Set.range (factorPorts w s) := by rintro ⟨j, rfl⟩; dsimp [factorPorts] at hq; omega
      exact hfFac_out x q hno
  have hConj_indep (x y : Fin W → Bool) (hxy : ∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → x q = y q) :
      (∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → fConj x q = fConj y q) ∧
      (∀ q : Fin W, 2 * w ≤ q.val ∧ q.val < 3 * w → fConj x q = x q) := by
    constructor
    · intro q hq
      dsimp only [fConj]
      by_cases hT : termBase w ≤ q.val ∧ q.val < termBase w + w * w
      · rw [dite_eq_left hT, dite_eq_left hT, hxy q hq]
        apply congrArg (xor (y q)); apply decide_eq_decide.mpr
        exact forall_congr' fun k => by rw [hxy _ (by dsimp; omega)]
      · rw [dite_eq_right hT, dite_eq_right hT, hxy q hq]
    · intro q hq; dsimp only [fConj]; exact dite_eq_right (by dsimp [termBase]; omega)
  have hUinv_indep (x y : Fin W → Bool) (hxy : ∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → x q = y q) :
      (∀ q : Fin W, ¬ (2 * w ≤ q.val ∧ q.val < 3 * w) → Uinv x q = Uinv y q) ∧
      (∀ q : Fin W, 2 * w ≤ q.val ∧ q.val < 3 * w → Uinv x q = x q) := by
    have h1 := hConj_indep x y hxy
    have h2 := hFac_indep _ _ h1.1
    have h3 := hPad_indep _ _ h2.1
    have h4 := hFlags_indep _ _ h3.1
    refine ⟨h4.1, fun q hq => ?_⟩
    dsimp [Uinv]; rw [h4.2 q hq, h3.2 q hq, h2.2 q hq, h1.2 q hq]
  have hU_c_unch (x : Fin W → Bool) (q : Fin W) (hq : 2 * w ≤ q.val ∧ q.val < 3 * w) : U x q = x q := by
    dsimp [U]
    rw [(hConj_indep _ _ (fun _ _ => rfl)).2 q hq,
        (hFac_indep _ _ (fun _ _ => rfl)).2 q hq,
        (hPad_indep _ _ (fun _ _ => rfl)).2 q hq,
        (hFlags_indep _ _ (fun _ _ => rfl)).2 q hq]
  -- `fRd` ONLY modifies `[2*w, 3*w)`!
  have hfRd_out (x : Fin W → Bool) (q : Fin W) (hq : q ∉ Set.range (readoutPorts w s)) :
      fRd x q = x q :=
    placedInvolutive_outside (le_refl _) (readoutPorts w s) (addReadoutWord w) x q hq
  have hRd_outside_c (y : Fin W → Bool) (q : Fin W) (hq : ¬ (2 * w ≤ q.val ∧ q.val < 3 * w)) :
      fRd y q = y q := by
    by_cases hR : ∃ j : Fin (readoutWidth w), readoutPorts w s j = q
    · obtain ⟨j, rfl⟩ := hR
      rw [hfRd_at]
      have hnot_inr : j.val < w + w * w := by
        by_contra hge
        have hv : (readoutPorts w s j).val = 2 * w + (j.val - (w + w * w)) := by
          simp [readoutPorts, readoutAddress, show ¬ (j.val < w) by omega, show ¬ (j.val < w + w * w) by omega]
        have hj := j.isLt; dsimp [readoutWidth] at hj; omega
      obtain ⟨j', hj'⟩ := (readoutChart w).surjective j
      rw [← hj']
      have hinl : ∃ z, j' = Sum.inl z := by
        cases j' with
        | inl z => exact ⟨z, rfl⟩
        | inr o =>
          have : (readoutChart w (.inr o)).val = (w + w * w) + o.val := by
            simp [readoutChart, finSumFinEquiv]
          rw [hj'] at this; omega
      obtain ⟨z, rfl⟩ := hinl
      rcases z with p | v <;> simp [addReadoutWord, readoutWord, Function.comp_apply, Equiv.symm_apply_apply]
    · exact hfRd_out y q (fun ⟨j, hj⟩ => hR ⟨j, hj⟩)
  -- Therefore `Uinv (fRd (U x))` agrees with `x` EVERYWHERE outside `[2*w, 3*w)`!
  have hFinal_outside_c (x : Fin W → Bool) (q : Fin W) (hq : ¬ (2 * w ≤ q.val ∧ q.val < 3 * w)) :
      Uinv (fRd (U x)) q = x q := by
    have h1 := (hUinv_indep (fRd (U x)) (U x) (fun r hr => hRd_outside_c (U x) r hr)).1 q hq
    rw [h1, hU_inv x]
  have hFinal_at_c (x : Fin W → Bool) (q : Fin W) (hq : 2 * w ≤ q.val ∧ q.val < 3 * w) :
      Uinv (fRd (U x)) q = fRd (U x) q :=
    (hUinv_indep (fRd (U x)) (fRd (U x)) (fun _ _ => rfl)).2 q hq
  -- Finally, evaluate the ket pointwise!
  funext x
  change cleanPrefix (carryJoinWidth_ge w W_zt) φ (Uinv (fRd (U x))) =
    cleanPrefix (carryJoinWidth_ge w W_zt) (φ ∘ adderWord w) x
  have hclean_iff :
      (∀ a : Fin (W - 3 * w), Uinv (fRd (U x)) (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inr a)) = false) ↔
      (∀ a : Fin (W - 3 * w), x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inr a)) = false) := by
    rw [writePrefixClean_iff, writePrefixClean_iff]
    constructor <;> intro h q hq
    · rw [← hFinal_outside_c x q (by omega)]; exact h q hq
    · rw [hFinal_outside_c x q (by omega)]; exact h q hq
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
  by_cases hc : ∀ a : Fin (W - 3 * w), x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inr a)) = false
  · rw [ite_eq_left (hclean_iff.mpr hc), ite_eq_left hc]
    have hx_hi : ∀ q : Fin W, 3 * w ≤ q.val → x q = false := (writePrefixClean_iff _ x).mp hc
    exact congrArg φ (funext fun i => by
      change Uinv (fRd (U x)) (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl i)) =
        adderWord w (fun j => x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl j))) i
      have hi_fin : writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl i) =
          ⟨i.val, i.isLt.trans_le (carryJoinWidth_ge w W_zt)⟩ :=
        Fin.ext (writePrefixLayout_left_val (3 * w) W (carryJoinWidth_ge w W_zt) i)
      rw [hi_fin]
      by_cases hic : 2 * w ≤ i.val
      · -- Output wire `c` (`2*w ≤ i < 3*w`)!
        have hic_pair : 2 * w ≤ i.val ∧ i.val < 3 * w := ⟨hic, i.isLt⟩
        rw [hFinal_at_c x ⟨i.val, _⟩ hic_pair]
        let aW : Fin w → Bool := fun k => x ⟨k.val, by have := carryJoinWidth_ge w W_zt; omega⟩
        let bW : Fin w → Bool := fun k => x ⟨w + k.val, by have := carryJoinWidth_ge w W_zt; omega⟩
        let gW : Fin w → Bool := fun k => aW k && bW k
        let pW : Fin w → Bool := fun k => xor (aW k) (bW k)
        let xF := fFlags x
        let xP := fPad xF
        let xFac := fFac xP
        let xC := U x
        -- Step 1: `xF` has `gW` on `[3w, 4w)`, `pW` on `[4w, 5w)`, and `false` on `≥ 5w`!
        have hxF_g (k : Fin w) : xF ⟨3 * w + k.val, by have := carryJoinWidth_ge w W_zt; dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ = gW k := by
          have hq : joinedFlagPorts w s (flagChart w (k, 3)) =
              ⟨3 * w + k.val, by dsimp [joinWidth, termBase]; omega⟩ :=
            Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; rfl)
          rw [← hq]; dsimp only [xF]; rw [hfFlags_at, flagMove_at]
          have h0 : x (joinedFlagPorts w s (flagChart w (k, 0))) = aW k :=
            congrArg x (Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega))
          have h1 : x (joinedFlagPorts w s (flagChart w (k, 1))) = bW k :=
            congrArg x (Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega))
          have h3 : x (joinedFlagPorts w s (flagChart w (k, 3))) = false :=
            hx_hi _ (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega)
          simp [flagSiteMove, h0, h1, h3, gW]
        have hxF_p (k : Fin w) : xF ⟨4 * w + k.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ = pW k := by
          have hq : joinedFlagPorts w s (flagChart w (k, 4)) =
              ⟨4 * w + k.val, by dsimp [joinWidth, termBase]; omega⟩ :=
            Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; rfl)
          rw [← hq]; dsimp only [xF]; rw [hfFlags_at, flagMove_at]
          have h0 : x (joinedFlagPorts w s (flagChart w (k, 0))) = aW k :=
            congrArg x (Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega))
          have h1 : x (joinedFlagPorts w s (flagChart w (k, 1))) = bW k :=
            congrArg x (Fin.ext (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega))
          have h4 : x (joinedFlagPorts w s (flagChart w (k, 4))) = false :=
            hx_hi _ (by dsimp [joinedFlagPorts]; rw [flagChart_value]; dsimp; omega)
          simp [flagSiteMove, h0, h1, h4, pW]
        have hxF_hi (q : Fin W) (hq : 5 * w ≤ q.val) : xF q = false := by
          dsimp only [xF]; rw [hFlags_hi x q hq, hx_hi q (by omega)]
        -- Step 2: `xP` matches `factorVal w gW pW` on `[3w, 5w + 2)` and is `false` on `≥ 5w + 2`!
        let facIn : Fin (inputWidth w) ⊕ Fin (factorWidth w) → Bool :=
          fun q => xP (factorPorts w s (finSumFinEquiv q))
        have hfacIn_l (u : ShorCarryLookahead.Factor w) :
            facIn (.inl ⟨factorAddress w u, factorAddress_lt w u⟩) = factorVal w gW pW u := by
          rcases u with (k | k) | b
          · dsimp [facIn, factorPorts, xP, fPad, factorAddress, factorVal]
            rw [ite_eq_right (by omega)]; exact hxF_g k
          · dsimp [facIn, factorPorts, xP, fPad, factorAddress, factorVal]
            rw [ite_eq_right (by omega)]
            have hidx : (⟨3 * w + (w + k.val), by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ : Fin W) =
                ⟨4 * w + k.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hxF_p k
          · cases b
            · dsimp [facIn, factorPorts, xP, fPad, factorAddress, factorVal]
              rw [ite_eq_right (by omega)]; exact hxF_hi _ (by dsimp; omega)
            · dsimp [facIn, factorPorts, xP, fPad, factorAddress, factorVal]
              rw [ite_eq_left (by omega), hxF_hi _ (by dsimp; omega)]; rfl
        have hfacIn_r (j : Fin (factorWidth w)) : facIn (.inr j) = false := by
          dsimp [facIn, factorPorts, xP, fPad]
          rw [ite_eq_right (by dsimp [inputWidth]; omega)]
          exact hxF_hi _ (by dsimp [inputWidth]; omega)
        -- Step 3: `xFac` has `pW` on `[4w, 5w)`, `factorVal` on `[5w+2, termBase)`, `false` on `≥ termBase`!
        have hxFac_p (k : Fin w) : xFac ⟨4 * w + k.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ = pW k := by
          have hq : factorPorts w s ⟨w + k.val, by dsimp [inputWidth]; omega⟩ =
              ⟨4 * w + k.val, by dsimp [joinWidth, termBase]; omega⟩ :=
            Fin.ext (by dsimp [factorPorts]; omega)
          rw [← hq]; dsimp only [xFac]; rw [hfFac_at]
          dsimp only [factorCopyWord]
          have hsym : (finSumFinEquiv (m := inputWidth w) (n := factorWidth w)).symm ⟨w + k.val, by dsimp [inputWidth]; omega⟩ =
              .inl ⟨w + k.val, by dsimp [inputWidth]; omega⟩ := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
          rw [hsym]; simp only [Scatter.copyWord]
          have hpad : xP (factorPorts w s (finSumFinEquiv (.inl ⟨w + k.val, by dsimp [inputWidth]; omega⟩))) =
              xF ⟨4 * w + k.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ := by
            dsimp [xP, fPad, factorPorts]; rw [ite_eq_right (by omega)]
            exact congrArg xF (Fin.ext (by dsimp; omega))
          exact hpad.trans (hxF_p k)
        have hxFac_all (r : Fin (w * w)) :
            decide (∀ k : Fin (w + 1), xFac ⟨5 * w + 2 + (r.val * (w + 1) + k.val), by
              have h1 := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at h1; have := k.isLt
              dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ = true) =
            ShorCarryLookahead.term w gW pW (finProdFinEquiv.symm r) := by
          have hall := factorProgram_all w facIn gW pW hfacIn_l hfacIn_r (finProdFinEquiv.symm r)
          rw [← hall]
          have hlit (k : Fin (w + 1)) :
              xFac ⟨5 * w + 2 + (r.val * (w + 1) + k.val), by
                have h1 := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at h1; have := k.isLt
                dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ =
              Scatter.copyWord (factorOrigin w) facIn (.inr (factorChart w (finProdFinEquiv.symm r, k))) := by
            have hfc_val : (factorChart w (finProdFinEquiv.symm r, k)).val = r.val * (w + 1) + k.val := by
              simp only [factorChart, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
                Equiv.refl_apply, Equiv.apply_symm_apply]
              exact finProdFinEquiv_val r k
            have hq : factorPorts w s (finSumFinEquiv (.inr (factorChart w (finProdFinEquiv.symm r, k)))) =
                ⟨5 * w + 2 + (r.val * (w + 1) + k.val), by
                  have h1 := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at h1; have := k.isLt
                  dsimp [joinWidth, termBase, factorWidth]; omega⟩ :=
              Fin.ext (by dsimp [factorPorts, finSumFinEquiv, inputWidth]; omega)
            rw [← hq]; dsimp only [xFac]; rw [hfFac_at]
            dsimp only [factorCopyWord]
            exact congrArg (Scatter.copyWord (factorOrigin w) facIn) (Equiv.symm_apply_apply _ _)
          simp_rw [hlit]
          cases h : (List.finRange (w + 1)).all (fun k => Scatter.copyWord (factorOrigin w) facIn
              (.inr (factorChart w (finProdFinEquiv.symm r, k))))
          · simp only [decide_eq_false_iff_not]; intro hall'
            have := (List.all_eq_true.mpr (fun k _ => hall' k)).symm.trans h; cases this
          · simp only [decide_eq_true_iff]
            intro k; exact List.all_eq_true.mp h k (List.mem_finRange k)
        have hxFac_hi (q : Fin W) (hq : termBase w ≤ q.val) : xFac q = false := by
          dsimp only [xFac]; rw [hFac_hi xP q hq]; dsimp only [xP]
          rw [hPad_hi xF q (by dsimp [termBase] at hq; omega), hxF_hi q (by dsimp [termBase] at hq; omega)]
        -- Step 4: `xC = U x = fConj xFac` has `pW` on `[4w, 5w)` and `term w gW pW` on `[termBase, termBase + w*w)`!
        have hxC_p (k : Fin w) : xC ⟨4 * w + k.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ = pW k := by
          dsimp [xC, U, fConj]; rw [dite_eq_right (by dsimp [termBase]; omega)]; exact hxFac_p k
        have hxC_term (r : Fin (w * w)) :
            xC ⟨termBase w + r.val, by dsimp [W, carryJoinWidth, joinWidth]; omega⟩ =
              ShorCarryLookahead.term w gW pW (finProdFinEquiv.symm r) := by
          dsimp only [xC, U, fConj]
          rw [dite_eq_left (by omega : termBase w ≤ termBase w + r.val ∧ termBase w + r.val < termBase w + w * w)]
          change (xFac ⟨termBase w + r.val, by dsimp [W, carryJoinWidth, joinWidth]; omega⟩ ^^
              decide (∀ k : Fin (w + 1), xFac ⟨5 * w + 2 + ((termBase w + r.val - termBase w) * (w + 1) + k.val), by
                have h1 := Nat.mul_le_mul_right (w + 1) r.isLt; rw [Nat.succ_mul] at h1; have := k.isLt
                have hsub0 : termBase w + r.val - termBase w = r.val := Nat.add_sub_cancel_left _ _
                rw [hsub0]; dsimp [W, carryJoinWidth, joinWidth, termBase, factorWidth]; omega⟩ = true)) = _
          rw [hxFac_hi _ (by dsimp; omega), Bool.false_xor]
          have hsub : termBase w + r.val - termBase w = r.val := Nat.add_sub_cancel_left _ _
          simp_rw [hsub]; exact hxFac_all r
        -- Step 5: Evaluate `fRd xC` at wire `i` (`2*w ≤ i < 3*w`) via `readout_sum_bit`!
        let idxC : Fin w := ⟨i.val - 2 * w, by omega⟩
        have hqRd : readoutPorts w s (readoutChart w (.inr idxC)) = ⟨i.val, i.isLt.trans_le (carryJoinWidth_ge w W_zt)⟩ := by
          apply Fin.ext
          have hch : (readoutChart w (.inr idxC)).val = w + w * w + idxC.val := by
            simp [readoutChart, finSumFinEquiv]
          simp [readoutPorts, readoutAddress, hch, show ¬ (w + w * w + idxC.val < w) by omega,
            show ¬ (w + w * w + idxC.val < w + w * w) by omega, idxC]; omega
        rw [← hqRd]; rw [hfRd_at]
        simp only [addReadoutWord, readoutWord, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        have hP_rd : xC (readoutPorts w s (readoutChart w (.inl (.inl idxC)))) = pW idxC := by
          have hch : (readoutChart w (.inl (.inl idxC))).val = idxC.val := by
            simp [readoutChart, finSumFinEquiv]
          have hfin : readoutPorts w s (readoutChart w (.inl (.inl idxC))) =
              ⟨4 * w + idxC.val, by dsimp [W, carryJoinWidth, joinWidth, termBase]; omega⟩ :=
            Fin.ext (by simp [readoutPorts, readoutAddress, hch, idxC.isLt])
          rw [hfin]; exact hxC_p idxC
        have hO_rd : xC (readoutPorts w s (readoutChart w (.inr idxC))) = x ⟨i.val, i.isLt.trans_le (carryJoinWidth_ge w W_zt)⟩ := by
          rw [hqRd]; exact hU_c_unch x ⟨i.val, _⟩ hic_pair
        have hV_rd (r : Fin (w * w)) :
            xC (readoutPorts w s (readoutChart w (.inl (.inr r)))) =
              ShorCarryLookahead.term w gW pW (finProdFinEquiv.symm r) := by
          have hch : (readoutChart w (.inl (.inr r))).val = w + r.val := by
            simp [readoutChart, finSumFinEquiv]
          have hfin : readoutPorts w s (readoutChart w (.inl (.inr r))) =
              ⟨termBase w + r.val, by dsimp [W, carryJoinWidth, joinWidth]; omega⟩ :=
            Fin.ext (by simp [readoutPorts, readoutAddress, hch, show ¬ (w + r.val < w) by omega,
              show w + r.val < w + w * w by omega])
          rw [hfin]; exact hxC_term r
        change (xC (readoutPorts w s (readoutChart w (.inr idxC))) ^^
            LinearWriteFast.parityAt (ShorParityEmit.target w w)
              (fun j => xC (readoutPorts w s (readoutChart w (.inl (.inr j))))) idxC ^^
            xC (readoutPorts w s (readoutChart w (.inl (.inl idxC))))) = _
        rw [hP_rd, hO_rd]
        let aBV : BitVec w := BitVec.ofNat w (wordVal aW)
        let bBV : BitVec w := BitVec.ofNat w (wordVal bW)
        have haBV (k : Fin w) : aBV.getLsbD k.val = aW k := by
          rw [BitVec.getLsbD_ofNat]; simp [k.isLt, wordVal_testBit]
        have hbBV (k : Fin w) : bBV.getLsbD k.val = bW k := by
          rw [BitVec.getLsbD_ofNat]; simp [k.isLt, wordVal_testBit]
        have hv_eq (j k : Fin w) :
            (fun r => xC (readoutPorts w s (readoutChart w (.inl (.inr r))))) (finProdFinEquiv (j, k)) =
              ShorCarryLookahead.term w
                (fun r => aBV.getLsbD r.val && bBV.getLsbD r.val)
                (fun r => xor (aBV.getLsbD r.val) (bBV.getLsbD r.val)) (j, k) :=
          (hV_rd (finProdFinEquiv (j, k))).trans (by
            rw [Equiv.symm_apply_apply]
            simp only [haBV, hbBV]; rfl)
        have hsum := readout_sum_bit aBV bBV (fun r => xC (readoutPorts w s (readoutChart w (.inl (.inr r))))) hv_eq idxC
        have hsum_bit : (aBV + bBV).getLsbD idxC.val = (wordVal aW + wordVal bW).testBit idxC.val := by
          rw [BitVec.getLsbD_eq_getElem idxC.isLt, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt aW),
            Nat.mod_eq_of_lt (wordVal_lt bW), Nat.testBit_mod_two_pow, decide_eq_true idxC.isLt, Bool.true_and]
        rw [Bool.xor_assoc, Bool.xor_comm (LinearWriteFast.parityAt _ _ _)]
        have hp_eq : pW idxC = xor (aBV.getLsbD idxC.val) (bBV.getLsbD idxC.val) := by
          rw [haBV, hbBV]
        rw [hp_eq, hsum, hsum_bit]
        -- Match with `adderWord w`!
        simp only [adderWord, hic, ↓reduceIte]
        have hi_w : writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl i) =
            ⟨i.val, i.isLt.trans_le (carryJoinWidth_ge w W_zt)⟩ := hi_fin
        have ha_w : wordA (fun j => x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl j))) = aW := by
          funext k; dsimp [wordA, aW]; apply congrArg x; apply Fin.ext
          exact writePrefixLayout_left_val (3 * w) W (carryJoinWidth_ge w W_zt) ⟨k.val, by omega⟩
        have hb_w : wordB (fun j => x (writePrefixLayout (3 * w) W (carryJoinWidth_ge w W_zt) (.inl j))) = bW := by
          funext k; dsimp [wordB, bW]; apply congrArg x; apply Fin.ext
          exact writePrefixLayout_left_val (3 * w) W (carryJoinWidth_ge w W_zt) ⟨w + k.val, by omega⟩
        rw [hi_w, ha_w, hb_w]
      · -- Input wires `a, b` (`i < 2 * w`) are completely unchanged!
        rw [hFinal_outside_c x ⟨i.val, _⟩ (by dsimp; omega)]
        simp only [adderWord, hic, ↓reduceIte, hi_fin])
  · rw [ite_eq_right (fun h => hc (hclean_iff.mp h)), ite_eq_right hc]

end DepthReduction.Uniform.ArithmeticUniform
