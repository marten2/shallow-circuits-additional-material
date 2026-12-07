module

public import DepthReduction.Uniform.ArithmeticUniformRadixCol

/-! # Online Base-`B` Radix Tree Node (`emitRadixNodeOnline`) -/


@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode
open NativeBank (basis)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize (smallQuery smallQuery_eval)
open SerializedCircuitRoute (routeCircuit)
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans declaredCircuitWidth declaredCircuitWidth_coded
  decodedWidthSource writePrefixLayout writePrefixClean_iff writePrefixLayout_left_val)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


/-! ## Section 4: Online Base-`B` Radix Tree Node (`emitRadixNodeOnline`) -/

/-- Logical data width of `emitRadixNodeOnline`: `B` `K`-bit numbers plus `K`-bit output. -/
def radixNodeDataWidth (B K : ℕ) : ℕ := B * K + K

/-- Number of supplied `cosetBankKet (B^2 - 1)` banks needed by one radix node: `R_FIXED * B^2`. -/
def radixNodeBanks (R_FIXED B : ℕ) : ℕ := R_FIXED * (B * B)

/-- Logical prefix width of `emitRadixNodeOnline` including `R_FIXED * B^2` supplied banks. -/
def radixNodeLogical (R_FIXED B K : ℕ) : ℕ :=
  radixNodeDataWidth B K + radixNodeBanks R_FIXED B * cosetBankWidth (B * B - 1)

/-- Total wire width of `emitRadixNodeOnline`. -/
def radixNodeWidth (R_FIXED b B K W_add2b W_zt2b W_addK : ℕ) : ℕ :=
  let colScr := radixColWidth b B W_add2b W_zt2b - radixColLogical b B
  radixNodeLogical R_FIXED B K +
    R_FIXED * B * b +
    R_FIXED * (2 * b) +
    R_FIXED * colScr +
    b +
    (W_addK - 3 * K)

theorem radixNodeLogical_le_width (R_FIXED b B K W_add2b W_zt2b W_addK : ℕ) :
    radixNodeLogical R_FIXED B K ≤ radixNodeWidth R_FIXED b B K W_add2b W_zt2b W_addK := by
  dsimp only [radixNodeWidth]; omega

/-- Logical XOR action of `emitRadixNodeOnline`: sums `B` `K`-bit numbers mod `2^K` into output. -/
def radixNodeWord (B K : ℕ) (x : Fin (B * K + K) → Bool) : Fin (B * K + K) → Bool :=
  fun q =>
    if h : B * K ≤ q.val then
      let total := ∑ i : Fin B,
        wordVal (fun j : Fin K => x ⟨i.val * K + j.val, by
          have hi : (i.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K i.isLt
          have hj : i.val * K + j.val < (i.val + 1) * K := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          omega⟩)
      xor (x q) (total.testBit (q.val - B * K))
    else x q

/-- Online radix-`B` tree node summing `B` `K`-bit numbers mod `2^K` (`K ≤ R_FIXED * b`):
depth `32 * depth(add2b) + 4 * depth(zt2b) + depth(addK) + 454` (independent of `R_FIXED`!). -/
@[no_expose] def emitRadixNodeOnline (R_FIXED : ℕ) (bQ B_Q K_Q : Query)
    (add2b zt2b addK : Transducer) : Transducer :=
  let b := constQ bQ
  let B := constQ B_Q
  let K := constQ K_Q
  let R := smallQuery R_FIXED
  let B2 := mulQ B B
  let twoB := mulQ (smallQuery 2) b
  let dataW := addQ (mulQ B K) K
  let bankW := mulQ (mulQ twoB B2) twoB
  let banksBase := dataW
  let logW := addQ dataW (mulQ (mulQ R B2) bankW)
  let padZeroBase := logW
  let colOutBase := addQ padZeroBase (mulQ (mulQ R B) b)
  let colScrBase := addQ colOutBase (mulQ R twoB)
  let colTrans := emitRadixColumnOnline bQ B_Q add2b zt2b
  let colLog := addQ (addQ (mulQ B b) twoB) (mulQ B2 bankW)
  let colW := constQ (declaredCircuitWidth colTrans)
  let colScr := subQ colW colLog
  let hiZeroBase := addQ colScrBase (mulQ R colScr)
  let addWorkBase := addQ hiZeroBase b
  let addWork := subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K)
  let W := addQ addWorkBase addWork
  let colPort (d j : Query) : Query :=
    let Bb := mulQ B b
    chooseLtQ j Bb
      (let i := divQ j b
       let r := modQ j b
       let bitPos := addQ (mulQ d b) r
       chooseLtQ bitPos K
         (addQ (mulQ i K) bitPos)
         (addQ padZeroBase (addQ (mulQ (addQ (mulQ d B) i) b) r)))
      (chooseLtQ j (addQ Bb twoB)
        (addQ colOutBase (addQ (mulQ d twoB) (subQ j Bb)))
        (chooseLtQ j colLog
          (addQ banksBase (addQ (mulQ d (mulQ B2 bankW)) (subQ j (addQ Bb twoB))))
          (addQ colScrBase (addQ (mulQ d colScr) (subQ j colLog)))))
  let addPort (j : Query) : Query :=
    chooseLtQ j K
      (addQ colOutBase (addQ (mulQ (divQ j b) twoB) (modQ j b)))
      (chooseLtQ j (mulQ (smallQuery 2) K)
        (let idx := subQ j K
         chooseLtQ idx b
           (addQ hiZeroBase idx)
           (addQ colOutBase (addQ (mulQ (subQ (divQ idx b) (smallQuery 1)) twoB) (addQ b (modQ idx b)))))
        (chooseLtQ j (mulQ (smallQuery 3) K)
          (addQ (mulQ B K) (subQ j (mulQ (smallQuery 2) K)))
          (addQ addWorkBase (subQ j (mulQ (smallQuery 3) K)))))
  let repCol := replicateCircuit R colTrans W colPort
  let routedAdd := routeCircuit addK W (clampWireQ W addPort)
  serialGen repCol (serialGen routedAdd repCol)

/-- Base-`2^b` digit decomposition identity: summing `B` `K`-bit numbers (`K ≤ R_FIXED * b`) equals
adding the packed low `b`-bit halves and shifted high `b`-bit halves of the `R_FIXED` column sums! -/
theorem radix_node_pack_sum_mod {R_FIXED b B K : ℕ} (hb : 1 ≤ b) (hB : B = 2 ^ b) (hK : K ≤ R_FIXED * b)
    (x : Fin B → Fin K → Bool) :
    let colSum (d : Fin R_FIXED) : ℕ :=
      ∑ i : Fin B,
        wordVal (fun r : Fin b =>
          if h : d.val * b + r.val < K then x i ⟨d.val * b + r.val, h⟩ else false)
    let wordLo : Fin K → Bool := fun j =>
      (colSum ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK)⟩).testBit (j.val % b)
    let wordHi : Fin K → Bool := fun j =>
      if j.val < b then false
      else (colSum ⟨j.val / b - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) ((Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK))⟩).testBit (b + j.val % b)
    (wordVal wordLo + wordVal wordHi) % 2 ^ K = (∑ i : Fin B, wordVal (x i)) % 2 ^ K := by
  intro colSum wordLo wordHi
  have hBpos : 0 < B := by subst hB; exact Nat.two_pow_pos b
  have hcol_lt (d : Fin R_FIXED) : colSum d < 2 ^ (2 * b) := by
    have hle : colSum d ≤ ∑ _i : Fin B, (B - 1) := by
      apply Finset.sum_le_sum; intro i _
      have := wordVal_lt (fun r : Fin b => if h : d.val * b + r.val < K then x i ⟨d.val * b + r.val, h⟩ else false)
      rw [← hB] at this; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hpow : 2 ^ (2 * b) = B * B := by rw [hB, ← pow_add, show b + b = 2 * b by omega]
    have : B * (B - 1) + B = B * B := by
      have hleB : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel hleB]
    omega
  -- Express `∑ i, wordVal (x i) = ∑ d < R_FIXED, colSum d * B^d`
  have hrow_decomp (i : Fin B) :
      wordVal (x i) =
        ∑ d : Fin R_FIXED,
          wordVal (fun r : Fin b => if h : d.val * b + r.val < K then x i ⟨d.val * b + r.val, h⟩ else false) * B ^ d.val := by
    have hext : wordVal (x i) =
        wordVal (fun p : Fin (R_FIXED * b) => if h : p.val < K then x i ⟨p.val, h⟩ else false) := by
      unfold wordVal
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (R_FIXED * b) => p.val < K)]
      have hz : (∑ p ∈ Finset.univ.filter (fun p : Fin (R_FIXED * b) => ¬ p.val < K),
          (if h : p.val < K then x i ⟨p.val, h⟩ else false).toNat * 2 ^ p.val) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hz, Nat.add_zero]
      refine Finset.sum_bij (fun j _ => ⟨j.val, j.isLt.trans_le hK⟩) ?_ ?_ ?_ ?_
      · intro j _; simp [j.isLt]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro p hp; have hlt : p.val < K := (Finset.mem_filter.mp hp).2
        exact ⟨⟨p.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; simp [j.isLt]
    rw [hext]
    unfold wordVal
    rw [← (finProdFinEquiv (m := R_FIXED) (n := b)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    have hval : (finProdFinEquiv (d, r)).val = d.val * b + r.val := finProdFinEquiv_val d r
    simp only [hval, hB, ← pow_mul, ← pow_add, mul_assoc]
    apply congrArg ((if h : d.val * b + r.val < K then x i ⟨d.val * b + r.val, h⟩ else false).toNat * ·)
    rw [show d.val * b + r.val = r.val + b * d.val by ring]
  have hsum_cols : (∑ i : Fin B, wordVal (x i)) = ∑ d : Fin R_FIXED, colSum d * B ^ d.val := by
    simp_rw [hrow_decomp]
    dsimp only [colSum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Split each `colSum d = lo d + hi d * B`
  let lo (d : Fin R_FIXED) : ℕ := colSum d % B
  let hi (d : Fin R_FIXED) : ℕ := colSum d / B
  have hsplit_col (d : Fin R_FIXED) : colSum d = lo d + hi d * B := by
    dsimp only [lo, hi]
    rw [mul_comm (colSum d / B) B, add_comm]
    exact (Nat.div_add_mod (colSum d) B).symm
  have hlo_lt (d : Fin R_FIXED) : lo d < B := Nat.mod_lt _ hBpos
  have hhi_lt (d : Fin R_FIXED) : hi d < B := by
    dsimp [hi]; apply (Nat.div_lt_iff_lt_mul hBpos).mpr
    have := hcol_lt d; rw [hB, ← pow_add, show b + b = 2 * b by omega]; exact this
  -- Compare `wordVal wordLo` with `(∑ d, lo d * B^d) % 2^K` and `wordVal wordHi` with `(∑ d, hi d * B^(d+1)) % 2^K`
  have hword_bits_sum (a : Fin R_FIXED → ℕ) (ha : ∀ d, a d < B) (j : Fin (R_FIXED * b)) :
      (∑ d : Fin R_FIXED, a d * B ^ d.val).testBit j.val =
        (a ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt⟩).testBit (j.val % b) := by
    have hval_eq : (∑ d : Fin R_FIXED, a d * B ^ d.val) =
        wordVal (fun p : Fin (R_FIXED * b) =>
          (a ⟨p.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr p.isLt⟩).testBit (p.val % b)) := by
      unfold wordVal
      rw [← (finProdFinEquiv (m := R_FIXED) (n := b)).sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro d _
      have hterm (r : Fin b) :
          (finProdFinEquiv (d, r)).val = d.val * b + r.val := finProdFinEquiv_val d r
      have hdiv (r : Fin b) : (d.val * b + r.val) / b = d.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod (r : Fin b) : (d.val * b + r.val) % b = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have had : a d = wordVal (fun r : Fin b => (a d).testBit r.val) := by
        rw [wordVal_of_testBit, Nat.mod_eq_of_lt (by rw [← hB]; exact ha d)]
      conv_lhs => rw [had]
      unfold wordVal; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      simp only [hterm r, hdiv r, hmod r, hB, ← pow_mul, mul_assoc]
      rw [mul_comm (2 ^ r.val) (2 ^ (b * d.val)), ← pow_add, show b * d.val + r.val = d.val * b + r.val by ring]
    rw [hval_eq, wordVal_testBit]
  have hwordLo_eq : wordVal wordLo = (∑ d : Fin R_FIXED, lo d * B ^ d.val) % 2 ^ K := by
    rw [← wordVal_of_testBit]
    congr 1; funext j
    rw [hword_bits_sum lo hlo_lt ⟨j.val, j.isLt.trans_le hK⟩]
    dsimp [wordLo, lo]
    have hmod_pow : (colSum ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK)⟩ % B).testBit (j.val % b) =
        (colSum ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK)⟩ % 2 ^ b).testBit (j.val % b) :=
      congrArg (fun m => (colSum ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK)⟩ % m).testBit (j.val % b)) hB
    rw [hmod_pow, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and]
  have hwordHi_eq : wordVal wordHi = (∑ d : Fin R_FIXED, hi d * B ^ (d.val + 1)) % 2 ^ K := by
    rw [← wordVal_of_testBit]
    congr 1; funext j
    have hshift :
        (∑ d : Fin R_FIXED, hi d * B ^ (d.val + 1)) =
        (∑ d : Fin R_FIXED, (if h : 0 < d.val then hi ⟨d.val - 1, by omega⟩ else 0) * B ^ d.val) +
          (if h : 0 < R_FIXED then hi ⟨R_FIXED - 1, by omega⟩ * B ^ R_FIXED else 0) := by
      cases R_FIXED with
      | zero => simp
      | succ R' =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_mul, Nat.zero_add,
          Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last]
        rfl
    have hmod_drop :
        (∑ d : Fin R_FIXED, hi d * B ^ (d.val + 1)) % 2 ^ K =
        (∑ d : Fin R_FIXED, (if h : 0 < d.val then hi ⟨d.val - 1, by omega⟩ else 0) * B ^ d.val) % 2 ^ K := by
      rw [hshift]
      by_cases hR : 0 < R_FIXED
      · rw [dite_eq_left hR]
        have hdvd : 2 ^ K ∣ B ^ R_FIXED := by
          rw [hB, ← pow_mul]; exact Nat.pow_dvd_pow 2 (by rw [mul_comm]; exact hK)
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, show hi ⟨R_FIXED - 1, by omega⟩ * (2 ^ K * q) = 2 ^ K * (hi ⟨R_FIXED - 1, by omega⟩ * q) by ring,
            Nat.add_mul_mod_self_left]
      · simp [hR]
    have hmod_tb (n : ℕ) : n.testBit j.val = (n % 2 ^ K).testBit j.val := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
    rw [hmod_tb, hmod_drop, ← hmod_tb]
    rw [hword_bits_sum (fun d => if h : 0 < d.val then hi ⟨d.val - 1, by omega⟩ else 0)
      (fun d => by
        by_cases hd : 0 < d.val
        · rw [dite_eq_left hd]; exact hhi_lt _
        · rw [dite_eq_right hd]; exact hBpos) ⟨j.val, j.isLt.trans_le hK⟩]
    dsimp [wordHi, hi]
    by_cases hjb : j.val < b
    · have hd0 : j.val / b = 0 := Nat.div_eq_of_lt hjb
      simp [hjb, hd0]
    · have hdpos : 0 < j.val / b := Nat.div_pos (by omega) (by omega)
      rw [ite_eq_right hjb, dite_eq_left hdpos]
      have hdiv_lt : j.val / b - 1 < R_FIXED := by
        have hlt : j.val / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK)
        omega
      have hdiv_pow : (colSum ⟨j.val / b - 1, hdiv_lt⟩ / B).testBit (j.val % b) =
          (colSum ⟨j.val / b - 1, hdiv_lt⟩ / 2 ^ b).testBit (j.val % b) :=
        congrArg (fun m => (colSum ⟨j.val / b - 1, hdiv_lt⟩ / m).testBit (j.val % b)) hB
      rw [hdiv_pow, Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hwordLo_eq, hwordHi_eq, Nat.mod_add_mod, Nat.add_mod_mod, hsum_cols]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [hsplit_col d, Nat.add_mul, pow_succ]
  ring

theorem emitRadixNodeOnline_read (R_FIXED : ℕ) (bQ B_Q K_Q : Query)
    (add2b zt2b addK : Transducer) (t : Input)
    {b B K W_add2b W_zt2b W_addK : ℕ}
    (hb : 1 ≤ b) (hB_pow : B = 2 ^ b) (hK_le : K ≤ R_FIXED * b)
    (fitsAdd2b : 3 * (2 * b) ≤ W_add2b) (fitsZT2b : 2 * b + 1 ≤ W_zt2b) (fitsAddK : 3 * K ≤ W_addK)
    (pAdd2b : Program (Fin W_add2b)) (pZT2b : Program (Fin W_zt2b)) (pAddK : Program (Fin W_addK))
    (hbQ : bQ.eval t 0 = b) (hBQ : B_Q.eval t 0 = B) (hKQ : K_Q.eval t 0 = K)
    (hAdd2b_read : read (add2b.output t).toList = some ⟨W_add2b, pAdd2b⟩)
    (hAdd2b_act : ∀ φ : Ket (Fin (3 * (2 * b))),
      run pAdd2b (cleanPrefix fitsAdd2b φ) = cleanPrefix fitsAdd2b (φ ∘ adderWord (2 * b)))
    (hZT2b_read : read (zt2b.output t).toList = some ⟨W_zt2b, pZT2b⟩)
    (hZT2b_act : ∀ φ : Ket (Fin (2 * b + 1)),
      run pZT2b (cleanPrefix fitsZT2b φ) = cleanPrefix fitsZT2b (φ ∘ zeroTestWord (2 * b)))
    (hAddK_read : read (addK.output t).toList = some ⟨W_addK, pAddK⟩)
    (hAddK_act : ∀ φ : Ket (Fin (3 * K)),
      run pAddK (cleanPrefix fitsAddK φ) = cleanPrefix fitsAddK (φ ∘ adderWord K)) :
    let W := radixNodeWidth R_FIXED b B K W_add2b W_zt2b W_addK
    ∃ p : Program (Fin W),
      read ((emitRadixNodeOnline R_FIXED bQ B_Q K_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ ∧
      depth p = 32 * depth pAdd2b + 4 * depth pZT2b + depth pAddK + 454 ∧
      ∀ ψ : Ket (Fin (radixNodeDataWidth B K)),
        run p (catalyticInputKet (B * B - 1) (radixNodeBanks R_FIXED B) (radixNodeDataWidth B K) W
            (radixNodeLogical_le_width R_FIXED b B K W_add2b W_zt2b W_addK) ψ) =
          catalyticInputKet (B * B - 1) (radixNodeBanks R_FIXED B) (radixNodeDataWidth B K) W
            (radixNodeLogical_le_width R_FIXED b B K W_add2b W_zt2b W_addK)
            (ψ ∘ radixNodeWord B K) := by
  intro W
  have hB2_pos : 1 ≤ B * B := by
    subst hB_pow
    exact Nat.mul_pos (Nat.one_le_pow b 2 (by decide)) (Nat.one_le_pow b 2 (by decide))
  have hKc : Nat.clog 2 ((B * B - 1) + 1) = 2 * b := by subst hB_pow; exact clog2_pow2_sq b hb
  have hbankW : cosetBankWidth (B * B - 1) = (2 * b) * (B * B) * (2 * b) := by
    unfold cosetBankWidth; rw [hKc, Nat.sub_add_cancel hB2_pos]
  let uc := B * B - 1
  let M := B * B
  let bankW := cosetBankWidth uc
  let dataW := radixNodeDataWidth B K
  let logW := radixNodeLogical R_FIXED B K
  let padZeroBase := logW
  let colOutBase := padZeroBase + R_FIXED * B * b
  let colScrBase := colOutBase + R_FIXED * (2 * b)
  let colW := radixColWidth b B W_add2b W_zt2b
  let colLog := radixColLogical b B
  let colScr := colW - colLog
  let hiZeroBase := colScrBase + R_FIXED * colScr
  let addWorkBase := hiZeroBase + b
  have hcolLog_le : colLog ≤ colW := radixColLogical_le_width b B W_add2b W_zt2b
  have hW_eq : W = addWorkBase + (W_addK - 3 * K) := by
    unfold W radixNodeWidth; rfl
  -- Named queries matching `emitRadixNodeOnline`
  let b_c := constQ bQ
  let B_c := constQ B_Q
  let K_c := constQ K_Q
  let R_c := smallQuery R_FIXED
  let B2_c := mulQ B_c B_c
  let twoB_c := mulQ (smallQuery 2) b_c
  let dataW_c := addQ (mulQ B_c K_c) K_c
  let bankW_c := mulQ (mulQ twoB_c B2_c) twoB_c
  let logW_c := addQ dataW_c (mulQ (mulQ R_c B2_c) bankW_c)
  let padZeroBase_c := logW_c
  let colOutBase_c := addQ padZeroBase_c (mulQ (mulQ R_c B_c) b_c)
  let colScrBase_c := addQ colOutBase_c (mulQ R_c twoB_c)
  let colTrans := emitRadixColumnOnline bQ B_Q add2b zt2b
  let colLog_c := addQ (addQ (mulQ B_c b_c) twoB_c) (mulQ B2_c bankW_c)
  let colW_c := constQ (declaredCircuitWidth colTrans)
  let colScr_c := subQ colW_c colLog_c
  let hiZeroBase_c := addQ colScrBase_c (mulQ R_c colScr_c)
  let addWorkBase_c := addQ hiZeroBase_c b_c
  let addWork_c := subQ (constQ (declaredCircuitWidth addK)) (mulQ (smallQuery 3) K_c)
  let W_c := addQ addWorkBase_c addWork_c
  -- Read `colTrans` and `addK` widths
  obtain ⟨pCol, hpCol_read, hpCol_dep, hpCol_act⟩ :=
    emitRadixColumnOnline_read bQ B_Q add2b zt2b t hb hB_pow fitsAdd2b fitsZT2b
      pAdd2b pZT2b hbQ hBQ hAdd2b_read hAdd2b_act hZT2b_read hZT2b_act
  obtain ⟨clCol, hbytesCol, _⟩ := decodedWidthSource colTrans t pCol hpCol_read
  have hWcol_eval (i : ℕ) : colW_c.eval t i = colW := by
    rw [show colW_c = constQ (declaredCircuitWidth colTrans) from rfl, constQ_eval]
    exact declaredCircuitWidth_coded colTrans t ⟨colW, clCol⟩ hbytesCol 0
  obtain ⟨clAddK, hbytesAddK, _⟩ := decodedWidthSource addK t pAddK hAddK_read
  have hWaddK_eval : (declaredCircuitWidth addK).eval t 0 = W_addK :=
    declaredCircuitWidth_coded addK t ⟨W_addK, clAddK⟩ hbytesAddK 0
  have hW_eval (i : ℕ) : W_c.eval t i = W := by
    simp [W_c, addWork_c, addWorkBase_c, hiZeroBase_c, colScr_c, colScrBase_c, colOutBase_c,
      padZeroBase_c, logW_c, bankW_c, dataW_c, twoB_c, B2_c, R_c, K_c, B_c, b_c, colLog_c,
      addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hbQ, hBQ, hKQ, hWcol_eval, hWaddK_eval,
      hW_eq, addWorkBase, hiZeroBase, colScr, colScrBase, colOutBase, padZeroBase, logW,
      radixNodeLogical, radixNodeBanks, dataW, radixNodeDataWidth, bankW, hbankW,
      colLog, radixColLogical, radixColDataWidth, M]
  -- 1. Replicate `colTrans` `R_FIXED` times
  let colPortQ (d j : Query) : Query :=
    let Bb := mulQ B_c b_c
    chooseLtQ j Bb
      (let i := divQ j b_c
       let r := modQ j b_c
       let bitPos := addQ (mulQ d b_c) r
       chooseLtQ bitPos K_c
         (addQ (mulQ i K_c) bitPos)
         (addQ padZeroBase_c (addQ (mulQ (addQ (mulQ d B_c) i) b_c) r)))
      (chooseLtQ j (addQ Bb twoB_c)
        (addQ colOutBase_c (addQ (mulQ d twoB_c) (subQ j Bb)))
        (chooseLtQ j colLog_c
          (addQ dataW_c (addQ (mulQ d (mulQ B2_c bankW_c)) (subQ j (addQ Bb twoB_c))))
          (addQ colScrBase_c (addQ (mulQ d colScr_c) (subQ j colLog_c)))))
  let colAddr (d j : ℕ) : ℕ :=
    if j < B * b then
      let i := j / b; let r := j % b
      if d * b + r < K then i * K + (d * b + r)
      else padZeroBase + (d * B + i) * b + r
    else if j < B * b + 2 * b then colOutBase + d * (2 * b) + (j - B * b)
    else if j < colLog then dataW + d * (M * bankW) + (j - (B * b + 2 * b))
    else colScrBase + d * colScr + (j - colLog)
  have hcolAddr_lt (d : Fin R_FIXED) (j : Fin colW) : colAddr d.val j.val < W := by
    have hd := d.isLt; have hj := j.isLt
    unfold colAddr
    by_cases h1 : j.val < B * b
    · simp only [h1, ite_true]
      have hdm : j.val / b < B ∧ j.val % b < b := ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr h1, Nat.mod_lt _ (by omega)⟩
      split
      · rename_i hlt
        have hi : (j.val / b + 1) * K ≤ B * K := Nat.mul_le_mul_right K hdm.1
        have hstep : (j.val / b) * K + (d.val * b + j.val % b) < (j.val / b + 1) * K := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        dsimp [W, radixNodeWidth, radixNodeLogical, radixNodeDataWidth] at *; omega
      · have hdb : d.val * B + j.val / b < R_FIXED * B :=
          calc d.val * B + j.val / b < d.val * B + B := Nat.add_lt_add_left hdm.1 _
            _ = (d.val + 1) * B := by ring
            _ ≤ R_FIXED * B := Nat.mul_le_mul_right B hd
        have htot : (d.val * B + j.val / b) * b + j.val % b < R_FIXED * B * b :=
          calc (d.val * B + j.val / b) * b + j.val % b < (d.val * B + j.val / b) * b + b := Nat.add_lt_add_left hdm.2 _
            _ = (d.val * B + j.val / b + 1) * b := by ring
            _ ≤ (R_FIXED * B) * b := Nat.mul_le_mul_right b hdb
        dsimp [W, radixNodeWidth, padZeroBase] at *; omega
    · by_cases h2 : j.val < B * b + 2 * b
      · simp only [h1, h2, ite_false, ite_true]
        have htot : d.val * (2 * b) + (j.val - B * b) < R_FIXED * (2 * b) :=
          calc d.val * (2 * b) + (j.val - B * b) < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
            _ = (d.val + 1) * (2 * b) := by ring
            _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) hd
        dsimp [W, radixNodeWidth, colOutBase, padZeroBase] at *; omega
      · by_cases h3 : j.val < colLog
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hsub : j.val - (B * b + 2 * b) < M * bankW := by
            dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at h3 ⊢; omega
          have htot : d.val * (M * bankW) + (j.val - (B * b + 2 * b)) < R_FIXED * (M * bankW) :=
            calc d.val * (M * bankW) + (j.val - (B * b + 2 * b))
                < d.val * (M * bankW) + M * bankW := Nat.add_lt_add_left hsub _
              _ = (d.val + 1) * (M * bankW) := by ring
              _ ≤ R_FIXED * (M * bankW) := Nat.mul_le_mul_right (M * bankW) hd
          have hmul : R_FIXED * (M * bankW) = radixNodeBanks R_FIXED B * bankW := by
            unfold radixNodeBanks; ring
          dsimp only [W, radixNodeWidth, radixNodeLogical, dataW, bankW, uc] at *; omega
        · simp only [h1, h2, h3, ite_false]
          have hsub : j.val - colLog < colScr := by dsimp [colScr]; omega
          have htot : d.val * colScr + (j.val - colLog) < R_FIXED * colScr :=
            calc d.val * colScr + (j.val - colLog) < d.val * colScr + colScr := Nat.add_lt_add_left hsub _
              _ = (d.val + 1) * colScr := by ring
              _ ≤ R_FIXED * colScr := Nat.mul_le_mul_right colScr hd
          have hhi_le : colScrBase + R_FIXED * colScr ≤ W := by
            dsimp only [W, radixNodeWidth, colScrBase, colOutBase, padZeroBase, logW, colScr, colW, colLog]; omega
          omega
  -- Helper: distinct `(d, j)` never collide across `colAddr`!
  have hcol_inj_all (d₁ d₂ : Fin R_FIXED) (a b' : Fin colW) (heq : colAddr d₁.val a.val = colAddr d₂.val b'.val) :
      d₁ = d₂ ∧ a = b' := by
    have hblk (u₁ u₂ : Fin R_FIXED) (o₁ o₂ S_blk : ℕ) (ho₁ : o₁ < S_blk) (ho₂ : o₂ < S_blk)
        (h : u₁.val * S_blk + o₁ = u₂.val * S_blk + o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
      have hu : u₁.val = u₂.val := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right S_blk hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right S_blk hgt; rw [Nat.succ_mul] at this; omega
      exact ⟨Fin.ext hu, by rw [hu] at h; omega⟩
    -- Region bounds for each branch of `colAddr`
    have hreg (d : Fin R_FIXED) (j : Fin colW) :
        (j.val < B * b ∧ d.val * b + j.val % b < K ∧ colAddr d.val j.val < B * K) ∨
        (j.val < B * b ∧ ¬ (d.val * b + j.val % b < K) ∧ padZeroBase ≤ colAddr d.val j.val ∧ colAddr d.val j.val < colOutBase) ∨
        (B * b ≤ j.val ∧ j.val < B * b + 2 * b ∧ colOutBase ≤ colAddr d.val j.val ∧ colAddr d.val j.val < colScrBase) ∨
        (B * b + 2 * b ≤ j.val ∧ j.val < colLog ∧ dataW ≤ colAddr d.val j.val ∧ colAddr d.val j.val < padZeroBase) ∨
        (colLog ≤ j.val ∧ colScrBase ≤ colAddr d.val j.val ∧ colAddr d.val j.val < hiZeroBase) := by
      unfold colAddr
      by_cases h1 : j.val < B * b
      · have hdm : j.val / b < B ∧ j.val % b < b := ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr h1, Nat.mod_lt _ (by omega)⟩
        by_cases hk : d.val * b + j.val % b < K
        · left; refine ⟨h1, hk, ?_⟩
          simp only [h1, hk, ite_true]
          have hi : (j.val / b + 1) * K ≤ B * K := Nat.mul_le_mul_right K hdm.1
          rw [Nat.add_mul, Nat.one_mul] at hi; omega
        · right; left; refine ⟨h1, hk, ?_, ?_⟩
          · simp only [h1, hk, ite_true, ite_false]; omega
          · simp only [h1, hk, ite_true, ite_false]
            have hdb : d.val * B + j.val / b < R_FIXED * B :=
              calc d.val * B + j.val / b < d.val * B + B := Nat.add_lt_add_left hdm.1 _
                _ = (d.val + 1) * B := by ring
                _ ≤ R_FIXED * B := Nat.mul_le_mul_right B d.isLt
            have htot : (d.val * B + j.val / b) * b + j.val % b < R_FIXED * B * b :=
              calc (d.val * B + j.val / b) * b + j.val % b < (d.val * B + j.val / b) * b + b := Nat.add_lt_add_left hdm.2 _
                _ = (d.val * B + j.val / b + 1) * b := by ring
                _ ≤ (R_FIXED * B) * b := Nat.mul_le_mul_right b hdb
            dsimp [colOutBase]; omega
      · by_cases h2 : j.val < B * b + 2 * b
        · right; right; left; refine ⟨by omega, h2, ?_, ?_⟩
          · simp only [h1, h2, ite_false, ite_true]; omega
          · simp only [h1, h2, ite_false, ite_true]
            have htot : d.val * (2 * b) + (j.val - B * b) < R_FIXED * (2 * b) :=
              calc d.val * (2 * b) + (j.val - B * b) < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
                _ = (d.val + 1) * (2 * b) := by ring
                _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
            dsimp [colScrBase]; omega
        · by_cases h3 : j.val < colLog
          · right; right; right; left; refine ⟨by omega, h3, ?_, ?_⟩
            · simp only [h1, h2, h3, ite_false, ite_true]; omega
            · simp only [h1, h2, h3, ite_false, ite_true]
              have hsub : j.val - (B * b + 2 * b) < M * bankW := by
                dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at h3 ⊢; omega
              have htot : d.val * (M * bankW) + (j.val - (B * b + 2 * b)) < R_FIXED * (M * bankW) :=
                calc d.val * (M * bankW) + (j.val - (B * b + 2 * b))
                    < d.val * (M * bankW) + M * bankW := Nat.add_lt_add_left hsub _
                  _ = (d.val + 1) * (M * bankW) := by ring
                  _ ≤ R_FIXED * (M * bankW) := Nat.mul_le_mul_right (M * bankW) d.isLt
              have hmul : R_FIXED * (M * bankW) = radixNodeBanks R_FIXED B * bankW := by
                unfold radixNodeBanks; ring
              dsimp only [padZeroBase, logW, radixNodeLogical, dataW, bankW, uc] at *; omega
          · right; right; right; right; refine ⟨by omega, ?_, ?_⟩
            · simp only [h1, h2, h3, ite_false]; omega
            · simp only [h1, h2, h3, ite_false]
              have hsub : j.val - colLog < colScr := by dsimp [colScr]; have := j.isLt; omega
              have htot : d.val * colScr + (j.val - colLog) < R_FIXED * colScr :=
                calc d.val * colScr + (j.val - colLog) < d.val * colScr + colScr := Nat.add_lt_add_left hsub _
                  _ = (d.val + 1) * colScr := by ring
                  _ ≤ R_FIXED * colScr := Nat.mul_le_mul_right colScr d.isLt
              dsimp [hiZeroBase]; omega
    have hord : B * K ≤ dataW ∧ dataW ≤ padZeroBase ∧ padZeroBase ≤ colOutBase ∧
        colOutBase ≤ colScrBase ∧ colScrBase ≤ hiZeroBase := by
      dsimp [hiZeroBase, colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical, dataW, radixNodeDataWidth]; omega
    have hBb_colLog : B * b + 2 * b ≤ colLog := by
      dsimp only [colLog, radixColLogical, radixColDataWidth]; omega
    rcases hreg d₁ a with ⟨ha1, hak, haR⟩ | ⟨ha1, hak, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, haL, haR⟩ <;>
    rcases hreg d₂ b' with ⟨hb1, hbk, hbR⟩ | ⟨hb1, hbk, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hbL, hbR⟩
    all_goals try omega
    · -- both in `[0, B * K)`
      simp only [colAddr, ha1, hak, hb1, hbk, ite_true] at heq
      have hi1 : a.val / b < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr ha1
      have hi2 : b'.val / b < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr hb1
      have hr1 : a.val % b < b := Nat.mod_lt _ (by omega)
      have hr2 : b'.val % b < b := Nat.mod_lt _ (by omega)
      have hdiv_K : a.val / b = b'.val / b := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right K hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right K hgt; rw [Nat.succ_mul] at this; omega
      have hpos_eq : d₁.val * b + a.val % b = d₂.val * b + b'.val % b := by rw [hdiv_K] at heq; omega
      have ⟨hd, hm⟩ := hblk d₁ d₂ (a.val % b) (b'.val % b) b hr1 hr2 hpos_eq
      exact ⟨hd, Fin.ext (by rw [← Nat.div_add_mod a.val b, ← Nat.div_add_mod b'.val b, hdiv_K, hm])⟩
    · -- both in `padZero`
      simp only [colAddr, ha1, hak, hb1, hbk, ite_true, ite_false] at heq
      have hr1 : a.val % b < b := Nat.mod_lt _ (by omega)
      have hr2 : b'.val % b < b := Nat.mod_lt _ (by omega)
      have hi1 : a.val / b < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr ha1
      have hi2 : b'.val / b < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr hb1
      have hq_eq : (d₁.val * B + a.val / b) * b + a.val % b = (d₂.val * B + b'.val / b) * b + b'.val % b := by omega
      have hdb_eq : d₁.val * B + a.val / b = d₂.val * B + b'.val / b := by
        have h1 := congrArg (· / b) hq_eq
        rw [Nat.mul_comm _ b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, Nat.add_zero,
            Nat.mul_comm _ b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, Nat.add_zero] at h1
        exact h1
      have hm_eq : a.val % b = b'.val % b := by rw [hdb_eq] at hq_eq; omega
      have ⟨hd, hi⟩ := hblk d₁ d₂ (a.val / b) (b'.val / b) B hi1 hi2 hdb_eq
      exact ⟨hd, Fin.ext (by rw [← Nat.div_add_mod a.val b, ← Nat.div_add_mod b'.val b, hi, hm_eq])⟩
    · -- both in `colOut`
      simp only [colAddr, show ¬ a.val < B * b by omega, ha2, show ¬ b'.val < B * b by omega, hb2, ite_false, ite_true] at heq
      have ⟨hd, ho⟩ := hblk d₁ d₂ (a.val - B * b) (b'.val - B * b) (2 * b) (by omega) (by omega) (by omega)
      exact ⟨hd, Fin.ext (by omega)⟩
    · -- both in `banks`
      simp only [colAddr, show ¬ a.val < B * b by omega, show ¬ a.val < B * b + 2 * b by omega, ha2,
        show ¬ b'.val < B * b by omega, show ¬ b'.val < B * b + 2 * b by omega, hb2, ite_false, ite_true] at heq
      have ho1 : a.val - (B * b + 2 * b) < M * bankW := by dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at ha2 ⊢; omega
      have ho2 : b'.val - (B * b + 2 * b) < M * bankW := by dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at hb2 ⊢; omega
      have ⟨hd, ho⟩ := hblk d₁ d₂ (a.val - (B * b + 2 * b)) (b'.val - (B * b + 2 * b)) (M * bankW) ho1 ho2 (by omega)
      exact ⟨hd, Fin.ext (by omega)⟩
    · -- both in `colScr`
      simp only [colAddr, show ¬ a.val < B * b by omega, show ¬ a.val < B * b + 2 * b by omega,
        show ¬ a.val < colLog by omega, show ¬ b'.val < B * b by omega, show ¬ b'.val < B * b + 2 * b by omega,
        show ¬ b'.val < colLog by omega, ite_false] at heq
      have ho1 : a.val - colLog < colScr := by dsimp [colScr]; have := a.isLt; omega
      have ho2 : b'.val - colLog < colScr := by dsimp [colScr]; have := b'.isLt; omega
      have ⟨hd, ho⟩ := hblk d₁ d₂ (a.val - colLog) (b'.val - colLog) colScr ho1 ho2 (by omega)
      exact ⟨hd, Fin.ext (by omega)⟩
  let eCol (d : Fin R_FIXED) : Fin colW ↪ Fin W :=
    ⟨fun j => ⟨colAddr d.val j.val, hcolAddr_lt d j⟩, fun a b' hab =>
      (hcol_inj_all d d a b' (congrArg Fin.val hab)).2⟩
  have heCol_disj : ∀ d₁ d₂ : Fin R_FIXED, d₁ ≠ d₂ → ∀ a b', eCol d₁ a ≠ eCol d₂ b' :=
    fun d₁ d₂ hne a b' hab => hne (hcol_inj_all d₁ d₂ a b' (congrArg Fin.val hab)).1
  obtain ⟨hRepCol_read, _⟩ := replicateCircuit_read_of_read R_c colTrans W_c colPortQ t
    colAddr pCol eCol heCol_disj hpCol_read (smallQuery_eval R_FIXED t 0) (hW_eval 0)
    (fun dQ jQ i _ => by
      simp [colPortQ, colScrBase_c, colScr_c, colOutBase_c, padZeroBase_c, logW_c, colLog_c,
        bankW_c, dataW_c, twoB_c, B2_c, R_c, K_c, B_c, b_c, chooseLtQ_eval, addQ_eval, subQ_eval,
        mulQ_eval, divQ_eval, modQ_eval, constQ_eval, smallQuery_eval, hbQ, hBQ, hKQ, hWcol_eval,
        colAddr, colScrBase, colScr, colOutBase, padZeroBase, logW, radixNodeLogical, radixNodeBanks,
        colLog, radixColLogical, radixColDataWidth, dataW, radixNodeDataWidth, bankW, hbankW, uc, M,
        Nat.add_assoc])
    (fun _ _ => rfl)
  -- 2. Route `addK`
  let addPortQ (j : Query) : Query :=
    chooseLtQ j K_c
      (addQ colOutBase_c (addQ (mulQ (divQ j b_c) twoB_c) (modQ j b_c)))
      (chooseLtQ j (mulQ (smallQuery 2) K_c)
        (let idx := subQ j K_c
         chooseLtQ idx b_c
           (addQ hiZeroBase_c idx)
           (addQ colOutBase_c (addQ (mulQ (subQ (divQ idx b_c) (smallQuery 1)) twoB_c) (addQ b_c (modQ idx b_c)))))
        (chooseLtQ j (mulQ (smallQuery 3) K_c)
          (addQ (mulQ B_c K_c) (subQ j (mulQ (smallQuery 2) K_c)))
          (addQ addWorkBase_c (subQ j (mulQ (smallQuery 3) K_c)))))
  let addAddr (j : ℕ) : ℕ :=
    if j < K then colOutBase + (j / b) * (2 * b) + j % b
    else if j < 2 * K then
      let idx := j - K
      if idx < b then hiZeroBase + idx
      else colOutBase + (idx / b - 1) * (2 * b) + (b + idx % b)
    else if j < 3 * K then B * K + (j - 2 * K)
    else addWorkBase + (j - 3 * K)
  have haddAddr_lt (j : Fin W_addK) : addAddr j.val < W := by
    have hj := j.isLt
    unfold addAddr
    by_cases h1 : j.val < K
    · simp only [h1, ite_true]
      have hd : j.val / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (h1.trans_le hK_le)
      have hm : j.val % b < b := Nat.mod_lt _ (by omega)
      have htot : (j.val / b) * (2 * b) + j.val % b < R_FIXED * (2 * b) :=
        calc (j.val / b) * (2 * b) + j.val % b < (j.val / b) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
          _ = (j.val / b + 1) * (2 * b) := by ring
          _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) hd
      dsimp [W, radixNodeWidth, colOutBase, padZeroBase] at *; omega
    · by_cases h2 : j.val < 2 * K
      · simp only [h1, h2, ite_false, ite_true]
        split
        · rename_i hlt
          have hhiW : hiZeroBase + b ≤ W := by
            dsimp only [W, radixNodeWidth, hiZeroBase, colScrBase, colOutBase, padZeroBase, logW, colScr, colW, colLog]; omega
          omega
        · rename_i hge
          have hd : (j.val - K) / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hd1 : 1 ≤ (j.val - K) / b := Nat.div_pos (by omega) (by omega)
          have hm : (j.val - K) % b < b := Nat.mod_lt _ (by omega)
          have htot : ((j.val - K) / b - 1) * (2 * b) + (b + (j.val - K) % b) < R_FIXED * (2 * b) :=
            calc ((j.val - K) / b - 1) * (2 * b) + (b + (j.val - K) % b)
                < ((j.val - K) / b - 1) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
              _ = (((j.val - K) / b - 1) + 1) * (2 * b) := by ring
              _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
          dsimp [W, radixNodeWidth, colOutBase, padZeroBase] at *; omega
      · by_cases h3 : j.val < 3 * K
        · simp only [h1, h2, h3, ite_false, ite_true]
          dsimp [W, radixNodeWidth, radixNodeLogical, radixNodeDataWidth] at *; omega
        · simp only [h1, h2, h3, ite_false]
          have haddW : addWorkBase + (W_addK - 3 * K) = W := by
            dsimp only [W, radixNodeWidth, addWorkBase, hiZeroBase, colScrBase, colOutBase, padZeroBase, logW, colScr, colW, colLog]
          omega
  let eAdd : Fin W_addK ↪ Fin W :=
    ⟨fun j => ⟨addAddr j.val, haddAddr_lt j⟩, by
      intro a b' hab
      have h : addAddr a.val = addAddr b'.val := congrArg Fin.val hab
      have hblk (u₁ u₂ o₁ o₂ : ℕ) (ho₁ : o₁ < 2 * b) (ho₂ : o₂ < 2 * b)
          (heq : u₁ * (2 * b) + o₁ = u₂ * (2 * b) + o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
        have hu : u₁ = u₂ := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.mul_le_mul_right (2 * b) hlt; rw [Nat.succ_mul] at this; omega
          · have := Nat.mul_le_mul_right (2 * b) hgt; rw [Nat.succ_mul] at this; omega
        exact ⟨hu, by rw [hu] at heq; omega⟩
      have hreg (j : Fin W_addK) :
          (j.val < K ∧ colOutBase ≤ addAddr j.val ∧ addAddr j.val < colScrBase) ∨
          (K ≤ j.val ∧ j.val < 2 * K ∧ j.val - K < b ∧ hiZeroBase ≤ addAddr j.val ∧ addAddr j.val < addWorkBase) ∨
          (K ≤ j.val ∧ j.val < 2 * K ∧ b ≤ j.val - K ∧ colOutBase ≤ addAddr j.val ∧ addAddr j.val < colScrBase) ∨
          (2 * K ≤ j.val ∧ j.val < 3 * K ∧ B * K ≤ addAddr j.val ∧ addAddr j.val < dataW) ∨
          (3 * K ≤ j.val ∧ addWorkBase ≤ addAddr j.val) := by
        unfold addAddr
        by_cases h1 : j.val < K
        · left; refine ⟨h1, ?_, ?_⟩
          · simp only [h1, ite_true]; omega
          · simp only [h1, ite_true]
            have hd : j.val / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (h1.trans_le hK_le)
            have hm : j.val % b < b := Nat.mod_lt _ (by omega)
            have htot : (j.val / b) * (2 * b) + j.val % b < R_FIXED * (2 * b) :=
              calc (j.val / b) * (2 * b) + j.val % b < (j.val / b) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
                _ = (j.val / b + 1) * (2 * b) := by ring
                _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) hd
            dsimp [colScrBase]; omega
        · by_cases h2 : j.val < 2 * K
          · by_cases h3 : j.val - K < b
            · right; left; refine ⟨by omega, h2, h3, ?_, ?_⟩
              · simp [h1, h2, h3]
              · simp only [h1, h2, h3, ite_false, ite_true]; dsimp [addWorkBase]; omega
            · right; right; left; refine ⟨by omega, h2, by omega, ?_, ?_⟩
              · simp only [h1, h2, h3, ite_false, ite_true]; omega
              · simp only [h1, h2, h3, ite_false, ite_true]
                have hd : (j.val - K) / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
                have hd1 : 1 ≤ (j.val - K) / b := Nat.div_pos (by omega) (by omega)
                have hm : (j.val - K) % b < b := Nat.mod_lt _ (by omega)
                have htot : ((j.val - K) / b - 1) * (2 * b) + (b + (j.val - K) % b) < R_FIXED * (2 * b) :=
                  calc ((j.val - K) / b - 1) * (2 * b) + (b + (j.val - K) % b)
                      < ((j.val - K) / b - 1) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
                    _ = (((j.val - K) / b - 1) + 1) * (2 * b) := by ring
                    _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
                dsimp [colScrBase]; omega
          · by_cases h3 : j.val < 3 * K
            · right; right; right; left; refine ⟨by omega, h3, ?_, ?_⟩
              · simp [h1, h2, h3]
              · simp only [h1, h2, h3, ite_false, ite_true]; dsimp [dataW, radixNodeDataWidth]; omega
            · right; right; right; right; refine ⟨by omega, ?_⟩; simp [h1, h2, h3]
      have hord : dataW ≤ colOutBase ∧ colOutBase ≤ colScrBase ∧ colScrBase ≤ hiZeroBase ∧ hiZeroBase ≤ addWorkBase := by
        dsimp [addWorkBase, hiZeroBase, colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical, dataW]; omega
      rcases hreg a with ⟨ha1, haL, haR⟩ | ⟨ha1, ha2, ha3, haL, haR⟩ | ⟨ha1, ha2, ha3, haL, haR⟩ | ⟨ha1, ha2, haL, haR⟩ | ⟨ha1, haL⟩ <;>
      rcases hreg b' with ⟨hb1, hbL, hbR⟩ | ⟨hb1, hb2, hb3, hbL, hbR⟩ | ⟨hb1, hb2, hb3, hbL, hbR⟩ | ⟨hb1, hb2, hbL, hbR⟩ | ⟨hb1, hbL⟩
      all_goals try omega
      · simp only [addAddr, ha1, hb1, ite_true] at h
        have ⟨hd, hm⟩ := hblk (a.val / b) (b'.val / b) (a.val % b) (b'.val % b)
          ((Nat.mod_lt _ (by omega)).trans (by omega)) ((Nat.mod_lt _ (by omega)).trans (by omega)) (by omega)
        exact Fin.ext (by rw [← Nat.div_add_mod a.val b, ← Nat.div_add_mod b'.val b, hd, hm])
      · simp only [addAddr, ha1, show ¬ b'.val < K by omega, hb2, show ¬ b'.val - K < b by omega, ite_true, ite_false] at h
        have ⟨_, hm⟩ := hblk (a.val / b) ((b'.val - K) / b - 1) (a.val % b) (b + (b'.val - K) % b)
          ((Nat.mod_lt _ (by omega)).trans (by omega)) (by have := Nat.mod_lt (b'.val - K) (by omega : 0 < b); omega) (by omega)
        have := Nat.mod_lt a.val (by omega : 0 < b); omega
      · simp only [addAddr, show ¬ a.val < K by omega, ha2, ha3, show ¬ b'.val < K by omega, hb2, hb3, ite_false, ite_true] at h
        exact Fin.ext (by omega)
      · simp only [addAddr, show ¬ a.val < K by omega, ha2, show ¬ a.val - K < b by omega, hb1, ite_false, ite_true] at h
        have ⟨_, hm⟩ := hblk ((a.val - K) / b - 1) (b'.val / b) (b + (a.val - K) % b) (b'.val % b)
          (by have := Nat.mod_lt (a.val - K) (by omega : 0 < b); omega) ((Nat.mod_lt _ (by omega)).trans (by omega)) (by omega)
        have := Nat.mod_lt b'.val (by omega : 0 < b); omega
      · simp only [addAddr, show ¬ a.val < K by omega, ha2, show ¬ a.val - K < b by omega,
          show ¬ b'.val < K by omega, hb2, show ¬ b'.val - K < b by omega, ite_false, ite_true] at h
        have hd1 : 1 ≤ (a.val - K) / b := Nat.div_pos ha3 (by omega)
        have hd2 : 1 ≤ (b'.val - K) / b := Nat.div_pos hb3 (by omega)
        have ⟨hd, hm⟩ := hblk ((a.val - K) / b - 1) ((b'.val - K) / b - 1) (b + (a.val - K) % b) (b + (b'.val - K) % b)
          (by have := Nat.mod_lt (a.val - K) (by omega : 0 < b); omega)
          (by have := Nat.mod_lt (b'.val - K) (by omega : 0 < b); omega) (by omega)
        have hdiv : (a.val - K) / b = (b'.val - K) / b := by omega
        have hsub : a.val - K = b'.val - K := by
          rw [← Nat.div_add_mod (a.val - K) b, ← Nat.div_add_mod (b'.val - K) b, hdiv]; omega
        exact Fin.ext (by omega)
      · simp only [addAddr, show ¬ a.val < K by omega, show ¬ a.val < 2 * K by omega, ha2,
          show ¬ b'.val < K by omega, show ¬ b'.val < 2 * K by omega, hb2, ite_false, ite_true] at h
        exact Fin.ext (by omega)
      · simp only [addAddr, show ¬ a.val < K by omega, show ¬ a.val < 2 * K by omega, show ¬ a.val < 3 * K by omega,
          show ¬ b'.val < K by omega, show ¬ b'.val < 2 * K by omega, show ¬ b'.val < 3 * K by omega, ite_false] at h
        exact Fin.ext (by omega)⟩
  have heCol_val (d : Fin R_FIXED) (j : Fin colW) : (eCol d j).val = colAddr d.val j.val := rfl
  have heAdd_val (j : Fin W_addK) : (eAdd j).val = addAddr j.val := rfl
  let clampedAdd (j : ℕ) : ℕ := if addAddr j < W then addAddr j else 0
  obtain ⟨hAdd_routed_read, _⟩ := routeCircuit_read_of_read addK W_c (clampWireQ W_c addPortQ) t clampedAdd pAddK eAdd hAddK_read
    hW_eval
    (fun q i => by
      simp [clampWireQ, addPortQ, W_c, addWork_c, addWorkBase_c, hiZeroBase_c, colScr_c, colScrBase_c, colOutBase_c,
        padZeroBase_c, logW_c, colLog_c, bankW_c, dataW_c, twoB_c, B2_c, R_c, K_c, B_c, b_c,
        chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, constQ_eval,
        smallQuery_eval, hbQ, hBQ, hKQ, hWcol_eval, hWaddK_eval, clampedAdd, addAddr, W, radixNodeWidth,
        addWorkBase, hiZeroBase, colScr, colW, colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical,
        radixNodeBanks, colLog, radixColLogical, radixColDataWidth, dataW, radixNodeDataWidth, bankW,
        hbankW, uc, M, Nat.add_assoc])
    (fun j => by dsimp [clampedAdd]; rw [ite_eq_left (haddAddr_lt j), heAdd_val])
    (fun j => by dsimp [clampedAdd]; split_ifs <;> omega)
  -- Assemble `p = pRepCol ++ (pAddR ++ pRepCol)`
  let pRepCol : Program (Fin W) := repProgram eCol heCol_disj pCol
  let pAddR : Program (Fin W) := pAddK.map (Layer.rename eAdd)
  let p : Program (Fin W) := pRepCol ++ (pAddR ++ pRepCol)
  have hp_read : read ((emitRadixNodeOnline R_FIXED bQ B_Q K_Q add2b zt2b addK).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hRepCol_read (serialGen_read _ _ t W _ _ hAdd_routed_read hRepCol_read)
  have hp_dep : depth p = 32 * depth pAdd2b + 4 * depth pZT2b + depth pAddK + 454 := by
    simp only [p, pRepCol, pAddR, depth, List.length_append, List.length_map]
    have d1 : (repProgram eCol heCol_disj pCol).length = pCol.length := repProgram_depth eCol heCol_disj pCol
    have d2 : pCol.length = 16 * pAdd2b.length + 2 * pZT2b.length + 227 := hpCol_dep
    omega
  refine ⟨p, hp_read, hp_dep, fun ψ => ?_⟩
  -- Semantic proof via `run_repProgram_catalytic_perm` + `placed_cleanPrefix_perm`!
  let S_tot := radixNodeBanks R_FIXED B
  let bankWire (s : Fin S_tot) (j : Fin bankW) : Fin W :=
    ⟨dataW + s.val * bankW + j.val, by
      have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right _ s.isLt
      have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      dsimp only [W, radixNodeWidth, radixNodeLogical, dataW, S_tot, bankW, uc] at *; omega⟩
  let bankSlot (d : Fin R_FIXED) (m : Fin M) : Fin S_tot :=
    ⟨d.val * M + m.val, by
      have hd : (d.val + 1) * M ≤ R_FIXED * M := Nat.mul_le_mul_right M d.isLt
      have hm : d.val * M + m.val < (d.val + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left m.isLt _
      dsimp only [S_tot, radixNodeBanks, M] at *; omega⟩
  have hbank_inj (d : Fin R_FIXED) : Function.Injective (bankSlot d) := by
    intro m₁ m₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [bankSlot] at this; omega)
  have hbank_match (d : Fin R_FIXED) (m : Fin M) (j : Fin bankW) :
      eCol d ⟨radixColDataWidth b B + m.val * bankW + j.val, by
        have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right _ m.isLt
        have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        have := hcolLog_le; dsimp only [colW, colLog, radixColLogical, M, bankW, uc] at this hm hj ⊢; omega⟩ =
      bankWire (bankSlot d m) j := by
    apply Fin.ext
    rw [heCol_val]
    dsimp only [colAddr, bankWire, bankSlot, radixColDataWidth]
    have hm : (m.val + 1) * bankW ≤ M * bankW := Nat.mul_le_mul_right _ m.isLt
    have hj : m.val * bankW + j.val < (m.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at hm hj ⊢; omega)]
    have hmul : (d.val * M + m.val) * bankW = d.val * (M * bankW) + m.val * bankW := by ring
    omega
  have hbank_disj_data (d : Fin R_FIXED) (i : Fin (radixColDataWidth b B)) (s : Fin S_tot) (j : Fin bankW) :
      eCol d ⟨i.val, i.isLt.trans_le (by have := hcolLog_le; dsimp only [colW, colLog, radixColLogical] at this ⊢; omega)⟩ ≠
      bankWire s j := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [heCol_val] at hv
    dsimp only [colAddr, bankWire] at hv
    have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right _ s.isLt
    have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    by_cases h1 : i.val < B * b
    · simp only [h1, ite_true] at hv
      have hdm : i.val / b < B := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
      split at hv
      · rename_i hlt
        have hi : (i.val / b + 1) * K ≤ B * K := Nat.mul_le_mul_right K hdm
        rw [Nat.add_mul, Nat.one_mul] at hi
        dsimp [dataW, radixNodeDataWidth] at *; omega
      · dsimp only [padZeroBase, logW, radixNodeLogical, dataW, S_tot, bankW, uc] at *; omega
    · have h2 : i.val < B * b + 2 * b := i.isLt
      simp only [h1, h2, ite_false, ite_true] at hv
      dsimp only [colOutBase, padZeroBase, logW, radixNodeLogical, dataW, S_tot, bankW, uc] at *; omega
  have hbank_disj_other (d : Fin R_FIXED) (s : Fin S_tot) (j : Fin bankW)
      (hnot : ∀ m : Fin M, bankSlot d m ≠ s) (k : Fin colW) (hk : radixColDataWidth b B ≤ k.val) :
      eCol d k ≠ bankWire s j := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [heCol_val] at hv
    dsimp only [colAddr, bankWire] at hv
    have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right _ s.isLt
    have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    have h1 : ¬ k.val < B * b := by dsimp [radixColDataWidth] at hk; omega
    have h2 : ¬ k.val < B * b + 2 * b := by dsimp [radixColDataWidth] at hk; omega
    by_cases h3 : k.val < colLog
    · simp only [h1, h2, h3, ite_false, ite_true] at hv
      have hbw_pos : 0 < bankW := by dsimp only [bankW, uc]; rw [hbankW]; exact Nat.mul_pos (Nat.mul_pos (by omega) hB2_pos) (by omega)
      have ho : k.val - (B * b + 2 * b) < M * bankW := by dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at h3 ⊢; omega
      let mVal := (k.val - (B * b + 2 * b)) / bankW
      have hm_lt : mVal < M := (Nat.div_lt_iff_lt_mul hbw_pos).mpr ho
      have hm_mod : (k.val - (B * b + 2 * b)) % bankW < bankW := Nat.mod_lt _ hbw_pos
      have hmul : d.val * (M * bankW) + (k.val - (B * b + 2 * b)) =
          (d.val * M + mVal) * bankW + (k.val - (B * b + 2 * b)) % bankW := by
        have hdm := Nat.div_add_mod (k.val - (B * b + 2 * b)) bankW
        dsimp [mVal]
        calc d.val * (M * bankW) + (k.val - (B * b + 2 * b))
            = d.val * (M * bankW) + (bankW * ((k.val - (B * b + 2 * b)) / bankW) + (k.val - (B * b + 2 * b)) % bankW) := by rw [hdm]
          _ = (d.val * M + (k.val - (B * b + 2 * b)) / bankW) * bankW + (k.val - (B * b + 2 * b)) % bankW := by ring
      have hdiv_eq : d.val * M + mVal = s.val := by
        have hq : (d.val * M + mVal) * bankW + (k.val - (B * b + 2 * b)) % bankW = s.val * bankW + j.val := by omega
        have h1 := congrArg (· / bankW) hq
        rw [Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt hm_mod, Nat.add_zero,
            Nat.mul_comm _ bankW, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at h1
        exact h1
      exact hnot ⟨mVal, hm_lt⟩ (Fin.ext hdiv_eq)
    · simp only [h1, h2, h3, ite_false] at hv
      dsimp only [colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical, dataW, S_tot, bankW, uc] at *; omega
  have hcolData_le : radixColDataWidth b B ≤ colW := by
    have := hcolLog_le; dsimp only [colLog, radixColLogical] at this; omega
  let fCol := repPlacedInvolutive hcolData_le eCol (radixColWord b B)
  let fAdd := placedInvolutive fitsAddK eAdd (adderWord K)
  have hfCol_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < colOutBase ∨ colScrBase ≤ q.val) :
      fCol x q = x q := by
    dsimp only [fCol]
    by_cases hex : ∃ (d : Fin R_FIXED) (i : Fin (radixColDataWidth b B)),
        eCol d ⟨i.val, i.isLt.trans_le hcolData_le⟩ = q
    · obtain ⟨d, i, rfl⟩ := hex
      rw [repPlacedInvolutive_at_data hcolData_le eCol heCol_disj]
      have hi : i.val < B * b := by
        by_contra hge
        have hval : (eCol d ⟨i.val, i.isLt.trans_le hcolData_le⟩).val = colOutBase + d.val * (2 * b) + (i.val - B * b) := by
          rw [heCol_val]; dsimp only [colAddr]
          rw [ite_eq_right hge, ite_eq_left (by have := i.isLt; dsimp only [radixColDataWidth] at this; omega)]
        have htot : d.val * (2 * b) + (i.val - B * b) < R_FIXED * (2 * b) :=
          calc d.val * (2 * b) + (i.val - B * b) < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left (by have := i.isLt; dsimp [radixColDataWidth] at this; omega) _
            _ = (d.val + 1) * (2 * b) := by ring
            _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
        dsimp [colScrBase] at hq; omega
      simp [radixColWord, show ¬ B * b ≤ i.val by omega]
    · exact repPlacedInvolutive_outside hcolData_le eCol (radixColWord b B) x q (fun d i hi => hex ⟨d, i, hi⟩)
  have hfCol_out (x : Fin W → Bool) (d : Fin R_FIXED) (k : Fin (2 * b)) :
      fCol x ⟨colOutBase + d.val * (2 * b) + k.val, by
        have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
          calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
            _ = (d.val + 1) * (2 * b) := by ring
            _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
        dsimp [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ =
        xor (x ⟨colOutBase + d.val * (2 * b) + k.val, by
          have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
            calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
              _ = (d.val + 1) * (2 * b) := by ring
              _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
          dsimp [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩)
          ((∑ i : Fin B, wordVal (fun r : Fin b =>
            x (eCol d ⟨i.val * b + r.val, by
              have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
              have hr : i.val * b + r.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
              have := hcolLog_le; dsimp [colLog, radixColLogical, radixColDataWidth] at this ⊢; omega⟩))).testBit k.val) := by
    have he : eCol d ⟨B * b + k.val, by have := hcolData_le; dsimp [radixColDataWidth] at this; omega⟩ =
        ⟨colOutBase + d.val * (2 * b) + k.val, by
          have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
            calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
              _ = (d.val + 1) * (2 * b) := by ring
              _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
          dsimp [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ := by
      apply Fin.ext; rw [heCol_val]; dsimp only [colAddr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fCol]
    rw [← he, repPlacedInvolutive_at_data hcolData_le eCol heCol_disj (radixColWord b B) x d ⟨B * b + k.val, by dsimp [radixColDataWidth]; omega⟩]
    simp only [radixColWord, show B * b ≤ B * b + k.val by omega, ↓reduceDIte, Nat.add_sub_cancel_left, he]
  have hfAdd_other (x : Fin W → Bool) (q : Fin W) (hq : q.val < B * K ∨ dataW ≤ q.val) :
      fAdd x q = x q := by
    dsimp only [fAdd]
    by_cases hex : ∃ i : Fin (3 * K), eAdd ⟨i.val, i.isLt.trans_le fitsAddK⟩ = q
    · obtain ⟨i, rfl⟩ := hex
      rw [placedInvolutive_at_data]
      have hi : i.val < 2 * K := by
        by_contra hge
        have hv : (eAdd ⟨i.val, i.isLt.trans_le fitsAddK⟩).val = B * K + (i.val - 2 * K) := by
          rw [heAdd_val]; dsimp only [addAddr]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left i.isLt]
        dsimp [dataW, radixNodeDataWidth] at hq; omega
      simp [adderWord, show ¬ 2 * K ≤ i.val by omega]
    · by_cases hin : q ∈ Set.range eAdd
      · obtain ⟨j, rfl⟩ := hin
        have hj : 3 * K ≤ j.val := by
          by_contra hlt; exact hex ⟨⟨j.val, by omega⟩, rfl⟩
        exact placedInvolutive_at_scratch fitsAddK eAdd (adderWord K) x j hj
      · exact placedInvolutive_outside fitsAddK eAdd (adderWord K) x q hin
  -- Chain the 3 steps (`pRepCol ++ pAddR ++ pRepCol`)!
  let ψ0 := catalyticInputKet uc S_tot dataW W (radixNodeLogical_le_width R_FIXED b B K W_add2b W_zt2b W_addK) ψ
  let ψ0Core (x : Fin W → Bool) : ℂ :=
    if ∀ q : Fin W, logW ≤ q.val → x q = false then
      ψ (fun i : Fin dataW => x ⟨i.val, i.isLt.trans_le (by dsimp only [W, radixNodeWidth, radixNodeLogical, dataW]; omega)⟩)
    else 0
  have hψ0_fac (x : Fin W → Bool) :
      ψ0 x = (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j))) * ψ0Core x := by
    unfold ψ0 catalyticInputKet ψ0Core
    have hlog_def : dataW + S_tot * cosetBankWidth uc = logW := rfl
    simp only [hlog_def]
    by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
    · rw [ite_eq_left hsc, ite_eq_left hsc, mul_comm]
    · rw [ite_eq_right hsc, ite_eq_right hsc, mul_zero]
  have hS1 : run pRepCol ψ0 = ψ0 ∘ fCol := by
    refine run_repProgram_catalytic_perm hcolLog_le eCol heCol_disj pCol (radixColWord b B) hpCol_act
      bankWire bankSlot hbank_inj hbank_match hbank_disj_data hbank_disj_other ψ0 ψ0Core hψ0_fac ?_ ?_
    · intro x y hxy hsc
      dsimp only [ψ0Core]
      have hdata (q : Fin W) (hq : q.val < dataW) : x q = y q := by
        apply hxy q; intro d k hk heq
        have hv := congrArg Fin.val heq; rw [heCol_val] at hv; dsimp only [colAddr] at hv
        have h1 : ¬ k.val < B * b := by dsimp [radixColDataWidth] at hk; omega
        have h2 : ¬ k.val < B * b + 2 * b := by dsimp [radixColDataWidth] at hk; omega
        by_cases h3 : k.val < colLog <;> simp only [h1, h2, h3, ite_false, ite_true] at hv <;>
          (dsimp [colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical, dataW] at *; omega)
      have hsc_all (q : Fin W) (hq : logW ≤ q.val) : x q = y q := by
        by_cases hcs : colScrBase ≤ q.val ∧ q.val < hiZeroBase
        · have hscr_pos : 0 < colScr := Nat.pos_of_ne_zero fun h0 => by
            dsimp only [hiZeroBase] at hcs; rw [h0, Nat.mul_zero, Nat.add_zero] at hcs; omega
          let off := q.val - colScrBase
          have hoff : off < R_FIXED * colScr := by dsimp [hiZeroBase] at hcs; omega
          let d : Fin R_FIXED := ⟨off / colScr, (Nat.div_lt_iff_lt_mul hscr_pos).mpr hoff⟩
          let k : Fin colW := ⟨colLog + off % colScr, by
            have hmod := Nat.mod_lt off hscr_pos; have hcl := hcolLog_le; dsimp only [colScr] at hmod ⊢; omega⟩
          have heq : eCol d k = q := by
            apply Fin.ext; rw [heCol_val]; dsimp only [colAddr, k, d]
            rw [ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth]; omega),
                ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth]; omega),
                ite_eq_right (by omega), Nat.add_sub_cancel_left]
            have hdm := Nat.div_add_mod off colScr; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
          rw [← heq]; exact hsc d k (by dsimp only [k, colLog, radixColLogical, bankW, M, uc]; omega)
        · apply hxy q; intro d k hk heq
          have hv := congrArg Fin.val heq; rw [heCol_val] at hv; dsimp only [colAddr] at hv
          have h1 : ¬ k.val < B * b := by dsimp [radixColDataWidth] at hk; omega
          have h2 : ¬ k.val < B * b + 2 * b := by dsimp [radixColDataWidth] at hk; omega
          by_cases h3 : k.val < colLog
          · simp only [h1, h2, h3, ite_false, ite_true] at hv
            have ho : k.val - (B * b + 2 * b) < M * bankW := by
              dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at h3 ⊢; omega
            have htot : d.val * (M * bankW) + (k.val - (B * b + 2 * b)) < R_FIXED * (M * bankW) :=
              calc d.val * (M * bankW) + (k.val - (B * b + 2 * b)) < d.val * (M * bankW) + M * bankW := Nat.add_lt_add_left ho _
                _ = (d.val + 1) * (M * bankW) := by ring
                _ ≤ R_FIXED * (M * bankW) := Nat.mul_le_mul_right (M * bankW) d.isLt
            have hmul : R_FIXED * (M * bankW) = radixNodeBanks R_FIXED B * bankW := by unfold radixNodeBanks; ring
            dsimp only [logW, radixNodeLogical, dataW, bankW, uc] at hq hmul htot hv ⊢; omega
          · simp only [h1, h2, h3, ite_false] at hv
            have ho : k.val - colLog < colScr := by dsimp [colScr]; have := k.isLt; omega
            have htot : d.val * colScr + (k.val - colLog) < R_FIXED * colScr :=
              calc d.val * colScr + (k.val - colLog) < d.val * colScr + colScr := Nat.add_lt_add_left ho _
                _ = (d.val + 1) * colScr := by ring
                _ ≤ R_FIXED * colScr := Nat.mul_le_mul_right colScr d.isLt
            dsimp [hiZeroBase] at hcs; omega
      have hiff : (∀ q : Fin W, logW ≤ q.val → x q = false) ↔ (∀ q : Fin W, logW ≤ q.val → y q = false) := by
        constructor <;> intro h q hq <;> [rw [← hsc_all q hq]; rw [hsc_all q hq]] <;> exact h q hq
      by_cases hx : ∀ q : Fin W, logW ≤ q.val → x q = false
      · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
        apply congrArg ψ; funext i; exact hdata _ i.isLt
      · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))]
    · intro x ⟨d, k, hk, hxt⟩
      have hge : logW ≤ (eCol d k).val := by
        rw [heCol_val]; dsimp only [colAddr]
        have hcl : colLog ≤ k.val := hk
        rw [ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth] at hcl; omega),
            ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth] at hcl; omega),
            ite_eq_right (by omega)]
        dsimp [colScrBase, colOutBase, padZeroBase]; omega
      unfold ψ0Core
      have hno : ¬ ∀ q : Fin W, logW ≤ q.val → x q = false := fun h => by
        have := h (eCol d k) hge; rw [hxt] at this; cases this
      rw [ite_eq_right hno]
  have hS2 : run pAddR (ψ0 ∘ fCol) = (ψ0 ∘ fCol) ∘ fAdd := by
    refine placed_cleanPrefix_perm fitsAddK eAdd pAddK (adderWord K) hAddK_act _ ?_
    intro x ⟨j, hj, hxt⟩
    have hge : addWorkBase ≤ (eAdd j).val := by
      rw [heAdd_val]; dsimp only [addAddr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    simp only [Function.comp_apply, ψ0]
    refine catalyticInputKet_eq_zero_of_scratch _ ψ _ (eAdd j)
      (by dsimp only [addWorkBase, hiZeroBase, colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical, dataW, S_tot, uc] at hge ⊢; omega) ?_
    rw [hfCol_other x (eAdd j) (Or.inr (by dsimp [addWorkBase, hiZeroBase] at hge; omega)), hxt]
  have hS3 : run pRepCol ((ψ0 ∘ fCol) ∘ fAdd) = ((ψ0 ∘ fCol) ∘ fAdd) ∘ fCol := by
    refine run_repProgram_catalytic_perm hcolLog_le eCol heCol_disj pCol (radixColWord b B) hpCol_act
      bankWire bankSlot hbank_inj hbank_match hbank_disj_data hbank_disj_other
      ((ψ0 ∘ fCol) ∘ fAdd) ((ψ0Core ∘ fCol) ∘ fAdd)
      (fun x => by
        simp only [Function.comp_apply, hψ0_fac (fCol (fAdd x))]
        apply congrArg (· * ψ0Core (fCol (fAdd x)))
        apply Finset.prod_congr rfl; intro s _
        apply congrArg (cosetBankKet uc); funext j
        have hqB : dataW ≤ (bankWire s j).val ∧ (bankWire s j).val < colOutBase := by
          have hs : (s.val + 1) * bankW ≤ S_tot * bankW := Nat.mul_le_mul_right _ s.isLt
          have hj : s.val * bankW + j.val < (s.val + 1) * bankW := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          dsimp only [bankWire, colOutBase, padZeroBase, logW, radixNodeLogical, dataW, S_tot, bankW, uc] at *; omega
        rw [hfCol_other _ _ (Or.inl hqB.2), hfAdd_other _ _ (Or.inr hqB.1)])
      (fun x y hxy hsc => by
        simp only [Function.comp_apply, ψ0Core]
        have hnonB (q : Fin W) (hq : q.val < dataW ∨ logW ≤ q.val) : x q = y q := by
          by_cases hcs : colScrBase ≤ q.val ∧ q.val < hiZeroBase
          · have hscr_pos : 0 < colScr := Nat.pos_of_ne_zero fun h0 => by
              dsimp only [hiZeroBase] at hcs; rw [h0, Nat.mul_zero, Nat.add_zero] at hcs; omega
            let off := q.val - colScrBase
            have hoff : off < R_FIXED * colScr := by dsimp [hiZeroBase] at hcs; omega
            let d : Fin R_FIXED := ⟨off / colScr, (Nat.div_lt_iff_lt_mul hscr_pos).mpr hoff⟩
            let k : Fin colW := ⟨colLog + off % colScr, by
              have hmod := Nat.mod_lt off hscr_pos; have hcl := hcolLog_le; dsimp only [colScr] at hmod ⊢; omega⟩
            have heq : eCol d k = q := by
              apply Fin.ext; rw [heCol_val]; dsimp only [colAddr, k, d]
              rw [ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth]; omega),
                  ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth]; omega),
                  ite_eq_right (by omega), Nat.add_sub_cancel_left]
              have hdm := Nat.div_add_mod off colScr; rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
            rw [← heq]; exact hsc d k (by dsimp only [k, colLog, radixColLogical, bankW, M, uc]; omega)
          · apply hxy q; intro d k hk heq
            have hv := congrArg Fin.val heq; rw [heCol_val] at hv; dsimp only [colAddr] at hv
            have h1 : ¬ k.val < B * b := by dsimp [radixColDataWidth] at hk; omega
            have h2 : ¬ k.val < B * b + 2 * b := by dsimp [radixColDataWidth] at hk; omega
            by_cases h3 : k.val < colLog
            · simp only [h1, h2, h3, ite_false, ite_true] at hv
              have ho : k.val - (B * b + 2 * b) < M * bankW := by
                dsimp only [colLog, radixColLogical, radixColDataWidth, M, bankW, uc] at h3 ⊢; omega
              have htot : d.val * (M * bankW) + (k.val - (B * b + 2 * b)) < R_FIXED * (M * bankW) :=
                calc d.val * (M * bankW) + (k.val - (B * b + 2 * b)) < d.val * (M * bankW) + M * bankW := Nat.add_lt_add_left ho _
                  _ = (d.val + 1) * (M * bankW) := by ring
                  _ ≤ R_FIXED * (M * bankW) := Nat.mul_le_mul_right (M * bankW) d.isLt
              have hmul : R_FIXED * (M * bankW) = radixNodeBanks R_FIXED B * bankW := by unfold radixNodeBanks; ring
              dsimp only [logW, radixNodeLogical, dataW, bankW, uc] at hq hmul htot hv ⊢; omega
            · simp only [h1, h2, h3, ite_false] at hv
              have ho : k.val - colLog < colScr := by dsimp [colScr]; have := k.isLt; omega
              have htot : d.val * colScr + (k.val - colLog) < R_FIXED * colScr :=
                calc d.val * colScr + (k.val - colLog) < d.val * colScr + colScr := Nat.add_lt_add_left ho _
                  _ = (d.val + 1) * colScr := by ring
                  _ ≤ R_FIXED * colScr := Nat.mul_le_mul_right colScr d.isLt
              dsimp [hiZeroBase] at hcs; omega
        have hA (q : Fin W) (hq : q.val < dataW ∨ logW ≤ q.val) : fAdd x q = fAdd y q := by
          by_cases hqO : B * K ≤ q.val ∧ q.val < dataW
          · have he : eAdd ⟨2 * K + (q.val - B * K), by dsimp [dataW, radixNodeDataWidth] at hqO; omega⟩ = q := by
              apply Fin.ext; rw [heAdd_val]; dsimp only [addAddr]
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by dsimp [dataW, radixNodeDataWidth] at hqO; omega)]; omega
            dsimp only [fAdd]
            rw [← he, placedInvolutive_at_data fitsAddK eAdd (adderWord K) x ⟨2 * K + (q.val - B * K), by dsimp [dataW, radixNodeDataWidth] at hqO; omega⟩,
                placedInvolutive_at_data fitsAddK eAdd (adderWord K) y ⟨2 * K + (q.val - B * K), by dsimp [dataW, radixNodeDataWidth] at hqO; omega⟩]
            have harg : (fun j : Fin (3 * K) => x (eAdd ⟨j.val, j.isLt.trans_le fitsAddK⟩)) =
                (fun j : Fin (3 * K) => y (eAdd ⟨j.val, j.isLt.trans_le fitsAddK⟩)) := by
              funext j; apply hnonB
              rw [heAdd_val]; dsimp only [addAddr]
              by_cases h1 : j.val < K
              · right; simp only [h1, ite_true]; dsimp [colOutBase, padZeroBase]; omega
              · by_cases h2 : j.val < 2 * K
                · right; simp only [h1, h2, ite_false, ite_true]
                  split <;> (dsimp [hiZeroBase, colScrBase, colOutBase, padZeroBase]; omega)
                · left; simp only [h1, h2, ite_false, j.isLt, ite_true]
                  dsimp [dataW, radixNodeDataWidth]; omega
            rw [harg]
          · rw [hfAdd_other x q (by omega), hfAdd_other y q (by omega)]; exact hnonB q hq
        have hC (q : Fin W) (hq : q.val < dataW ∨ logW ≤ q.val) : fCol (fAdd x) q = fCol (fAdd y) q := by
          by_cases hqO : colOutBase ≤ q.val ∧ q.val < colScrBase
          · let off := q.val - colOutBase
            have hoff : off < R_FIXED * (2 * b) := by dsimp [colScrBase] at hqO; omega
            let d : Fin R_FIXED := ⟨off / (2 * b), (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff⟩
            let k : Fin (2 * b) := ⟨off % (2 * b), Nat.mod_lt _ (by omega)⟩
            have hq_eq : q = ⟨colOutBase + d.val * (2 * b) + k.val, by
              have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
                calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
                  _ = (d.val + 1) * (2 * b) := by ring
                  _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
              dsimp [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ := by
              apply Fin.ext; dsimp only [d, k]; have hdm := Nat.div_add_mod off (2 * b); rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
            rw [hq_eq, hfCol_out (fAdd x) d k, hfCol_out (fAdd y) d k]
            rw [hA _ (Or.inr (by dsimp [colOutBase, padZeroBase]; omega))]
            apply congrArg (xor _); apply congrArg (fun n : ℕ => n.testBit k.val)
            apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext r
            apply hA
            rw [heCol_val]; dsimp only [colAddr]
            have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
            have hr : i.val * b + r.val < B * b := by rw [Nat.add_mul, Nat.one_mul] at hi; omega
            simp only [hr, ite_true]
            split
            · rename_i hlt; left
              have hdiv : (i.val * b + r.val) / b = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
              rw [hdiv]
              have hiK : (i.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hiK; dsimp [dataW, radixNodeDataWidth]; omega
            · right; dsimp [padZeroBase]; omega
          · rw [hfCol_other (fAdd x) q (by omega), hfCol_other (fAdd y) q (by omega)]; exact hA q hq
        have hiff : (∀ q : Fin W, logW ≤ q.val → fCol (fAdd x) q = false) ↔
            (∀ q : Fin W, logW ≤ q.val → fCol (fAdd y) q = false) := by
          constructor <;> intro h q hq <;> [rw [← hC q (Or.inr hq)]; rw [hC q (Or.inr hq)]] <;> exact h q hq
        by_cases hx : ∀ q : Fin W, logW ≤ q.val → fCol (fAdd x) q = false
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
          apply congrArg ψ; funext i; exact hC _ (Or.inl i.isLt)
        · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))])
      (fun x ⟨d, k, hk, hxt⟩ => by
        have hge : colScrBase ≤ (eCol d k).val := by
          rw [heCol_val]; dsimp only [colAddr]
          have hcl : colLog ≤ k.val := hk
          rw [ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth] at hcl; omega),
              ite_eq_right (by dsimp [colLog, radixColLogical, radixColDataWidth] at hcl; omega),
              ite_eq_right (by omega)]
          omega
        simp only [Function.comp_apply, ψ0Core]
        have hno : ¬ ∀ q : Fin W, logW ≤ q.val → fCol (fAdd x) q = false := fun h => by
          have := h (eCol d k) (by dsimp [colScrBase, colOutBase, padZeroBase] at hge; omega)
          rw [hfCol_other _ _ (Or.inr hge),
              hfAdd_other _ _ (Or.inr (by dsimp [colScrBase, colOutBase, padZeroBase, logW, radixNodeLogical] at hge; omega)),
              hxt] at this
          cases this
        rw [ite_eq_right hno])
  change run p ψ0 = _
  simp only [p, run_append, hS1, hS2, hS3]
  -- Evaluate `x3 = fCol (fAdd (fCol x))`!
  funext x; simp only [Function.comp_apply]
  let x1 := fCol x
  let x2 := fAdd x1
  let x3 := fCol x2
  -- Show `x3` equals `x` everywhere outside `[B * K, dataW)`!
  have hx3_eq_x (q : Fin W) (hq : q.val < B * K ∨ dataW ≤ q.val) : x3 q = x q := by
    by_cases hqO : colOutBase ≤ q.val ∧ q.val < colScrBase
    · let off := q.val - colOutBase
      have hoff : off < R_FIXED * (2 * b) := by dsimp [colScrBase] at hqO; omega
      let d : Fin R_FIXED := ⟨off / (2 * b), (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff⟩
      let k : Fin (2 * b) := ⟨off % (2 * b), Nat.mod_lt _ (by omega)⟩
      have hq_eq : q = ⟨colOutBase + d.val * (2 * b) + k.val, by
        have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
          calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
            _ = (d.val + 1) * (2 * b) := by ring
            _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
        dsimp [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ := by
        apply Fin.ext; dsimp only [d, k]; have hdm := Nat.div_add_mod off (2 * b); rw [Nat.mul_comm] at hdm; dsimp only [off] at *; omega
      rw [hq_eq]
      dsimp [x3, x2, x1]
      rw [hfCol_out (fAdd (fCol x)) d k,
          hfAdd_other (fCol x) _ (Or.inr (by dsimp [colOutBase, padZeroBase, logW, radixNodeLogical]; omega)),
          hfCol_out x d k]
      have hdigits (i : Fin B) (r : Fin b) :
          fAdd (fCol x) (eCol d ⟨i.val * b + r.val, by
            have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
            have hr : i.val * b + r.val < B * b := by rw [Nat.add_mul, Nat.one_mul] at hi; omega
            have := hcolLog_le; dsimp [colLog, radixColLogical, radixColDataWidth] at this ⊢; omega⟩) =
          x (eCol d ⟨i.val * b + r.val, by
            have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
            have hr : i.val * b + r.val < B * b := by rw [Nat.add_mul, Nat.one_mul] at hi; omega
            have := hcolLog_le; dsimp [colLog, radixColLogical, radixColDataWidth] at this ⊢; omega⟩) := by
        have hr_lt : i.val * b + r.val < B * b := by
          have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hi; omega
        have hdiv : (i.val * b + r.val) / b = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : (i.val * b + r.val) % b = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        have hcol_lt : i.val * b + r.val < colW := by
          have := hcolLog_le; dsimp only [colLog, radixColLogical, radixColDataWidth] at this ⊢; omega
        by_cases hk : d.val * b + r.val < K
        · have hv : (eCol d ⟨i.val * b + r.val, hcol_lt⟩).val < B * K := by
            dsimp [eCol, colAddr]; rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_left hk]
            have hi : (i.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hi; omega
          rw [hfAdd_other _ _ (Or.inl hv), hfCol_other _ _ (Or.inl (by dsimp [colOutBase, padZeroBase, logW, radixNodeLogical, dataW, radixNodeDataWidth]; omega))]
        · have hv : padZeroBase ≤ (eCol d ⟨i.val * b + r.val, hcol_lt⟩).val ∧ (eCol d ⟨i.val * b + r.val, hcol_lt⟩).val < colOutBase := by
            dsimp [eCol, colAddr]; rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_right hk]
            have hdb : d.val * B + i.val < R_FIXED * B :=
              calc d.val * B + i.val < d.val * B + B := Nat.add_lt_add_left i.isLt _
                _ = (d.val + 1) * B := by ring
                _ ≤ R_FIXED * B := Nat.mul_le_mul_right B d.isLt
            have htot : (d.val * B + i.val) * b + r.val < R_FIXED * B * b :=
              calc (d.val * B + i.val) * b + r.val < (d.val * B + i.val) * b + b := Nat.add_lt_add_left r.isLt _
                _ = (d.val * B + i.val + 1) * b := by ring
                _ ≤ (R_FIXED * B) * b := Nat.mul_le_mul_right b hdb
            dsimp [colOutBase]; omega
          rw [hfAdd_other _ _ (Or.inr (by dsimp [padZeroBase, logW, radixNodeLogical] at hv; omega)),
              hfCol_other _ _ (Or.inl hv.2)]
      simp_rw [hdigits]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [x3, x2, x1]
      rw [hfCol_other _ q (by omega), hfAdd_other _ q hq, hfCol_other _ q (by omega)]
  unfold ψ0 catalyticInputKet
  have hlog_def : dataW + S_tot * cosetBankWidth uc = logW := rfl
  have hlog_def2 : radixNodeDataWidth B K + radixNodeBanks R_FIXED B * cosetBankWidth (B * B - 1) = logW := rfl
  simp only [hlog_def, hlog_def2]
  have hsc_iff : (∀ q : Fin W, logW ≤ q.val → x3 q = false) ↔ (∀ q : Fin W, logW ≤ q.val → x q = false) := by
    constructor <;> intro h q hq <;>
      [rw [← hx3_eq_x q (Or.inr (by dsimp only [logW, radixNodeLogical] at hq; omega))];
       rw [hx3_eq_x q (Or.inr (by dsimp only [logW, radixNodeLogical] at hq; omega))]] <;> exact h q hq
  by_cases hsc : ∀ q : Fin W, logW ≤ q.val → x q = false
  · rw [ite_eq_left (hsc_iff.mpr hsc), ite_eq_left hsc]
    have hbanks :
        (∏ s : Fin S_tot, cosetBankKet uc (fun j => x3 (bankWire s j))) =
        ∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)) := by
      apply Finset.prod_congr rfl; intro s _; apply congrArg (cosetBankKet uc); funext j
      exact hx3_eq_x (bankWire s j) (Or.inr (by dsimp only [bankWire]; omega))
    change _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => x3 (bankWire s j))) =
        _ * (∏ s : Fin S_tot, cosetBankKet uc (fun j => x (bankWire s j)))
    rw [hbanks]
    apply congrArg (· * _); apply congrArg ψ; funext q
    by_cases hqO : B * K ≤ q.val
    · have hj_lt : q.val - B * K < K := by have := q.isLt; dsimp only [dataW, radixNodeDataWidth] at this; omega
      have hq_fin : (⟨q.val, q.isLt.trans_le (by dsimp only [W, radixNodeWidth, radixNodeLogical, dataW]; omega)⟩ : Fin W) =
          eAdd ⟨2 * K + (q.val - B * K), by omega⟩ := by
        apply Fin.ext; rw [heAdd_val]; dsimp only [addAddr]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      change x3 _ = _
      dsimp only [x3]
      rw [hq_fin]
      rw [hfCol_other _ _ (Or.inl (by rw [← hq_fin]; dsimp only [colOutBase, padZeroBase, logW, radixNodeLogical, dataW, radixNodeDataWidth]; omega))]
      dsimp only [x2, fAdd]
      rw [placedInvolutive_at_data fitsAddK eAdd (adderWord K) x1 ⟨2 * K + (q.val - B * K), by omega⟩]
      simp only [adderWord, show 2 * K ≤ 2 * K + (q.val - B * K) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      have hx1q : x1 ⟨q.val, q.isLt.trans_le (by dsimp only [W, radixNodeWidth, radixNodeLogical, dataW]; omega)⟩ =
          x ⟨q.val, q.isLt.trans_le (by dsimp only [W, radixNodeWidth, radixNodeLogical, dataW]; omega)⟩ :=
        hfCol_other x _ (Or.inl (by dsimp only [colOutBase, padZeroBase, logW, radixNodeLogical, dataW, radixNodeDataWidth]; omega))
      rw [← hq_fin, hx1q]
      -- Compute `wordA` and `wordB` of `x1 ∘ eAdd` and invoke `radix_node_pack_sum_mod`!
      let xIn (i : Fin B) (j : Fin K) : Bool :=
        x ⟨i.val * K + j.val, by
          have hi : (i.val + 1) * K ≤ B * K := Nat.mul_le_mul_right K i.isLt
          have hj : i.val * K + j.val < (i.val + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          dsimp only [W, radixNodeWidth, radixNodeLogical, radixNodeDataWidth]; omega⟩
      let colSum (d : Fin R_FIXED) : ℕ :=
        ∑ i : Fin B, wordVal (fun r : Fin b =>
          if h : d.val * b + r.val < K then xIn i ⟨d.val * b + r.val, h⟩ else false)
      have hx1_col (d : Fin R_FIXED) (k : Fin (2 * b)) :
          x1 ⟨colOutBase + d.val * (2 * b) + k.val, by
            have htot : d.val * (2 * b) + k.val < R_FIXED * (2 * b) :=
              calc d.val * (2 * b) + k.val < d.val * (2 * b) + 2 * b := Nat.add_lt_add_left k.isLt _
                _ = (d.val + 1) * (2 * b) := by ring
                _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) d.isLt
            dsimp only [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ =
          (colSum d).testBit k.val := by
        dsimp [x1]
        rw [hfCol_out x d k, hsc _ (by dsimp only [colOutBase, padZeroBase]; omega), Bool.false_xor]
        apply congrArg (fun n : ℕ => n.testBit k.val); apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext r
        have hr_lt : i.val * b + r.val < B * b := by
          have hi : (i.val + 1) * b ≤ B * b := Nat.mul_le_mul_right b i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hi; omega
        have hdiv : (i.val * b + r.val) / b = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : (i.val * b + r.val) % b = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        by_cases hk : d.val * b + r.val < K
        · simp only [hk, dite_true]
          apply congrArg x; apply Fin.ext; rw [heCol_val]; dsimp only [colAddr]
          rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_left hk]
        · simp only [hk, dite_false]
          apply hsc; rw [heCol_val]; dsimp only [colAddr]; rw [ite_eq_left hr_lt, hdiv, hmod, ite_eq_right hk]
          dsimp only [padZeroBase]; omega
      have hA_eq : wordA (fun j : Fin (3 * K) => x1 (eAdd ⟨j.val, j.isLt.trans_le fitsAddK⟩)) =
          fun j : Fin K => (colSum ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK_le)⟩).testBit (j.val % b) := by
        funext j
        have he : eAdd ⟨j.val, by omega⟩ = ⟨colOutBase + (j.val / b) * (2 * b) + j.val % b, by
          have hd : j.val / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK_le)
          have hm : j.val % b < b := Nat.mod_lt _ (by omega)
          have htot : (j.val / b) * (2 * b) + j.val % b < R_FIXED * (2 * b) :=
            calc (j.val / b) * (2 * b) + j.val % b < (j.val / b) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
              _ = (j.val / b + 1) * (2 * b) := by ring
              _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) hd
          dsimp only [W, radixNodeWidth, colOutBase, padZeroBase]; omega⟩ := by
          apply Fin.ext; rw [heAdd_val]; dsimp only [addAddr]; rw [ite_eq_left j.isLt]
        dsimp [wordA]; rw [he]
        exact hx1_col ⟨j.val / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK_le)⟩
          ⟨j.val % b, (Nat.mod_lt _ (by omega)).trans (by omega)⟩
      have hB_eq : wordB (fun j : Fin (3 * K) => x1 (eAdd ⟨j.val, j.isLt.trans_le fitsAddK⟩)) =
          fun j : Fin K =>
            if j.val < b then false
            else (colSum ⟨j.val / b - 1,
              (Nat.sub_le _ 1).trans_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK_le))⟩).testBit (b + j.val % b) := by
        funext j
        dsimp [wordB]
        by_cases hjb : j.val < b
        · simp only [hjb, ite_true]
          have he : eAdd ⟨K + j.val, by omega⟩ = ⟨hiZeroBase + j.val, by
            rw [hW_eq]; dsimp only [addWorkBase]; omega⟩ := by
            apply Fin.ext; rw [heAdd_val]; dsimp only [addAddr]
            rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, ite_eq_left hjb]
          rw [he]
          dsimp only [x1]
          rw [hfCol_other x _ (Or.inr (by dsimp only [hiZeroBase]; omega)),
              hsc _ (by dsimp only [hiZeroBase, colScrBase, colOutBase, padZeroBase]; omega)]
        · simp only [hjb, ite_false]
          have hd : j.val / b < R_FIXED := (Nat.div_lt_iff_lt_mul (by omega)).mpr (j.isLt.trans_le hK_le)
          have hdpos : 1 ≤ j.val / b := Nat.div_pos (by omega) (by omega)
          have hm : j.val % b < b := Nat.mod_lt _ (by omega)
          have he : eAdd ⟨K + j.val, by omega⟩ = ⟨colOutBase + (j.val / b - 1) * (2 * b) + (b + j.val % b), by
            have htot : (j.val / b - 1) * (2 * b) + (b + j.val % b) < R_FIXED * (2 * b) :=
              calc (j.val / b - 1) * (2 * b) + (b + j.val % b) < (j.val / b - 1) * (2 * b) + 2 * b := Nat.add_lt_add_left (by omega) _
                _ = ((j.val / b - 1) + 1) * (2 * b) := by ring
                _ ≤ R_FIXED * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
            rw [hW_eq]; dsimp only [addWorkBase, hiZeroBase, colScrBase]; omega⟩ := by
            apply Fin.ext; rw [heAdd_val]; dsimp only [addAddr]
            rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, ite_eq_right hjb]
          rw [he]
          exact hx1_col ⟨j.val / b - 1, by omega⟩ ⟨b + j.val % b, by omega⟩
      rw [hA_eq, hB_eq]
      have hmod := radix_node_pack_sum_mod hb hB_pow hK_le xIn
      have hbit : ∀ a b' : ℕ, a % 2 ^ K = b' % 2 ^ K → a.testBit (q.val - B * K) = b'.testBit (q.val - B * K) := by
        intro a b' heq
        have h1 := Nat.testBit_mod_two_pow a K (q.val - B * K)
        have h2 := Nat.testBit_mod_two_pow b' K (q.val - B * K)
        simp only [hj_lt, decide_true, Bool.true_and] at h1 h2
        rw [← h1, ← h2, heq]
      rw [hbit _ _ hmod]
      simp only [radixNodeWord, hqO, ↓reduceDIte]
      rfl
    · change x3 _ = _
      rw [hx3_eq_x _ (Or.inl (by dsimp only; omega))]
      simp only [radixNodeWord, hqO, ↓reduceDIte]
  · rw [ite_eq_right (fun h => hsc (hsc_iff.mp h)), ite_eq_right hsc]


end DepthReduction.Uniform.ArithmeticUniform
