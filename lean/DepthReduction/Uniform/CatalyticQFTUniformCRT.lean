module

public import DepthReduction.Uniform.CatalyticQFTUniformTable

/-! # Strict-Logspace Constant-Depth CRT Modular Quotient (`emitGuardedMaskQuotient`)

Implements `Exact.CatalyticQFT.guardedMaskQuotient n` (`n ≥ 1`) in constant depth
(`≤ H₀ = MainUniform.uniformDepthBound`), polynomial width, and strict `O(log N)` classical space:
1. `emitCRTResidues`: computes `x % q_i` (`d` bits) for all `i < maskCRTSize n` in parallel
   via `emitManySum` + `emitParallelTableLookup`.
2. `emitCRTArms`: single `emitParallelTableLookup` mapping `(a % q_i, c % q_i)` to
   `(⌈D * arm_i / q_i⌉₊, (arm_i * W_i) mod 2^n)`.
3. `emitCRTFinish`: single `emitParallelTableLookup` + `emitSubtractor n` computing
   `(S - (T / D) * M) mod 2^n`.
4. `emitGuardedMaskQuotient`: composes `a = 1 - b`, `emitCRTResidues`, `emitCRTArms`,
   `emitManySum`, `emitCRTFinish`, and the `b[0]` oddness guard, uncomputing all scratch
   cleanly and compiling with `MainUniform.compileStep`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem routeCircuit_read_clamped (m : Transducer) (widthQ : Query)
    (rawPort : Query → Query) (t : Input) {w W : ℕ} (rawAddr : ℕ → ℕ)
    (p : Program (Fin w)) (e : Fin w ↪ Fin W)
    (decoded : read (m.output t).toList = some ⟨w, p⟩)
    (wide : ∀ i, widthQ.eval t i = W)
    (hraw : ∀ (q : Query) (i : ℕ), (rawPort q).eval t i = rawAddr (q.eval t i))
    (hagree : ∀ j : Fin w, rawAddr j.val = (e j).val) :
    read ((routeCircuit m widthQ (clampWireQ widthQ rawPort)).output t).toList =
      some ⟨W, p.map (Layer.rename e)⟩ :=
  (routeCircuit_read_of_read m widthQ (clampWireQ widthQ rawPort) t
    (fun r => if rawAddr r < W then rawAddr r else 0) p e decoded wide
    (fun q i => by simp only [clampWireQ, chooseLtQ_eval, smallQuery_eval, wide i, hraw q i])
    (fun j => by rw [hagree j, ite_eq_left (e j).isLt])
    (fun j => clamp_le _ W)).1

private theorem placedInvolutive_out {k w W : ℕ} (fits : k ≤ w) (e : Fin w ↪ Fin W)
    (f : (Fin k → Bool) → Fin k → Bool) (y : Fin W → Bool) (q : Fin W)
    (hnot : q ∉ Set.range e) : placedInvolutive fits e f y q = y q := by
  have hno : ¬ ∃ i : Fin k, e ⟨i.val, i.isLt.trans_le fits⟩ = q := by
    rintro ⟨i, hi⟩; exact hnot ⟨⟨i.val, i.isLt.trans_le fits⟩, hi⟩
  exact dite_eq_right hno

/-! ## Section 1: Parallel CRT Residue Computation (`emitCRTResidues`) -/

/-- Out-of-place XOR bijection on `Fin (n + maskCRTSize n * maskCRTDigits n)` computing
`(wordVal x % allSortedModulus (maskCRTLimit n) i).testBit b` for all `i, b`. -/
def crtResiduesWord (n : ℕ)
    (x : Fin (n + maskCRTSize n * maskCRTDigits n) → Bool) :
    Fin (n + maskCRTSize n * maskCRTDigits n) → Bool :=
  let s := maskCRTSize n
  let d := maskCRTDigits n
  let K := maskCRTLimit n
  fun q =>
    if h : n ≤ q.val then
      have hd_pos : 0 < d := maskCRTDigits_pos n
      let rel := q.val - n
      let i : Fin s := ⟨rel / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (by have := q.isLt; dsimp [rel, s, d]; omega)⟩
      let b : Fin d := ⟨rel % d, Nat.mod_lt rel hd_pos⟩
      let xVal := wordVal (fun j : Fin n => x ⟨j.val, by have := j.isLt; omega⟩)
      xor (x q) ((xVal % allSortedModulus K i).testBit b.val)
    else x q

private theorem crtResiduesWord_involutive (n : ℕ)
    (z : Fin (n + maskCRTSize n * maskCRTDigits n) → Bool) :
    crtResiduesWord n (crtResiduesWord n z) = z := by
  funext q
  by_cases h1 : n ≤ q.val
  · have hstep (y : Fin (n + maskCRTSize n * maskCRTDigits n) → Bool) :
        crtResiduesWord n y q =
          xor (y q) ((wordVal (fun j : Fin n => y ⟨j.val, by have := j.isLt; omega⟩) %
            allSortedModulus (maskCRTLimit n) ⟨(q.val - n) / maskCRTDigits n,
              (Nat.div_lt_iff_lt_mul (maskCRTDigits_pos n)).mpr (by rw [allBankSize_eq_maskCRTSize]; have := q.isLt; omega)⟩).testBit
              ((q.val - n) % maskCRTDigits n)) := by
      unfold crtResiduesWord; exact dite_eq_left h1
    have ha : (fun j : Fin n => crtResiduesWord n z ⟨j.val, by have := j.isLt; omega⟩) =
        (fun j : Fin n => z ⟨j.val, by have := j.isLt; omega⟩) := by
      funext j; unfold crtResiduesWord; exact dite_eq_right (by dsimp; have := j.isLt; omega)
    rw [hstep (crtResiduesWord n z), ha, hstep z, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have hstep (y : Fin (n + maskCRTSize n * maskCRTDigits n) → Bool) :
        crtResiduesWord n y q = y q := by
      unfold crtResiduesWord; exact dite_eq_right h1
    rw [hstep, hstep]

private theorem tableLookupWord_involutive {S inW M outW : ℕ}
    (tbl : Fin S → Fin M → Fin outW → Bool)
    (z : Fin (S * inW + S * outW) → Bool) :
    tableLookupWord S inW M outW tbl (tableLookupWord S inW M outW tbl z) = z := by
  funext q
  by_cases h1 : S * inW ≤ q.val
  · by_cases hout : 0 < outW
    · have hstep (y : Fin (S * inW + S * outW) → Bool) :
          tableLookupWord S inW M outW tbl y q =
            let rel := q.val - S * inW
            let i : Fin S := ⟨rel / outW, (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)⟩
            let j : Fin outW := ⟨rel % outW, Nat.mod_lt rel hout⟩
            let xVal := wordVal (fun b : Fin inW => y ⟨i.val * inW + b.val, by
              have hm : (i.val + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; omega⟩)
            if hv : xVal < M then xor (y q) (tbl i ⟨xVal, hv⟩ j) else y q := by
        unfold tableLookupWord; rw [dite_eq_left h1, dite_eq_left hout]
      have ha : (fun b : Fin inW => tableLookupWord S inW M outW tbl z
          ⟨((q.val - S * inW) / outW) * inW + b.val, by
            have hi : (q.val - S * inW) / outW < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
            have hm : ((q.val - S * inW) / outW + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
            rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; omega⟩) =
          (fun b : Fin inW => z ⟨((q.val - S * inW) / outW) * inW + b.val, by
            have hi : (q.val - S * inW) / outW < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
            have hm : ((q.val - S * inW) / outW + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
            rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; omega⟩) := by
        funext b; unfold tableLookupWord; apply dite_eq_right
        have hi : (q.val - S * inW) / outW < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
        have hm : ((q.val - S * inW) / outW + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
        rw [Nat.add_mul, Nat.one_mul] at hm; dsimp; have := b.isLt; omega
      rw [hstep (tableLookupWord S inW M outW tbl z)]; dsimp only
      rw [ha]
      by_cases hv : wordVal (fun b : Fin inW => z ⟨((q.val - S * inW) / outW) * inW + b.val, by
            have hi : (q.val - S * inW) / outW < S := (Nat.div_lt_iff_lt_mul hout).mpr (by have := q.isLt; omega)
            have hm : ((q.val - S * inW) / outW + 1) * inW ≤ S * inW := Nat.mul_le_mul_right inW hi
            rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; omega⟩) < M
      · rw [dite_eq_left hv, hstep z]; dsimp only
        rw [dite_eq_left hv, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right hv, hstep z]; dsimp only; rw [dite_eq_right hv]
    · have hstep (y : Fin (S * inW + S * outW) → Bool) :
          tableLookupWord S inW M outW tbl y q = y q := by
        unfold tableLookupWord; rw [dite_eq_left h1, dite_eq_right hout]
      rw [hstep, hstep]
  · have hstep (y : Fin (S * inW + S * outW) → Bool) :
        tableLookupWord S inW M outW tbl y q = y q := by
      unfold tableLookupWord; exact dite_eq_right h1
    rw [hstep, hstep]

private theorem wordVal_two_mul_split (d : ℕ) (f : Fin (2 * d) → Bool) :
    wordVal f = wordVal (fun b : Fin d => f ⟨b.val, by omega⟩) +
      2 ^ d * wordVal (fun b : Fin d => f ⟨d + b.val, by omega⟩) := by
  unfold wordVal
  have h2d : 2 * d = d + d := by omega
  rw [← Equiv.sum_comp (finCongr h2d.symm), Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  have hfb : finCongr h2d.symm (Fin.natAdd d b) = ⟨d + b.val, by omega⟩ := Fin.ext rfl
  rw [hfb, pow_add]; dsimp only; ring

/-- Constant-depth (`≤ H₀`), strict-logspace residue bank emitter on `Fin (n + s * d)`. -/
noncomputable def emitCRTResidues (nQ : Query) : Transducer :=
  let n := constQ nQ
  let K := crtLimitQ nQ
  let s := crtSizeQ nQ
  let d := crtDigitsQ nQ
  let sd := mulQ s d
  let dataW := addQ n sd
  let M := addQ (mulQ n K) (smallQuery 1)
  let wSum := clog2SuccQ M
  let nsd := mulQ n sd
  let termLen := mulQ (mulQ s n) wSum
  let sumLen := mulQ s wSum
  let msM := emitManySum n wSum
  let msScr := subQ (constQ (declaredCircuitWidth msM)) (addQ (mulQ n wSum) wSum)
  let modTblBit (iQ vQ bQ : Query) : Query :=
    let q := .reindex (crtModulusAtQ nQ) iQ
    bitAtBoundedQ (mulQ (smallQuery 4) (addQ K (smallQuery 2))) (modQ vQ q) bQ
  let tblM := emitParallelTableLookup s wSum M d modTblBit
  let tblDataW := addQ sumLen sd
  let tblScr := subQ (constQ (declaredCircuitWidth tblM)) tblDataW
  let xCopyBase := dataW
  let powBase := addQ xCopyBase nsd
  let termBase := addQ powBase nsd
  let sumBase := addQ termBase termLen
  let msScrBase := addQ sumBase sumLen
  let tblScrBase := addQ msScrBase (mulQ s msScr)
  let W := addQ tblScrBase tblScr
  -- Step 1: fan out each `x[j]` (`j < n`) to `sd` copies at `xCopyBase + j * sd + ib`
  let xFan := emitRangeFanout W n id (fun j => addQ xCopyBase (mulQ j sd)) (fun _ => sd)
  -- Step 2: `emitMaskX` sets `pow[j * sd + i * d + b] = (2^j % q_i).testBit b`
  let maskAct (g : Query) : Query :=
    chooseLtQ g powBase (smallQuery 0)
      (chooseLtQ g termBase
        (let rel := subQ g powBase
         let j := divQ rel sd
         let ib := modQ rel sd
         let i := divQ ib d
         let b := modQ ib d
         bitAtBoundedQ (mulQ (smallQuery 4) (addQ K (smallQuery 2))) (crtPow2ModQ nQ i j) b)
        (smallQuery 0))
  let maskX := emitMaskX W maskAct
  -- Step 3: `n * sd` Toffolis: `xCopy[p] && pow[p] -> term[(i * n + j) * wSum + b]`
  let termTgt (p : Query) : Query :=
    let j := divQ p sd
    let ib := modQ p sd
    let i := divQ ib d
    let b := modQ ib d
    addQ termBase (addQ (mulQ (addQ (mulQ i n) j) wSum) b)
  let toff := emitToffoliBank W nsd (fun p => addQ xCopyBase p) (fun p => addQ powBase p) termTgt
  -- Step 4: `s` parallel `emitManySum n wSum` summing `term[i, 0..n-1]` into `sum[i]`
  let nwSum := mulQ n wSum
  let msPort (i r : Query) : Query :=
    chooseLtQ r nwSum
      (addQ termBase (addQ (mulQ i nwSum) r))
      (chooseLtQ r (addQ nwSum wSum)
        (addQ sumBase (addQ (mulQ i wSum) (subQ r nwSum)))
        (addQ msScrBase (addQ (mulQ i msScr) (subQ r (addQ nwSum wSum)))))
  let repMS := replicateCircuit s msM W msPort
  -- Step 5: route `tblM` reading `sum[0..s-1]` -> XORing `out[0..s-1]`
  let tblPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' sumLen (addQ sumBase r')
        (chooseLtQ r' tblDataW (addQ n (subQ r' sumLen))
          (addQ tblScrBase (subQ r' tblDataW)))) r
  let rTbl := routeCircuit tblM W tblPort
  let prep := serialGen xFan (serialGen maskX (serialGen toff repMS))
  let unprep := serialGen repMS (serialGen toff (serialGen maskX xFan))
  MainUniform.compileStep.comp (serialGen prep (serialGen rTbl unprep))

theorem emitCRTResidues_exact (nQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (hn_pos : 0 < n) :
    ∃ (W : ℕ) (fits : n + maskCRTSize n * maskCRTDigits n ≤ W) (p : Program (Fin W)),
      read ((emitCRTResidues nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitCRTResidues nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (n + maskCRTSize n * maskCRTDigits n)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ crtResiduesWord n) := by
  let n_Q := constQ nQ
  let K_Q := crtLimitQ nQ
  let s_Q := crtSizeQ nQ
  let d_Q := crtDigitsQ nQ
  let K := maskCRTLimit n
  let s := maskCRTSize n
  let d := maskCRTDigits n
  have hs_pos : 0 < s := maskCRTSize_pos n
  have hd_pos : 0 < d := maskCRTDigits_pos n
  have hK7 : 7 ≤ K := le_max_left _ _
  let sd := s * d
  let dataW := n + sd
  let M := n * K + 1
  let wSum := Nat.clog 2 (M + 1)
  let nsd := n * sd
  let nwSum := n * wSum
  let termLen := s * n * wSum
  let sumLen := s * wSum
  let tblDataW := sumLen + sd
  have hd_le_wSum : d ≤ wSum := by
    apply Nat.clog_mono_right
    have : K ≤ n * K := Nat.le_mul_of_pos_left K hn_pos
    omega
  have hM_le_pow : M ≤ 2 ^ wSum := (Nat.le_succ M).trans (Nat.le_pow_clog (by decide) _)
  let sd_Q := mulQ s_Q d_Q
  let dataW_Q := addQ n_Q sd_Q
  let M_Q := addQ (mulQ n_Q K_Q) (smallQuery 1)
  let wSum_Q := clog2SuccQ M_Q
  let nsd_Q := mulQ n_Q sd_Q
  let nwSum_Q := mulQ n_Q wSum_Q
  let termLen_Q := mulQ (mulQ s_Q n_Q) wSum_Q
  let sumLen_Q := mulQ s_Q wSum_Q
  let tblDataW_Q := addQ sumLen_Q sd_Q
  have hQ_n (i : ℕ) : n_Q.eval t i = n := by rw [constQ_eval, hn]
  have hQ_K (i : ℕ) : K_Q.eval t i = K := crtLimitQ_eval nQ t hn i
  have hQ_s (i : ℕ) : s_Q.eval t i = s := crtSizeQ_eval nQ t hn i
  have hQ_d (i : ℕ) : d_Q.eval t i = d := crtDigitsQ_eval nQ t hn i
  have hQ_sd (i : ℕ) : sd_Q.eval t i = sd := by simp only [sd_Q, mulQ_eval, hQ_s, hQ_d]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = dataW := by simp only [dataW_Q, addQ_eval, hQ_n, hQ_sd]; rfl
  have hQ_M (i : ℕ) : M_Q.eval t i = M := by simp only [M_Q, addQ_eval, mulQ_eval, smallQuery_eval, hQ_n, hQ_K]; rfl
  have hQ_wSum (i : ℕ) : wSum_Q.eval t i = wSum := by simp only [wSum_Q, clog2SuccQ_eval, hQ_M]; rfl
  have hQ_nsd (i : ℕ) : nsd_Q.eval t i = nsd := by simp only [nsd_Q, mulQ_eval, hQ_n, hQ_sd]; rfl
  have hQ_nwSum (i : ℕ) : nwSum_Q.eval t i = nwSum := by simp only [nwSum_Q, mulQ_eval, hQ_n, hQ_wSum]; rfl
  have hQ_termLen (i : ℕ) : termLen_Q.eval t i = termLen := by simp only [termLen_Q, mulQ_eval, hQ_s, hQ_n, hQ_wSum]; rfl
  have hQ_sumLen (i : ℕ) : sumLen_Q.eval t i = sumLen := by simp only [sumLen_Q, mulQ_eval, hQ_s, hQ_wSum]; rfl
  have hQ_tblDataW (i : ℕ) : tblDataW_Q.eval t i = tblDataW := by simp only [tblDataW_Q, addQ_eval, hQ_sumLen, hQ_sd]; rfl
  -- Subcircuits `msM` and `tblM`
  obtain ⟨W_ms, fitsMS, pMS, hMS_read, hMS_dep, _, hMS_act⟩ :=
    emitManySum_exact n_Q wSum_Q t (hQ_n 0) (hQ_wSum 0)
  obtain ⟨clMS, hbytesMS, _⟩ := decodedWidthSource (emitManySum n_Q wSum_Q) t pMS hMS_read
  have hWms : (declaredCircuitWidth (emitManySum n_Q wSum_Q)).eval t 0 = W_ms :=
    declaredCircuitWidth_coded _ t ⟨W_ms, clMS⟩ hbytesMS 0
  let modTblBit (iQ vQ bQ : Query) : Query :=
    let q := .reindex (crtModulusAtQ nQ) iQ
    bitAtBoundedQ (mulQ (smallQuery 4) (addQ K_Q (smallQuery 2))) (modQ vQ q) bQ
  let modTbl : Fin s → Fin M → Fin d → Bool :=
    fun i v b => (v.val % allSortedModulus K i).testBit b.val
  have h2d_le : 2 ^ d ≤ 2 * (K + 1) := two_pow_clog_le_two_mul (by omega)
  obtain ⟨W_tbl, fitsTbl, pTbl, hTbl_read, hTbl_dep, _, hTbl_act⟩ :=
    emitParallelTableLookup_exact s_Q wSum_Q M_Q d_Q modTblBit t modTbl
      (hQ_s 0) (hQ_wSum 0) (hQ_M 0) (hQ_d 0) hM_le_pow
      (fun iQ vQ bQ idx i v b hi hv hb => by
        have hpow_fit : 2 ^ b.val ≤ 4 * (K + 2) + 2 := by
          have : 2 ^ b.val ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) b.isLt.le
          omega
        rw [bitAtBoundedQ_eval _ _ _ t idx (by
          simp only [mulQ_eval, addQ_eval, smallQuery_eval, hQ_K, hb]; exact hpow_fit)]
        have hq : (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx = allSortedModulus K i := by
          change (crtModulusAtQ nQ).eval t (iQ.eval t idx) = _
          rw [hi]; exact crtModulusAtQ_eval nQ t hn i
        simp only [modQ_eval, hv, hq, hb, modTbl])
  obtain ⟨clTbl, hbytesTbl, _⟩ :=
    decodedWidthSource (emitParallelTableLookup s_Q wSum_Q M_Q d_Q modTblBit) t pTbl hTbl_read
  have hWtbl : (declaredCircuitWidth (emitParallelTableLookup s_Q wSum_Q M_Q d_Q modTblBit)).eval t 0 = W_tbl :=
    declaredCircuitWidth_coded _ t ⟨W_tbl, clTbl⟩ hbytesTbl 0
  let msScr := W_ms - (nwSum + wSum)
  let tblScr := W_tbl - tblDataW
  let xCopyBase := dataW
  let powBase := xCopyBase + nsd
  let termBase := powBase + nsd
  let sumBase := termBase + termLen
  let msScrBase := sumBase + sumLen
  let tblScrBase := msScrBase + s * msScr
  let W_raw := tblScrBase + tblScr
  let msScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum n_Q wSum_Q))) (addQ nwSum_Q wSum_Q)
  let tblScr_Q := subQ (constQ (declaredCircuitWidth (emitParallelTableLookup s_Q wSum_Q M_Q d_Q modTblBit))) tblDataW_Q
  let powBase_Q := addQ dataW_Q nsd_Q
  let termBase_Q := addQ powBase_Q nsd_Q
  let sumBase_Q := addQ termBase_Q termLen_Q
  let msScrBase_Q := addQ sumBase_Q sumLen_Q
  let tblScrBase_Q := addQ msScrBase_Q (mulQ s_Q msScr_Q)
  let W_raw_Q := addQ tblScrBase_Q tblScr_Q
  have hQ_msScr (i : ℕ) : msScr_Q.eval t i = msScr := by
    simp only [msScr_Q, subQ_eval, addQ_eval, constQ_eval, hWms, hQ_nwSum, hQ_wSum]; rfl
  have hQ_tblScr (i : ℕ) : tblScr_Q.eval t i = tblScr := by
    simp only [tblScr_Q, subQ_eval, constQ_eval, hWtbl, hQ_tblDataW]; rfl
  have hQ_powBase (i : ℕ) : powBase_Q.eval t i = powBase := by simp only [powBase_Q, addQ_eval, hQ_dataW, hQ_nsd]; rfl
  have hQ_termBase (i : ℕ) : termBase_Q.eval t i = termBase := by simp only [termBase_Q, addQ_eval, hQ_powBase, hQ_nsd]; rfl
  have hQ_sumBase (i : ℕ) : sumBase_Q.eval t i = sumBase := by simp only [sumBase_Q, addQ_eval, hQ_termBase, hQ_termLen]; rfl
  have hQ_msScrBase (i : ℕ) : msScrBase_Q.eval t i = msScrBase := by simp only [msScrBase_Q, addQ_eval, hQ_sumBase, hQ_sumLen]; rfl
  have hQ_tblScrBase (i : ℕ) : tblScrBase_Q.eval t i = tblScrBase := by
    simp only [tblScrBase_Q, addQ_eval, mulQ_eval, hQ_msScrBase, hQ_s, hQ_msScr]; rfl
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = W_raw := by simp only [W_raw_Q, addQ_eval, hQ_tblScrBase, hQ_tblScr]; rfl
  -- Step 1: `xFan`
  have hxFan_lt (j : ℕ) (hj : j < n) : xCopyBase + j * sd + sd ≤ powBase := by
    have hm : (j + 1) * sd ≤ n * sd := Nat.mul_le_mul_right sd hj
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  obtain ⟨lXF, hXF_read, _, hXF_act⟩ := emitRangeFanout_read W_raw_Q n_Q id
    (fun j => addQ dataW_Q (mulQ j sd_Q)) (fun _ => sd_Q) t
    id (fun j => xCopyBase + j * sd) (fun _ => sd)
    (hQ_W 0) (hQ_n 0) (fun _ _ _ => rfl)
    (fun _ i _ => by simp only [addQ_eval, mulQ_eval, hQ_dataW, hQ_sd, xCopyBase])
    (fun _ i _ => hQ_sd i)
    (fun j hj => by dsimp; omega) (fun j hj => by have := hxFan_lt j hj; omega) (fun _ _ => by dsimp; omega)
    (fun j1 j2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, fun _ _ => by
      by_cases hlt : j1 < j2
      · have := Nat.mul_le_mul_right sd (show j1 + 1 ≤ j2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right sd (show j2 + 1 ≤ j1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
  -- Step 2: `maskX`
  have hsd_pos : 0 < sd := Nat.mul_pos hs_pos hd_pos
  let powMask : Fin W_raw → Bool := fun q =>
    if h : powBase ≤ q.val ∧ q.val < termBase then
      let rel := q.val - powBase
      let j := rel / sd
      let ib := rel % sd
      let i : Fin s := ⟨ib / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (Nat.mod_lt _ hsd_pos)⟩
      let b := ib % d
      (2 ^ j % allSortedModulus K i).testBit b
    else false
  let maskActQ (g : Query) : Query :=
    chooseLtQ g powBase_Q (smallQuery 0)
      (chooseLtQ g termBase_Q
        (let rel := subQ g powBase_Q
         let j := divQ rel sd_Q
         let ib := modQ rel sd_Q
         let i := divQ ib d_Q
         let b := modQ ib d_Q
         bitAtBoundedQ (mulQ (smallQuery 4) (addQ K_Q (smallQuery 2))) (crtPow2ModQ nQ i j) b)
        (smallQuery 0))
  obtain ⟨pMX, hMX_read, hMX_dep, _, hMX_act⟩ := emitMaskX_read W_raw_Q maskActQ t powMask
    (hQ_W 0) (fun gQ idx hlt => by
      simp only [maskActQ, chooseLtQ_eval, subQ_eval, divQ_eval, modQ_eval, smallQuery_eval,
        hQ_powBase, hQ_termBase, hQ_sd, hQ_d, powMask]
      by_cases h1 : gQ.eval t idx < powBase
      · simp [h1, show ¬ (powBase ≤ gQ.eval t idx ∧ gQ.eval t idx < termBase) by omega]
      · by_cases h2 : gQ.eval t idx < termBase
        · have hr : powBase ≤ gQ.eval t idx ∧ gQ.eval t idx < termBase := ⟨by omega, h2⟩
          simp only [h1, h2, hr, ↓reduceIte, not_false_eq_true, and_self]
          let rel := gQ.eval t idx - powBase
          have hj_lt : rel / sd < n := (Nat.div_lt_iff_lt_mul hsd_pos).mpr (by dsimp [termBase, nsd] at hr; omega)
          let i0 : Fin s := ⟨rel % sd / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (Nat.mod_lt _ hsd_pos)⟩
          have hb_lt : rel % sd % d < d := Nat.mod_lt _ hd_pos
          have hpow_fit : 2 ^ (rel % sd % d) ≤ 4 * (K + 2) + 2 := by
            have : 2 ^ (rel % sd % d) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hb_lt.le
            omega
          rw [bitAtBoundedQ_eval _ _ _ t idx (by
            simp only [mulQ_eval, addQ_eval, modQ_eval, subQ_eval, smallQuery_eval,
              hQ_K, hQ_powBase, hQ_sd, hQ_d]; exact hpow_fit)]
          have hp2 := crtPow2ModQ_eval nQ
            (divQ (modQ (subQ gQ powBase_Q) sd_Q) d_Q)
            (divQ (subQ gQ powBase_Q) sd_Q) t hn idx i0 (rel / sd)
            (by simp only [divQ_eval, modQ_eval, subQ_eval, hQ_powBase, hQ_sd, hQ_d]; rfl)
            (by simp only [divQ_eval, subQ_eval, hQ_powBase, hQ_sd]; rfl) hj_lt.le
          rw [hp2]
          simp only [modQ_eval, subQ_eval, hQ_powBase, hQ_sd, hQ_d]; rfl
        · simp [h1, h2, show ¬ (powBase ≤ gQ.eval t idx ∧ gQ.eval t idx < termBase) by omega])
  -- Step 3: `toff`
  let termTgtFn (p : ℕ) : ℕ :=
    let j := p / sd; let ib := p % sd; let i := ib / d; let b := ib % d
    termBase + ((i * n + j) * wSum + b)
  have htermTgt_lt (p : ℕ) (hp : p < nsd) : termTgtFn p < sumBase := by
    have hj : p / sd < n := (Nat.div_lt_iff_lt_mul hsd_pos).mpr hp
    have hib : p % sd < sd := Nat.mod_lt _ hsd_pos
    have hi : p % sd / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr hib
    have hb : p % sd % d < d := Nat.mod_lt _ hd_pos
    have hin : p % sd / d * n + p / sd < s * n := by
      have hm : (p % sd / d + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hm2 : (p % sd / d * n + p / sd + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum hin
    rw [Nat.add_mul, Nat.one_mul] at hm2
    dsimp [termTgtFn, sumBase, termLen]; omega
  have htermTgt_inj (p1 p2 : ℕ) (hp1 : p1 < nsd) (hp2 : p2 < nsd)
      (heq : termTgtFn p1 = termTgtFn p2) : p1 = p2 := by
    have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
    have hb1 : p1 % sd % d < wSum := (Nat.mod_lt _ hd_pos).trans_le hd_le_wSum
    have hb2 : p2 % sd % d < wSum := (Nat.mod_lt _ hd_pos).trans_le hd_le_wSum
    have hj1 : p1 / sd < n := (Nat.div_lt_iff_lt_mul hsd_pos).mpr hp1
    have hj2 : p2 / sd < n := (Nat.div_lt_iff_lt_mul hsd_pos).mpr hp2
    have hsub : (p1 % sd / d * n + p1 / sd) * wSum + p1 % sd % d =
        (p2 % sd / d * n + p2 / sd) * wSum + p2 % sd % d := by dsimp [termTgtFn] at heq; omega
    have hdW := congrArg (· / wSum) hsub; have hmW := congrArg (· % wSum) hsub
    rw [Nat.mul_comm _ wSum, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hb1, Nat.add_zero,
        Nat.mul_comm _ wSum, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hb2, Nat.add_zero] at hdW
    rw [Nat.mul_comm _ wSum, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
        Nat.mul_comm _ wSum, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hmW
    have hdn := congrArg (· / n) hdW; have hmn := congrArg (· % n) hdW
    rw [Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hj1, Nat.add_zero,
        Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hj2, Nat.add_zero] at hdn
    rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1,
        Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at hmn
    have d1 := Nat.div_add_mod' (p1 % sd) d; have d2 := Nat.div_add_mod' (p2 % sd) d
    have hmod : p1 % sd = p2 % sd := by rw [← d1, ← d2, hdn, hmW]
    have e1 := Nat.div_add_mod' p1 sd; have e2 := Nat.div_add_mod' p2 sd
    rw [← e1, ← e2, hmn, hmod]
  let termTgtQ (p : Query) : Query :=
    let j := divQ p sd_Q; let ib := modQ p sd_Q; let i := divQ ib d_Q; let b := modQ ib d_Q
    addQ termBase_Q (addQ (mulQ (addQ (mulQ i n_Q) j) wSum_Q) b)
  obtain ⟨pToff, hToff_read, hToff_dep, _, hToff_act⟩ := emitToffoliBank_read W_raw_Q nsd_Q
    (fun p => addQ dataW_Q p) (fun p => addQ powBase_Q p) termTgtQ t
    (fun p => xCopyBase + p) (fun p => powBase + p) termTgtFn
    (hQ_W 0) (hQ_nsd 0)
    (fun _ i _ => by simp only [addQ_eval, hQ_dataW, xCopyBase])
    (fun _ i _ => by simp only [addQ_eval, hQ_powBase])
    (fun _ i _ => by simp only [termTgtQ, addQ_eval, mulQ_eval, divQ_eval, modQ_eval,
      hQ_termBase, hQ_sd, hQ_d, hQ_n, hQ_wSum, termTgtFn])
    (fun p hp => by omega) (fun p hp => by omega) (fun p hp => by have := htermTgt_lt p hp; omega)
    (fun p hp => ⟨by omega, by have := htermTgt_lt p hp; dsimp [termTgtFn]; omega, by have := htermTgt_lt p hp; dsimp [termTgtFn]; omega⟩)
    (fun p1 p2 h1 h2 hne x hx1 hx2 => by
      have ha1 := htermTgt_lt p1 h1; have ha2 := htermTgt_lt p2 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · omega
      · omega
      · dsimp [termTgtFn] at h; omega
      · omega
      · omega
      · dsimp [termTgtFn] at h; omega
      · dsimp [termTgtFn] at h; omega
      · dsimp [termTgtFn] at h; omega
      · exact hne (htermTgt_inj p1 p2 h1 h2 h))
  -- Step 4: `repMS`
  let msAddr (i r : ℕ) : ℕ :=
    if r < nwSum then termBase + (i * nwSum + r)
    else if r < nwSum + wSum then sumBase + (i * wSum + (r - nwSum))
    else msScrBase + (i * msScr + (r - (nwSum + wSum)))
  have hms_lt (i : Fin s) (r : Fin W_ms) : msAddr i.val r.val < W_raw := by
    have hi := i.isLt; have hr := r.isLt
    dsimp only [msAddr]; split_ifs with h1 h2
    · have hm : (i.val + 1) * nwSum ≤ s * nwSum := Nat.mul_le_mul_right nwSum hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      have heq : s * nwSum = termLen := by dsimp [nwSum, termLen]; ring
      omega
    · have hm : (i.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum hi
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm : (i.val + 1) * msScr ≤ s * msScr := Nat.mul_le_mul_right msScr hi
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hms_inj_all : ∀ (i1 i2 : Fin s) (r1 r2 : Fin W_ms),
      msAddr i1.val r1.val = msAddr i2.val r2.val → i1 = i2 ∧ r1 = r2 := by
    intro i1 i2 r1 r2 heq
    have hi1 := i1.isLt; have hi2 := i2.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
    have hsnw : s * nwSum = termLen := by dsimp [nwSum, termLen]; ring
    have htb (i : Fin s) (r : Fin W_ms) (hr : r.val < nwSum) : termBase + (i.val * nwSum + r.val) < sumBase := by
      have hm : (i.val + 1) * nwSum ≤ s * nwSum := Nat.mul_le_mul_right nwSum i.isLt
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hsb (i : Fin s) (r : Fin W_ms) (hr1' : ¬ r.val < nwSum) (hr2' : r.val < nwSum + wSum) :
        sumBase + (i.val * wSum + (r.val - nwSum)) < msScrBase := by
      have hm : (i.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i.isLt
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    dsimp only [msAddr] at heq
    by_cases a1 : r1.val < nwSum
    · rw [ite_eq_left a1] at heq
      by_cases b1 : r2.val < nwSum
      · rw [ite_eq_left b1] at heq
        have hi_eq : i1.val = i2.val := by
          by_contra hne
          by_cases hlt : i1.val < i2.val
          · have := Nat.mul_le_mul_right nwSum (show i1.val + 1 ≤ i2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have := Nat.mul_le_mul_right nwSum (show i2.val + 1 ≤ i1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hi_eq] at heq; exact ⟨Fin.ext hi_eq, Fin.ext (by omega)⟩
      · rw [ite_eq_right b1] at heq; split_ifs at heq <;> (have := htb i1 r1 a1; omega)
    · rw [ite_eq_right a1] at heq
      by_cases b1 : r2.val < nwSum
      · rw [ite_eq_left b1] at heq; split_ifs at heq <;> (have := htb i2 r2 b1; omega)
      · rw [ite_eq_right b1] at heq
        by_cases a2 : r1.val < nwSum + wSum
        · rw [ite_eq_left a2] at heq
          by_cases b2 : r2.val < nwSum + wSum
          · rw [ite_eq_left b2] at heq
            have hi_eq : i1.val = i2.val := by
              by_contra hne
              by_cases hlt : i1.val < i2.val
              · have := Nat.mul_le_mul_right wSum (show i1.val + 1 ≤ i2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have := Nat.mul_le_mul_right wSum (show i2.val + 1 ≤ i1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hi_eq] at heq; exact ⟨Fin.ext hi_eq, Fin.ext (by omega)⟩
          · rw [ite_eq_right b2] at heq; have := hsb i1 r1 a1 a2; omega
        · rw [ite_eq_right a2] at heq
          by_cases b2 : r2.val < nwSum + wSum
          · rw [ite_eq_left b2] at heq; have := hsb i2 r2 b1 b2; omega
          · rw [ite_eq_right b2] at heq
            have hi_eq : i1.val = i2.val := by
              by_contra hne
              by_cases hlt : i1.val < i2.val
              · have := Nat.mul_le_mul_right msScr (show i1.val + 1 ≤ i2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have := Nat.mul_le_mul_right msScr (show i2.val + 1 ≤ i1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hi_eq] at heq; exact ⟨Fin.ext hi_eq, Fin.ext (by omega)⟩
  let eMS (i : Fin s) : Fin W_ms ↪ Fin W_raw :=
    ⟨fun r => ⟨msAddr i.val r.val, hms_lt i r⟩, fun a b h => (hms_inj_all i i a b (congrArg Fin.val h)).2⟩
  have heMS_disj : ∀ i1 i2 : Fin s, i1 ≠ i2 → ∀ a b, eMS i1 a ≠ eMS i2 b :=
    fun i1 i2 hne a b h => hne (hms_inj_all i1 i2 a b (congrArg Fin.val h)).1
  let msPortQ (i r : Query) : Query :=
    chooseLtQ r nwSum_Q (addQ termBase_Q (addQ (mulQ i nwSum_Q) r))
      (chooseLtQ r (addQ nwSum_Q wSum_Q)
        (addQ sumBase_Q (addQ (mulQ i wSum_Q) (subQ r nwSum_Q)))
        (addQ msScrBase_Q (addQ (mulQ i msScr_Q) (subQ r (addQ nwSum_Q wSum_Q)))))
  obtain ⟨hRepMS_read, _⟩ := replicateCircuit_read_of_read s_Q (emitManySum n_Q wSum_Q) W_raw_Q
    msPortQ t msAddr pMS eMS heMS_disj hMS_read (hQ_s 0) (hQ_W 0)
    (fun _ _ _ _ => by
      simp only [msPortQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        hQ_nwSum, hQ_wSum, hQ_termBase, hQ_sumBase, hQ_msScrBase, hQ_msScr, msAddr])
    (fun _ _ => rfl)
  -- Step 5: `rTbl`
  have heTbl_lt (r : Fin W_tbl) :
      (if r.val < sumLen then sumBase + r.val
       else if r.val < tblDataW then n + (r.val - sumLen)
       else tblScrBase + (r.val - tblDataW)) < W_raw := by
    have := r.isLt; split_ifs <;> omega
  let eTbl : Fin W_tbl ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < sumLen then sumBase + r.val
      else if r.val < tblDataW then n + (r.val - sumLen)
      else tblScrBase + (r.val - tblDataW), heTbl_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let tblRawPortQ (r' : Query) : Query :=
    chooseLtQ r' sumLen_Q (addQ sumBase_Q r')
      (chooseLtQ r' tblDataW_Q (addQ n_Q (subQ r' sumLen_Q))
        (addQ tblScrBase_Q (subQ r' tblDataW_Q)))
  have hRTbl_read := routeCircuit_read_clamped
    (emitParallelTableLookup s_Q wSum_Q M_Q d_Q modTblBit) W_raw_Q tblRawPortQ t
    (fun r => if r < sumLen then sumBase + r else if r < tblDataW then n + (r - sumLen) else tblScrBase + (r - tblDataW))
    pTbl eTbl hTbl_read hQ_W
    (fun q i => by simp only [tblRawPortQ, chooseLtQ_eval, addQ_eval, subQ_eval, hQ_sumLen, hQ_tblDataW, hQ_sumBase, hQ_n, hQ_tblScrBase])
    (fun _ => rfl)
  -- Assemble and compile
  let pRepMS := repProgram eMS heMS_disj pMS
  let pRTbl := pTbl.map (Layer.rename eTbl)
  let pPrep := [lXF] ++ (pMX ++ (pToff ++ pRepMS))
  let pUnprep := pRepMS ++ (pToff ++ (pMX ++ [lXF]))
  let pRaw := pPrep ++ (pRTbl ++ pUnprep)
  have hPrep_read := serialGen_read_of_read _ _ t hXF_read
    (serialGen_read_of_read _ _ t hMX_read (serialGen_read_of_read _ _ t hToff_read hRepMS_read))
  have hUnprep_read := serialGen_read_of_read _ _ t hRepMS_read
    (serialGen_read_of_read _ _ t hToff_read (serialGen_read_of_read _ _ t hMX_read hXF_read))
  have hRaw_read := serialGen_read_of_read _ _ t hPrep_read
    (serialGen_read_of_read _ _ t hRTbl_read hUnprep_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : depth pRepMS = depth pMS := repProgram_depth eMS heMS_disj pMS
    have d2 : depth pRTbl = depth pTbl := List.length_map _
    have hlen_raw : depth pRaw ≤ 3 * H₀ + 32 := by
      simp only [pRaw, pPrep, pUnprep, depth, List.length_append, List.length_cons, List.length_nil]
      change 1 + (pMX.length + (pToff.length + pRepMS.length)) +
        (pRTbl.length + (pRepMS.length + (pToff.length + (pMX.length + 1)))) ≤ 3 * H₀ + 32
      have a1 : pMX.length = 4 := hMX_dep
      have a2 : pToff.length = 11 := hToff_dep
      have a3 : pRepMS.length = depth pMS := d1
      have a4 : pRTbl.length = depth pTbl := d2
      omega
    exact le_stepDepthCap_of_linear (hlen_raw.trans (by omega)) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitCRTResidues nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitCRTResidues, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitCRTResidues nQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ crtResiduesWord n) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define involutive maps for the 5 sub-stages
  let fXF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ j : Fin n, xCopyBase + j.val * sd ≤ q.val ∧ q.val < xCopyBase + j.val * sd + sd then
      xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fMX := maskFlipWord powMask
  let fToff (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ p : Fin nsd, termTgtFn p.val = q.val then
      xor (y q) (y ⟨xCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
        y ⟨powBase + h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fMS (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : sumBase ≤ q.val ∧ q.val < msScrBase then
      have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
      let rel := q.val - sumBase
      let i : Fin s := ⟨rel / wSum, (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at h; omega)⟩
      let b : Fin wSum := ⟨rel % wSum, Nat.mod_lt _ hw_pos⟩
      let sVal := ∑ j : Fin n, wordVal (fun r : Fin wSum =>
        y ⟨termBase + ((i.val * n + j.val) * wSum + r.val), by
          have hm1 : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm1
          have hm2 : (i.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩)
      xor (y q) (sVal.testBit b.val)
    else y q
  let fTbl := placedInvolutive fitsTbl eTbl (tableLookupWord s wSum M d modTbl)
  have hfXF_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (xCopyBase ≤ q.val ∧ q.val < powBase)) :
      fXF y q = y q := by
    have hno : ¬ ∃ j : Fin n, xCopyBase + j.val * sd ≤ q.val ∧ q.val < xCopyBase + j.val * sd + sd := by
      rintro ⟨j, h1, h2⟩; have := hxFan_lt j.val j.isLt; omega
    exact dite_eq_right hno
  have hfMX_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (powBase ≤ q.val ∧ q.val < termBase)) :
      fMX y q = y q := by
    dsimp [fMX, maskFlipWord, powMask]; rw [ite_eq_right hq, Bool.xor_false]
  have hfToff_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (termBase ≤ q.val ∧ q.val < sumBase)) :
      fToff y q = y q := by
    have hno : ¬ ∃ p : Fin nsd, termTgtFn p.val = q.val := by
      rintro ⟨p, heq⟩; have hlt := htermTgt_lt p.val p.isLt; rw [heq] at hlt; dsimp [termTgtFn] at heq; omega
    exact dite_eq_right hno
  have hfMS_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (sumBase ≤ q.val ∧ q.val < msScrBase)) :
      fMS y q = y q := dite_eq_right hq
  have hfTbl_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) :
      fTbl y q = y q := by
    by_cases hmem : q ∈ Set.range eTbl
    · obtain ⟨r, rfl⟩ := hmem
      by_cases hr : r.val < tblDataW
      · dsimp only [fTbl]; rw [placedInvolutive_at_data fitsTbl eTbl _ y ⟨r.val, hr⟩]
        dsimp [tableLookupWord]
        by_cases hs : sumLen ≤ r.val
        · exfalso; apply hq; dsimp [eTbl]; rw [ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [dite_eq_right hs]
      · exact placedInvolutive_at_scratch fitsTbl eTbl _ y r (by omega)
    · exact placedInvolutive_out fitsTbl eTbl _ y q hmem
  -- Evaluate `run pRepMS` via `repProgram_run_eq_foldl`
  have hrun_repMS (ξ : Ket (Fin W_raw))
      (hclean : ∀ y : Fin W_raw → Bool, (∃ i : Fin s, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i r) = true) → ξ y = 0) :
      run pRepMS ξ = ξ ∘ fMS := by
    rw [repProgram_run_eq_foldl eMS heMS_disj pMS ξ]
    have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
    have hrec : ∀ (is : List (Fin s)) (_ : is.Nodup) (ζ : Ket (Fin W_raw)),
        (∀ y : Fin W_raw → Bool, (∃ i ∈ is, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i r) = true) → ζ y = 0) →
        is.foldl (fun acc i => run (pMS.map (Layer.rename (eMS i))) acc) ζ =
          fun y => ζ (fun q =>
            if h : ∃ i ∈ is, sumBase + i.val * wSum ≤ q.val ∧ q.val < sumBase + i.val * wSum + wSum then
              let i := h.choose
              let b := q.val - (sumBase + i.val * wSum)
              let sVal := ∑ j : Fin n, wordVal (fun r : Fin wSum =>
                y ⟨termBase + ((i.val * n + j.val) * wSum + r.val), by
                  have hm1 : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hm1
                  have hm2 : (i.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩)
              xor (y q) (sVal.testBit b)
            else y q) := by
      intro is
      induction is with
      | nil => intro _ ζ _; funext y; simp
      | cons i rest ih =>
        intro hnd ζ hcl
        obtain ⟨hi_not, hnd_r⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons]
        have hstep := placed_cleanPrefix_perm fitsMS (eMS i) pMS (sumTreeWord n wSum) hMS_act ζ
          (fun y ⟨r, hr, hyt⟩ => hcl y ⟨i, List.mem_cons_self, r, hr, hyt⟩)
        rw [hstep]
        have hcl_r : ∀ y : Fin W_raw → Bool,
            (∃ i' ∈ rest, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i' r) = true) →
            (ζ ∘ placedInvolutive fitsMS (eMS i) (sumTreeWord n wSum)) y = 0 := by
          intro y ⟨i', hi', r, hr, hyt⟩
          apply hcl _ ⟨i', List.mem_cons_of_mem _ hi', r, hr, ?_⟩
          have hnot : eMS i' r ∉ Set.range (eMS i) := by
            rintro ⟨r', hr'⟩; exact hi_not ((heMS_disj i' i (fun h => hi_not (h ▸ hi')) r r' hr'.symm).elim)
          rw [placedInvolutive_out fitsMS (eMS i) _ y _ hnot, hyt]
        rw [ih hnd_r _ hcl_r]
        funext y; apply congrArg ζ; funext q
        let inner : Fin W_raw → Bool := fun q' =>
          if h : ∃ i' ∈ rest, sumBase + i'.val * wSum ≤ q'.val ∧ q'.val < sumBase + i'.val * wSum + wSum then
            let i' := h.choose
            let b := q'.val - (sumBase + i'.val * wSum)
            let sVal := ∑ j : Fin n, wordVal (fun r : Fin wSum =>
              y ⟨termBase + ((i'.val * n + j.val) * wSum + r.val), by
                have hm1 : (i'.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i'.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm1
                have hm2 : (i'.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩)
            xor (y q') (sVal.testBit b)
          else y q'
        have hinner_term (j : Fin n) (r : Fin wSum) :
            inner (eMS i ⟨j.val * wSum + r.val, by
              have hm : (j.val + 1) * wSum ≤ n * wSum := Nat.mul_le_mul_right wSum j.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩) =
            y ⟨termBase + ((i.val * n + j.val) * wSum + r.val), by
              have hm1 : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1
              have hm2 : (i.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩ := by
          have he : eMS i ⟨j.val * wSum + r.val, by
                have hm : (j.val + 1) * wSum ≤ n * wSum := Nat.mul_le_mul_right wSum j.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ =
              ⟨termBase + ((i.val * n + j.val) * wSum + r.val), by
                have hm1 : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm1
                have hm2 : (i.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩ := by
            apply Fin.ext; dsimp [eMS, msAddr]
            rw [ite_eq_left (by have hm : (j.val + 1) * wSum ≤ n * wSum := Nat.mul_le_mul_right wSum j.isLt; rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [nwSum]; omega)]
            dsimp [nwSum]; ring
          rw [he]
          have hno : ¬ ∃ i' ∈ rest, sumBase + i'.val * wSum ≤ termBase + ((i.val * n + j.val) * wSum + r.val) ∧
              termBase + ((i.val * n + j.val) * wSum + r.val) < sumBase + i'.val * wSum + wSum := by
            rintro ⟨i', _, h1, _⟩
            have hm1 : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm1
            have hm2 : (i.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm2; dsimp [sumBase, termLen] at h1; omega
          exact dite_eq_right hno
        by_cases hqi : sumBase + i.val * wSum ≤ q.val ∧ q.val < sumBase + i.val * wSum + wSum
        · let b0 := q.val - (sumBase + i.val * wSum)
          have hb0 : b0 < wSum := by omega
          have hmem : q = eMS i ⟨nwSum + b0, by omega⟩ := by
            apply Fin.ext; dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          have hno_r : ¬ ∃ i' ∈ rest, sumBase + i'.val * wSum ≤ q.val ∧ q.val < sumBase + i'.val * wSum + wSum := by
            rintro ⟨i', hi', h1, h2⟩
            have hi_eq : i.val = i'.val := by
              by_contra hne
              by_cases hlt : i.val < i'.val
              · have := Nat.mul_le_mul_right wSum (show i.val + 1 ≤ i'.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have := Nat.mul_le_mul_right wSum (show i'.val + 1 ≤ i.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            exact hi_not (Fin.ext hi_eq ▸ hi')
          have hex : ∃ i' ∈ i :: rest, sumBase + i'.val * wSum ≤ q.val ∧ q.val < sumBase + i'.val * wSum + wSum :=
            ⟨i, List.mem_cons_self, hqi⟩
          have hch : hex.choose = i := by
            by_contra hne; have hs := hex.choose_spec.2
            have hv : hex.choose.val ≠ i.val := fun e => hne (Fin.ext e)
            by_cases hlt : hex.choose.val < i.val
            · have := Nat.mul_le_mul_right wSum (show hex.choose.val + 1 ≤ i.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have := Nat.mul_le_mul_right wSum (show i.val + 1 ≤ hex.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hch_v : hex.choose.val = i.val := congrArg Fin.val hch
          have hpi := placedInvolutive_at_data fitsMS (eMS i) (sumTreeWord n wSum) inner ⟨nwSum + b0, by omega⟩
          rw [← hmem] at hpi
          rw [dite_eq_left hex, hpi]
          dsimp only [sumTreeWord]; rw [dite_eq_left (by dsimp [nwSum]; omega)]
          have hinner_q : inner (eMS i ⟨nwSum + b0, by omega⟩) = y q := by rw [← hmem]; exact dite_eq_right hno_r
          rw [hinner_q]
          apply congrArg (xor (y q))
          have hsub : nwSum + b0 - n * wSum = q.val - (sumBase + hex.choose.val * wSum) := by
            rw [hch_v]; dsimp [nwSum, b0]; omega
          rw [hsub]
          apply congrArg (fun k : ℕ => k.testBit _)
          apply Finset.sum_congr rfl; intro j _
          apply congrArg wordVal; funext r
          rw [hinner_term j r]
          exact congrArg y (Fin.ext (by dsimp; rw [hch_v]))
        · have hout : placedInvolutive fitsMS (eMS i) (sumTreeWord n wSum) inner q = inner q := by
            by_cases hmem : q ∈ Set.range (eMS i)
            · obtain ⟨r, rfl⟩ := hmem
              by_cases hr1 : r.val < nwSum
              · rw [placedInvolutive_at_data fitsMS (eMS i) _ inner ⟨r.val, by omega⟩]
                dsimp only [sumTreeWord]; rw [dite_eq_right (by dsimp [nwSum] at hr1; omega)]
              · by_cases hr2 : r.val < nwSum + wSum
                · exfalso; apply hqi; dsimp [eMS, msAddr]; rw [ite_eq_right hr1, ite_eq_left hr2]; omega
                · exact placedInvolutive_at_scratch fitsMS (eMS i) _ inner r (by omega)
            · exact placedInvolutive_out fitsMS (eMS i) _ inner q hmem
          rw [hout]
          by_cases hrest_ex : ∃ i' ∈ rest, sumBase + i'.val * wSum ≤ q.val ∧ q.val < sumBase + i'.val * wSum + wSum
          · have hex : ∃ i' ∈ i :: rest, sumBase + i'.val * wSum ≤ q.val ∧ q.val < sumBase + i'.val * wSum + wSum :=
              let ⟨i', hi', h⟩ := hrest_ex; ⟨i', List.mem_cons_of_mem _ hi', h⟩
            have hch : hex.choose = hrest_ex.choose := by
              by_contra hne; have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2
              have hv : hex.choose.val ≠ hrest_ex.choose.val := fun e => hne (Fin.ext e)
              by_cases hlt : hex.choose.val < hrest_ex.choose.val
              · have := Nat.mul_le_mul_right wSum (show hex.choose.val + 1 ≤ hrest_ex.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have := Nat.mul_le_mul_right wSum (show hrest_ex.choose.val + 1 ≤ hex.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
            apply congrArg (xor (y q))
            have hbit : q.val - (sumBase + hrest_ex.choose.val * wSum) = q.val - (sumBase + hex.choose.val * wSum) := by
              rw [congrArg Fin.val hch]
            rw [hbit]
            apply congrArg (fun k : ℕ => k.testBit _)
            apply Finset.sum_congr rfl; intro j _
            apply congrArg wordVal; funext r
            exact congrArg y (Fin.ext (by dsimp; rw [congrArg Fin.val hch]))
          · have hno : ¬ ∃ i' ∈ i :: rest, sumBase + i'.val * wSum ≤ q.val ∧ q.val < sumBase + i'.val * wSum + wSum := by
              rintro ⟨i', hi', h⟩
              rcases List.mem_cons.mp hi' with rfl | hi'
              · exact hqi h
              · exact hrest_ex ⟨i', hi', h⟩
            dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
    rw [hrec (List.finRange s) (List.nodup_finRange s) ξ
      (fun y ⟨i, _, r, hr, hyt⟩ => hclean y ⟨i, r, hr, hyt⟩)]
    funext y; apply congrArg ξ; funext q
    by_cases hq : sumBase ≤ q.val ∧ q.val < msScrBase
    · let i0 : Fin s := ⟨(q.val - sumBase) / wSum, (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hq; omega)⟩
      have hdm := Nat.div_add_mod' (q.val - sumBase) wSum
      have hrm := Nat.mod_lt (q.val - sumBase) hw_pos
      have hex : ∃ i ∈ List.finRange s, sumBase + i.val * wSum ≤ q.val ∧ q.val < sumBase + i.val * wSum + wSum :=
        ⟨i0, List.mem_finRange i0, by dsimp [i0]; omega, by dsimp [i0]; omega⟩
      have hch : hex.choose = i0 := by
        by_contra hne; have hs := hex.choose_spec.2
        have hv : hex.choose.val ≠ i0.val := fun e => hne (Fin.ext e)
        by_cases hlt : hex.choose.val < i0.val
        · have := Nat.mul_le_mul_right wSum (show hex.choose.val + 1 ≤ i0.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp [i0] at this; omega
        · have := Nat.mul_le_mul_right wSum (show i0.val + 1 ≤ hex.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp [i0] at this; omega
      have hch_v : hex.choose.val = i0.val := congrArg Fin.val hch
      dsimp only [fMS]; rw [dite_eq_left hex, dite_eq_left hq]
      apply congrArg (xor (y q))
      have hsub : q.val - (sumBase + hex.choose.val * wSum) = (q.val - sumBase) % wSum := by
        rw [hch_v]; dsimp [i0]; omega
      rw [hsub]
      apply congrArg (fun k : ℕ => k.testBit _); apply Finset.sum_congr rfl; intro j _
      apply congrArg wordVal; funext r
      exact congrArg y (Fin.ext (by dsimp [i0]; rw [hch_v]))
    · have hno : ¬ ∃ i ∈ List.finRange s, sumBase + i.val * wSum ≤ q.val ∧ q.val < sumBase + i.val * wSum + wSum := by
        rintro ⟨i, _, h1, h2⟩
        have hm : (i.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [msScrBase, sumLen] at hq; omega
      dsimp only [fMS]; rw [dite_eq_right hno, dite_eq_right hq]
  have hrun_rTbl (ξ : Ket (Fin W_raw))
      (hclean : ∀ y : Fin W_raw → Bool, (∃ r : Fin W_tbl, tblDataW ≤ r.val ∧ y (eTbl r) = true) → ξ y = 0) :
      run pRTbl ξ = ξ ∘ fTbl :=
    placed_cleanPrefix_perm fitsTbl eTbl pTbl (tableLookupWord s wSum M d modTbl) hTbl_act ξ hclean
  -- Run the full sequence
  have hsXF (ξ : Ket (Fin W_raw)) : run [lXF] ξ = ξ ∘ fXF := hXF_act ξ
  have hsMX (ξ : Ket (Fin W_raw)) : run pMX ξ = ξ ∘ fMX := hMX_act ξ
  have hsToff (ξ : Ket (Fin W_raw)) : run pToff ξ = ξ ∘ fToff := hToff_act ξ
  have hcl_ms0 (y : Fin W_raw → Bool) (h : ∃ i : Fin s, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i r) = true) :
      cleanPrefix fitsRaw φ y = 0 := by
    obtain ⟨i, r, hr, hyt⟩ := h
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : msScrBase ≤ (eMS i r).val := by
      dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun hc => by have := hc (eMS i r) (by omega); rw [hyt] at this; cases this)]
  have hrun_all :
      run pRaw (cleanPrefix fitsRaw φ) =
        (((((((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fToff) ∘ fMS) ∘ fTbl) ∘ fMS) ∘ fToff) ∘ fMX) ∘ fXF) := by
    simp only [pRaw, pPrep, pUnprep, run_append]
    rw [hsXF (cleanPrefix fitsRaw φ), hsMX (cleanPrefix fitsRaw φ ∘ fXF),
      hsToff ((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX)]
    have hcMS1 : ∀ y, (∃ i : Fin s, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i r) = true) →
        (((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fToff) y = 0 := by
      intro y ⟨i, r, hr, hyt⟩
      have hge : msScrBase ≤ (eMS i r).val := by
        dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl_ms0 _ ⟨i, r, hr, ?_⟩
      rw [hfXF_out _ _ (by omega), hfMX_out _ _ (by omega), hfToff_out _ _ (by omega), hyt]
    rw [hrun_repMS _ hcMS1]
    have hcTbl : ∀ y, (∃ r : Fin W_tbl, tblDataW ≤ r.val ∧ y (eTbl r) = true) →
        ((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fToff) ∘ fMS) y = 0 := by
      intro y ⟨r, hr, hyt⟩
      have hge : tblScrBase ≤ (eTbl r).val := by
        dsimp [eTbl]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      simp only [Function.comp_apply, cleanPrefix, relabel, cleanInput, writePrefixClean_iff]
      rw [ite_eq_right (fun hc => by
        have := hc (eTbl r) (by omega)
        rw [hfXF_out _ _ (by omega), hfMX_out _ _ (by omega), hfToff_out _ _ (by omega),
          hfMS_out _ _ (by omega), hyt] at this; cases this)]
    rw [hrun_rTbl _ hcTbl]
    have hcMS2 : ∀ y, (∃ i : Fin s, ∃ r : Fin W_ms, nwSum + wSum ≤ r.val ∧ y (eMS i r) = true) →
        (((((cleanPrefix fitsRaw φ ∘ fXF) ∘ fMX) ∘ fToff) ∘ fMS) ∘ fTbl) y = 0 := by
      intro y ⟨i, r, hr, hyt⟩
      have hge : msScrBase ≤ (eMS i r).val := by
        dsimp [eMS, msAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl_ms0 _ ⟨i, r, hr, ?_⟩
      rw [hfXF_out _ _ (by omega), hfMX_out _ _ (by omega), hfToff_out _ _ (by omega),
        hfMS_out _ _ (by omega), hfTbl_out _ _ (by omega), hyt]
    rw [hrun_repMS _ hcMS2, hsToff, hsMX, hsXF]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fXF x; let y2 := fMX y1; let y3 := fToff y2; let y4 := fMS y3
  let y5 := fTbl y4; let y6 := fMS y5; let y7 := fToff y6; let y8 := fMX y7; let y9 := fXF y8
  -- Clean uncomputation outside `[n, dataW)`
  have hy5_eq (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) : y5 q = y4 q := hfTbl_out y4 q hq
  have hy6_eq (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) : y6 q = y3 q := by
    by_cases hs' : sumBase ≤ q.val ∧ q.val < msScrBase
    · have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
      have h6 : y6 q = xor (y5 q) ((∑ j : Fin n, wordVal (fun r : Fin wSum =>
          y5 ⟨termBase + (((q.val - sumBase) / wSum * n + j.val) * wSum + r.val), by
            have hi : (q.val - sumBase) / wSum < s := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hs'; omega)
            have hm1 : ((q.val - sumBase) / wSum + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
            rw [Nat.add_mul, Nat.one_mul] at hm1
            have hm2 : ((q.val - sumBase) / wSum * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩)).testBit ((q.val - sumBase) % wSum)) := dite_eq_left hs'
      have h4 : y4 q = xor (y3 q) ((∑ j : Fin n, wordVal (fun r : Fin wSum =>
          y3 ⟨termBase + (((q.val - sumBase) / wSum * n + j.val) * wSum + r.val), by
            have hi : (q.val - sumBase) / wSum < s := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hs'; omega)
            have hm1 : ((q.val - sumBase) / wSum + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
            rw [Nat.add_mul, Nat.one_mul] at hm1
            have hm2 : ((q.val - sumBase) / wSum * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩)).testBit ((q.val - sumBase) % wSum)) := dite_eq_left hs'
      let idxT (j : Fin n) (r : Fin wSum) : Fin W_raw :=
        ⟨termBase + (((q.val - sumBase) / wSum * n + j.val) * wSum + r.val), by
          have hi : (q.val - sumBase) / wSum < s := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hs'; omega)
          have hm1 : ((q.val - sumBase) / wSum + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul] at hm1
          have hm2 : ((q.val - sumBase) / wSum * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩
      have hsum_eq : (∑ j : Fin n, wordVal (fun r : Fin wSum => y5 (idxT j r))) =
          ∑ j : Fin n, wordVal (fun r : Fin wSum => y3 (idxT j r)) := by
        apply Finset.sum_congr rfl; intro j _; apply congrArg wordVal; funext r
        rw [hy5_eq _ (by dsimp [idxT]; omega)]
        have hi : (q.val - sumBase) / wSum < s := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hs'; omega)
        have hm1 : ((q.val - sumBase) / wSum + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, Nat.one_mul] at hm1
        have hm2 : ((q.val - sumBase) / wSum * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm2
        have hlt_t : (idxT j r).val < sumBase := by
          calc (idxT j r).val = termBase + (((q.val - sumBase) / wSum * n + j.val) * wSum + r.val) := rfl
            _ < termBase + s * n * wSum := by have := r.isLt; omega
            _ = sumBase := rfl
        exact hfMS_out y3 _ (by omega)
      rw [h6, hy5_eq q hq, h4, hsum_eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · exact (hfMS_out y5 q hs').trans ((hy5_eq q hq).trans (hfMS_out y3 q hs'))
  have hy7_eq (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) : y7 q = y2 q := by
    by_cases h : ∃ p : Fin nsd, termTgtFn p.val = q.val
    · have h7 : y7 q = xor (y6 q) (y6 ⟨xCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
          y6 ⟨powBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      have h3 : y3 q = xor (y2 q) (y2 ⟨xCopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
          y2 ⟨powBase + h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      rw [h7, hy6_eq q hq, hy6_eq _ (by dsimp; omega), hy6_eq _ (by dsimp; omega), h3]
      dsimp only [y3]
      rw [hfToff_out y2 _ (by dsimp; have := h.choose.isLt; omega),
        hfToff_out y2 _ (by dsimp; have := h.choose.isLt; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h7 : y7 q = y6 q := dite_eq_right h
      have h3 : y3 q = y2 q := dite_eq_right h
      rw [h7, hy6_eq q hq, h3]
  have hy8_eq (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) : y8 q = y1 q := by
    dsimp only [y8, fMX, maskFlipWord]; rw [hy7_eq q hq]
    dsimp only [y2, fMX, maskFlipWord]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hy9_eq (q : Fin W_raw) (hq : ¬ (n ≤ q.val ∧ q.val < dataW)) : y9 q = x q := by
    by_cases h : ∃ j : Fin n, xCopyBase + j.val * sd ≤ q.val ∧ q.val < xCopyBase + j.val * sd + sd
    · have h9 : y9 q = xor (y8 q) (y8 ⟨h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      have h1 : y1 q = xor (x q) (x ⟨h.choose.val, by have := h.choose.isLt; omega⟩) := dite_eq_left h
      rw [h9, hy8_eq q hq, hy8_eq _ (by have := h.choose.isLt; dsimp; omega), h1]
      dsimp only [y1]
      rw [hfXF_out x _ (by dsimp; have := h.choose.isLt; omega),
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h9 : y9 q = y8 q := dite_eq_right h
      have h1 : y1 q = x q := dite_eq_right h
      rw [h9, hy8_eq q hq, h1]
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y9 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy9_eq r (by omega)]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext q
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw q
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl q) = ⟨q.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hq : n ≤ q.val
    · let rel := q.val - n
      have hrel : rel < sd := by have := q.isLt; dsimp [dataW] at *; omega
      let i0 : Fin s := ⟨rel / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr hrel⟩
      let b0 : Fin d := ⟨rel % d, Nat.mod_lt rel hd_pos⟩
      have hq_out : y9 ⟨q.val, by omega⟩ = y5 ⟨q.val, by omega⟩ := by
        dsimp only [y9, y8, y7, y6]
        rw [hfXF_out _ _ (by dsimp [xCopyBase]; omega), hfMX_out _ _ (by dsimp; omega),
          hfToff_out _ _ (by dsimp; omega), hfMS_out _ _ (by dsimp; omega)]
      have hy4_out : y4 ⟨q.val, by omega⟩ = x ⟨q.val, by omega⟩ := by
        dsimp only [y4, y3, y2, y1]
        rw [hfMS_out _ _ (by dsimp; omega), hfToff_out _ _ (by dsimp; omega),
          hfMX_out _ _ (by dsimp; omega), hfXF_out _ _ (by dsimp [xCopyBase]; omega)]
      -- Compute `y3` on `termBase + ((i0 * n + j) * wSum + r)` and `y4` on `sumBase + i0 * wSum + r`
      have hy3_term (j : Fin n) (r : Fin wSum) :
          y3 ⟨termBase + ((i0.val * n + j.val) * wSum + r.val), by
            have hm1 : (i0.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm1
            have hm2 : (i0.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩ =
          if r.val < d then (x ⟨j.val, by omega⟩ && (2 ^ j.val % allSortedModulus K i0).testBit r.val)
          else false := by
        let idxJ : Fin W_raw := ⟨termBase + ((i0.val * n + j.val) * wSum + r.val), by
          have hm1 : (i0.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm1
          have hm2 : (i0.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm2; have := r.isLt; omega⟩
        change y3 idxJ = _
        by_cases hrd : r.val < d
        · rw [ite_eq_left hrd]
          let ib0 := i0.val * d + r.val
          have hib0 : ib0 < sd := by
            have hm : (i0.val + 1) * d ≤ s * d := Nat.mul_le_mul_right d i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sd]; omega
          let p0 : Fin nsd := ⟨j.val * sd + ib0, by
            have hm : (j.val + 1) * sd ≤ n * sd := Nat.mul_le_mul_right sd j.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [nsd]; omega⟩
          have hp0_div : p0.val / sd = j.val := by
            dsimp [p0]; rw [Nat.mul_comm _ sd, Nat.mul_add_div hsd_pos, Nat.div_eq_of_lt hib0, Nat.add_zero]
          have hp0_mod : p0.val % sd = ib0 := by
            dsimp [p0]; rw [Nat.mul_comm _ sd, Nat.mul_add_mod, Nat.mod_eq_of_lt hib0]
          have hib_div : ib0 / d = i0.val := by
            dsimp [ib0]; rw [Nat.mul_comm _ d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hrd, Nat.add_zero]
          have hib_mod : ib0 % d = r.val := by
            dsimp [ib0]; rw [Nat.mul_comm _ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hrd]
          have htgt : termTgtFn p0.val = idxJ.val := by
            dsimp only [termTgtFn, idxJ]; rw [hp0_div, hp0_mod, hib_div, hib_mod]
          have hex : ∃ p : Fin nsd, termTgtFn p.val = idxJ.val := ⟨p0, htgt⟩
          have hch : hex.choose = p0 := Fin.ext (htermTgt_inj _ _ hex.choose.isLt p0.isLt (hex.choose_spec.trans htgt.symm))
          have h3 : y3 idxJ =
              xor (y2 idxJ)
                (y2 ⟨xCopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ &&
                 y2 ⟨powBase + hex.choose.val, by have := hex.choose.isLt; omega⟩) := dite_eq_left hex
          rw [h3]
          have hy2_0 : y2 idxJ = false := by
            dsimp only [y2, y1]; rw [hfMX_out _ _ (by dsimp [idxJ]; omega), hfXF_out _ _ (by dsimp [idxJ]; omega)]
            exact hxc _ (by dsimp [idxJ]; omega)
          have hch_v : hex.choose.val = p0.val := congrArg Fin.val hch
          have hy2_xc : y2 ⟨xCopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ = x ⟨j.val, by omega⟩ := by
            rw [show y2 ⟨xCopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ =
                y2 ⟨xCopyBase + p0.val, by have := p0.isLt; omega⟩ from congrArg y2 (Fin.ext (by dsimp; rw [hch_v]))]
            dsimp only [y2]; rw [hfMX_out _ _ (by have := p0.isLt; dsimp; omega)]
            have hex_xf : ∃ j' : Fin n, xCopyBase + j'.val * sd ≤ xCopyBase + p0.val ∧
                xCopyBase + p0.val < xCopyBase + j'.val * sd + sd := ⟨j, by dsimp [p0]; omega, by dsimp [p0]; omega⟩
            have hch_xf : hex_xf.choose = j := by
              by_contra hne; have hs' := hex_xf.choose_spec
              have hv : hex_xf.choose.val ≠ j.val := fun e => hne (Fin.ext e)
              by_cases hlt : hex_xf.choose.val < j.val
              · have := Nat.mul_le_mul_right sd (show hex_xf.choose.val + 1 ≤ j.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp [p0] at hs'; omega
              · have := Nat.mul_le_mul_right sd (show j.val + 1 ≤ hex_xf.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp [p0] at hs'; omega
            have h1_xf : y1 ⟨xCopyBase + p0.val, by have := p0.isLt; omega⟩ =
                xor (x ⟨xCopyBase + p0.val, by have := p0.isLt; omega⟩)
                  (x ⟨hex_xf.choose.val, by have := hex_xf.choose.isLt; omega⟩) := dite_eq_left hex_xf
            rw [h1_xf, hxc _ (by dsimp [xCopyBase]; omega), Bool.false_xor]
            exact congrArg x (Fin.ext (by dsimp; rw [congrArg Fin.val hch_xf]))
          have hy2_pw : y2 ⟨powBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ =
              (2 ^ j.val % allSortedModulus K i0).testBit r.val := by
            rw [show y2 ⟨powBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ =
                y2 ⟨powBase + p0.val, by have := p0.isLt; omega⟩ from congrArg y2 (Fin.ext (by dsimp; rw [hch_v]))]
            dsimp only [y2, fMX, maskFlipWord, powMask]
            have hpr : powBase ≤ powBase + p0.val ∧ powBase + p0.val < termBase := ⟨by omega, by have := p0.isLt; omega⟩
            rw [dite_eq_left hpr]
            have hy1_0 : y1 ⟨powBase + p0.val, by have := p0.isLt; omega⟩ = false := by
              dsimp only [y1]; rw [hfXF_out _ _ (by dsimp; omega)]; exact hxc _ (by dsimp; omega)
            rw [hy1_0, Bool.false_xor]
            have hsub : powBase + p0.val - powBase = p0.val := by omega
            have h1 : (powBase + p0.val - powBase) / sd = j.val := by rw [hsub, hp0_div]
            have h2 : (powBase + p0.val - powBase) % sd % d = r.val := by rw [hsub, hp0_mod, hib_mod]
            have h3 : (⟨(powBase + p0.val - powBase) % sd / d, by
                rw [hsub, hp0_mod, hib_div]; exact i0.isLt⟩ : Fin s) = i0 :=
              Fin.ext (by dsimp; rw [hsub, hp0_mod, hib_div])
            exact congrArg₂ Nat.testBit (congrArg₂ (· % ·) (congrArg (2 ^ ·) h1) (congrArg (allSortedModulus K) h3)) h2
          rw [hy2_0, Bool.false_xor, hy2_xc, hy2_pw]
        · rw [ite_eq_right hrd]
          have hno : ¬ ∃ p : Fin nsd, termTgtFn p.val = idxJ.val := by
            rintro ⟨p, heq⟩
            have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
            have hb_lt : p.val % sd % d < wSum := (Nat.mod_lt _ hd_pos).trans_le hd_le_wSum
            have hsub : (p.val % sd / d * n + p.val / sd) * wSum + p.val % sd % d =
                (i0.val * n + j.val) * wSum + r.val := by dsimp [termTgtFn, idxJ] at heq; omega
            have hmW := congrArg (· % wSum) hsub
            rw [Nat.mul_comm _ wSum, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt,
                Nat.mul_comm _ wSum, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] at hmW
            have : p.val % sd % d < d := Nat.mod_lt _ hd_pos
            omega
          have h3 : y3 idxJ = y2 idxJ := dite_eq_right hno
          rw [h3]; dsimp only [y2, y1]
          rw [hfMX_out _ _ (by dsimp [idxJ]; omega), hfXF_out _ _ (by dsimp [idxJ]; omega)]
          exact hxc _ (by dsimp [idxJ]; omega)
      -- Therefore `wordVal (y4 on sumBase + i0 * wSum ..) = ∑ j, (x j).toNat * (2^j % q_i0)`!
      let sumVal := ∑ j : Fin n, (x ⟨j.val, by omega⟩).toNat * (2 ^ j.val % allSortedModulus K i0)
      have hterm_val (j : Fin n) :
          wordVal (fun r : Fin wSum =>
            y3 ⟨termBase + ((i0.val * n + j.val) * wSum + r.val), by
              have hm1 : (i0.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1
              have hm2 : (i0.val * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm2; omega⟩) =
          (x ⟨j.val, by omega⟩).toNat * (2 ^ j.val % allSortedModulus K i0) := by
        simp_rw [hy3_term j]
        cases hx : x ⟨j.val, by omega⟩
        · simp [wordVal]
        · simp only [Bool.true_and, Bool.toNat_true, Nat.one_mul]
          have hlt_pow : 2 ^ j.val % allSortedModulus K i0 < 2 ^ d := by
            have h1 := Nat.mod_lt (2 ^ j.val) (allSortedModulus_bounds n i0).1
            have h2 := (allSortedModulus_bounds n i0).2
            have h3 : K + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
            dsimp [K] at h1 h3 ⊢; omega
          have hlt_w : 2 ^ j.val % allSortedModulus K i0 < 2 ^ wSum :=
            lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) hd_le_wSum)
          have hsum : wordVal (fun r : Fin wSum => if r.val < d then (2 ^ j.val % allSortedModulus K i0).testBit r.val else false) =
              ∑ r : Fin wSum, 2 ^ r.val * ((2 ^ j.val % allSortedModulus K i0).testBit r.val).toNat := by
            unfold wordVal; apply Finset.sum_congr rfl; intro r _
            rw [Nat.mul_comm]; dsimp only
            by_cases hrd : r.val < d
            · rw [ite_eq_left hrd]
            · rw [ite_eq_right hrd]
              have hlt_r : 2 ^ j.val % allSortedModulus K i0 < 2 ^ r.val :=
                lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) (by omega))
              rw [Nat.testBit_lt_two_pow hlt_r]
          rw [hsum]
          exact maskBinary_weight wSum _ hlt_w
      have hsumVal_lt : sumVal < M := by
        have hle : sumVal ≤ ∑ _ : Fin n, K := by
          apply Finset.sum_le_sum; intro j _
          have hb : (x ⟨j.val, by omega⟩).toNat ≤ 1 := by cases x _ <;> decide
          have hm : 2 ^ j.val % allSortedModulus K i0 ≤ K :=
            (Nat.mod_lt _ (allSortedModulus_bounds n i0).1).le.trans (allSortedModulus_bounds n i0).2
          calc (x ⟨j.val, by omega⟩).toNat * (2 ^ j.val % allSortedModulus K i0)
              ≤ 1 * K := Nat.mul_le_mul hb hm
            _ = K := Nat.one_mul K
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        dsimp [M]; omega
      have hy4_sum (r : Fin wSum) :
          y4 ⟨sumBase + (i0.val * wSum + r.val), by
            have hm : (i0.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ = sumVal.testBit r.val := by
        have hw_pos : 0 < wSum := lt_of_lt_of_le hd_pos hd_le_wSum
        let idxS : Fin W_raw := ⟨sumBase + (i0.val * wSum + r.val), by
          have hm : (i0.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩
        change y4 idxS = sumVal.testBit r.val
        have hsr : sumBase ≤ idxS.val ∧ idxS.val < msScrBase := by
          have hm : (i0.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [idxS, msScrBase, sumLen]; omega
        let idxT (j : Fin n) (r' : Fin wSum) : Fin W_raw :=
          ⟨termBase + (((idxS.val - sumBase) / wSum * n + j.val) * wSum + r'.val), by
            have hi : (idxS.val - sumBase) / wSum < s := (Nat.div_lt_iff_lt_mul hw_pos).mpr (by dsimp [msScrBase, sumLen] at hsr; omega)
            have hm1 : ((idxS.val - sumBase) / wSum + 1) * n ≤ s * n := Nat.mul_le_mul_right n hi
            rw [Nat.add_mul, Nat.one_mul] at hm1
            have hm2 : ((idxS.val - sumBase) / wSum * n + j.val + 1) * wSum ≤ s * n * wSum := Nat.mul_le_mul_right wSum (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm2; have := r'.isLt; omega⟩
        have h4 : y4 idxS =
            xor (y3 idxS)
              ((∑ j : Fin n, wordVal (fun r' : Fin wSum => y3 (idxT j r'))).testBit ((idxS.val - sumBase) % wSum)) :=
          dite_eq_left hsr
        rw [h4]
        have hy3_0 : y3 idxS = false := by
          dsimp only [y3, y2, y1]
          rw [hfToff_out _ _ (by dsimp [idxS]; omega), hfMX_out _ _ (by dsimp [idxS]; omega), hfXF_out _ _ (by dsimp [idxS]; omega)]
          exact hxc _ (by dsimp [idxS]; omega)
        have hdiv : (idxS.val - sumBase) / wSum = i0.val := by
          dsimp [idxS]; rw [Nat.add_sub_cancel_left, Nat.mul_comm _ wSum, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : (idxS.val - sumBase) % wSum = r.val := by
          dsimp [idxS]; rw [Nat.add_sub_cancel_left, Nat.mul_comm _ wSum, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        rw [hy3_0, Bool.false_xor, hmod]
        apply congrArg (fun k : ℕ => k.testBit r.val)
        dsimp only [sumVal]
        apply Finset.sum_congr rfl; intro j _
        rw [← hterm_val j]
        apply congrArg wordVal; funext r'
        exact congrArg y3 (Fin.ext (by dsimp [idxT]; rw [hdiv]))
      -- Apply `fTbl` at `eTbl ⟨sumLen + rel, _⟩ = ⟨q.val, _⟩`!
      have heTbl_q : eTbl ⟨sumLen + rel, by omega⟩ = ⟨q.val, by omega⟩ := by
        apply Fin.ext; dsimp [eTbl]; rw [ite_eq_right (by omega), ite_eq_left (by dsimp [tblDataW]; omega)]; omega
      change y9 ⟨q.val, by omega⟩ = _
      rw [hq_out, ← heTbl_q]
      dsimp only [y5, fTbl]
      rw [placedInvolutive_at_data fitsTbl eTbl _ y4 ⟨sumLen + rel, by omega⟩]
      dsimp only [tableLookupWord]
      rw [dite_eq_left (by omega), dite_eq_left hd_pos]
      have hsub_rel : sumLen + rel - s * wSum = rel := by dsimp [sumLen]; omega
      let idxTbl (r : Fin wSum) : Fin W_tbl := ⟨((sumLen + rel - s * wSum) / d) * wSum + r.val, by
        rw [hsub_rel]; have hm : (rel / d + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩
      have hxv_eq : wordVal (fun r : Fin wSum => y4 (eTbl (idxTbl r))) = sumVal := by
        have hbits : (fun r : Fin wSum => y4 (eTbl (idxTbl r))) =
            (fun r : Fin wSum => sumVal.testBit r.val) := by
          funext r
          have hlt_sw : i0.val * wSum + r.val < sumLen := by
            have hm : (i0.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sumLen]; omega
          have hidx_eq : idxTbl r = ⟨i0.val * wSum + r.val, by omega⟩ :=
            Fin.ext (by dsimp [idxTbl, i0]; rw [hsub_rel])
          have he : eTbl (idxTbl r) =
              ⟨sumBase + (i0.val * wSum + r.val), by
                have hm : (i0.val + 1) * wSum ≤ s * wSum := Nat.mul_le_mul_right wSum i0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩ := by
            rw [hidx_eq]; apply Fin.ext; dsimp [eTbl]; rw [ite_eq_left hlt_sw]
          rw [he, hy4_sum r]
        rw [hbits]
        have hsum : wordVal (fun r : Fin wSum => sumVal.testBit r.val) =
            ∑ r : Fin wSum, 2 ^ r.val * (sumVal.testBit r.val).toNat := by
          unfold wordVal; exact Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _
        rw [hsum]
        exact maskBinary_weight wSum sumVal (hsumVal_lt.trans_le hM_le_pow)
      rw [dite_eq_left (by rwa [hxv_eq]), heTbl_q, hy4_out]
      dsimp only [crtResiduesWord]; rw [dite_eq_left hq]
      rw [congrArg x hfin.symm]
      apply congrArg (xor _)
      have hmod_eq : sumVal % allSortedModulus K i0 =
          wordVal (fun j : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) %
            allSortedModulus K i0 := by
        have hxw : wordVal (fun j : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩))) =
            ∑ j : Fin n, (x ⟨j.val, by omega⟩).toNat * 2 ^ j.val := by
          unfold wordVal; apply Finset.sum_congr rfl; intro j _
          have hfj : writePrefixLayout dataW W_raw fitsRaw (.inl ⟨j.val, by omega⟩) = ⟨j.val, by omega⟩ :=
            Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨j.val, by omega⟩)
          dsimp only; rw [hfj]
        rw [hxw]
        change sumVal ≡ ∑ j : Fin n, (x ⟨j.val, by omega⟩).toNat * 2 ^ j.val [MOD allSortedModulus K i0]
        exact Nat.ModEq.sum fun j _ => Nat.ModEq.mul_left _ (Nat.mod_modEq (2 ^ j.val) (allSortedModulus K i0))
      have hi_eq : (⟨(sumLen + rel - s * wSum) / d, by rw [hsub_rel]; exact i0.isLt⟩ : Fin s) = i0 :=
        Fin.ext (by dsimp [i0]; rw [hsub_rel])
      have hb_eq : (⟨(sumLen + rel - s * wSum) % d, by rw [hsub_rel]; exact b0.isLt⟩ : Fin d) = b0 :=
        Fin.ext (by dsimp [b0]; rw [hsub_rel])
      have hmod_tbl : modTbl ⟨(sumLen + rel - s * wSum) / d, by rw [hsub_rel]; exact i0.isLt⟩
          ⟨wordVal (fun r : Fin wSum => y4 (eTbl (idxTbl r))), by rwa [hxv_eq]⟩
          ⟨(sumLen + rel - s * wSum) % d, by rw [hsub_rel]; exact b0.isLt⟩ =
          modTbl i0 ⟨sumVal, hsumVal_lt⟩ b0 := by
        rw [hi_eq, hb_eq, show (⟨wordVal (fun r : Fin wSum => y4 (eTbl (idxTbl r))), by rwa [hxv_eq]⟩ : Fin M) =
          ⟨sumVal, hsumVal_lt⟩ from Fin.ext hxv_eq]
      rw [hmod_tbl]
      dsimp only [modTbl]
      rw [hmod_eq]; rfl
    · change y9 ⟨q.val, by omega⟩ = _
      rw [hy9_eq _ (by dsimp; omega)]
      dsimp only [crtResiduesWord]; rw [dite_eq_right hq]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

/-! ## Section 2: Parallel CRT Arms (`emitCRTArms`) -/

/-- Out-of-place XOR bijection for `emitCRTArms` on
`Fin (s * (2 * d) + s * (h + n))`: for each site `i < s`, reads `(u_i, w_i)`
(each `d` bits) and XORs `(⌈D * arm_i / q_i⌉₊, arm_i * W_i mod 2^n)`. -/
noncomputable def crtArmsTbl (n : ℕ) :
    Fin (maskCRTSize n) → Fin (2 ^ (2 * maskCRTDigits n)) → Fin (maskCRTRoundedWidth n + n) → Bool :=
  let K := maskCRTLimit n
  let d := maskCRTDigits n
  let h := maskCRTRoundedWidth n
  let D := maskCRTScale n
  let qFn := allSortedModulus K
  fun i v j =>
    let u := v.val % 2 ^ d
    let w := v.val / 2 ^ d
    let arm := maskCRTArmValue n qFn (allSortedModulus_pair n) i (u % qFn i) (w % qFn i)
    if j.val < h then (⌈(D : ℝ) * (arm : ℝ) / (qFn i : ℝ)⌉₊).testBit j.val
    else (arm * maskCRTWeight qFn i).testBit (j.val - h)

/-- Constant-depth (`≤ H₀`), strict-logspace CRT arms emitter — literally ONE
`emitParallelTableLookup` call! -/
noncomputable def emitCRTArms (nQ : Query) : Transducer :=
  let K := crtLimitQ nQ
  let s := crtSizeQ nQ
  let d := crtDigitsQ nQ
  let twoD := mulQ (smallQuery 2) d
  let M := twoPowBoundedQ (mulQ (smallQuery 4) (powQ (addQ K (smallQuery 2)) 2)) twoD
  let outW := addQ (crtRoundedWidthQ nQ) (constQ nQ)
  emitParallelTableLookup s twoD M outW (crtArmTableBitQ nQ)

theorem emitCRTArms_exact (nQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (hn_pos : 0 < n) :
    ∃ (W : ℕ) (fits : maskCRTSize n * (2 * maskCRTDigits n) +
        maskCRTSize n * (maskCRTRoundedWidth n + n) ≤ W) (p : Program (Fin W)),
      read ((emitCRTArms nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitCRTArms nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (maskCRTSize n * (2 * maskCRTDigits n) +
          maskCRTSize n * (maskCRTRoundedWidth n + n))),
        run p (cleanPrefix fits φ) =
          cleanPrefix fits (φ ∘ tableLookupWord (maskCRTSize n) (2 * maskCRTDigits n)
            (2 ^ (2 * maskCRTDigits n)) (maskCRTRoundedWidth n + n) (crtArmsTbl n)) := by
  let K := maskCRTLimit n
  let d := maskCRTDigits n
  have h2d_le : 2 ^ d ≤ 2 * (K + 1) := two_pow_clog_le_two_mul (by omega)
  have h2_2d : 2 ^ (2 * d) ≤ 4 * (K + 2) ^ 2 + 2 := by
    calc 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [Nat.two_mul, pow_add]
      _ ≤ (2 * (K + 1)) * (2 * (K + 1)) := Nat.mul_le_mul h2d_le h2d_le
      _ ≤ 4 * (K + 2) ^ 2 + 2 := by nlinarith
  have hM_eval : (twoPowBoundedQ (mulQ (smallQuery 4) (powQ (addQ (crtLimitQ nQ) (smallQuery 2)) 2))
      (mulQ (smallQuery 2) (crtDigitsQ nQ))).eval t 0 = 2 ^ (2 * d) := by
    rw [twoPowBoundedQ_eval]
    · simp only [mulQ_eval, smallQuery_eval, crtDigitsQ_eval nQ t hn 0]; rfl
    · simp only [mulQ_eval, powQ_eval, addQ_eval, smallQuery_eval,
        crtDigitsQ_eval nQ t hn 0, crtLimitQ_eval nQ t hn 0]
      exact h2_2d
  exact emitParallelTableLookup_exact (crtSizeQ nQ) (mulQ (smallQuery 2) (crtDigitsQ nQ))
    (twoPowBoundedQ (mulQ (smallQuery 4) (powQ (addQ (crtLimitQ nQ) (smallQuery 2)) 2))
      (mulQ (smallQuery 2) (crtDigitsQ nQ)))
    (addQ (crtRoundedWidthQ nQ) (constQ nQ)) (crtArmTableBitQ nQ) t (crtArmsTbl n)
    (crtSizeQ_eval nQ t hn 0)
    (by simp only [mulQ_eval, smallQuery_eval, crtDigitsQ_eval nQ t hn 0])
    hM_eval
    (by simp only [addQ_eval, crtRoundedWidthQ_eval nQ t hn 0, constQ_eval, hn])
    le_rfl
    (fun iQ vQ jQ idx i v j hi hv hj => by
      have hdm : v.val = v.val % 2 ^ d + 2 ^ d * (v.val / 2 ^ d) := by
        have := Nat.div_add_mod v.val (2 ^ d); omega
      exact crtArmTableBitQ_eval nQ iQ vQ jQ t hn hn_pos idx i (v.val % 2 ^ d) (v.val / 2 ^ d)
        (Nat.mod_lt _ (by positivity)) (hv.trans hdm) hi j hj)

/-! ## Section 3: Final CRT Modular Correction (`emitCRTFinish`) -/

/-- Out-of-place XOR bijection on `Fin (maskCRTRoundedWidth n + n + n)` computing
`out ^= (S - (T / maskCRTScale n) * M) mod 2^n`. -/
noncomputable def crtFinishWord (n : ℕ) (x : Fin (maskCRTRoundedWidth n + n + n) → Bool) :
    Fin (maskCRTRoundedWidth n + n + n) → Bool :=
  let h := maskCRTRoundedWidth n
  let M := ∏ i : Fin (maskCRTSize n), maskCRTModulus n i
  fun q =>
    if hq : h + n ≤ q.val then
      let T := wordVal (fun i : Fin h => x ⟨i.val, by have := i.isLt; omega⟩)
      let S := wordVal (fun i : Fin n => x ⟨h + i.val, by have := i.isLt; omega⟩)
      let k := T / maskCRTScale n
      let diff : ZMod (2 ^ n) := (S : ZMod (2 ^ n)) - ((k * M : ℕ) : ZMod (2 ^ n))
      xor (x q) (diff.val.testBit (q.val - (h + n)))
    else x q

private theorem crtFinishWord_involutive (n : ℕ)
    (z : Fin (maskCRTRoundedWidth n + n + n) → Bool) :
    crtFinishWord n (crtFinishWord n z) = z := by
  funext q
  by_cases h1 : maskCRTRoundedWidth n + n ≤ q.val
  · have hstep (y : Fin (maskCRTRoundedWidth n + n + n) → Bool) :
        crtFinishWord n y q =
          xor (y q)
            ((((wordVal (fun i : Fin n => y ⟨maskCRTRoundedWidth n + i.val, by have := i.isLt; omega⟩) : ZMod (2 ^ n)) -
              (((wordVal (fun i : Fin (maskCRTRoundedWidth n) => y ⟨i.val, by have := i.isLt; omega⟩) / maskCRTScale n) *
                ∏ i : Fin (maskCRTSize n), maskCRTModulus n i : ℕ) : ZMod (2 ^ n))).val).testBit
              (q.val - (maskCRTRoundedWidth n + n))) := by
      unfold crtFinishWord; exact dite_eq_left h1
    have hT : (fun i : Fin (maskCRTRoundedWidth n) => crtFinishWord n z ⟨i.val, by have := i.isLt; omega⟩) =
        (fun i : Fin (maskCRTRoundedWidth n) => z ⟨i.val, by have := i.isLt; omega⟩) := by
      funext i; unfold crtFinishWord; exact dite_eq_right (by dsimp; have := i.isLt; omega)
    have hS : (fun i : Fin n => crtFinishWord n z ⟨maskCRTRoundedWidth n + i.val, by have := i.isLt; omega⟩) =
        (fun i : Fin n => z ⟨maskCRTRoundedWidth n + i.val, by have := i.isLt; omega⟩) := by
      funext i; unfold crtFinishWord; exact dite_eq_right (by dsimp; have := i.isLt; omega)
    rw [hstep (crtFinishWord n z), hT, hS, hstep z, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have hstep (y : Fin (maskCRTRoundedWidth n + n + n) → Bool) :
        crtFinishWord n y q = y q := by
      unfold crtFinishWord; exact dite_eq_right h1
    rw [hstep, hstep]

/-- Constant-depth (`≤ H₀`), strict-logspace CRT finish emitter on `Fin (h + n + n)`. -/
noncomputable def emitCRTFinish (nQ : Query) : Transducer :=
  let n := constQ nQ
  let K := crtLimitQ nQ
  let qb := crtQuotBitsQ nQ
  let rb := crtRoundBitsQ nQ
  let h := crtRoundedWidthQ nQ
  let hn := addQ h n
  let dataW := addQ hn n
  let twoQB := twoPowBoundedQ (mulQ (smallQuery 4) (addQ K (smallQuery 2))) qb
  let corrM := emitParallelTableLookup (smallQuery 1) qb twoQB n (fun _ kQ jQ => crtCorrBitQ nQ kQ jQ)
  let corrDataW := addQ qb n
  let corrScr := subQ (constQ (declaredCircuitWidth corrM)) corrDataW
  let subM := emitSubtractor n
  let subScr := subQ (constQ (declaredCircuitWidth subM)) (mulQ (smallQuery 3) n)
  let corrBufBase := dataW
  let corrScrBase := addQ corrBufBase n
  let subScrBase := addQ corrScrBase corrScr
  let W := addQ subScrBase subScr
  let corrPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' qb (addQ rb r')
        (chooseLtQ r' corrDataW (addQ corrBufBase (subQ r' qb))
          (addQ corrScrBase (subQ r' corrDataW)))) r
  let subPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' n (addQ h r')
        (chooseLtQ r' (mulQ (smallQuery 2) n) (addQ corrBufBase (subQ r' n))
          (chooseLtQ r' (mulQ (smallQuery 3) n) (addQ hn (subQ r' (mulQ (smallQuery 2) n)))
            (addQ subScrBase (subQ r' (mulQ (smallQuery 3) n)))))) r
  let rCorr := routeCircuit corrM W corrPort
  let rSub := routeCircuit subM W subPort
  MainUniform.compileStep.comp (serialGen rCorr (serialGen rSub rCorr))

theorem emitCRTFinish_exact (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    ∃ (W : ℕ) (fits : maskCRTRoundedWidth n + n + n ≤ W) (p : Program (Fin W)),
      read ((emitCRTFinish nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitCRTFinish nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (maskCRTRoundedWidth n + n + n)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ crtFinishWord n) := by
  let n_Q := constQ nQ
  let K_Q := crtLimitQ nQ
  let qb_Q := crtQuotBitsQ nQ
  let rb_Q := crtRoundBitsQ nQ
  let h_Q := crtRoundedWidthQ nQ
  let K := maskCRTLimit n
  let qb := maskCRTQuotientBits n
  let rb := maskCRTRoundBits n
  let h := maskCRTRoundedWidth n
  have hh_def : h = qb + rb := rfl
  let M_prod := ∏ i : Fin (maskCRTSize n), maskCRTModulus n i
  let twoQB_Q := twoPowBoundedQ (mulQ (smallQuery 4) (addQ K_Q (smallQuery 2))) qb_Q
  have h2qb_le : 2 ^ qb ≤ 4 * (K + 2) + 2 := by
    have h1 := two_pow_clog_le_two_mul (a := maskCRTSize n + 1) (by omega)
    have h2 := maskCRTSize_bound n
    change 2 ^ Nat.clog 2 (maskCRTSize n + 1) ≤ _; omega
  have h2qb_eval : twoQB_Q.eval t 0 = 2 ^ qb := by
    dsimp only [twoQB_Q]
    rw [twoPowBoundedQ_eval]
    · exact congrArg (2 ^ ·) (crtQuotBitsQ_eval nQ t hn 0)
    · dsimp only [K_Q, qb_Q]
      simp only [mulQ_eval, addQ_eval, smallQuery_eval, crtLimitQ_eval nQ t hn 0,
        crtQuotBitsQ_eval nQ t hn 0]; exact h2qb_le
  let corrTbl : Fin 1 → Fin (2 ^ qb) → Fin n → Bool :=
    fun _ k j => (k.val * M_prod).testBit j.val
  let corrM := emitParallelTableLookup (smallQuery 1) qb_Q twoQB_Q n_Q (fun _ kQ jQ => crtCorrBitQ nQ kQ jQ)
  obtain ⟨W_c, fitsC, pC, hC_read, hC_dep, _, hC_act⟩ :=
    emitParallelTableLookup_exact (smallQuery 1) qb_Q twoQB_Q n_Q (fun _ kQ jQ => crtCorrBitQ nQ kQ jQ)
      t corrTbl (smallQuery_eval 1 t 0) (crtQuotBitsQ_eval nQ t hn 0) h2qb_eval
      (by rw [constQ_eval, hn]) le_rfl
      (fun _ kQ jQ idx _ k j _ hk hj => crtCorrBitQ_eval nQ kQ jQ t hn idx j hk hj k.isLt)
  obtain ⟨clC, hbytesC, _⟩ := decodedWidthSource corrM t pC hC_read
  have hWc : (declaredCircuitWidth corrM).eval t 0 = W_c :=
    declaredCircuitWidth_coded _ t ⟨W_c, clC⟩ hbytesC 0
  obtain ⟨W_s, fitsS, pS, hS_read, hS_dep, _, hS_act⟩ :=
    emitSubtractor_exact n_Q t (by rw [constQ_eval, hn])
  obtain ⟨clS, hbytesS, _⟩ := decodedWidthSource (emitSubtractor n_Q) t pS hS_read
  have hWs : (declaredCircuitWidth (emitSubtractor n_Q)).eval t 0 = W_s :=
    declaredCircuitWidth_coded _ t ⟨W_s, clS⟩ hbytesS 0
  have hfitsC' : qb + n ≤ W_c := by simpa only [Nat.one_mul] using fitsC
  let hn_v := h + n
  let dataW := hn_v + n
  let corrDataW := qb + n
  let corrScr := W_c - corrDataW
  let subScr := W_s - 3 * n
  let corrBufBase := dataW
  let corrScrBase := corrBufBase + n
  let subScrBase := corrScrBase + corrScr
  let W_raw := subScrBase + subScr
  let hn_Q := addQ h_Q n_Q
  let dataW_Q := addQ hn_Q n_Q
  let corrDataW_Q := addQ qb_Q n_Q
  let corrScr_Q := subQ (constQ (declaredCircuitWidth corrM)) corrDataW_Q
  let subScr_Q := subQ (constQ (declaredCircuitWidth (emitSubtractor n_Q))) (mulQ (smallQuery 3) n_Q)
  let corrScrBase_Q := addQ dataW_Q n_Q
  let subScrBase_Q := addQ corrScrBase_Q corrScr_Q
  let W_raw_Q := addQ subScrBase_Q subScr_Q
  have hQ_n (i : ℕ) : n_Q.eval t i = n := by rw [constQ_eval, hn]
  have hQ_qb (i : ℕ) : qb_Q.eval t i = qb := crtQuotBitsQ_eval nQ t hn i
  have hQ_rb (i : ℕ) : rb_Q.eval t i = rb := crtRoundBitsQ_eval nQ t hn i
  have hQ_h (i : ℕ) : h_Q.eval t i = h := crtRoundedWidthQ_eval nQ t hn i
  have hQ_hn (i : ℕ) : hn_Q.eval t i = hn_v := by simp only [hn_Q, addQ_eval, hQ_h, hQ_n]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = dataW := by simp only [dataW_Q, addQ_eval, hQ_hn, hQ_n]; rfl
  have hQ_corrDataW (i : ℕ) : corrDataW_Q.eval t i = corrDataW := by simp only [corrDataW_Q, addQ_eval, hQ_qb, hQ_n]; rfl
  have hQ_corrScr (i : ℕ) : corrScr_Q.eval t i = corrScr := by simp only [corrScr_Q, subQ_eval, constQ_eval, hWc, hQ_corrDataW]; rfl
  have hQ_subScr (i : ℕ) : subScr_Q.eval t i = subScr := by
    simp only [subScr_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWs, hQ_n]; rfl
  have hQ_corrScrBase (i : ℕ) : corrScrBase_Q.eval t i = corrScrBase := by simp only [corrScrBase_Q, addQ_eval, hQ_dataW, hQ_n]; rfl
  have hQ_subScrBase (i : ℕ) : subScrBase_Q.eval t i = subScrBase := by simp only [subScrBase_Q, addQ_eval, hQ_corrScrBase, hQ_corrScr]; rfl
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = W_raw := by simp only [W_raw_Q, addQ_eval, hQ_subScrBase, hQ_subScr]; rfl
  have heC_lt (r : Fin W_c) :
      (if r.val < qb then rb + r.val
       else if r.val < corrDataW then corrBufBase + (r.val - qb)
       else corrScrBase + (r.val - corrDataW)) < W_raw := by
    have := r.isLt; split_ifs <;> omega
  let eC : Fin W_c ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < qb then rb + r.val
      else if r.val < corrDataW then corrBufBase + (r.val - qb)
      else corrScrBase + (r.val - corrDataW), heC_lt r⟩, by
      intro a b hab; have ha := congrArg Fin.val hab; dsimp at ha
      split_ifs at ha <;> exact Fin.ext (by omega)⟩
  have heS_lt (r : Fin W_s) :
      (if r.val < n then h + r.val
       else if r.val < 2 * n then corrBufBase + (r.val - n)
       else if r.val < 3 * n then hn_v + (r.val - 2 * n)
       else subScrBase + (r.val - 3 * n)) < W_raw := by
    have := r.isLt; split_ifs <;> omega
  let eS : Fin W_s ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < n then h + r.val
      else if r.val < 2 * n then corrBufBase + (r.val - n)
      else if r.val < 3 * n then hn_v + (r.val - 2 * n)
      else subScrBase + (r.val - 3 * n), heS_lt r⟩, by
      intro a b hab; have ha := congrArg Fin.val hab; dsimp at ha
      split_ifs at ha <;> exact Fin.ext (by omega)⟩
  let corrRawPort (r' : Query) : Query :=
    chooseLtQ r' qb_Q (addQ rb_Q r')
      (chooseLtQ r' corrDataW_Q (addQ dataW_Q (subQ r' qb_Q))
        (addQ corrScrBase_Q (subQ r' corrDataW_Q)))
  let subRawPort (r' : Query) : Query :=
    chooseLtQ r' n_Q (addQ h_Q r')
      (chooseLtQ r' (mulQ (smallQuery 2) n_Q) (addQ dataW_Q (subQ r' n_Q))
        (chooseLtQ r' (mulQ (smallQuery 3) n_Q) (addQ hn_Q (subQ r' (mulQ (smallQuery 2) n_Q)))
          (addQ subScrBase_Q (subQ r' (mulQ (smallQuery 3) n_Q)))))
  have hRC_read := routeCircuit_read_clamped corrM W_raw_Q corrRawPort t
    (fun r => if r < qb then rb + r else if r < corrDataW then corrBufBase + (r - qb) else corrScrBase + (r - corrDataW))
    pC eC hC_read hQ_W
    (fun q i => by simp only [corrRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, hQ_qb, hQ_rb, hQ_corrDataW, hQ_dataW, hQ_corrScrBase, corrBufBase])
    (fun _ => rfl)
  have hRS_read := routeCircuit_read_clamped (emitSubtractor n_Q) W_raw_Q subRawPort t
    (fun r => if r < n then h + r else if r < 2 * n then corrBufBase + (r - n) else if r < 3 * n then hn_v + (r - 2 * n) else subScrBase + (r - 3 * n))
    pS eS hS_read hQ_W
    (fun q i => by simp only [subRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, hQ_n, hQ_h, hQ_dataW, hQ_hn, hQ_subScrBase, corrBufBase])
    (fun _ => rfl)
  let pRC := pC.map (Layer.rename eC)
  let pRS := pS.map (Layer.rename eS)
  let pRaw := pRC ++ (pRS ++ pRC)
  have hRaw_read := serialGen_read_of_read _ _ t hRC_read (serialGen_read_of_read _ _ t hRS_read hRC_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : depth pRC = depth pC := List.length_map _
    have d2 : depth pRS = depth pS := List.length_map _
    have hlen : depth pRaw ≤ 3 * H₀ := by
      simp only [pRaw, depth, List.length_append]
      change pRC.length + (pRS.length + pRC.length) ≤ 3 * H₀
      have a1 : pRC.length = depth pC := d1
      have a2 : pRS.length = depth pS := d2
      omega
    exact le_stepDepthCap_of_linear (hlen.trans (by omega)) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitCRTFinish nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitCRTFinish, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitCRTFinish nQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ crtFinishWord n) by
    rw [hRaw_act, cleanPrefix_trans]
  let fC := placedInvolutive fitsC eC (tableLookupWord 1 qb (2 ^ qb) n corrTbl)
  let fS := placedInvolutive fitsS eS (subtractorWord n)
  have hfC_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (corrBufBase ≤ q.val ∧ q.val < corrScrBase)) :
      fC y q = y q := by
    by_cases hmem : q ∈ Set.range eC
    · obtain ⟨r, rfl⟩ := hmem
      by_cases hr : r.val < 1 * qb + 1 * n
      · dsimp only [fC]; rw [placedInvolutive_at_data fitsC eC _ y ⟨r.val, hr⟩]
        dsimp [tableLookupWord]
        by_cases h1 : 1 * qb ≤ r.val
        · exfalso; apply hq; dsimp [eC]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        · rw [dite_eq_right h1]
      · exact placedInvolutive_at_scratch fitsC eC _ y r (by omega)
    · exact placedInvolutive_out fitsC eC _ y q hmem
  have hfS_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (hn_v ≤ q.val ∧ q.val < dataW)) :
      fS y q = y q := by
    by_cases hmem : q ∈ Set.range eS
    · obtain ⟨r, rfl⟩ := hmem
      by_cases hr : r.val < 3 * n
      · dsimp only [fS]; rw [placedInvolutive_at_data fitsS eS _ y ⟨r.val, hr⟩]
        dsimp [subtractorWord]
        by_cases h2 : 2 * n ≤ r.val
        · exfalso; apply hq; dsimp [eS]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [ite_eq_right h2]
      · exact placedInvolutive_at_scratch fitsS eS _ y r (by omega)
    · exact placedInvolutive_out fitsS eS _ y q hmem
  have hrun_C (ξ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_c, 1 * qb + 1 * n ≤ r.val ∧ y (eC r) = true) → ξ y = 0) :
      run pRC ξ = ξ ∘ fC :=
    placed_cleanPrefix_perm fitsC eC pC (tableLookupWord 1 qb (2 ^ qb) n corrTbl) hC_act ξ hcl
  have hrun_S (ξ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_s, 3 * n ≤ r.val ∧ y (eS r) = true) → ξ y = 0) :
      run pRS ξ = ξ ∘ fS :=
    placed_cleanPrefix_perm fitsS eS pS (subtractorWord n) hS_act ξ hcl
  have hclC0 : ∀ y, (∃ r : Fin W_c, 1 * qb + 1 * n ≤ r.val ∧ y (eC r) = true) → cleanPrefix fitsRaw φ y = 0 := by
    intro y ⟨r, hr, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : corrScrBase ≤ (eC r).val := by
      dsimp [eC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun hc => by have := hc (eC r) (by omega); rw [hyt] at this; cases this)]
  have hclS : ∀ y, (∃ r : Fin W_s, 3 * n ≤ r.val ∧ y (eS r) = true) → (cleanPrefix fitsRaw φ ∘ fC) y = 0 := by
    intro y ⟨r, hr, hyt⟩
    simp only [Function.comp_apply, cleanPrefix, relabel, cleanInput, writePrefixClean_iff]
    have hge : subScrBase ≤ (eS r).val := by
      dsimp [eS]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun hc => by have := hc (eS r) (by omega); rw [hfC_out _ _ (by omega), hyt] at this; cases this)]
  have hclC2 : ∀ y, (∃ r : Fin W_c, 1 * qb + 1 * n ≤ r.val ∧ y (eC r) = true) →
      ((cleanPrefix fitsRaw φ ∘ fC) ∘ fS) y = 0 := by
    intro y ⟨r, hr, hyt⟩
    have hge : corrScrBase ≤ (eC r).val := by
      dsimp [eC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    apply hclC0 _ ⟨r, hr, ?_⟩
    rw [hfC_out _ _ (by omega), hfS_out _ _ (by omega), hyt]
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = (((cleanPrefix fitsRaw φ ∘ fC) ∘ fS) ∘ fC) := by
    simp only [pRaw, run_append]
    rw [hrun_C (cleanPrefix fitsRaw φ) hclC0, hrun_S _ hclS, hrun_C _ hclC2]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fC x; let y2 := fS y1; let y3 := fC y2
  have hy3_eq (q : Fin W_raw) (hq : ¬ (hn_v ≤ q.val ∧ q.val < dataW)) : y3 q = x q := by
    by_cases hcb : corrBufBase ≤ q.val ∧ q.val < corrScrBase
    · let j0 : Fin n := ⟨q.val - corrBufBase, by dsimp [corrScrBase] at hcb; omega⟩
      have he : eC ⟨qb + j0.val, by omega⟩ = q := by
        apply Fin.ext; dsimp [eC, j0]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      have hy2_q : y2 q = y1 q := hfS_out y1 q (by omega)
      have hy2_in (b : Fin qb) : y2 (eC ⟨0 * qb + b.val, by omega⟩) = x (eC ⟨0 * qb + b.val, by omega⟩) := by
        have hval_lt : (eC ⟨0 * qb + b.val, by omega⟩).val < h := by
          dsimp [eC]; rw [ite_eq_left (by have := b.isLt; omega)]; have := b.isLt; omega
        exact (hfS_out y1 _ (by omega)).trans (hfC_out x _ (by omega))
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
      have hy1_q : y1 q =
          (if hv : wordVal (fun b : Fin qb => x (eC ⟨(qb + j0.val - 1 * qb) / n * qb + b.val, by
              have hd : (qb + j0.val - 1 * qb) / n = 0 := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt j0.isLt
              rw [hd, Nat.zero_mul, Nat.zero_add]; exact b.isLt.trans (by omega)⟩)) < 2 ^ qb then
            xor (x q) (corrTbl ⟨(qb + j0.val - 1 * qb) / n, by
              rw [Nat.one_mul, Nat.add_sub_cancel_left, Nat.div_eq_of_lt j0.isLt]; decide⟩
              ⟨wordVal (fun b : Fin qb => x (eC ⟨(qb + j0.val - 1 * qb) / n * qb + b.val, by
                have hd : (qb + j0.val - 1 * qb) / n = 0 := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt j0.isLt
                rw [hd, Nat.zero_mul, Nat.zero_add]; exact b.isLt.trans (by omega)⟩)), hv⟩
              ⟨(qb + j0.val - 1 * qb) % n, Nat.mod_lt _ hn_pos⟩)
          else x q) := by
        conv_lhs => rw [← he]
        dsimp only [y1, fC]
        rw [placedInvolutive_at_data fitsC eC _ x ⟨qb + j0.val, by omega⟩]
        dsimp only [tableLookupWord]
        rw [dite_eq_left (by omega), dite_eq_left hn_pos, he]
      conv_lhs => rw [← he]
      dsimp only [y3, fC]
      rw [placedInvolutive_at_data fitsC eC _ y2 ⟨qb + j0.val, by omega⟩]
      dsimp only [tableLookupWord]
      rw [dite_eq_left (by omega), dite_eq_left hn_pos, he, hy2_q, hy1_q]
      let idxC (b : Fin qb) : Fin W_c := ⟨(qb + j0.val - 1 * qb) / n * qb + b.val, by
        have hd : (qb + j0.val - 1 * qb) / n = 0 := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt j0.isLt
        rw [hd, Nat.zero_mul, Nat.zero_add]; exact b.isLt.trans (by omega)⟩
      have hxv : wordVal (fun b : Fin qb => y2 (eC (idxC b))) = wordVal (fun b : Fin qb => x (eC (idxC b))) := by
        apply congrArg wordVal; funext b
        have hd : (qb + j0.val - 1 * qb) / n = 0 := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt j0.isLt
        have hfin_e : idxC b = ⟨0 * qb + b.val, by omega⟩ := Fin.ext (by dsimp [idxC]; rw [hd])
        rw [hfin_e]; exact hy2_in b
      have hlt : wordVal (fun b : Fin qb => x (eC (idxC b))) < 2 ^ qb := wordVal_lt _
      rw [dite_eq_left (by rwa [hxv]), dite_eq_left hlt]
      have hfin_v : (⟨wordVal (fun b : Fin qb => y2 (eC (idxC b))), by rwa [hxv]⟩ : Fin (2 ^ qb)) =
          ⟨wordVal (fun b : Fin qb => x (eC (idxC b))), hlt⟩ := Fin.ext hxv
      rw [hfin_v, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · exact (hfC_out y2 q hcb).trans ((hfS_out y1 q hq).trans (hfC_out x q hcb))
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y3 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy3_eq r (by omega)]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext q
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw q
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl q) = ⟨q.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hq : hn_v ≤ q.val
    · let j0 : Fin n := ⟨q.val - hn_v, by have := q.isLt; dsimp [dataW] at *; omega⟩
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
      have hy3_q : y3 ⟨q.val, by omega⟩ = y2 ⟨q.val, by omega⟩ := hfC_out y2 _ (by dsimp; omega)
      have heS_q : eS ⟨2 * n + j0.val, by omega⟩ = ⟨q.val, by omega⟩ := by
        apply Fin.ext; dsimp [eS, j0]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      -- Evaluate `y1` on `[h, h + n)` and `[corrBufBase, corrBufBase + n)`
      let kVal := wordVal (fun b : Fin qb => x ⟨rb + b.val, by have := b.isLt; omega⟩)
      have hkVal_eq : kVal = wordVal (fun i : Fin h => x ⟨i.val, by have := i.isLt; omega⟩) / maskCRTScale n := by
        have h1 := maskCRTHighWord_value qb rb (fun i : Fin h => x ⟨i.val, by have := i.isLt; omega⟩)
        rw [← wordVal_eq_wordValue_toNat qb, ← wordVal_eq_wordValue_toNat h] at h1
        have h2 : (fun b : Fin qb => x ⟨rb + b.val, by have := b.isLt; omega⟩) =
            maskCRTHighWord qb rb (fun i : Fin h => x ⟨i.val, by have := i.isLt; omega⟩) := by
          funext b; dsimp [maskCRTHighWord]; exact congrArg x (Fin.ext (by dsimp; omega))
        rw [← h2] at h1; exact h1
      have hy1_corr (j : Fin n) :
          y1 ⟨corrBufBase + j.val, by have := j.isLt; omega⟩ = (kVal * M_prod).testBit j.val := by
        have he : eC ⟨qb + j.val, by omega⟩ = ⟨corrBufBase + j.val, by have := j.isLt; omega⟩ := by
          apply Fin.ext; dsimp [eC]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [← he]; dsimp only [y1, fC]
        rw [placedInvolutive_at_data fitsC eC _ x ⟨qb + j.val, by omega⟩]
        dsimp only [tableLookupWord]
        rw [dite_eq_left (by omega), dite_eq_left hn_pos, he, hxc _ (by dsimp [corrBufBase]; omega)]
        have hd : (qb + j.val - 1 * qb) / n = 0 := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt j.isLt
        have hm : (qb + j.val - 1 * qb) % n = j.val := by rw [Nat.one_mul, Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt j.isLt
        let idxC (b : Fin qb) : Fin W_c := ⟨(qb + j.val - 1 * qb) / n * qb + b.val, by
          rw [hd, Nat.zero_mul, Nat.zero_add]; exact b.isLt.trans (by omega)⟩
        have hxv : wordVal (fun b : Fin qb => x (eC (idxC b))) = kVal := by
          apply congrArg wordVal; funext b
          have he' : eC (idxC b) = ⟨rb + b.val, by have := b.isLt; omega⟩ := by
            have hidx_eq : idxC b = ⟨b.val, b.isLt.trans (by omega)⟩ :=
              Fin.ext (by dsimp [idxC]; rw [hd, Nat.zero_mul, Nat.zero_add])
            rw [hidx_eq]; apply Fin.ext; dsimp [eC]; rw [ite_eq_left b.isLt]
          rw [he']
        rw [dite_eq_left (by rw [hxv]; exact wordVal_lt _), Bool.false_xor]
        dsimp only [corrTbl]; rw [hxv, hm]
      change y3 ⟨q.val, by omega⟩ = _
      rw [hy3_q, ← heS_q]; dsimp only [y2, fS]
      rw [placedInvolutive_at_data fitsS eS _ y1 ⟨2 * n + j0.val, by omega⟩]
      dsimp only [subtractorWord]
      rw [ite_eq_left (by omega), heS_q, show y1 ⟨q.val, by omega⟩ = x ⟨q.val, by omega⟩ from hfC_out x _ (by omega)]
      dsimp only [crtFinishWord]; rw [dite_eq_left hq, congrArg x hfin.symm]
      apply congrArg (xor _)
      have hsub_j : 2 * n + j0.val - 2 * n = q.val - (h + n) := by dsimp [j0, hn_v]; omega
      rw [hsub_j]
      apply congrArg (fun v : ℕ => v.testBit _); apply congrArg ZMod.val
      have hS_eq : wordVal (fun i : Fin n => y1 (eS ⟨i.val, by omega⟩)) =
          wordVal (fun i : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨h + i.val, by omega⟩))) := by
        apply congrArg wordVal; funext i
        have he : eS ⟨i.val, by omega⟩ = ⟨h + i.val, by omega⟩ := by
          apply Fin.ext; dsimp [eS]; rw [ite_eq_left i.isLt]
        have hfi : writePrefixLayout dataW W_raw fitsRaw (.inl ⟨h + i.val, by omega⟩) = ⟨h + i.val, by omega⟩ :=
          Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨h + i.val, by omega⟩)
        rw [he, hfi]; exact hfC_out x _ (by have := i.isLt; dsimp [corrBufBase, hn_v, dataW]; omega)
      have hC_eq : (wordVal (fun i : Fin n => y1 (eS ⟨n + i.val, by omega⟩)) : ZMod (2 ^ n)) =
          ((wordVal (fun i : Fin h => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i.val, by omega⟩))) /
            maskCRTScale n * M_prod : ℕ) : ZMod (2 ^ n)) := by
        have hbits : (fun i : Fin n => y1 (eS ⟨n + i.val, by omega⟩)) =
            (fun i : Fin n => ((kVal * M_prod) % 2 ^ n).testBit i.val) := by
          funext i
          have he : eS ⟨n + i.val, by omega⟩ = ⟨corrBufBase + i.val, by omega⟩ := by
            apply Fin.ext; dsimp [eS]; rw [ite_eq_right (by omega), ite_eq_left (by have := i.isLt; omega)]; omega
          rw [he, hy1_corr i, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
        have hval_c : wordVal (fun i : Fin n => y1 (eS ⟨n + i.val, by omega⟩)) = (kVal * M_prod) % 2 ^ n := by
          rw [hbits]
          have hsum : wordVal (fun i : Fin n => ((kVal * M_prod) % 2 ^ n).testBit i.val) =
              ∑ i : Fin n, 2 ^ i.val * (((kVal * M_prod) % 2 ^ n).testBit i.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
          rw [hsum]
          exact maskBinary_weight n _ (Nat.mod_lt _ (by positivity))
        have hT_eq : wordVal (fun i : Fin h => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i.val, by omega⟩))) =
            wordVal (fun i : Fin h => x ⟨i.val, by have := i.isLt; omega⟩) := by
          apply congrArg wordVal; funext i
          have hfi : writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i.val, by omega⟩) = ⟨i.val, by have := i.isLt; omega⟩ :=
            Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨i.val, by omega⟩)
          rw [hfi]
        rw [hval_c, hT_eq, ← hkVal_eq, ZMod.natCast_mod]
      change (wordVal (fun i : Fin n => y1 (eS ⟨i.val, by omega⟩)) : ZMod (2 ^ n)) -
        (wordVal (fun i : Fin n => y1 (eS ⟨n + i.val, by omega⟩)) : ZMod (2 ^ n)) = _
      rw [hS_eq, hC_eq]; rfl
    · change y3 ⟨q.val, by omega⟩ = _
      rw [hy3_eq _ (by dsimp; omega)]
      dsimp only [crtFinishWord]; rw [dite_eq_right hq]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

/-! ## Section 4: Full Guarded Modular Quotient (`emitGuardedMaskQuotient`) -/

/-- Flat-wire XOR bijection for `Exact.CatalyticQFT.guardedMaskQuotient n` on
`Fin (n + n + n + 1)`: inputs `(b, c)` at `[0, 2 * n)`, outputs `(g, rej)` at `[2 * n, 3 * n + 1)`. -/
noncomputable def guardedMaskQuotientWord (n : ℕ) (x : Fin (3 * n + 1) → Bool) : Fin (3 * n + 1) → Bool :=
  let inp : QuotientInput n → Bool :=
    Sum.elim (fun i : Fin n => x ⟨i.val, by have := i.isLt; omega⟩)
      (fun i : Fin n => x ⟨n + i.val, by have := i.isLt; omega⟩)
  let out := guardedMaskQuotient n inp
  fun q =>
    if h1 : 2 * n ≤ q.val then
      if h2 : q.val < 3 * n then
        xor (x q) (out (.inl ⟨q.val - 2 * n, by omega⟩))
      else xor (x q) (out (.inr ()))
    else x q

/-- Constant-depth (`≤ H₀`), strict-logspace emitter for `Exact.CatalyticQFT.guardedMaskQuotient n`
(`n ≥ 1`) on `Fin (3 * n + 1)`. -/
noncomputable def emitGuardedMaskQuotient (nQ : Query) : Transducer :=
  let n := constQ nQ
  let s := crtSizeQ nQ
  let d := crtDigitsQ nQ
  let h := crtRoundedWidthQ nQ
  let twoN := mulQ (smallQuery 2) n
  let threeN := mulQ (smallQuery 3) n
  let dataW := addQ threeN (smallQuery 1)
  let twoD := mulQ (smallQuery 2) d
  let hn := addQ h n
  let sd := mulQ s d
  let resLen := mulQ s twoD
  let armLen := mulQ s hn
  -- Subcircuits
  let subM := emitSubtractor n
  let resM := emitCRTResidues nQ
  let armM := emitCRTArms nQ
  let msTM := emitManySum s h
  let msSM := emitManySum s n
  let finM := emitCRTFinish nQ
  let subScr := subQ (constQ (declaredCircuitWidth subM)) threeN
  let resScr := subQ (constQ (declaredCircuitWidth resM)) (addQ n sd)
  let armScr := subQ (constQ (declaredCircuitWidth armM)) (addQ resLen armLen)
  let msTScr := subQ (constQ (declaredCircuitWidth msTM)) (addQ (mulQ s h) h)
  let msSScr := subQ (constQ (declaredCircuitWidth msSM)) (addQ (mulQ s n) n)
  let finScr := subQ (constQ (declaredCircuitWidth finM)) (addQ hn n)
  -- Wire layout
  let oneBase := dataW
  let aBase := addQ oneBase n
  let resBase := addQ aBase n
  let armBase := addQ resBase resLen
  let sumTBase := addQ armBase armLen
  let sumSBase := addQ sumTBase h
  let gRawBase := addQ sumSBase n
  let b0CopyBase := addQ gRawBase n
  let subScrBase := addQ b0CopyBase n
  let resScrBase := addQ subScrBase subScr
  let armScrBase := addQ resScrBase resScr
  let msTScrBase := addQ armScrBase armScr
  let msSScrBase := addQ msTScrBase msTScr
  let finScrBase := addQ msSScrBase msSScr
  let W := addQ finScrBase finScr
  -- Step 1: set `oneBase + 0 := true`
  let maskOne := emitMaskX W (fun g => chooseEqQ g oneBase (smallQuery 1) (smallQuery 0))
  -- Step 2: `a := 1 - b` via `subM` on `(one, b, a)`
  let subPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' n (addQ oneBase r')
        (chooseLtQ r' twoN (subQ r' n)
          (chooseLtQ r' threeN (addQ aBase (subQ r' twoN))
            (addQ subScrBase (subQ r' threeN))))) r
  let rSub := routeCircuit subM W subPort
  -- Step 3 & 4: `aRes` and `cRes` routed directly into interleaved `resBase` slots!
  let resAPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' n (addQ aBase r')
        (chooseLtQ r' (addQ n sd)
          (let rel := subQ r' n; let i := divQ rel d; let b := modQ rel d
           addQ resBase (addQ (mulQ i twoD) b))
          (addQ resScrBase (subQ r' (addQ n sd))))) r
  let resCPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' n (addQ n r')
        (chooseLtQ r' (addQ n sd)
          (let rel := subQ r' n; let i := divQ rel d; let b := modQ rel d
           addQ resBase (addQ (mulQ i twoD) (addQ d b)))
          (addQ resScrBase (subQ r' (addQ n sd))))) r
  let rResA := routeCircuit resM W resAPort
  let rResC := routeCircuit resM W resCPort
  -- Step 5: `armM` directly on `(resBase, armBase)`
  let armPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' resLen (addQ resBase r')
        (chooseLtQ r' (addQ resLen armLen) (addQ armBase (subQ r' resLen))
          (addQ armScrBase (subQ r' (addQ resLen armLen))))) r
  let rArm := routeCircuit armM W armPort
  -- Step 6 & 7: `msTM` (reading `tArm` slots) and `msSM` (reading `sArm` slots)
  let sh := mulQ s h
  let sn := mulQ s n
  let msTPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' sh
        (let i := divQ r' h; let j := modQ r' h
         addQ armBase (addQ (mulQ i hn) j))
        (chooseLtQ r' (addQ sh h) (addQ sumTBase (subQ r' sh))
          (addQ msTScrBase (subQ r' (addQ sh h))))) r
  let msSPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' sn
        (let i := divQ r' n; let j := modQ r' n
         addQ armBase (addQ (mulQ i hn) (addQ h j)))
        (chooseLtQ r' (addQ sn n) (addQ sumSBase (subQ r' sn))
          (addQ msSScrBase (subQ r' (addQ sn n))))) r
  let rMST := routeCircuit msTM W msTPort
  let rMSS := routeCircuit msSM W msSPort
  -- Step 8: `finM` on `(sumT, sumS, gRaw)`
  let finPort (r : Query) : Query :=
    clampWireQ W (fun r' =>
      chooseLtQ r' hn (addQ sumTBase r')
        (chooseLtQ r' (addQ hn n) (addQ gRawBase (subQ r' hn))
          (addQ finScrBase (subQ r' (addQ hn n))))) r
  let rFin := routeCircuit finM W finPort
  -- Step 9: fan out `b[0]` to `b0Copy[0..n-1]`
  let b0Fan := emitRangeFanout W (smallQuery 1) (fun _ => smallQuery 0) (fun _ => b0CopyBase) (fun _ => n)
  -- Step 10 & 11: guarded write `out_g[j] ^= b0Copy[j] && gRaw[j]` and `out_rej ^= !b[0]`
  let toffGuard := emitToffoliBank W n
    (fun j => addQ b0CopyBase j) (fun j => addQ gRawBase j) (fun j => addQ twoN j)
  let rejCNOT := emitCNOTClock W (smallQuery 1) (fun _ => smallQuery 0) (fun _ => threeN) (fun _ => smallQuery 1)
  let rejX := emitMaskX W (fun g => chooseEqQ g threeN (smallQuery 1) (smallQuery 0))
  let writeOut := serialGen toffGuard (serialGen rejCNOT rejX)
  let prep := serialGen maskOne (serialGen rSub (serialGen rResA (serialGen rResC
    (serialGen rArm (serialGen rMST (serialGen rMSS (serialGen rFin b0Fan)))))))
  let unprep := serialGen b0Fan (serialGen rFin (serialGen rMSS (serialGen rMST
    (serialGen rArm (serialGen rResC (serialGen rResA (serialGen rSub maskOne)))))))
  MainUniform.compileStep.comp (serialGen prep (serialGen writeOut unprep))

set_option maxHeartbeats 6000000 in
theorem emitGuardedMaskQuotient_exact (nQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (hn_pos : 0 < n) :
    ∃ (W : ℕ) (fits : 3 * n + 1 ≤ W) (p : Program (Fin W)),
      read ((emitGuardedMaskQuotient nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitGuardedMaskQuotient nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (3 * n + 1)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ guardedMaskQuotientWord n) := by
  let n_Q := constQ nQ
  let s_Q := crtSizeQ nQ
  let d_Q := crtDigitsQ nQ
  let h_Q := crtRoundedWidthQ nQ
  let K := maskCRTLimit n
  let s := maskCRTSize n
  let d := maskCRTDigits n
  let h := maskCRTRoundedWidth n
  have hs_pos : 0 < s := maskCRTSize_pos n
  have hd_pos : 0 < d := maskCRTDigits_pos n
  have hqb_pos : 0 < maskCRTQuotientBits n := Nat.clog_pos (by decide) (by omega)
  have hh_pos : 0 < h := by dsimp [h, maskCRTRoundedWidth, maskCRTRoundBits]; omega
  let twoN := 2 * n; let threeN := 3 * n; let dataW := threeN + 1
  let twoD := 2 * d; let hn_v := h + n; let sd := s * d
  let resLen := s * twoD; let armLen := s * hn_v; let sh := s * h; let sn := s * n
  let twoN_Q := mulQ (smallQuery 2) n_Q
  let threeN_Q := mulQ (smallQuery 3) n_Q
  let dataW_Q := addQ threeN_Q (smallQuery 1)
  let twoD_Q := mulQ (smallQuery 2) d_Q
  let hn_Q := addQ h_Q n_Q
  let sd_Q := mulQ s_Q d_Q
  let resLen_Q := mulQ s_Q twoD_Q
  let armLen_Q := mulQ s_Q hn_Q
  let sh_Q := mulQ s_Q h_Q
  let sn_Q := mulQ s_Q n_Q
  have hQ_n (i : ℕ) : n_Q.eval t i = n := by rw [constQ_eval, hn]
  have hQ_s (i : ℕ) : s_Q.eval t i = s := crtSizeQ_eval nQ t hn i
  have hQ_d (i : ℕ) : d_Q.eval t i = d := crtDigitsQ_eval nQ t hn i
  have hQ_h (i : ℕ) : h_Q.eval t i = h := crtRoundedWidthQ_eval nQ t hn i
  have hQ_2n (i : ℕ) : twoN_Q.eval t i = twoN := by simp only [twoN_Q, mulQ_eval, smallQuery_eval, hQ_n]; rfl
  have hQ_3n (i : ℕ) : threeN_Q.eval t i = threeN := by simp only [threeN_Q, mulQ_eval, smallQuery_eval, hQ_n]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = dataW := by simp only [dataW_Q, addQ_eval, smallQuery_eval, hQ_3n]; rfl
  have hQ_2d (i : ℕ) : twoD_Q.eval t i = twoD := by simp only [twoD_Q, mulQ_eval, smallQuery_eval, hQ_d]; rfl
  have hQ_hn (i : ℕ) : hn_Q.eval t i = hn_v := by simp only [hn_Q, addQ_eval, hQ_h, hQ_n]; rfl
  have hQ_sd (i : ℕ) : sd_Q.eval t i = sd := by simp only [sd_Q, mulQ_eval, hQ_s, hQ_d]; rfl
  have hQ_resLen (i : ℕ) : resLen_Q.eval t i = resLen := by simp only [resLen_Q, mulQ_eval, hQ_s, hQ_2d]; rfl
  have hQ_armLen (i : ℕ) : armLen_Q.eval t i = armLen := by simp only [armLen_Q, mulQ_eval, hQ_s, hQ_hn]; rfl
  have hQ_sh (i : ℕ) : sh_Q.eval t i = sh := by simp only [sh_Q, mulQ_eval, hQ_s, hQ_h]; rfl
  have hQ_sn (i : ℕ) : sn_Q.eval t i = sn := by simp only [sn_Q, mulQ_eval, hQ_s, hQ_n]; rfl
  -- Decode all 6 subcircuits
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, _, hSub_act⟩ := emitSubtractor_exact n_Q t (hQ_n 0)
  obtain ⟨W_res, fitsRes, pRes, hRes_read, hRes_dep, _, hRes_act⟩ := emitCRTResidues_exact nQ t hn hn_pos
  obtain ⟨W_arm, fitsArm, pArm, hArm_read, hArm_dep, _, hArm_act⟩ := emitCRTArms_exact nQ t hn hn_pos
  obtain ⟨W_msT, fitsMST, pMST, hMST_read, hMST_dep, _, hMST_act⟩ := emitManySum_exact s_Q h_Q t (hQ_s 0) (hQ_h 0)
  obtain ⟨W_msS, fitsMSS, pMSS, hMSS_read, hMSS_dep, _, hMSS_act⟩ := emitManySum_exact s_Q n_Q t (hQ_s 0) (hQ_n 0)
  obtain ⟨W_fin, fitsFin', pFin, hFin_read, hFin_dep, _, hFin_act⟩ := emitCRTFinish_exact nQ t hn
  obtain ⟨clSub, hbSub, _⟩ := decodedWidthSource (emitSubtractor n_Q) t pSub hSub_read
  obtain ⟨clRes, hbRes, _⟩ := decodedWidthSource (emitCRTResidues nQ) t pRes hRes_read
  obtain ⟨clArm, hbArm, _⟩ := decodedWidthSource (emitCRTArms nQ) t pArm hArm_read
  obtain ⟨clMST, hbMST, _⟩ := decodedWidthSource (emitManySum s_Q h_Q) t pMST hMST_read
  obtain ⟨clMSS, hbMSS, _⟩ := decodedWidthSource (emitManySum s_Q n_Q) t pMSS hMSS_read
  obtain ⟨clFin, hbFin, _⟩ := decodedWidthSource (emitCRTFinish nQ) t pFin hFin_read
  have hWsub : (declaredCircuitWidth (emitSubtractor n_Q)).eval t 0 = W_sub := declaredCircuitWidth_coded _ t ⟨W_sub, clSub⟩ hbSub 0
  have hWres : (declaredCircuitWidth (emitCRTResidues nQ)).eval t 0 = W_res := declaredCircuitWidth_coded _ t ⟨W_res, clRes⟩ hbRes 0
  have hWarm : (declaredCircuitWidth (emitCRTArms nQ)).eval t 0 = W_arm := declaredCircuitWidth_coded _ t ⟨W_arm, clArm⟩ hbArm 0
  have hWmsT : (declaredCircuitWidth (emitManySum s_Q h_Q)).eval t 0 = W_msT := declaredCircuitWidth_coded _ t ⟨W_msT, clMST⟩ hbMST 0
  have hWmsS : (declaredCircuitWidth (emitManySum s_Q n_Q)).eval t 0 = W_msS := declaredCircuitWidth_coded _ t ⟨W_msS, clMSS⟩ hbMSS 0
  have hWfin : (declaredCircuitWidth (emitCRTFinish nQ)).eval t 0 = W_fin := declaredCircuitWidth_coded _ t ⟨W_fin, clFin⟩ hbFin 0
  let subScr := W_sub - threeN
  let resScr := W_res - (n + sd)
  let armScr := W_arm - (resLen + armLen)
  let msTScr := W_msT - (sh + h)
  let msSScr := W_msS - (sn + n)
  let finScr := W_fin - (hn_v + n)
  let oneBase := dataW
  let aBase := oneBase + n
  let resBase := aBase + n
  let armBase := resBase + resLen
  let sumTBase := armBase + armLen
  let sumSBase := sumTBase + h
  let gRawBase := sumSBase + n
  let b0CopyBase := gRawBase + n
  let subScrBase := b0CopyBase + n
  let resScrBase := subScrBase + subScr
  let armScrBase := resScrBase + resScr
  let msTScrBase := armScrBase + armScr
  let msSScrBase := msTScrBase + msTScr
  let finScrBase := msSScrBase + msSScr
  let W_raw := finScrBase + finScr
  let subScr_Q := subQ (constQ (declaredCircuitWidth (emitSubtractor n_Q))) threeN_Q
  let resScr_Q := subQ (constQ (declaredCircuitWidth (emitCRTResidues nQ))) (addQ n_Q sd_Q)
  let armScr_Q := subQ (constQ (declaredCircuitWidth (emitCRTArms nQ))) (addQ resLen_Q armLen_Q)
  let msTScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum s_Q h_Q))) (addQ sh_Q h_Q)
  let msSScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum s_Q n_Q))) (addQ sn_Q n_Q)
  let finScr_Q := subQ (constQ (declaredCircuitWidth (emitCRTFinish nQ))) (addQ hn_Q n_Q)
  let aBase_Q := addQ dataW_Q n_Q
  let resBase_Q := addQ aBase_Q n_Q
  let armBase_Q := addQ resBase_Q resLen_Q
  let sumTBase_Q := addQ armBase_Q armLen_Q
  let sumSBase_Q := addQ sumTBase_Q h_Q
  let gRawBase_Q := addQ sumSBase_Q n_Q
  let b0CopyBase_Q := addQ gRawBase_Q n_Q
  let subScrBase_Q := addQ b0CopyBase_Q n_Q
  let resScrBase_Q := addQ subScrBase_Q subScr_Q
  let armScrBase_Q := addQ resScrBase_Q resScr_Q
  let msTScrBase_Q := addQ armScrBase_Q armScr_Q
  let msSScrBase_Q := addQ msTScrBase_Q msTScr_Q
  let finScrBase_Q := addQ msSScrBase_Q msSScr_Q
  let W_raw_Q := addQ finScrBase_Q finScr_Q
  have hQ_subScr (i : ℕ) : subScr_Q.eval t i = subScr := by simp only [subScr_Q, subQ_eval, constQ_eval, hWsub, hQ_3n]; rfl
  have hQ_resScr (i : ℕ) : resScr_Q.eval t i = resScr := by simp only [resScr_Q, subQ_eval, addQ_eval, constQ_eval, hWres, hQ_n, hQ_sd]; rfl
  have hQ_armScr (i : ℕ) : armScr_Q.eval t i = armScr := by simp only [armScr_Q, subQ_eval, addQ_eval, constQ_eval, hWarm, hQ_resLen, hQ_armLen]; rfl
  have hQ_msTScr (i : ℕ) : msTScr_Q.eval t i = msTScr := by simp only [msTScr_Q, subQ_eval, addQ_eval, constQ_eval, hWmsT, hQ_sh, hQ_h]; rfl
  have hQ_msSScr (i : ℕ) : msSScr_Q.eval t i = msSScr := by simp only [msSScr_Q, subQ_eval, addQ_eval, constQ_eval, hWmsS, hQ_sn, hQ_n]; rfl
  have hQ_finScr (i : ℕ) : finScr_Q.eval t i = finScr := by simp only [finScr_Q, subQ_eval, addQ_eval, constQ_eval, hWfin, hQ_hn, hQ_n]; rfl
  have hQ_aBase (i : ℕ) : aBase_Q.eval t i = aBase := by simp only [aBase_Q, addQ_eval, hQ_dataW, hQ_n]; rfl
  have hQ_resBase (i : ℕ) : resBase_Q.eval t i = resBase := by simp only [resBase_Q, addQ_eval, hQ_aBase, hQ_n]; rfl
  have hQ_armBase (i : ℕ) : armBase_Q.eval t i = armBase := by simp only [armBase_Q, addQ_eval, hQ_resBase, hQ_resLen]; rfl
  have hQ_sumTBase (i : ℕ) : sumTBase_Q.eval t i = sumTBase := by simp only [sumTBase_Q, addQ_eval, hQ_armBase, hQ_armLen]; rfl
  have hQ_sumSBase (i : ℕ) : sumSBase_Q.eval t i = sumSBase := by simp only [sumSBase_Q, addQ_eval, hQ_sumTBase, hQ_h]; rfl
  have hQ_gRawBase (i : ℕ) : gRawBase_Q.eval t i = gRawBase := by simp only [gRawBase_Q, addQ_eval, hQ_sumSBase, hQ_n]; rfl
  have hQ_b0CopyBase (i : ℕ) : b0CopyBase_Q.eval t i = b0CopyBase := by simp only [b0CopyBase_Q, addQ_eval, hQ_gRawBase, hQ_n]; rfl
  have hQ_subScrBase (i : ℕ) : subScrBase_Q.eval t i = subScrBase := by simp only [subScrBase_Q, addQ_eval, hQ_b0CopyBase, hQ_n]; rfl
  have hQ_resScrBase (i : ℕ) : resScrBase_Q.eval t i = resScrBase := by simp only [resScrBase_Q, addQ_eval, hQ_subScrBase, hQ_subScr]; rfl
  have hQ_armScrBase (i : ℕ) : armScrBase_Q.eval t i = armScrBase := by simp only [armScrBase_Q, addQ_eval, hQ_resScrBase, hQ_resScr]; rfl
  have hQ_msTScrBase (i : ℕ) : msTScrBase_Q.eval t i = msTScrBase := by simp only [msTScrBase_Q, addQ_eval, hQ_armScrBase, hQ_armScr]; rfl
  have hQ_msSScrBase (i : ℕ) : msSScrBase_Q.eval t i = msSScrBase := by simp only [msSScrBase_Q, addQ_eval, hQ_msTScrBase, hQ_msTScr]; rfl
  have hQ_finScrBase (i : ℕ) : finScrBase_Q.eval t i = finScrBase := by simp only [finScrBase_Q, addQ_eval, hQ_msSScrBase, hQ_msSScr]; rfl
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = W_raw := by simp only [W_raw_Q, addQ_eval, hQ_finScrBase, hQ_finScr]; rfl
  -- Construct embeddings for all 11 sub-pieces
  let maskOneFn : Fin W_raw → Bool := fun q => decide (q.val = oneBase)
  obtain ⟨pMOne, hMOne_read, hMOne_dep, _, hMOne_act⟩ := emitMaskX_read W_raw_Q
    (fun g => chooseEqQ g dataW_Q (smallQuery 1) (smallQuery 0)) t maskOneFn (hQ_W 0)
    (fun gQ idx _ => by
      simp only [chooseEqQ_eval, smallQuery_eval, hQ_dataW, maskOneFn, oneBase]
      by_cases h1 : gQ.eval t idx = dataW <;> simp [h1])
  have heSub_lt (r : Fin W_sub) :
      (if r.val < n then oneBase + r.val
       else if r.val < twoN then r.val - n
       else if r.val < threeN then aBase + (r.val - twoN)
       else subScrBase + (r.val - threeN)) < W_raw := by have := r.isLt; split_ifs <;> omega
  let eSub : Fin W_sub ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < n then oneBase + r.val
      else if r.val < twoN then r.val - n
      else if r.val < threeN then aBase + (r.val - twoN)
      else subScrBase + (r.val - threeN), heSub_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have heResA_lt (r : Fin W_res) :
      (if r.val < n then aBase + r.val
       else if r.val < n + sd then resBase + ((r.val - n) / d * twoD + (r.val - n) % d)
       else resScrBase + (r.val - (n + sd))) < W_raw := by
    have := r.isLt; split_ifs with h1 h2
    · omega
    · have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
      have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
      have hm : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      have hlt : (r.val - n) / d * twoD + (r.val - n) % d < resLen := by dsimp [resLen, twoD] at *; omega
      omega
    · omega
  let eResA : Fin W_res ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < n then aBase + r.val
      else if r.val < n + sd then resBase + ((r.val - n) / d * twoD + (r.val - n) % d)
      else resScrBase + (r.val - (n + sd)), heResA_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      have hbd (r : Fin W_res) (h1 : ¬ r.val < n) (h2 : r.val < n + sd) :
          resBase + ((r.val - n) / d * twoD + (r.val - n) % d) < armBase := by
        have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
        have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
        have hm : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hlt : (r.val - n) / d * twoD + (r.val - n) % d < resLen := by dsimp [resLen, twoD] at *; omega
        omega
      by_cases a1 : a.val < n
      · rw [ite_eq_left a1] at h
        by_cases b1 : b.val < n
        · rw [ite_eq_left b1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right b1] at h
          by_cases b2 : b.val < n + sd
          · rw [ite_eq_left b2] at h; omega
          · rw [ite_eq_right b2] at h; omega
      · rw [ite_eq_right a1] at h
        by_cases a2 : a.val < n + sd
        · rw [ite_eq_left a2] at h
          by_cases b1 : b.val < n
          · rw [ite_eq_left b1] at h; omega
          · rw [ite_eq_right b1] at h
            by_cases b2 : b.val < n + sd
            · rw [ite_eq_left b2] at h
              have h2d_pos : 0 < twoD := by dsimp [twoD]; omega
              have hb1 : (a.val - n) % d < twoD := (Nat.mod_lt _ hd_pos).trans (by dsimp [twoD]; omega)
              have hb2 : (b.val - n) % d < twoD := (Nat.mod_lt _ hd_pos).trans (by dsimp [twoD]; omega)
              have hsub : (a.val - n) / d * twoD + (a.val - n) % d = (b.val - n) / d * twoD + (b.val - n) % d := by omega
              have hdiv := congrArg (· / twoD) hsub; have hmod := congrArg (· % twoD) hsub
              rw [Nat.mul_comm _ twoD, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hb1, Nat.add_zero,
                  Nat.mul_comm _ twoD, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hb2, Nat.add_zero] at hdiv
              rw [Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
                  Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hmod
              have d1 := Nat.div_add_mod' (a.val - n) d; have d2 := Nat.div_add_mod' (b.val - n) d
              have hsub_eq : a.val - n = b.val - n := by rw [← d1, ← d2, hdiv, hmod]
              exact Fin.ext (by omega)
            · rw [ite_eq_right b2] at h; have := hbd a a1 a2; omega
        · rw [ite_eq_right a2] at h
          by_cases b1 : b.val < n
          · rw [ite_eq_left b1] at h; omega
          · rw [ite_eq_right b1] at h
            by_cases b2 : b.val < n + sd
            · rw [ite_eq_left b2] at h; have := hbd b b1 b2; omega
            · rw [ite_eq_right b2] at h; exact Fin.ext (by omega)⟩
  have heResC_lt (r : Fin W_res) :
      (if r.val < n then n + r.val
       else if r.val < n + sd then resBase + ((r.val - n) / d * twoD + (d + (r.val - n) % d))
       else resScrBase + (r.val - (n + sd))) < W_raw := by
    have := r.isLt; split_ifs with h1 h2
    · omega
    · have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
      have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
      have hm : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      have hlt : (r.val - n) / d * twoD + (d + (r.val - n) % d) < resLen := by dsimp [resLen, twoD] at *; omega
      omega
    · omega
  let eResC : Fin W_res ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < n then n + r.val
      else if r.val < n + sd then resBase + ((r.val - n) / d * twoD + (d + (r.val - n) % d))
      else resScrBase + (r.val - (n + sd)), heResC_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      have hbd (r : Fin W_res) (h1 : ¬ r.val < n) (h2 : r.val < n + sd) :
          resBase + ((r.val - n) / d * twoD + (d + (r.val - n) % d)) < armBase := by
        have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
        have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
        have hm : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hlt : (r.val - n) / d * twoD + (d + (r.val - n) % d) < resLen := by dsimp [resLen, twoD] at *; omega
        omega
      by_cases a1 : a.val < n
      · rw [ite_eq_left a1] at h
        by_cases b1 : b.val < n
        · rw [ite_eq_left b1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right b1] at h
          by_cases b2 : b.val < n + sd
          · rw [ite_eq_left b2] at h; omega
          · rw [ite_eq_right b2] at h; omega
      · rw [ite_eq_right a1] at h
        by_cases a2 : a.val < n + sd
        · rw [ite_eq_left a2] at h
          by_cases b1 : b.val < n
          · rw [ite_eq_left b1] at h; omega
          · rw [ite_eq_right b1] at h
            by_cases b2 : b.val < n + sd
            · rw [ite_eq_left b2] at h
              have h2d_pos : 0 < twoD := by dsimp [twoD]; omega
              have hb1 : d + (a.val - n) % d < twoD := by have := Nat.mod_lt (a.val - n) hd_pos; dsimp [twoD]; omega
              have hb2 : d + (b.val - n) % d < twoD := by have := Nat.mod_lt (b.val - n) hd_pos; dsimp [twoD]; omega
              have hsub : (a.val - n) / d * twoD + (d + (a.val - n) % d) = (b.val - n) / d * twoD + (d + (b.val - n) % d) := by omega
              have hdiv := congrArg (· / twoD) hsub; have hmod := congrArg (· % twoD) hsub
              rw [Nat.mul_comm _ twoD, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hb1, Nat.add_zero,
                  Nat.mul_comm _ twoD, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hb2, Nat.add_zero] at hdiv
              rw [Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
                  Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hmod
              have hmod' : (a.val - n) % d = (b.val - n) % d := by omega
              have d1 := Nat.div_add_mod' (a.val - n) d; have d2 := Nat.div_add_mod' (b.val - n) d
              have hsub_eq : a.val - n = b.val - n := by rw [← d1, ← d2, hdiv, hmod']
              exact Fin.ext (by omega)
            · rw [ite_eq_right b2] at h; have := hbd a a1 a2; omega
        · rw [ite_eq_right a2] at h
          by_cases b1 : b.val < n
          · rw [ite_eq_left b1] at h; omega
          · rw [ite_eq_right b1] at h
            by_cases b2 : b.val < n + sd
            · rw [ite_eq_left b2] at h; have := hbd b b1 b2; omega
            · rw [ite_eq_right b2] at h; exact Fin.ext (by omega)⟩
  have heArm_lt (r : Fin W_arm) :
      (if r.val < resLen then resBase + r.val
       else if r.val < resLen + armLen then armBase + (r.val - resLen)
       else armScrBase + (r.val - (resLen + armLen))) < W_raw := by have := r.isLt; split_ifs <;> omega
  let eArm : Fin W_arm ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < resLen then resBase + r.val
      else if r.val < resLen + armLen then armBase + (r.val - resLen)
      else armScrBase + (r.val - (resLen + armLen)), heArm_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have heMST_lt (r : Fin W_msT) :
      (if r.val < sh then armBase + (r.val / h * hn_v + r.val % h)
       else if r.val < sh + h then sumTBase + (r.val - sh)
       else msTScrBase + (r.val - (sh + h))) < W_raw := by
    have := r.isLt; split_ifs with h1 h2
    · have hi : r.val / h < s := (Nat.div_lt_iff_lt_mul hh_pos).mpr h1
      have hj : r.val % h < h := Nat.mod_lt _ hh_pos
      have hm : (r.val / h + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      have hlt : r.val / h * hn_v + r.val % h < armLen := by dsimp [armLen, hn_v] at *; omega
      omega
    · omega
    · omega
  let eMST : Fin W_msT ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < sh then armBase + (r.val / h * hn_v + r.val % h)
      else if r.val < sh + h then sumTBase + (r.val - sh)
      else msTScrBase + (r.val - (sh + h)), heMST_lt r⟩, by
      intro a b hab; have h' := congrArg Fin.val hab; dsimp at h'
      have hbd (r : Fin W_msT) (h1 : r.val < sh) : armBase + (r.val / h * hn_v + r.val % h) < sumTBase := by
        have hi : r.val / h < s := (Nat.div_lt_iff_lt_mul hh_pos).mpr h1
        have hj : r.val % h < h := Nat.mod_lt _ hh_pos
        have hm : (r.val / h + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v hi
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hlt : r.val / h * hn_v + r.val % h < armLen := by dsimp [armLen, hn_v] at *; omega
        omega
      by_cases a1 : a.val < sh
      · rw [ite_eq_left a1] at h'
        by_cases b1 : b.val < sh
        · rw [ite_eq_left b1] at h'
          have hhn_pos : 0 < hn_v := by dsimp [hn_v]; omega
          have hj1 : a.val % h < hn_v := (Nat.mod_lt _ hh_pos).trans (by dsimp [hn_v]; omega)
          have hj2 : b.val % h < hn_v := (Nat.mod_lt _ hh_pos).trans (by dsimp [hn_v]; omega)
          have hsub : a.val / h * hn_v + a.val % h = b.val / h * hn_v + b.val % h := by omega
          have hdiv := congrArg (· / hn_v) hsub; have hmod := congrArg (· % hn_v) hsub
          rw [Nat.mul_comm _ hn_v, Nat.mul_add_div hhn_pos, Nat.div_eq_of_lt hj1, Nat.add_zero,
              Nat.mul_comm _ hn_v, Nat.mul_add_div hhn_pos, Nat.div_eq_of_lt hj2, Nat.add_zero] at hdiv
          rw [Nat.mul_comm _ hn_v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1,
              Nat.mul_comm _ hn_v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at hmod
          have d1 := Nat.div_add_mod' a.val h; have d2 := Nat.div_add_mod' b.val h
          exact Fin.ext (by rw [← d1, ← d2, hdiv, hmod])
        · rw [ite_eq_right b1] at h'
          by_cases b2 : b.val < sh + h
          · rw [ite_eq_left b2] at h'; have := hbd a a1; omega
          · rw [ite_eq_right b2] at h'; have := hbd a a1; omega
      · rw [ite_eq_right a1] at h'
        by_cases a2 : a.val < sh + h
        · rw [ite_eq_left a2] at h'
          by_cases b1 : b.val < sh
          · rw [ite_eq_left b1] at h'; have := hbd b b1; omega
          · rw [ite_eq_right b1] at h'
            by_cases b2 : b.val < sh + h
            · rw [ite_eq_left b2] at h'; exact Fin.ext (by omega)
            · rw [ite_eq_right b2] at h'; omega
        · rw [ite_eq_right a2] at h'
          by_cases b1 : b.val < sh
          · rw [ite_eq_left b1] at h'; have := hbd b b1; omega
          · rw [ite_eq_right b1] at h'
            by_cases b2 : b.val < sh + h
            · rw [ite_eq_left b2] at h'; omega
            · rw [ite_eq_right b2] at h'; exact Fin.ext (by omega)⟩
  have heMSS_lt (r : Fin W_msS) :
      (if r.val < sn then armBase + (r.val / n * hn_v + (h + r.val % n))
       else if r.val < sn + n then sumSBase + (r.val - sn)
       else msSScrBase + (r.val - (sn + n))) < W_raw := by
    have := r.isLt; split_ifs with h1 h2
    · have hi : r.val / n < s := (Nat.div_lt_iff_lt_mul hn_pos).mpr h1
      have hj : r.val % n < n := Nat.mod_lt _ hn_pos
      have hm : (r.val / n + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      have hlt : r.val / n * hn_v + (h + r.val % n) < armLen := by dsimp [armLen, hn_v] at *; omega
      omega
    · omega
    · omega
  let eMSS : Fin W_msS ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < sn then armBase + (r.val / n * hn_v + (h + r.val % n))
      else if r.val < sn + n then sumSBase + (r.val - sn)
      else msSScrBase + (r.val - (sn + n)), heMSS_lt r⟩, by
      intro a b hab; have h' := congrArg Fin.val hab; dsimp at h'
      have hbd (r : Fin W_msS) (h1 : r.val < sn) : armBase + (r.val / n * hn_v + (h + r.val % n)) < sumTBase := by
        have hi : r.val / n < s := (Nat.div_lt_iff_lt_mul hn_pos).mpr h1
        have hj : r.val % n < n := Nat.mod_lt _ hn_pos
        have hm : (r.val / n + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v hi
        rw [Nat.add_mul, Nat.one_mul] at hm
        have hlt : r.val / n * hn_v + (h + r.val % n) < armLen := by dsimp [armLen, hn_v] at *; omega
        omega
      by_cases a1 : a.val < sn
      · rw [ite_eq_left a1] at h'
        by_cases b1 : b.val < sn
        · rw [ite_eq_left b1] at h'
          have hhn_pos : 0 < hn_v := by dsimp [hn_v]; omega
          have hj1 : h + a.val % n < hn_v := by have := Nat.mod_lt a.val hn_pos; dsimp [hn_v]; omega
          have hj2 : h + b.val % n < hn_v := by have := Nat.mod_lt b.val hn_pos; dsimp [hn_v]; omega
          have hsub : a.val / n * hn_v + (h + a.val % n) = b.val / n * hn_v + (h + b.val % n) := by omega
          have hdiv := congrArg (· / hn_v) hsub; have hmod := congrArg (· % hn_v) hsub
          rw [Nat.mul_comm _ hn_v, Nat.mul_add_div hhn_pos, Nat.div_eq_of_lt hj1, Nat.add_zero,
              Nat.mul_comm _ hn_v, Nat.mul_add_div hhn_pos, Nat.div_eq_of_lt hj2, Nat.add_zero] at hdiv
          rw [Nat.mul_comm _ hn_v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1,
              Nat.mul_comm _ hn_v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at hmod
          have hmod' : a.val % n = b.val % n := by omega
          have d1 := Nat.div_add_mod' a.val n; have d2 := Nat.div_add_mod' b.val n
          exact Fin.ext (by rw [← d1, ← d2, hdiv, hmod'])
        · rw [ite_eq_right b1] at h'
          by_cases b2 : b.val < sn + n
          · rw [ite_eq_left b2] at h'; have := hbd a a1; omega
          · rw [ite_eq_right b2] at h'; have := hbd a a1; omega
      · rw [ite_eq_right a1] at h'
        by_cases a2 : a.val < sn + n
        · rw [ite_eq_left a2] at h'
          by_cases b1 : b.val < sn
          · rw [ite_eq_left b1] at h'; have := hbd b b1; omega
          · rw [ite_eq_right b1] at h'
            by_cases b2 : b.val < sn + n
            · rw [ite_eq_left b2] at h'; exact Fin.ext (by omega)
            · rw [ite_eq_right b2] at h'; omega
        · rw [ite_eq_right a2] at h'
          by_cases b1 : b.val < sn
          · rw [ite_eq_left b1] at h'; have := hbd b b1; omega
          · rw [ite_eq_right b1] at h'
            by_cases b2 : b.val < sn + n
            · rw [ite_eq_left b2] at h'; omega
            · rw [ite_eq_right b2] at h'; exact Fin.ext (by omega)⟩
  have heFin_lt (r : Fin W_fin) :
      (if r.val < hn_v then sumTBase + r.val
       else if r.val < hn_v + n then gRawBase + (r.val - hn_v)
       else finScrBase + (r.val - (hn_v + n))) < W_raw := by have := r.isLt; split_ifs <;> omega
  let eFin : Fin W_fin ↪ Fin W_raw :=
    ⟨fun r => ⟨if r.val < hn_v then sumTBase + r.val
      else if r.val < hn_v + n then gRawBase + (r.val - hn_v)
      else finScrBase + (r.val - (hn_v + n)), heFin_lt r⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  -- Route all 6 subcircuits + fanout/Toffoli/CNOT/X
  let subRawPort (r' : Query) : Query :=
    chooseLtQ r' n_Q (addQ dataW_Q r')
      (chooseLtQ r' twoN_Q (subQ r' n_Q)
        (chooseLtQ r' threeN_Q (addQ aBase_Q (subQ r' twoN_Q)) (addQ subScrBase_Q (subQ r' threeN_Q))))
  let resARawPort (r' : Query) : Query :=
    chooseLtQ r' n_Q (addQ aBase_Q r')
      (chooseLtQ r' (addQ n_Q sd_Q)
        (let rel := subQ r' n_Q; addQ resBase_Q (addQ (mulQ (divQ rel d_Q) twoD_Q) (modQ rel d_Q)))
        (addQ resScrBase_Q (subQ r' (addQ n_Q sd_Q))))
  let resCRawPort (r' : Query) : Query :=
    chooseLtQ r' n_Q (addQ n_Q r')
      (chooseLtQ r' (addQ n_Q sd_Q)
        (let rel := subQ r' n_Q; addQ resBase_Q (addQ (mulQ (divQ rel d_Q) twoD_Q) (addQ d_Q (modQ rel d_Q))))
        (addQ resScrBase_Q (subQ r' (addQ n_Q sd_Q))))
  let armRawPort (r' : Query) : Query :=
    chooseLtQ r' resLen_Q (addQ resBase_Q r')
      (chooseLtQ r' (addQ resLen_Q armLen_Q) (addQ armBase_Q (subQ r' resLen_Q))
        (addQ armScrBase_Q (subQ r' (addQ resLen_Q armLen_Q))))
  let msTRawPort (r' : Query) : Query :=
    chooseLtQ r' sh_Q
      (addQ armBase_Q (addQ (mulQ (divQ r' h_Q) hn_Q) (modQ r' h_Q)))
      (chooseLtQ r' (addQ sh_Q h_Q) (addQ sumTBase_Q (subQ r' sh_Q))
        (addQ msTScrBase_Q (subQ r' (addQ sh_Q h_Q))))
  let msSRawPort (r' : Query) : Query :=
    chooseLtQ r' sn_Q
      (addQ armBase_Q (addQ (mulQ (divQ r' n_Q) hn_Q) (addQ h_Q (modQ r' n_Q))))
      (chooseLtQ r' (addQ sn_Q n_Q) (addQ sumSBase_Q (subQ r' sn_Q))
        (addQ msSScrBase_Q (subQ r' (addQ sn_Q n_Q))))
  let finRawPort (r' : Query) : Query :=
    chooseLtQ r' hn_Q (addQ sumTBase_Q r')
      (chooseLtQ r' (addQ hn_Q n_Q) (addQ gRawBase_Q (subQ r' hn_Q))
        (addQ finScrBase_Q (subQ r' (addQ hn_Q n_Q))))
  have hRSub_read := routeCircuit_read_clamped (emitSubtractor n_Q) W_raw_Q subRawPort t
    (fun r => if r < n then oneBase + r else if r < twoN then r - n else if r < threeN then aBase + (r - twoN) else subScrBase + (r - threeN))
    pSub eSub hSub_read hQ_W
    (fun q i => by simp only [subRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, hQ_n, hQ_2n, hQ_3n, hQ_dataW, hQ_aBase, hQ_subScrBase, oneBase])
    (fun _ => rfl)
  have hRResA_read := routeCircuit_read_clamped (emitCRTResidues nQ) W_raw_Q resARawPort t
    (fun r => if r < n then aBase + r else if r < n + sd then resBase + ((r - n) / d * twoD + (r - n) % d) else resScrBase + (r - (n + sd)))
    pRes eResA hRes_read hQ_W
    (fun q i => by simp only [resARawPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, hQ_n, hQ_sd, hQ_d, hQ_2d, hQ_aBase, hQ_resBase, hQ_resScrBase])
    (fun _ => rfl)
  have hRResC_read := routeCircuit_read_clamped (emitCRTResidues nQ) W_raw_Q resCRawPort t
    (fun r => if r < n then n + r else if r < n + sd then resBase + ((r - n) / d * twoD + (d + (r - n) % d)) else resScrBase + (r - (n + sd)))
    pRes eResC hRes_read hQ_W
    (fun q i => by simp only [resCRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, hQ_n, hQ_sd, hQ_d, hQ_2d, hQ_resBase, hQ_resScrBase])
    (fun _ => rfl)
  have hRArm_read := routeCircuit_read_clamped (emitCRTArms nQ) W_raw_Q armRawPort t
    (fun r => if r < resLen then resBase + r else if r < resLen + armLen then armBase + (r - resLen) else armScrBase + (r - (resLen + armLen)))
    pArm eArm hArm_read hQ_W
    (fun q i => by simp only [armRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, hQ_resLen, hQ_armLen, hQ_resBase, hQ_armBase, hQ_armScrBase])
    (fun _ => rfl)
  have hRMST_read := routeCircuit_read_clamped (emitManySum s_Q h_Q) W_raw_Q msTRawPort t
    (fun r => if r < sh then armBase + (r / h * hn_v + r % h) else if r < sh + h then sumTBase + (r - sh) else msTScrBase + (r - (sh + h)))
    pMST eMST hMST_read hQ_W
    (fun q i => by simp only [msTRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, hQ_sh, hQ_h, hQ_hn, hQ_armBase, hQ_sumTBase, hQ_msTScrBase])
    (fun _ => rfl)
  have hRMSS_read := routeCircuit_read_clamped (emitManySum s_Q n_Q) W_raw_Q msSRawPort t
    (fun r => if r < sn then armBase + (r / n * hn_v + (h + r % n)) else if r < sn + n then sumSBase + (r - sn) else msSScrBase + (r - (sn + n)))
    pMSS eMSS hMSS_read hQ_W
    (fun q i => by simp only [msSRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, divQ_eval, modQ_eval, hQ_sn, hQ_n, hQ_h, hQ_hn, hQ_armBase, hQ_sumSBase, hQ_msSScrBase])
    (fun _ => rfl)
  have hRFin_read := routeCircuit_read_clamped (emitCRTFinish nQ) W_raw_Q finRawPort t
    (fun r => if r < hn_v then sumTBase + r else if r < hn_v + n then gRawBase + (r - hn_v) else finScrBase + (r - (hn_v + n)))
    pFin eFin hFin_read hQ_W
    (fun q i => by simp only [finRawPort, chooseLtQ_eval, addQ_eval, subQ_eval, hQ_hn, hQ_n, hQ_sumTBase, hQ_gRawBase, hQ_finScrBase])
    (fun _ => rfl)
  obtain ⟨lBF, hBF_read, _, hBF_act⟩ := emitRangeFanout_read W_raw_Q (smallQuery 1)
    (fun _ => smallQuery 0) (fun _ => b0CopyBase_Q) (fun _ => n_Q) t
    (fun _ => 0) (fun _ => b0CopyBase) (fun _ => n)
    (hQ_W 0) (smallQuery_eval 1 t 0)
    (fun _ _ _ => smallQuery_eval 0 t _) (fun _ i _ => hQ_b0CopyBase i) (fun _ i _ => hQ_n i)
    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
    (fun g1 g2 h1 h2 hne => by omega)
  obtain ⟨pToff, hToff_read, hToff_dep, _, hToff_act⟩ := emitToffoliBank_read W_raw_Q n_Q
    (fun j => addQ b0CopyBase_Q j) (fun j => addQ gRawBase_Q j) (fun j => addQ twoN_Q j) t
    (fun j => b0CopyBase + j) (fun j => gRawBase + j) (fun j => twoN + j)
    (hQ_W 0) (hQ_n 0)
    (fun _ i _ => by simp only [addQ_eval, hQ_b0CopyBase])
    (fun _ i _ => by simp only [addQ_eval, hQ_gRawBase])
    (fun _ i _ => by simp only [addQ_eval, hQ_2n])
    (fun j hj => by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => ⟨by omega, by omega, by omega⟩)
    (fun j1 j2 h1 h2 hne x hx1 hx2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega)
  obtain ⟨pRC, hRC_read, hRC_dep, _, hRC_act⟩ := emitCNOTClock_action W_raw_Q (smallQuery 1)
    (fun _ => smallQuery 0) (fun _ => threeN_Q) (fun _ => smallQuery 1) t
    (fun _ => 0) (fun _ => threeN) (fun _ => true)
    (hQ_W 0) (smallQuery_eval 1 t 0)
    (fun _ _ _ => smallQuery_eval 0 t _) (fun _ i _ => hQ_3n i) (fun _ _ _ => smallQuery_eval 1 t _)
    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
    (fun g1 g2 h1 h2 hne => by omega)
  let rejMaskFn : Fin W_raw → Bool := fun q => decide (q.val = threeN)
  obtain ⟨pRX, hRX_read, hRX_dep, _, hRX_act⟩ := emitMaskX_read W_raw_Q
    (fun g => chooseEqQ g threeN_Q (smallQuery 1) (smallQuery 0)) t rejMaskFn (hQ_W 0)
    (fun gQ idx _ => by
      simp only [chooseEqQ_eval, smallQuery_eval, hQ_3n, rejMaskFn]
      by_cases h1 : gQ.eval t idx = threeN <;> simp [h1])
  -- Assemble raw circuit & compile
  let pRSub := pSub.map (Layer.rename eSub)
  let pRResA := pRes.map (Layer.rename eResA)
  let pRResC := pRes.map (Layer.rename eResC)
  let pRArm := pArm.map (Layer.rename eArm)
  let pRMST := pMST.map (Layer.rename eMST)
  let pRMSS := pMSS.map (Layer.rename eMSS)
  let pRFin := pFin.map (Layer.rename eFin)
  let pPrep := pMOne ++ (pRSub ++ (pRResA ++ (pRResC ++ (pRArm ++ (pRMST ++ (pRMSS ++ (pRFin ++ [lBF])))))))
  let pUnprep := [lBF] ++ (pRFin ++ (pRMSS ++ (pRMST ++ (pRArm ++ (pRResC ++ (pRResA ++ (pRSub ++ pMOne)))))))
  let pWrite := pToff ++ (pRC ++ pRX)
  let pRaw := pPrep ++ (pWrite ++ pUnprep)
  have hPrep_read := serialGen_read_of_read _ _ t hMOne_read (serialGen_read_of_read _ _ t hRSub_read
    (serialGen_read_of_read _ _ t hRResA_read (serialGen_read_of_read _ _ t hRResC_read
      (serialGen_read_of_read _ _ t hRArm_read (serialGen_read_of_read _ _ t hRMST_read
        (serialGen_read_of_read _ _ t hRMSS_read (serialGen_read_of_read _ _ t hRFin_read hBF_read)))))))
  have hUnprep_read := serialGen_read_of_read _ _ t hBF_read (serialGen_read_of_read _ _ t hRFin_read
    (serialGen_read_of_read _ _ t hRMSS_read (serialGen_read_of_read _ _ t hRMST_read
      (serialGen_read_of_read _ _ t hRArm_read (serialGen_read_of_read _ _ t hRResC_read
        (serialGen_read_of_read _ _ t hRResA_read (serialGen_read_of_read _ _ t hRSub_read hMOne_read)))))))
  have hWrite_read := serialGen_read_of_read _ _ t hToff_read (serialGen_read_of_read _ _ t hRC_read hRX_read)
  have hRaw_read := serialGen_read_of_read _ _ t hPrep_read (serialGen_read_of_read _ _ t hWrite_read hUnprep_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : depth pRSub = depth pSub := List.length_map _
    have d2 : depth pRResA = depth pRes := List.length_map _
    have d3 : depth pRResC = depth pRes := List.length_map _
    have d4 : depth pRArm = depth pArm := List.length_map _
    have d5 : depth pRMST = depth pMST := List.length_map _
    have d6 : depth pRMSS = depth pMSS := List.length_map _
    have d7 : depth pRFin = depth pFin := List.length_map _
    have hlen : depth pRaw ≤ 14 * H₀ + 26 := by
      simp only [pRaw, pPrep, pUnprep, pWrite, depth, List.length_append, List.length_cons, List.length_nil]
      change pMOne.length + (pRSub.length + (pRResA.length + (pRResC.length + (pRArm.length +
          (pRMST.length + (pRMSS.length + (pRFin.length + 1))))))) +
        (pToff.length + (pRC.length + pRX.length) +
          (1 + (pRFin.length + (pRMSS.length + (pRMST.length + (pRArm.length +
            (pRResC.length + (pRResA.length + (pRSub.length + pMOne.length))))))))) ≤ 14 * H₀ + 26
      have a1 : pMOne.length = 4 := hMOne_dep
      have a2 : pToff.length = 11 := hToff_dep
      have a3 : pRX.length = 4 := hRX_dep
      have a4 : pRC.length = 1 := hRC_dep
      have b1 : pRSub.length = depth pSub := d1
      have b2 : pRResA.length = depth pRes := d2
      have b3 : pRResC.length = depth pRes := d3
      have b4 : pRArm.length = depth pArm := d4
      have b5 : pRMST.length = depth pMST := d5
      have b6 : pRMSS.length = depth pMSS := d6
      have b7 : pRFin.length = depth pFin := d7
      omega
    exact le_stepDepthCap_of_linear (hlen.trans (by omega)) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitGuardedMaskQuotient nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitGuardedMaskQuotient, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitGuardedMaskQuotient nQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ guardedMaskQuotientWord n) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define involutive maps for all 12 operations
  let fMOne := maskFlipWord maskOneFn
  let fSub := placedInvolutive fitsSub eSub (subtractorWord n)
  let fResA := placedInvolutive fitsRes eResA (crtResiduesWord n)
  let fResC := placedInvolutive fitsRes eResC (crtResiduesWord n)
  let fArm := placedInvolutive fitsArm eArm (tableLookupWord s twoD (2 ^ twoD) hn_v (crtArmsTbl n))
  let fMST := placedInvolutive fitsMST eMST (sumTreeWord s h)
  let fMSS := placedInvolutive fitsMSS eMSS (sumTreeWord s n)
  let fFin := placedInvolutive fitsFin' eFin (crtFinishWord n)
  let fBF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ _ : Fin 1, b0CopyBase + 0 ≤ q.val ∧ q.val < b0CopyBase + n then
      xor (y q) (y ⟨0, by omega⟩)
    else y q
  let fToff (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ j : Fin n, twoN + j.val = q.val then
      xor (y q) (y ⟨b0CopyBase + h.choose.val, by have := h.choose.isLt; omega⟩ &&
        y ⟨gRawBase + h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fRC (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ _ : Fin 1, true = true ∧ threeN = q.val then
      xor (y q) (y ⟨0, by omega⟩)
    else y q
  let fRX := maskFlipWord rejMaskFn
  -- Out-of-band frame lemmas (every map only modifies its own clean target band!)
  have hfMOne_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val ≠ oneBase) : fMOne y q = y q := by
    dsimp [fMOne, maskFlipWord, maskOneFn]; rw [decide_eq_false hq, Bool.xor_false]
  have hfSub_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (aBase ≤ q.val ∧ q.val < resBase)) : fSub y q = y q := by
    by_cases hm : q ∈ Set.range eSub
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < threeN
      · dsimp only [fSub]; rw [placedInvolutive_at_data fitsSub eSub _ y ⟨r.val, hr⟩]; dsimp [subtractorWord]
        by_cases h2 : twoN ≤ r.val
        · exfalso; apply hq; dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [ite_eq_right (by dsimp [twoN] at h2; omega)]
      · exact placedInvolutive_at_scratch fitsSub eSub _ y r (by omega)
    · exact placedInvolutive_out fitsSub eSub _ y q hm
  have hfResA_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (resBase ≤ q.val ∧ q.val < armBase)) : fResA y q = y q := by
    by_cases hm : q ∈ Set.range eResA
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < n + sd
      · dsimp only [fResA]; rw [placedInvolutive_at_data fitsRes eResA _ y ⟨r.val, hr⟩]; dsimp [crtResiduesWord]
        by_cases h1 : n ≤ r.val
        · exfalso; apply hq; dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_left hr]
          have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
          have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
          have hm' : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
          rw [Nat.add_mul, Nat.one_mul] at hm'
          have hlt : (r.val - n) / d * twoD + (r.val - n) % d < resLen := by dsimp [resLen, twoD] at *; omega
          omega
        · rw [dite_eq_right h1]
      · exact placedInvolutive_at_scratch fitsRes eResA _ y r (by dsimp [sd, s, d] at hr ⊢; omega)
    · exact placedInvolutive_out fitsRes eResA _ y q hm
  have hfResC_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (resBase ≤ q.val ∧ q.val < armBase)) : fResC y q = y q := by
    by_cases hm : q ∈ Set.range eResC
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < n + sd
      · dsimp only [fResC]; rw [placedInvolutive_at_data fitsRes eResC _ y ⟨r.val, hr⟩]; dsimp [crtResiduesWord]
        by_cases h1 : n ≤ r.val
        · exfalso; apply hq; dsimp [eResC]; rw [ite_eq_right (by omega), ite_eq_left hr]
          have hi : (r.val - n) / d < s := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
          have hb : (r.val - n) % d < d := Nat.mod_lt _ hd_pos
          have hm' : ((r.val - n) / d + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD hi
          rw [Nat.add_mul, Nat.one_mul] at hm'
          have hlt : (r.val - n) / d * twoD + (d + (r.val - n) % d) < resLen := by dsimp [resLen, twoD] at *; omega
          omega
        · rw [dite_eq_right h1]
      · exact placedInvolutive_at_scratch fitsRes eResC _ y r (by dsimp [sd, s, d] at hr ⊢; omega)
    · exact placedInvolutive_out fitsRes eResC _ y q hm
  have hfArm_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (armBase ≤ q.val ∧ q.val < sumTBase)) : fArm y q = y q := by
    by_cases hm : q ∈ Set.range eArm
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < resLen + armLen
      · dsimp only [fArm]; rw [placedInvolutive_at_data fitsArm eArm _ y ⟨r.val, hr⟩]; dsimp [tableLookupWord]
        by_cases h1 : resLen ≤ r.val
        · exfalso; apply hq; dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [dite_eq_right (by dsimp [resLen] at h1; omega)]
      · exact placedInvolutive_at_scratch fitsArm eArm _ y r (by dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hr ⊢; omega)
    · exact placedInvolutive_out fitsArm eArm _ y q hm
  have hfMST_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (sumTBase ≤ q.val ∧ q.val < sumSBase)) : fMST y q = y q := by
    by_cases hm : q ∈ Set.range eMST
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < sh + h
      · dsimp only [fMST]; rw [placedInvolutive_at_data fitsMST eMST _ y ⟨r.val, hr⟩]; dsimp [sumTreeWord]
        by_cases h1 : sh ≤ r.val
        · exfalso; apply hq; dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [ite_eq_right (by dsimp [sh] at h1; omega)]
      · exact placedInvolutive_at_scratch fitsMST eMST _ y r (by omega)
    · exact placedInvolutive_out fitsMST eMST _ y q hm
  have hfMSS_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (sumSBase ≤ q.val ∧ q.val < gRawBase)) : fMSS y q = y q := by
    by_cases hm : q ∈ Set.range eMSS
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < sn + n
      · dsimp only [fMSS]; rw [placedInvolutive_at_data fitsMSS eMSS _ y ⟨r.val, hr⟩]; dsimp [sumTreeWord]
        by_cases h1 : sn ≤ r.val
        · exfalso; apply hq; dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [ite_eq_right (by dsimp [sn] at h1; omega)]
      · exact placedInvolutive_at_scratch fitsMSS eMSS _ y r (by omega)
    · exact placedInvolutive_out fitsMSS eMSS _ y q hm
  have hfFin_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (gRawBase ≤ q.val ∧ q.val < b0CopyBase)) : fFin y q = y q := by
    by_cases hm : q ∈ Set.range eFin
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < hn_v + n
      · dsimp only [fFin]; rw [placedInvolutive_at_data fitsFin' eFin _ y ⟨r.val, hr⟩]; dsimp [crtFinishWord]
        by_cases h1 : hn_v ≤ r.val
        · exfalso; apply hq; dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_left hr]; omega
        · rw [dite_eq_right (by dsimp [hn_v] at h1; omega)]
      · exact placedInvolutive_at_scratch fitsFin' eFin _ y r (by omega)
    · exact placedInvolutive_out fitsFin' eFin _ y q hm
  have hfBF_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (b0CopyBase ≤ q.val ∧ q.val < subScrBase)) : fBF y q = y q := by
    have hno : ¬ ∃ _ : Fin 1, b0CopyBase + 0 ≤ q.val ∧ q.val < b0CopyBase + n := by
      rintro ⟨_, h1, h2⟩; dsimp [subScrBase] at hq; omega
    exact dite_eq_right hno
  have hfToff_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (twoN ≤ q.val ∧ q.val < threeN)) : fToff y q = y q := by
    have hno : ¬ ∃ j : Fin n, twoN + j.val = q.val := by rintro ⟨j, heq⟩; have := j.isLt; omega
    exact dite_eq_right hno
  have hfRC_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val ≠ threeN) : fRC y q = y q := by
    have hno : ¬ ∃ _ : Fin 1, true = true ∧ threeN = q.val := by rintro ⟨_, _, heq⟩; omega
    exact dite_eq_right hno
  have hfRX_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val ≠ threeN) : fRX y q = y q := by
    dsimp [fRX, maskFlipWord, rejMaskFn]; rw [decide_eq_false hq, Bool.xor_false]
  -- Define `fPrep`, `fWrite`, `fUnprep` and note `fPrep` NEVER touches `[twoN, dataW)` or `[subScrBase, W_raw)`,
  -- AND `fPrep` is independent of `[twoN, dataW)`, AND `fUnprep ∘ fPrep = id`!
  let fPrep (y : Fin W_raw → Bool) : Fin W_raw → Bool :=
    fBF (fFin (fMSS (fMST (fArm (fResC (fResA (fSub (fMOne y))))))))
  let fUnprep (y : Fin W_raw → Bool) : Fin W_raw → Bool :=
    fMOne (fSub (fResA (fResC (fArm (fMST (fMSS (fFin (fBF y))))))))
  let fWrite (y : Fin W_raw → Bool) : Fin W_raw → Bool := fRX (fRC (fToff y))
  have hfWrite_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : ¬ (twoN ≤ q.val ∧ q.val < dataW)) : fWrite y q = y q := by
    dsimp only [fWrite]; rw [hfRX_out _ _ (by dsimp [dataW] at hq; omega),
      hfRC_out _ _ (by dsimp [dataW] at hq; omega), hfToff_out _ _ (by dsimp [dataW] at hq; omega)]
  have hfPrep_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val < dataW ∨ subScrBase ≤ q.val) :
      fPrep y q = y q := by
    dsimp only [fPrep]
    rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega),
      hfMST_out _ _ (by omega), hfArm_out _ _ (by omega), hfResC_out _ _ (by omega),
      hfResA_out _ _ (by omega), hfSub_out _ _ (by omega), hfMOne_out _ _ (by omega)]
  have hfUnprep_out (y : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val < dataW ∨ subScrBase ≤ q.val) :
      fUnprep y q = y q := by
    dsimp only [fUnprep]
    rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega),
      hfResC_out _ _ (by omega), hfArm_out _ _ (by omega), hfMST_out _ _ (by omega),
      hfMSS_out _ _ (by omega), hfFin_out _ _ (by omega), hfBF_out _ _ (by omega)]
  -- Each of the 9 prep maps is an involution!
  have hpi_inv {dW mW : ℕ} (fits : dW ≤ mW) (e : Fin mW ↪ Fin W_raw) (f : (Fin dW → Bool) → (Fin dW → Bool))
      (hfinv : ∀ z, f (f z) = z) (y : Fin W_raw → Bool) :
      placedInvolutive fits e f (placedInvolutive fits e f y) = y := by
    funext q
    by_cases hm : q ∈ Set.range e
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < dW
      · rw [placedInvolutive_at_data fits e f _ ⟨r.val, hr⟩]
        have hcomp : (fun j : Fin dW => placedInvolutive fits e f y (e ⟨j.val, by have := j.isLt; omega⟩)) =
            f (fun j : Fin dW => y (e ⟨j.val, by have := j.isLt; omega⟩)) := by
          funext j; exact placedInvolutive_at_data fits e f y j
        rw [hcomp, hfinv]
      · rw [placedInvolutive_at_scratch fits e f _ r (by omega), placedInvolutive_at_scratch fits e f y r (by omega)]
    · rw [placedInvolutive_out fits e f _ q hm, placedInvolutive_out fits e f y q hm]
  have hfSub_inv : ∀ y, fSub (fSub y) = y := hpi_inv fitsSub eSub (subtractorWord n) (fun z => by
    funext q
    conv_lhs => rw [subtractorWord]
    by_cases h2 : 2 * n ≤ q.val
    · rw [ite_eq_left h2]
      have ha : wordA (subtractorWord n z) = wordA z := by
        funext i; dsimp only [wordA, subtractorWord]; exact ite_eq_right (by have := i.isLt; omega)
      have hb : wordB (subtractorWord n z) = wordB z := by
        funext i; dsimp only [wordB, subtractorWord]; exact ite_eq_right (by have := i.isLt; omega)
      rw [ha, hb]
      conv_lhs => arg 1; rw [subtractorWord]; rw [ite_eq_left h2]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [ite_eq_right h2]; dsimp only [subtractorWord]; rw [ite_eq_right h2])
  have hfResA_inv : ∀ y, fResA (fResA y) = y := hpi_inv fitsRes eResA (crtResiduesWord n) (crtResiduesWord_involutive n)
  have hfResC_inv : ∀ y, fResC (fResC y) = y := hpi_inv fitsRes eResC (crtResiduesWord n) (crtResiduesWord_involutive n)
  have hfArm_inv : ∀ y, fArm (fArm y) = y :=
    hpi_inv fitsArm eArm (tableLookupWord s twoD (2 ^ twoD) hn_v (crtArmsTbl n)) (tableLookupWord_involutive (crtArmsTbl n))
  have hsum_w_inv (m' w' : ℕ) (z : Fin (m' * w' + w') → Bool) : sumTreeWord m' w' (sumTreeWord m' w' z) = z := by
    funext q
    conv_lhs => rw [sumTreeWord]
    by_cases h1 : m' * w' ≤ q.val
    · rw [dite_eq_left h1]
      have hs' (i : Fin m') (j : Fin w') (hlt : i.val * w' + j.val < m' * w' + w') :
          sumTreeWord m' w' z ⟨i.val * w' + j.val, hlt⟩ = z ⟨i.val * w' + j.val, hlt⟩ := by
        dsimp only [sumTreeWord]; apply dite_eq_right
        have hm : (i.val + 1) * w' ≤ m' * w' := Nat.mul_le_mul_right w' i.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm; have := j.isLt; omega
      simp_rw [hs']
      conv_lhs => arg 1; rw [sumTreeWord]; rw [dite_eq_left h1]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [dite_eq_right h1]; dsimp only [sumTreeWord]; rw [dite_eq_right h1]
  have hfMST_inv : ∀ y, fMST (fMST y) = y := hpi_inv fitsMST eMST (sumTreeWord s h) (hsum_w_inv s h)
  have hfMSS_inv : ∀ y, fMSS (fMSS y) = y := hpi_inv fitsMSS eMSS (sumTreeWord s n) (hsum_w_inv s n)
  have hfFin_inv : ∀ y, fFin (fFin y) = y := hpi_inv fitsFin' eFin (crtFinishWord n) (crtFinishWord_involutive n)
  have hfMOne_inv : ∀ y, fMOne (fMOne y) = y := maskFlipWord_involutive maskOneFn
  have hfBF_inv (y : Fin W_raw → Bool) : fBF (fBF y) = y := by
    funext q; by_cases h : ∃ _ : Fin 1, b0CopyBase + 0 ≤ q.val ∧ q.val < b0CopyBase + n
    · have h1 : fBF (fBF y) q = xor (fBF y q) (fBF y ⟨0, by omega⟩) := dite_eq_left h
      have h2 : fBF y q = xor (y q) (y ⟨0, by omega⟩) := dite_eq_left h
      rw [h1, h2, hfBF_out y _ (by dsimp; omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h1 : fBF (fBF y) q = fBF y q := dite_eq_right h
      have h2 : fBF y q = y q := dite_eq_right h
      rw [h1, h2]
  have hfUnprep_fPrep (y : Fin W_raw → Bool) : fUnprep (fPrep y) = y := by
    dsimp only [fUnprep, fPrep]
    rw [hfBF_inv, hfFin_inv, hfMSS_inv, hfMST_inv, hfArm_inv, hfResC_inv, hfResA_inv, hfSub_inv, hfMOne_inv]
  -- `fPrep` depends ONLY on wires outside `[twoN, dataW)`!
  have hpi_indep {dW mW : ℕ} (fits : dW ≤ mW) (e : Fin mW ↪ Fin W_raw) (f : (Fin dW → Bool) → (Fin dW → Bool))
      (hdisj : ∀ j : Fin dW, ¬ (twoN ≤ (e ⟨j.val, by have := j.isLt; omega⟩).val ∧ (e ⟨j.val, by have := j.isLt; omega⟩).val < dataW))
      (y z : Fin W_raw → Bool) (h : ∀ q : Fin W_raw, ¬ (twoN ≤ q.val ∧ q.val < dataW) → y q = z q) :
      ∀ q : Fin W_raw, ¬ (twoN ≤ q.val ∧ q.val < dataW) → placedInvolutive fits e f y q = placedInvolutive fits e f z q := by
    intro q hq
    by_cases hm : q ∈ Set.range e
    · obtain ⟨r, rfl⟩ := hm
      by_cases hr : r.val < dW
      · rw [placedInvolutive_at_data fits e f y ⟨r.val, hr⟩, placedInvolutive_at_data fits e f z ⟨r.val, hr⟩]
        have heq : (fun j : Fin dW => y (e ⟨j.val, by have := j.isLt; omega⟩)) =
            (fun j : Fin dW => z (e ⟨j.val, by have := j.isLt; omega⟩)) := funext fun j => h _ (hdisj j)
        rw [heq]
      · rw [placedInvolutive_at_scratch fits e f y r (by omega), placedInvolutive_at_scratch fits e f z r (by omega), h _ hq]
    · rw [placedInvolutive_out fits e f y q hm, placedInvolutive_out fits e f z q hm, h q hq]
  have hfPrep_indep (y z : Fin W_raw → Bool) (hyz : ∀ q : Fin W_raw, ¬ (twoN ≤ q.val ∧ q.val < dataW) → y q = z q) :
      ∀ q : Fin W_raw, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fPrep y q = fPrep z q := by
    have h1 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fMOne y q = fMOne z q :=
      fun q hq => by dsimp [fMOne, maskFlipWord]; rw [hyz q hq]
    have h2 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fSub (fMOne y) q = fSub (fMOne z) q :=
      hpi_indep fitsSub eSub (subtractorWord n) (fun j => by dsimp [eSub, twoN]; split_ifs <;> omega) _ _ h1
    have h3 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fResA (fSub (fMOne y)) q = fResA (fSub (fMOne z)) q :=
      hpi_indep fitsRes eResA (crtResiduesWord n) (fun j => by dsimp [eResA, twoN]; split_ifs <;> omega) _ _ h2
    have h4 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fResC (fResA (fSub (fMOne y))) q = fResC (fResA (fSub (fMOne z))) q :=
      hpi_indep fitsRes eResC (crtResiduesWord n) (fun j => by dsimp [eResC, twoN]; split_ifs <;> omega) _ _ h3
    have h5 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fArm (fResC (fResA (fSub (fMOne y)))) q = fArm (fResC (fResA (fSub (fMOne z)))) q :=
      hpi_indep fitsArm eArm (tableLookupWord s twoD (2 ^ twoD) hn_v (crtArmsTbl n)) (fun j => by dsimp [eArm, twoN]; split_ifs <;> omega) _ _ h4
    have h6 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fMST (fArm (fResC (fResA (fSub (fMOne y))))) q = fMST (fArm (fResC (fResA (fSub (fMOne z))))) q :=
      hpi_indep fitsMST eMST (sumTreeWord s h) (fun j => by dsimp [eMST, twoN]; split_ifs <;> omega) _ _ h5
    have h7 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fMSS (fMST (fArm (fResC (fResA (fSub (fMOne y)))))) q = fMSS (fMST (fArm (fResC (fResA (fSub (fMOne z)))))) q :=
      hpi_indep fitsMSS eMSS (sumTreeWord s n) (fun j => by dsimp [eMSS, twoN]; split_ifs <;> omega) _ _ h6
    have h8 : ∀ q, ¬ (twoN ≤ q.val ∧ q.val < dataW) → fFin (fMSS (fMST (fArm (fResC (fResA (fSub (fMOne y))))))) q = fFin (fMSS (fMST (fArm (fResC (fResA (fSub (fMOne z))))))) q :=
      hpi_indep fitsFin' eFin (crtFinishWord n) (fun j => by dsimp [eFin, twoN]; split_ifs <;> omega) _ _ h7
    intro q hq; dsimp only [fPrep, fBF]
    by_cases hbf : ∃ _ : Fin 1, b0CopyBase + 0 ≤ q.val ∧ q.val < b0CopyBase + n
    · rw [dite_eq_left hbf, dite_eq_left hbf, h8 q hq, h8 _ (by dsimp [twoN]; omega)]
    · rw [dite_eq_right hbf, dite_eq_right hbf, h8 q hq]
  -- Evaluate `run pRaw (cleanPrefix fitsRaw φ)` cleanly!
  have hsSub (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_sub, 3 * n ≤ r.val ∧ y (eSub r) = true) → ζ y = 0) :
      run pRSub ζ = ζ ∘ fSub :=
    placed_cleanPrefix_perm fitsSub eSub pSub (subtractorWord n) hSub_act ζ hcl
  have hsResA (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_res, n + sd ≤ r.val ∧ y (eResA r) = true) → ζ y = 0) :
      run pRResA ζ = ζ ∘ fResA :=
    placed_cleanPrefix_perm fitsRes eResA pRes (crtResiduesWord n) hRes_act ζ hcl
  have hsResC (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_res, n + sd ≤ r.val ∧ y (eResC r) = true) → ζ y = 0) :
      run pRResC ζ = ζ ∘ fResC :=
    placed_cleanPrefix_perm fitsRes eResC pRes (crtResiduesWord n) hRes_act ζ hcl
  have hsArm (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_arm, resLen + armLen ≤ r.val ∧ y (eArm r) = true) → ζ y = 0) :
      run pRArm ζ = ζ ∘ fArm :=
    placed_cleanPrefix_perm fitsArm eArm pArm (tableLookupWord s twoD (2 ^ twoD) hn_v (crtArmsTbl n)) hArm_act ζ hcl
  have hsMST (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_msT, sh + h ≤ r.val ∧ y (eMST r) = true) → ζ y = 0) :
      run pRMST ζ = ζ ∘ fMST :=
    placed_cleanPrefix_perm fitsMST eMST pMST (sumTreeWord s h) hMST_act ζ hcl
  have hsMSS (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_msS, sn + n ≤ r.val ∧ y (eMSS r) = true) → ζ y = 0) :
      run pRMSS ζ = ζ ∘ fMSS :=
    placed_cleanPrefix_perm fitsMSS eMSS pMSS (sumTreeWord s n) hMSS_act ζ hcl
  have hsFin (ζ : Ket (Fin W_raw))
      (hcl : ∀ y, (∃ r : Fin W_fin, hn_v + n ≤ r.val ∧ y (eFin r) = true) → ζ y = 0) :
      run pRFin ζ = ζ ∘ fFin :=
    placed_cleanPrefix_perm fitsFin' eFin pFin (crtFinishWord n) hFin_act ζ hcl
  have hrun_prep (ξ : Ket (Fin W_raw)) (hcl : ∀ y : Fin W_raw → Bool, (∃ r : Fin W_raw, subScrBase ≤ r.val ∧ y r = true) → ξ y = 0) :
      run pPrep ξ = ξ ∘ fUnprep := by
    have hsMOne (ζ : Ket (Fin W_raw)) : run pMOne ζ = ζ ∘ fMOne := hMOne_act ζ
    have hsBF (ζ : Ket (Fin W_raw)) : run [lBF] ζ = ζ ∘ fBF := hBF_act ζ
    simp only [pPrep, run_append]
    rw [hsMOne ξ]
    rw [hsSub (ξ ∘ fMOne) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eSub r, by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : subScrBase ≤ (eSub r).val := by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hyt]⟩)]
    rw [hsResA ((ξ ∘ fMOne) ∘ fSub) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eResA r, by dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : resScrBase ≤ (eResA r).val := by dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hyt]⟩)]
    rw [hsResC (((ξ ∘ fMOne) ∘ fSub) ∘ fResA) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eResC r, by dsimp [eResC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : resScrBase ≤ (eResC r).val := by dsimp [eResC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega), hyt]⟩)]
    rw [hsArm ((((ξ ∘ fMOne) ∘ fSub) ∘ fResA) ∘ fResC) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eArm r, by dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : armScrBase ≤ (eArm r).val := by dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega), hfResC_out _ _ (by omega), hyt]⟩)]
    rw [hsMST (((((ξ ∘ fMOne) ∘ fSub) ∘ fResA) ∘ fResC) ∘ fArm) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eMST r, by dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : msTScrBase ≤ (eMST r).val := by dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega), hfResC_out _ _ (by omega), hfArm_out _ _ (by omega), hyt]⟩)]
    rw [hsMSS ((((((ξ ∘ fMOne) ∘ fSub) ∘ fResA) ∘ fResC) ∘ fArm) ∘ fMST) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eMSS r, by dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : msSScrBase ≤ (eMSS r).val := by dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega), hfResC_out _ _ (by omega), hfArm_out _ _ (by omega), hfMST_out _ _ (by omega), hyt]⟩)]
    rw [hsFin (((((((ξ ∘ fMOne) ∘ fSub) ∘ fResA) ∘ fResC) ∘ fArm) ∘ fMST) ∘ fMSS) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eFin r, by dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : finScrBase ≤ (eFin r).val := by dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfMOne_out _ _ (by omega), hfSub_out _ _ (by omega), hfResA_out _ _ (by omega), hfResC_out _ _ (by omega), hfArm_out _ _ (by omega), hfMST_out _ _ (by omega), hfMSS_out _ _ (by omega), hyt]⟩)]
    rw [hsBF]
    rfl
  have hrun_unprep (ξ : Ket (Fin W_raw)) (hcl : ∀ y : Fin W_raw → Bool, (∃ r : Fin W_raw, subScrBase ≤ r.val ∧ y r = true) → ξ y = 0) :
      run pUnprep ξ = ξ ∘ fPrep := by
    have hsMOne (ζ : Ket (Fin W_raw)) : run pMOne ζ = ζ ∘ fMOne := hMOne_act ζ
    have hsBF (ζ : Ket (Fin W_raw)) : run [lBF] ζ = ζ ∘ fBF := hBF_act ζ
    simp only [pUnprep, run_append]
    rw [hsBF ξ]
    rw [hsFin (ξ ∘ fBF) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eFin r, by dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : finScrBase ≤ (eFin r).val := by dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hyt]⟩)]
    rw [hsMSS ((ξ ∘ fBF) ∘ fFin) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eMSS r, by dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : msSScrBase ≤ (eMSS r).val := by dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hyt]⟩)]
    rw [hsMST (((ξ ∘ fBF) ∘ fFin) ∘ fMSS) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eMST r, by dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : msTScrBase ≤ (eMST r).val := by dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega), hyt]⟩)]
    rw [hsArm ((((ξ ∘ fBF) ∘ fFin) ∘ fMSS) ∘ fMST) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eArm r, by dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : armScrBase ≤ (eArm r).val := by dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega), hfMST_out _ _ (by omega), hyt]⟩)]
    rw [hsResC (((((ξ ∘ fBF) ∘ fFin) ∘ fMSS) ∘ fMST) ∘ fArm) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eResC r, by dsimp [eResC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : resScrBase ≤ (eResC r).val := by dsimp [eResC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega), hfMST_out _ _ (by omega), hfArm_out _ _ (by omega), hyt]⟩)]
    rw [hsResA ((((((ξ ∘ fBF) ∘ fFin) ∘ fMSS) ∘ fMST) ∘ fArm) ∘ fResC) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eResA r, by dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : resScrBase ≤ (eResA r).val := by dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega), hfMST_out _ _ (by omega), hfArm_out _ _ (by omega), hfResC_out _ _ (by omega), hyt]⟩)]
    rw [hsSub (((((((ξ ∘ fBF) ∘ fFin) ∘ fMSS) ∘ fMST) ∘ fArm) ∘ fResC) ∘ fResA) (fun y ⟨r, hr, hyt⟩ =>
      hcl _ ⟨eSub r, by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega, by
        have hge : subScrBase ≤ (eSub r).val := by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [hfBF_out _ _ (by omega), hfFin_out _ _ (by omega), hfMSS_out _ _ (by omega), hfMST_out _ _ (by omega), hfArm_out _ _ (by omega), hfResC_out _ _ (by omega), hfResA_out _ _ (by omega), hyt]⟩)]
    rw [hsMOne]
    rfl
  have hcl0 (y : Fin W_raw → Bool) (h : ∃ r : Fin W_raw, subScrBase ≤ r.val ∧ y r = true) :
      cleanPrefix fitsRaw φ y = 0 := by
    obtain ⟨r, hr, hyt⟩ := h
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    rw [ite_eq_right (fun hc => by have := hc r (by omega); rw [hyt] at this; cases this)]
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = ((cleanPrefix fitsRaw φ ∘ fUnprep) ∘ fWrite) ∘ fPrep := by
    simp only [pRaw, run_append]
    rw [hrun_prep (cleanPrefix fitsRaw φ) hcl0]
    have hsW (ζ : Ket (Fin W_raw)) : run pWrite ζ = ζ ∘ fWrite := by
      simp only [pWrite, run_append]; rw [hToff_act, hRC_act, hRX_act]
      funext y; apply congrArg ζ; funext q
      change fToff (fRC (fRX y)) q = fRX (fRC (fToff y)) q
      by_cases hq2 : twoN ≤ q.val ∧ q.val < threeN
      · rw [hfRX_out _ q (by omega), hfRC_out _ q (by omega)]
        have hex : ∃ j : Fin n, twoN + j.val = q.val :=
          ⟨⟨q.val - twoN, by dsimp [twoN, threeN] at hq2; omega⟩, by dsimp [twoN]; omega⟩
        have hch : hex.choose.val = q.val - twoN := by have := hex.choose_spec; omega
        have h1 : fToff (fRC (fRX y)) q =
            xor (fRC (fRX y) q) (fRC (fRX y) ⟨b0CopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ &&
              fRC (fRX y) ⟨gRawBase + hex.choose.val, by have := hex.choose.isLt; omega⟩) := dite_eq_left hex
        have h2 : fToff y q =
            xor (y q) (y ⟨b0CopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ &&
              y ⟨gRawBase + hex.choose.val, by have := hex.choose.isLt; omega⟩) := dite_eq_left hex
        rw [h1, h2, hfRC_out _ q (by omega), hfRX_out _ q (by omega),
          hfRC_out _ _ (by dsimp; omega), hfRX_out _ _ (by dsimp; omega),
          hfRC_out _ _ (by dsimp; omega), hfRX_out _ _ (by dsimp; omega)]
      · rw [hfToff_out _ q hq2]
        by_cases hq3 : q.val = threeN
        · have hrc : ∃ _ : Fin 1, true = true ∧ threeN = q.val := ⟨⟨0, by decide⟩, rfl, hq3.symm⟩
          have hl : fRC (fRX y) q = xor (fRX y q) (fRX y ⟨0, by omega⟩) := dite_eq_left hrc
          have hr : fRC (fToff y) q = xor (fToff y q) (fToff y ⟨0, by omega⟩) := dite_eq_left hrc
          rw [hl]; dsimp only [fRX, maskFlipWord, rejMaskFn]
          rw [hr, hfToff_out y q hq2, hfToff_out y ⟨0, by omega⟩ (by dsimp [twoN]; omega),
            decide_eq_true hq3, decide_eq_false (show (0 : ℕ) ≠ threeN by dsimp [threeN]; omega), Bool.xor_false]
          cases y q <;> cases y ⟨0, by omega⟩ <;> decide
        · rw [hfRX_out _ q hq3, hfRC_out _ q hq3, hfRC_out _ q hq3, hfRX_out _ q hq3, hfToff_out _ q hq2]
    rw [hsW]
    refine hrun_unprep _ (fun y ⟨r, hr, hyt⟩ => hcl0 _ ⟨r, hr, ?_⟩)
    rw [hfUnprep_out _ _ (Or.inr hr), hfWrite_out _ _ (by omega), hyt]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let z1 := fPrep x
  let z2 := fWrite z1
  let z3 := fUnprep z2
  -- Notice `z2` agrees with `z1` outside `[twoN, dataW)`, so `fUnprep z2` agrees with `fUnprep z1 = x` outside `[twoN, dataW)`!
  have hz3_out (q : Fin W_raw) (hq : ¬ (twoN ≤ q.val ∧ q.val < dataW)) : z3 q = x q := by
    have hagree : ∀ r : Fin W_raw, ¬ (twoN ≤ r.val ∧ r.val < dataW) → z2 r = z1 r :=
      fun r hr => hfWrite_out z1 r hr
    -- `fUnprep` is also independent of `[twoN, dataW)`!
    have hun_indep : ∀ r : Fin W_raw, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fUnprep z2 r = fUnprep z1 r := by
      have h1 (r : Fin W_raw) (hr : ¬ (twoN ≤ r.val ∧ r.val < dataW)) : fBF z2 r = fBF z1 r := by
        dsimp only [fBF]; by_cases hbf : ∃ _ : Fin 1, b0CopyBase + 0 ≤ r.val ∧ r.val < b0CopyBase + n
        · rw [dite_eq_left hbf, dite_eq_left hbf, hagree r hr, hagree _ (by dsimp [twoN]; omega)]
        · rw [dite_eq_right hbf, dite_eq_right hbf, hagree r hr]
      have h2 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fFin (fBF z2) r = fFin (fBF z1) r :=
        hpi_indep fitsFin' eFin (crtFinishWord n) (fun j => by dsimp [eFin, twoN]; split_ifs <;> omega) _ _ h1
      have h3 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fMSS (fFin (fBF z2)) r = fMSS (fFin (fBF z1)) r :=
        hpi_indep fitsMSS eMSS (sumTreeWord s n) (fun j => by dsimp [eMSS, twoN]; split_ifs <;> omega) _ _ h2
      have h4 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fMST (fMSS (fFin (fBF z2))) r = fMST (fMSS (fFin (fBF z1))) r :=
        hpi_indep fitsMST eMST (sumTreeWord s h) (fun j => by dsimp [eMST, twoN]; split_ifs <;> omega) _ _ h3
      have h5 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fArm (fMST (fMSS (fFin (fBF z2)))) r = fArm (fMST (fMSS (fFin (fBF z1)))) r :=
        hpi_indep fitsArm eArm (tableLookupWord s twoD (2 ^ twoD) hn_v (crtArmsTbl n)) (fun j => by dsimp [eArm, twoN]; split_ifs <;> omega) _ _ h4
      have h6 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fResC (fArm (fMST (fMSS (fFin (fBF z2))))) r = fResC (fArm (fMST (fMSS (fFin (fBF z1))))) r :=
        hpi_indep fitsRes eResC (crtResiduesWord n) (fun j => by dsimp [eResC, twoN]; split_ifs <;> omega) _ _ h5
      have h7 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fResA (fResC (fArm (fMST (fMSS (fFin (fBF z2)))))) r = fResA (fResC (fArm (fMST (fMSS (fFin (fBF z1)))))) r :=
        hpi_indep fitsRes eResA (crtResiduesWord n) (fun j => by dsimp [eResA, twoN]; split_ifs <;> omega) _ _ h6
      have h8 : ∀ r, ¬ (twoN ≤ r.val ∧ r.val < dataW) → fSub (fResA (fResC (fArm (fMST (fMSS (fFin (fBF z2))))))) r = fSub (fResA (fResC (fArm (fMST (fMSS (fFin (fBF z1))))))) r :=
        hpi_indep fitsSub eSub (subtractorWord n) (fun j => by dsimp [eSub, twoN]; split_ifs <;> omega) _ _ h7
      intro r hr; dsimp only [fUnprep, fMOne, maskFlipWord]; rw [h8 r hr]
    dsimp only [z3]
    rw [hun_indep q hq]
    exact congrFun (hfUnprep_fPrep x) q
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → z3 r = false) ↔ (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hz3_out r (by omega)]
  change (if ∀ r : Fin W_raw, dataW ≤ r.val → z3 r = false then
      φ ((z3 ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) else 0) = _
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext q
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw q
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl q) = ⟨q.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hq : twoN ≤ q.val
    · -- Compute `z1` on `[gRawBase, gRawBase + n)` and `[b0CopyBase, b0CopyBase + n)` when `hxc` holds!
      let bWord : Fin n → Bool := fun i => x ⟨i.val, by have := i.isLt; omega⟩
      let cWord : Fin n → Bool := fun i => x ⟨n + i.val, by have := i.isLt; omega⟩
      let aBV : BitVec n := 1 - wordValue bWord
      let aVal : ℕ := aBV.toNat
      let cVal : ℕ := (wordValue cWord).toNat
      have ha_lt : aVal < 2 ^ n := aBV.isLt
      have hc_lt : cVal < 2 ^ n := (wordValue cWord).isLt
      let p1 := fMOne x; let p2 := fSub p1; let p3 := fResA p2; let p4 := fResC p3
      let p5 := fArm p4; let p6 := fMST p5; let p7 := fMSS p6; let p8 := fFin p7
      have hz1_def : z1 = fBF p8 := rfl
      -- Step-by-step evaluation of `p1..p8` on clean ancillas:
      have hp1_one (j : Fin n) : p1 ⟨oneBase + j.val, by have := j.isLt; omega⟩ = decide (j.val = 0) := by
        dsimp only [p1, fMOne, maskFlipWord, maskOneFn]
        rw [hxc _ (by dsimp [oneBase]; omega), Bool.false_xor]
        exact decide_eq_decide.mpr (by omega)
      have hp2_a (j : Fin n) : p2 ⟨aBase + j.val, by have := j.isLt; omega⟩ = aVal.testBit j.val := by
        have he : eSub ⟨twoN + j.val, by omega⟩ = ⟨aBase + j.val, by omega⟩ := by
          apply Fin.ext; dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [← he]; dsimp only [p2, fSub]
        rw [placedInvolutive_at_data fitsSub eSub _ p1 ⟨twoN + j.val, by omega⟩]
        dsimp only [subtractorWord]; rw [ite_eq_left (by dsimp [twoN]; omega), he]
        have hp1_a : p1 ⟨aBase + j.val, by have := j.isLt; omega⟩ = false := by
          dsimp only [p1]
          rw [hfMOne_out x ⟨aBase + j.val, by have := j.isLt; omega⟩ (by dsimp [aBase, oneBase]; omega)]
          exact hxc ⟨aBase + j.val, by have := j.isLt; omega⟩ (by dsimp [aBase, oneBase]; omega)
        rw [hp1_a, Bool.false_xor]
        have hsub_j : twoN + j.val - 2 * n = j.val := by dsimp [twoN]; omega
        rw [hsub_j]
        have hw1 : wordVal (fun i : Fin n => p1 (eSub ⟨i.val, by omega⟩)) = 1 := by
          have hb : (fun i : Fin n => p1 (eSub ⟨i.val, by omega⟩)) = fun i : Fin n => decide (i.val = 0) := by
            funext i
            have he' : eSub ⟨i.val, by omega⟩ = ⟨oneBase + i.val, by omega⟩ := by apply Fin.ext; dsimp [eSub]; rw [ite_eq_left i.isLt]
            rw [he', hp1_one i]
          rw [hb]; unfold wordVal
          rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
          · simp
          · intro i _ hi; have : i.val ≠ 0 := fun e => hi (Fin.ext e); simp [this]
          · simp
        have hw2 : wordVal (fun i : Fin n => p1 (eSub ⟨n + i.val, by omega⟩)) = (wordValue bWord).toNat := by
          rw [← wordVal_eq_wordValue_toNat n bWord]
          apply congrArg wordVal; funext i
          have he' : eSub ⟨n + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
            apply Fin.ext; dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_left (by have := i.isLt; dsimp [twoN]; omega)]; omega
          rw [he']; dsimp only [p1]; rw [hfMOne_out x _ (by have := i.isLt; dsimp [oneBase, dataW, threeN]; omega)]
        change (((wordVal (fun i : Fin n => p1 (eSub ⟨i.val, by omega⟩)) : ZMod (2 ^ n)) -
          (wordVal (fun i : Fin n => p1 (eSub ⟨n + i.val, by omega⟩)) : ZMod (2 ^ n))).val).testBit j.val = _
        rw [hw1, hw2]
        have hzm : (((1 : ℕ) : ZMod (2 ^ n)) - ((wordValue bWord).toNat : ZMod (2 ^ n))).val = aVal := by
          have h1 : (wordResidue (1 - wordValue bWord) : ZMod (2 ^ n)) =
              ((1 : ℕ) : ZMod (2 ^ n)) - ((wordValue bWord).toNat : ZMod (2 ^ n)) := by
            rw [wordResidue_sub, mask_wordResidue_one]; simp [wordResidue]
          have h2 : (wordResidue aBV).val = aVal := by
            dsimp [wordResidue, aVal]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt aBV.isLt]
          rw [← h2, ← h1]
        rw [hzm]
      have hp3_resA (i : Fin s) (b : Fin d) :
          p3 ⟨resBase + (i.val * twoD + b.val), by
            have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
            omega⟩ =
          (aVal % allSortedModulus K i).testBit b.val := by
        have hidx : i.val * d + b.val < sd := by
          have hm : (i.val + 1) * d ≤ s * d := Nat.mul_le_mul_right d i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sd]; omega
        have he : eResA ⟨n + (i.val * d + b.val), by have := fitsRes; dsimp [sd, s, d] at hidx ⊢; omega⟩ =
            ⟨resBase + (i.val * twoD + b.val), by
              have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm
              have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
              omega⟩ := by
          apply Fin.ext; dsimp [eResA]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        rw [← he]; dsimp only [p3, fResA]
        rw [placedInvolutive_at_data fitsRes eResA _ p2 ⟨n + (i.val * d + b.val), by dsimp [sd, s, d] at hidx ⊢; omega⟩]
        dsimp only [crtResiduesWord]; rw [dite_eq_left (by omega), he]
        have hp2_0 : p2 ⟨resBase + (i.val * twoD + b.val), by
            have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
            omega⟩ = false := by
          dsimp only [p2, p1]
          rw [hfSub_out _ _ (by dsimp [resBase, aBase, oneBase]; omega),
            hfMOne_out _ _ (by dsimp [resBase, aBase, oneBase]; omega)]
          exact hxc _ (by dsimp [resBase, aBase, oneBase]; omega)
        rw [hp2_0, Bool.false_xor]
        have hdiv : (n + (i.val * d + b.val) - n) / d = i.val := by
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod : (n + (i.val * d + b.val) - n) % d = b.val := by
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hi_eq : (⟨(n + (i.val * d + b.val) - n) / d, by rw [hdiv]; exact i.isLt⟩ : Fin s) = i :=
          Fin.ext (by dsimp; exact hdiv)
        have hw_a : wordVal (fun j : Fin n => p2 (eResA ⟨j.val, by omega⟩)) = aVal := by
          have hbits : (fun j : Fin n => p2 (eResA ⟨j.val, by omega⟩)) = fun j : Fin n => aVal.testBit j.val := by
            funext j
            have he' : eResA ⟨j.val, by omega⟩ = ⟨aBase + j.val, by omega⟩ := by apply Fin.ext; dsimp [eResA]; rw [ite_eq_left j.isLt]
            rw [he', hp2_a j]
          rw [hbits]
          have hsum : wordVal (fun j : Fin n => aVal.testBit j.val) = ∑ j : Fin n, 2 ^ j.val * (aVal.testBit j.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
          rw [hsum]; exact maskBinary_weight n aVal ha_lt
        rw [hi_eq, hmod, hw_a]
      have hp4_resA (i : Fin s) (b : Fin d) :
          p4 ⟨resBase + (i.val * twoD + b.val), by
            have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
            omega⟩ =
          (aVal % allSortedModulus K i).testBit b.val := by
        -- `eResC` never hits `i * twoD + b` (since `eResC` puts output at `i * twoD + d + b`)!
        let idxA : Fin W_raw := ⟨resBase + (i.val * twoD + b.val), by
          have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
          omega⟩
        have hnot : idxA ∉ Set.range eResC := by
          rintro ⟨r, hr⟩; have h := congrArg Fin.val hr; dsimp [eResC, idxA] at h
          split_ifs at h with g1 g2
          · omega
          · have h2d_pos : 0 < twoD := by dsimp [twoD]; omega
            have hb1 : d + (r.val - n) % d < twoD := by have := Nat.mod_lt (r.val - n) hd_pos; dsimp [twoD]; omega
            have hb2 : b.val < twoD := b.isLt.trans (by dsimp [twoD]; omega)
            have hsub : (r.val - n) / d * twoD + (d + (r.val - n) % d) = i.val * twoD + b.val := by omega
            have hm := congrArg (· % twoD) hsub
            rw [Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
                Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hm
            omega
          · have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
            omega
        change p4 idxA = _
        dsimp only [p4, fResC]
        rw [placedInvolutive_out fitsRes eResC _ p3 idxA hnot]; exact hp3_resA i b
      have hp4_resC (i : Fin s) (b : Fin d) :
          p4 ⟨resBase + (i.val * twoD + (d + b.val)), by
            have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * twoD + (d + b.val) < resLen := by dsimp [resLen, twoD] at *; omega
            omega⟩ =
          (cVal % allSortedModulus K i).testBit b.val := by
        have hidx : i.val * d + b.val < sd := by
          have hm : (i.val + 1) * d ≤ s * d := Nat.mul_le_mul_right d i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sd]; omega
        let idxC : Fin W_raw := ⟨resBase + (i.val * twoD + (d + b.val)), by
          have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hlt : i.val * twoD + (d + b.val) < resLen := by dsimp [resLen, twoD] at *; omega
          omega⟩
        have he : eResC ⟨n + (i.val * d + b.val), by have := fitsRes; dsimp [sd, s, d] at hidx ⊢; omega⟩ = idxC := by
          apply Fin.ext; dsimp [eResC, idxC]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        change p4 idxC = _
        rw [← he]; dsimp only [p4, fResC]
        rw [placedInvolutive_at_data fitsRes eResC _ p3 ⟨n + (i.val * d + b.val), by dsimp [sd, s, d] at hidx ⊢; omega⟩]
        dsimp only [crtResiduesWord]; rw [dite_eq_left (by omega), he]
        -- `p3` at `resBase + i * twoD + d + b` is clean `false` because `eResA` never hits it!
        have hp3_0 : p3 idxC = false := by
          have hnot : idxC ∉ Set.range eResA := by
            rintro ⟨r, hr⟩; have h := congrArg Fin.val hr; dsimp [eResA, idxC] at h
            split_ifs at h with g1 g2
            · omega
            · have h2d_pos : 0 < twoD := by dsimp [twoD]; omega
              have hb1 : (r.val - n) % d < twoD := (Nat.mod_lt _ hd_pos).trans (by dsimp [twoD]; omega)
              have hb2 : d + b.val < twoD := by have := b.isLt; dsimp [twoD]; omega
              have hsub : (r.val - n) / d * twoD + (r.val - n) % d = i.val * twoD + (d + b.val) := by omega
              have hm := congrArg (· % twoD) hsub
              rw [Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
                  Nat.mul_comm _ twoD, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at hm
              have : (r.val - n) % d < d := Nat.mod_lt _ hd_pos; omega
            · have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm
              have hlt : i.val * twoD + (d + b.val) < resLen := by dsimp [resLen, twoD] at *; omega
              omega
          dsimp only [p3, fResA]
          rw [placedInvolutive_out fitsRes eResA _ p2 idxC hnot]
          dsimp only [p2, p1]; rw [hfSub_out _ _ (by dsimp [idxC]; omega), hfMOne_out _ _ (by dsimp [idxC]; omega)]
          exact hxc _ (by dsimp [idxC]; omega)
        rw [hp3_0, Bool.false_xor]
        have hdiv : (n + (i.val * d + b.val) - n) / d = i.val := by
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod : (n + (i.val * d + b.val) - n) % d = b.val := by
          rw [show n + (i.val * d + b.val) - n = i.val * d + b.val by omega,
            Nat.mul_comm _ d, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hi_eq : (⟨(n + (i.val * d + b.val) - n) / d, by rw [hdiv]; exact i.isLt⟩ : Fin s) = i :=
          Fin.ext (by dsimp; exact hdiv)
        have hw_c : wordVal (fun j : Fin n => p3 (eResC ⟨j.val, by omega⟩)) = cVal := by
          rw [show cVal = wordVal cWord from (wordVal_eq_wordValue_toNat n cWord).symm]
          apply congrArg wordVal; funext j
          have he' : eResC ⟨j.val, by omega⟩ = ⟨n + j.val, by omega⟩ := by apply Fin.ext; dsimp [eResC]; rw [ite_eq_left j.isLt]
          rw [he']; dsimp only [p3, p2, p1]
          rw [hfResA_out _ _ (by dsimp; omega), hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
        rw [hi_eq, hmod, hw_c]
      -- Step 5: `p5` on `armBase` holds `(tArm, sArm)`!
      let qFn := allSortedModulus K
      let armFn (i : Fin s) : ℕ := maskCRTArmValue n qFn (allSortedModulus_pair n) i (aVal % qFn i) (cVal % qFn i)
      let tArmVal (i : Fin s) : ℕ := ⌈(maskCRTScale n : ℝ) * (armFn i : ℝ) / (qFn i : ℝ)⌉₊
      let sArmVal (i : Fin s) : ℕ := armFn i * maskCRTWeight qFn i
      have hp5_arm (i : Fin s) (j : Fin hn_v) :
          p5 ⟨armBase + (i.val * hn_v + j.val), by
            have hm : (i.val + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v i.isLt
            rw [Nat.add_mul, Nat.one_mul] at hm
            have hlt : i.val * hn_v + j.val < armLen := by dsimp [armLen]; omega
            omega⟩ =
          if j.val < h then (tArmVal i).testBit j.val else (sArmVal i).testBit (j.val - h) := by
        have hidx : i.val * hn_v + j.val < armLen := by
          have hm : (i.val + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [armLen]; omega
        have he : eArm ⟨resLen + (i.val * hn_v + j.val), by
            have := fitsArm; dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hidx ⊢; omega⟩ =
            ⟨armBase + (i.val * hn_v + j.val), by omega⟩ := by
          apply Fin.ext; dsimp [eArm]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        have hhn_pos : 0 < hn_v := by dsimp [hn_v]; omega
        rw [← he]; dsimp only [p5, fArm]
        rw [placedInvolutive_at_data fitsArm eArm _ p4 ⟨resLen + (i.val * hn_v + j.val), by dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hidx ⊢; omega⟩]
        dsimp only [tableLookupWord]; rw [dite_eq_left (by dsimp [resLen]; omega), dite_eq_left hhn_pos, he]
        have hp4_0 : p4 ⟨armBase + (i.val * hn_v + j.val), by omega⟩ = false := by
          dsimp only [p4, p3, p2, p1]
          rw [hfResC_out _ _ (by dsimp; omega), hfResA_out _ _ (by dsimp; omega),
            hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hp4_0]
        have hsub_r : resLen + (i.val * hn_v + j.val) - s * twoD = i.val * hn_v + j.val := by dsimp [resLen]; omega
        have hdiv_i : (resLen + (i.val * hn_v + j.val) - s * twoD) / hn_v = i.val := by
          rw [hsub_r, Nat.mul_comm _ hn_v, Nat.mul_add_div hhn_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod_j : (resLen + (i.val * hn_v + j.val) - s * twoD) % hn_v = j.val := by
          rw [hsub_r, Nat.mul_comm _ hn_v, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        let idxArm (b : Fin twoD) : Fin W_arm := ⟨(resLen + (i.val * hn_v + j.val) - s * twoD) / hn_v * twoD + b.val, by
          rw [hdiv_i]
          have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hlt : i.val * twoD + b.val < resLen := by dsimp [resLen, twoD] at *; omega
          have := fitsArm; dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hlt ⊢; omega⟩
        have hxv : wordVal (fun b : Fin twoD => p4 (eArm (idxArm b))) =
            (aVal % qFn i) + 2 ^ d * (cVal % qFn i) := by
          have ha_lt_d : aVal % qFn i < 2 ^ d := by
            have := Nat.mod_lt aVal (allSortedModulus_bounds n i).1
            have := (allSortedModulus_bounds n i).2
            have := Nat.le_pow_clog (by decide : 1 < 2) (K + 1)
            dsimp [d, maskCRTDigits, K, qFn] at *; omega
          have hc_lt_d : cVal % qFn i < 2 ^ d := by
            have := Nat.mod_lt cVal (allSortedModulus_bounds n i).1
            have := (allSortedModulus_bounds n i).2
            have := Nat.le_pow_clog (by decide : 1 < 2) (K + 1)
            dsimp [d, maskCRTDigits, K, qFn] at *; omega
          rw [wordVal_two_mul_split d]
          have hlow : wordVal (fun b : Fin d => p4 (eArm (idxArm ⟨b.val, by have := b.isLt; dsimp [twoD]; omega⟩))) = aVal % qFn i := by
            have hbits : (fun b : Fin d => p4 (eArm (idxArm ⟨b.val, by have := b.isLt; dsimp [twoD]; omega⟩))) =
                fun b : Fin d => (aVal % qFn i).testBit b.val := by
              funext b
              have hlt_r : i.val * twoD + b.val < resLen := by
                have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; dsimp [resLen, twoD] at hm ⊢; omega
              have hidx_eq : idxArm ⟨b.val, by have := b.isLt; dsimp [twoD]; omega⟩ =
                  ⟨i.val * twoD + b.val, by have := fitsArm; dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hlt_r ⊢; omega⟩ :=
                Fin.ext (by dsimp [idxArm]; rw [hdiv_i])
              have he' : eArm (idxArm ⟨b.val, by have := b.isLt; dsimp [twoD]; omega⟩) =
                  ⟨resBase + (i.val * twoD + b.val), by omega⟩ := by
                rw [hidx_eq]; apply Fin.ext; dsimp [eArm]; rw [ite_eq_left hlt_r]
              rw [he', hp4_resA i b]
            rw [hbits]
            have h1 : wordVal (fun b : Fin d => (aVal % qFn i).testBit b.val) = ∑ b : Fin d, 2 ^ b.val * ((aVal % qFn i).testBit b.val).toNat := by
              unfold wordVal; exact Finset.sum_congr rfl fun b _ => Nat.mul_comm _ _
            rw [h1]; exact maskBinary_weight d _ ha_lt_d
          have hhigh : wordVal (fun b : Fin d => p4 (eArm (idxArm ⟨d + b.val, by have := b.isLt; dsimp [twoD]; omega⟩))) = cVal % qFn i := by
            have hbits : (fun b : Fin d => p4 (eArm (idxArm ⟨d + b.val, by have := b.isLt; dsimp [twoD]; omega⟩))) =
                fun b : Fin d => (cVal % qFn i).testBit b.val := by
              funext b
              have hlt_r : i.val * twoD + (d + b.val) < resLen := by
                have hm : (i.val + 1) * twoD ≤ s * twoD := Nat.mul_le_mul_right twoD i.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm; have := b.isLt; dsimp [resLen, twoD] at hm ⊢; omega
              have hidx_eq : idxArm ⟨d + b.val, by have := b.isLt; dsimp [twoD]; omega⟩ =
                  ⟨i.val * twoD + (d + b.val), by have := fitsArm; dsimp [resLen, armLen, s, twoD, hn_v, d, h] at hlt_r ⊢; omega⟩ :=
                Fin.ext (by dsimp [idxArm]; rw [hdiv_i])
              have he' : eArm (idxArm ⟨d + b.val, by have := b.isLt; dsimp [twoD]; omega⟩) =
                  ⟨resBase + (i.val * twoD + (d + b.val)), by omega⟩ := by
                rw [hidx_eq]; apply Fin.ext; dsimp [eArm]; rw [ite_eq_left hlt_r]
              rw [he', hp4_resC i b]
            rw [hbits]
            have h1 : wordVal (fun b : Fin d => (cVal % qFn i).testBit b.val) = ∑ b : Fin d, 2 ^ b.val * ((cVal % qFn i).testBit b.val).toNat := by
              unfold wordVal; exact Finset.sum_congr rfl fun b _ => Nat.mul_comm _ _
            rw [h1]; exact maskBinary_weight d _ hc_lt_d
          rw [hlow, hhigh]
        have hlt_v : wordVal (fun b : Fin twoD => p4 (eArm (idxArm b))) < 2 ^ twoD := wordVal_lt _
        rw [dite_eq_left hlt_v, Bool.false_xor]
        have hi_eq : (⟨(resLen + (i.val * hn_v + j.val) - s * twoD) / hn_v, by rw [hdiv_i]; exact i.isLt⟩ : Fin s) = i :=
          Fin.ext (by dsimp; exact hdiv_i)
        have hj_eq : (⟨(resLen + (i.val * hn_v + j.val) - s * twoD) % hn_v, by rw [hmod_j]; exact j.isLt⟩ : Fin hn_v) = j :=
          Fin.ext (by dsimp; exact hmod_j)
        have hcrt_eq : crtArmsTbl n ⟨(resLen + (i.val * hn_v + j.val) - s * twoD) / hn_v, by rw [hdiv_i]; exact i.isLt⟩
            ⟨wordVal (fun b : Fin twoD => p4 (eArm (idxArm b))), hlt_v⟩
            ⟨(resLen + (i.val * hn_v + j.val) - s * twoD) % hn_v, by rw [hmod_j]; exact j.isLt⟩ =
            crtArmsTbl n i ⟨aVal % qFn i + 2 ^ d * (cVal % qFn i), by rw [← hxv]; exact hlt_v⟩ j := by
          rw [hi_eq, hj_eq, show (⟨wordVal (fun b : Fin twoD => p4 (eArm (idxArm b))), hlt_v⟩ : Fin (2 ^ twoD)) =
            ⟨aVal % qFn i + 2 ^ d * (cVal % qFn i), by rw [← hxv]; exact hlt_v⟩ from Fin.ext hxv]
        rw [hcrt_eq]
        dsimp only [crtArmsTbl]
        have ha_lt_d : aVal % qFn i < 2 ^ d := by
          have := Nat.mod_lt aVal (allSortedModulus_bounds n i).1
          have := (allSortedModulus_bounds n i).2
          have := Nat.le_pow_clog (by decide : 1 < 2) (K + 1)
          dsimp [d, maskCRTDigits, K, qFn] at *; omega
        have hv_mod : (aVal % qFn i + 2 ^ d * (cVal % qFn i)) % 2 ^ d = aVal % qFn i := by
          rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt_d]
        have hv_div : (aVal % qFn i + 2 ^ d * (cVal % qFn i)) / 2 ^ d = cVal % qFn i := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha_lt_d, Nat.zero_add]
        rw [hv_mod, hv_div, Nat.mod_mod, Nat.mod_mod]
      -- Step 6 & 7: `p6` on `sumTBase` = `maskCRTConcreteT n aVal cVal`, `p7` on `sumSBase` = `maskCRTConcreteS n aVal cVal % 2^n`
      have htArm_lt (i : Fin s) : tArmVal i < 2 ^ h := by
        have hle : tArmVal i ≤ maskCRTScale n := by
          dsimp [tArmVal]; apply Nat.ceil_le.mpr
          have hqp : (0 : ℝ) < qFn i := by exact_mod_cast (allSortedModulus_bounds n i).1
          have hal : (armFn i : ℝ) ≤ qFn i := by
            exact_mod_cast (maskCRTArmValue_bounds n qFn (allSortedModulus_pair n) (fun r => (allSortedModulus_bounds n r).1) i aVal cVal).1.le
          exact (div_le_iff₀ hqp).mpr (mul_le_mul_of_nonneg_left hal (by positivity))
        have hlt : maskCRTScale n < 2 ^ h := by
          dsimp [h, maskCRTRoundedWidth, maskCRTScale]
          rw [pow_add]
          have h1 : 1 < 2 ^ maskCRTQuotientBits n := by
            have : 2 ^ 1 ≤ 2 ^ maskCRTQuotientBits n := Nat.pow_le_pow_right (by decide) hqb_pos; omega
          exact (Nat.one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
        omega
      have hp6_T (j : Fin h) : p6 ⟨sumTBase + j.val, by have := j.isLt; omega⟩ = (maskCRTConcreteT n aVal cVal).testBit j.val := by
        have he : eMST ⟨sh + j.val, by omega⟩ = ⟨sumTBase + j.val, by omega⟩ := by
          apply Fin.ext; dsimp [eMST]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [← he]; dsimp only [p6, fMST]
        rw [placedInvolutive_at_data fitsMST eMST _ p5 ⟨sh + j.val, by omega⟩]
        dsimp only [sumTreeWord]; rw [dite_eq_left (by omega), he]
        have hp5_0 : p5 ⟨sumTBase + j.val, by omega⟩ = false := by
          dsimp only [p5, p4, p3, p2, p1]
          rw [hfArm_out _ _ (by dsimp; omega), hfResC_out _ _ (by dsimp; omega),
            hfResA_out _ _ (by dsimp; omega), hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hp5_0, Bool.false_xor, show sh + j.val - s * h = j.val by dsimp [sh]; omega]
        let idxMST (i : Fin s) (r : Fin h) : Fin W_msT := ⟨i.val * h + r.val, by
          have hm : (i.val + 1) * h ≤ s * h := Nat.mul_le_mul_right h i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hlt : i.val * h + r.val < sh := by dsimp [sh]; omega
          omega⟩
        have hsum_eq : (∑ i : Fin s, wordVal (fun r : Fin h => p5 (eMST (idxMST i r)))) = maskCRTConcreteT n aVal cVal := by
          rw [← (sorted_crt_sums_eq n aVal cVal).1]
          apply Finset.sum_congr rfl; intro i _
          have hbits : (fun r : Fin h => p5 (eMST (idxMST i r))) = fun r : Fin h => (tArmVal i).testBit r.val := by
            funext r
            have he' : eMST (idxMST i r) = ⟨armBase + (i.val * hn_v + r.val), by
                have hm : (i.val + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v i.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm
                have hlt : i.val * hn_v + r.val < armLen := by dsimp [armLen, hn_v] at *; omega
                omega⟩ := by
              apply Fin.ext; dsimp [eMST, idxMST]
              rw [ite_eq_left (by have hm : (i.val + 1) * h ≤ s * h := Nat.mul_le_mul_right h i.isLt; rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sh]; omega),
                Nat.mul_comm _ h, Nat.mul_add_div hh_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            rw [he', hp5_arm i ⟨r.val, by dsimp [hn_v]; omega⟩, ite_eq_left r.isLt]
          rw [hbits]
          have h1 : wordVal (fun r : Fin h => (tArmVal i).testBit r.val) = ∑ r : Fin h, 2 ^ r.val * ((tArmVal i).testBit r.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _
          rw [h1]; exact maskBinary_weight h (tArmVal i) (htArm_lt i)
        rw [hsum_eq]
      have hp7_S (j : Fin n) : p7 ⟨sumSBase + j.val, by have := j.isLt; omega⟩ = (maskCRTConcreteS n aVal cVal).testBit j.val := by
        have he : eMSS ⟨sn + j.val, by omega⟩ = ⟨sumSBase + j.val, by omega⟩ := by
          apply Fin.ext; dsimp [eMSS]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [← he]; dsimp only [p7, fMSS]
        rw [placedInvolutive_at_data fitsMSS eMSS _ p6 ⟨sn + j.val, by omega⟩]
        dsimp only [sumTreeWord]; rw [dite_eq_left (by omega), he]
        have hp6_0 : p6 ⟨sumSBase + j.val, by omega⟩ = false := by
          dsimp only [p6, p5, p4, p3, p2, p1]
          rw [hfMST_out _ _ (by dsimp; omega), hfArm_out _ _ (by dsimp; omega),
            hfResC_out _ _ (by dsimp; omega), hfResA_out _ _ (by dsimp; omega),
            hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hp6_0, Bool.false_xor, show sn + j.val - s * n = j.val by dsimp [sn]; omega]
        let idxMSS (i : Fin s) (r : Fin n) : Fin W_msS := ⟨i.val * n + r.val, by
          have hm : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm
          have hlt : i.val * n + r.val < sn := by dsimp [sn]; omega
          omega⟩
        have hsum_mod : (∑ i : Fin s, wordVal (fun r : Fin n => p6 (eMSS (idxMSS i r)))) % 2 ^ n =
            maskCRTConcreteS n aVal cVal % 2 ^ n := by
          rw [← (sorted_crt_sums_eq n aVal cVal).2]
          change (∑ i : Fin s, wordVal (fun r : Fin n => p6 (eMSS (idxMSS i r)))) ≡ ∑ i : Fin s, sArmVal i [MOD 2 ^ n]
          apply Nat.ModEq.sum; intro i _
          have hbits : (fun r : Fin n => p6 (eMSS (idxMSS i r))) = fun r : Fin n => (sArmVal i % 2 ^ n).testBit r.val := by
            funext r
            have he' : eMSS (idxMSS i r) = ⟨armBase + (i.val * hn_v + (h + r.val)), by
                have hm : (i.val + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v i.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm
                have hlt : i.val * hn_v + (h + r.val) < armLen := by dsimp [armLen, hn_v] at *; omega
                omega⟩ := by
              apply Fin.ext; dsimp [eMSS, idxMSS]
              rw [ite_eq_left (by have hm : (i.val + 1) * n ≤ s * n := Nat.mul_le_mul_right n i.isLt; rw [Nat.add_mul, Nat.one_mul] at hm; dsimp [sn]; omega),
                Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            rw [he']; dsimp only [p6]
            rw [hfMST_out p5 _ (by
              have hm : (i.val + 1) * hn_v ≤ s * hn_v := Nat.mul_le_mul_right hn_v i.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm
              have hlt : i.val * hn_v + (h + r.val) < armLen := by dsimp [armLen, hn_v] at *; omega
              dsimp [sumTBase]; omega),
              hp5_arm i ⟨h + r.val, by have := r.isLt; dsimp [hn_v]; omega⟩]
            dsimp only
            rw [ite_eq_right (by omega), show h + r.val - h = r.val by omega,
              Nat.testBit_mod_two_pow, decide_eq_true r.isLt, Bool.true_and]
          rw [hbits]
          have h1 : wordVal (fun r : Fin n => (sArmVal i % 2 ^ n).testBit r.val) =
              ∑ r : Fin n, 2 ^ r.val * ((sArmVal i % 2 ^ n).testBit r.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun r _ => Nat.mul_comm _ _
          rw [h1, maskBinary_weight n _ (Nat.mod_lt _ (by positivity))]
          exact Nat.mod_modEq _ _
        have hb1 : (∑ i : Fin s, wordVal (fun r : Fin n => p6 (eMSS (idxMSS i r)))).testBit j.val =
            ((∑ i : Fin s, wordVal (fun r : Fin n => p6 (eMSS (idxMSS i r)))) % 2 ^ n).testBit j.val := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
        have hb2 : (maskCRTConcreteS n aVal cVal).testBit j.val =
            (maskCRTConcreteS n aVal cVal % 2 ^ n).testBit j.val := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
        rw [hb1, hb2, hsum_mod]
      -- Step 8: `p8` on `gRawBase` = `wordEquiv n (wordValue cWord * ∑ k < n, (1 - wordValue bWord)^k)`!
      have hp8_gRaw (j : Fin n) :
          p8 ⟨gRawBase + j.val, by have := j.isLt; omega⟩ =
          wordEquiv n (wordValue cWord * ∑ k ∈ Finset.range n, (1 - wordValue bWord) ^ k) j := by
        have he : eFin ⟨hn_v + j.val, by omega⟩ = ⟨gRawBase + j.val, by omega⟩ := by
          apply Fin.ext; dsimp [eFin]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        rw [← he]; dsimp only [p8, fFin]
        rw [placedInvolutive_at_data fitsFin' eFin _ p7 ⟨hn_v + j.val, by omega⟩]
        dsimp only [crtFinishWord]; rw [dite_eq_left (by dsimp [hn_v]; omega), he]
        have hp7_0 : p7 ⟨gRawBase + j.val, by omega⟩ = false := by
          dsimp only [p7, p6, p5, p4, p3, p2, p1]
          rw [hfMSS_out _ _ (by dsimp; omega), hfMST_out _ _ (by dsimp; omega), hfArm_out _ _ (by dsimp; omega),
            hfResC_out _ _ (by dsimp; omega), hfResA_out _ _ (by dsimp; omega),
            hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hp7_0, Bool.false_xor, show hn_v + j.val - (h + n) = j.val by dsimp [hn_v]; omega]
        have hT_eq : wordVal (fun i : Fin h => p7 (eFin ⟨i.val, by omega⟩)) = maskCRTConcreteT n aVal cVal := by
          have hbits : (fun i : Fin h => p7 (eFin ⟨i.val, by omega⟩)) = fun i : Fin h => (maskCRTConcreteT n aVal cVal).testBit i.val := by
            funext i
            have he' : eFin ⟨i.val, by omega⟩ = ⟨sumTBase + i.val, by omega⟩ := by apply Fin.ext; dsimp [eFin]; rw [ite_eq_left (by have := i.isLt; dsimp [hn_v]; omega)]
            rw [he']; dsimp only [p7]; rw [hfMSS_out p6 _ (by have := i.isLt; dsimp [sumSBase]; omega), hp6_T i]
          rw [hbits]
          have h1 : wordVal (fun i : Fin h => (maskCRTConcreteT n aVal cVal).testBit i.val) =
              ∑ i : Fin h, 2 ^ i.val * ((maskCRTConcreteT n aVal cVal).testBit i.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
          rw [h1]; exact maskBinary_weight h _ (maskCRTConcreteT_fits n aVal cVal)
        have hS_eq : (wordVal (fun i : Fin n => p7 (eFin ⟨h + i.val, by omega⟩)) : ZMod (2 ^ n)) =
            (maskCRTConcreteS n aVal cVal : ZMod (2 ^ n)) := by
          have hbits : (fun i : Fin n => p7 (eFin ⟨h + i.val, by omega⟩)) = fun i : Fin n => (maskCRTConcreteS n aVal cVal % 2 ^ n).testBit i.val := by
            funext i
            have he' : eFin ⟨h + i.val, by omega⟩ = ⟨sumSBase + i.val, by omega⟩ := by
              apply Fin.ext; dsimp [eFin]; rw [ite_eq_left (by have := i.isLt; dsimp [hn_v]; omega)]; dsimp [sumSBase]; omega
            rw [he', hp7_S i, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
          rw [hbits]
          have h1 : wordVal (fun i : Fin n => (maskCRTConcreteS n aVal cVal % 2 ^ n).testBit i.val) =
              ∑ i : Fin n, 2 ^ i.val * ((maskCRTConcreteS n aVal cVal % 2 ^ n).testBit i.val).toNat := by
            unfold wordVal; exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
          rw [h1, maskBinary_weight n _ (Nat.mod_lt _ (by positivity)), ZMod.natCast_mod]
        rw [hT_eq, hS_eq, Nat.cast_mul, maskCRTConcrete_low n aVal cVal hn_pos ha_lt hc_lt]
        have hgeo := congrFun (maskCRTGeometric_oneSub n (Sum.elim bWord cWord)) j
        have h_el : Sum.elim bWord cWord ∘ Sum.inl = bWord := rfl
        have h_er : Sum.elim bWord cWord ∘ Sum.inr = cWord := rfl
        rw [h_el, h_er] at hgeo
        dsimp only [maskCRTGeometric, maskOneSub] at hgeo
        have h_in_l : wordValue (Sum.elim (wordEquiv n (1 - wordValue bWord)) cWord ∘ Sum.inl) = aBV :=
          (wordEquiv n).symm_apply_apply aBV
        have h_in_r : wordValue (Sum.elim (wordEquiv n (1 - wordValue bWord)) cWord ∘ Sum.inr) = wordValue cWord := rfl
        rw [h_in_l, h_in_r] at hgeo
        rw [← hgeo, wordEquiv_apply_testBit, BitVec.toNat_ofNat, ZMod.val_natCast]
      -- Step 9: `z1` on `b0CopyBase + j` = `x ⟨0, _⟩` and `z1` on `gRawBase + j` = `p8`
      have hz1_b0 (j : Fin n) : z1 ⟨b0CopyBase + j.val, by have := j.isLt; omega⟩ = x ⟨0, by omega⟩ := by
        have hbf : ∃ _ : Fin 1, b0CopyBase + 0 ≤ b0CopyBase + j.val ∧ b0CopyBase + j.val < b0CopyBase + n :=
          ⟨⟨0, by decide⟩, by omega, by have := j.isLt; omega⟩
        have h1 : z1 ⟨b0CopyBase + j.val, by omega⟩ = xor (p8 ⟨b0CopyBase + j.val, by omega⟩) (p8 ⟨0, by omega⟩) :=
          dite_eq_left hbf
        have hp8_b0 : p8 ⟨b0CopyBase + j.val, by omega⟩ = false := by
          dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]
          rw [hfFin_out _ _ (by dsimp; omega), hfMSS_out _ _ (by dsimp; omega), hfMST_out _ _ (by dsimp; omega),
            hfArm_out _ _ (by dsimp; omega), hfResC_out _ _ (by dsimp; omega), hfResA_out _ _ (by dsimp; omega),
            hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have hp8_0 : p8 ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
          dsimp only [p8, p7, p6, p5, p4, p3, p2, p1]
          rw [hfFin_out _ _ (by dsimp; omega), hfMSS_out _ _ (by dsimp; omega), hfMST_out _ _ (by dsimp; omega),
            hfArm_out _ _ (by dsimp; omega), hfResC_out _ _ (by dsimp; omega), hfResA_out _ _ (by dsimp; omega),
            hfSub_out _ _ (by dsimp; omega), hfMOne_out _ _ (by dsimp; omega)]
        rw [h1, hp8_b0, Bool.false_xor, hp8_0]
      have hz1_gRaw (j : Fin n) : z1 ⟨gRawBase + j.val, by have := j.isLt; omega⟩ =
          wordEquiv n (wordValue cWord * ∑ k ∈ Finset.range n, (1 - wordValue bWord) ^ k) j := by
        rw [hz1_def, hfBF_out p8 _ (by dsimp; omega)]; exact hp8_gRaw j
      -- Finally evaluate `z3 ⟨q.val, _⟩ = z2 ⟨q.val, _⟩` for `twoN ≤ q.val`!
      have hz3_q : z3 ⟨q.val, by omega⟩ = z2 ⟨q.val, by omega⟩ := hfUnprep_out z2 _ (Or.inl q.isLt)
      have hz1_q : z1 ⟨q.val, by omega⟩ = x ⟨q.val, by omega⟩ := hfPrep_out x _ (Or.inl q.isLt)
      have hb0_lsb : (wordValue bWord).getLsbD 0 = x ⟨0, by omega⟩ := by
        have h := congrFun ((wordEquiv n).apply_symm_apply bWord) ⟨0, hn_pos⟩
        exact h
      have hbc_eq : Sum.elim (fun i : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i.val, by omega⟩)))
          (fun i : Fin n => x (writePrefixLayout dataW W_raw fitsRaw (.inl ⟨n + i.val, by omega⟩))) =
          Sum.elim bWord cWord := by
        funext r; rcases r with i | i
        · have hfi : writePrefixLayout dataW W_raw fitsRaw (.inl ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩ :=
            Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨i.val, by omega⟩)
          exact congrArg x hfi
        · have hfi : writePrefixLayout dataW W_raw fitsRaw (.inl ⟨n + i.val, by omega⟩) = ⟨n + i.val, by omega⟩ :=
            Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨n + i.val, by omega⟩)
          exact congrArg x hfi
      change z3 ⟨q.val, by omega⟩ = _
      rw [hz3_q]
      dsimp only [guardedMaskQuotientWord, Function.comp_apply]
      rw [dite_eq_left hq]
      by_cases hlt3 : q.val < threeN
      · rw [dite_eq_left hlt3]
        let j0 : Fin n := ⟨q.val - twoN, by omega⟩
        have h2_q : z2 ⟨q.val, by omega⟩ = fToff z1 ⟨q.val, by omega⟩ := by
          dsimp only [z2, fWrite]; rw [hfRX_out _ _ (by dsimp; omega), hfRC_out _ _ (by dsimp; omega)]
        have hex : ∃ j : Fin n, twoN + j.val = q.val := ⟨j0, by dsimp [j0]; omega⟩
        have hch : hex.choose = j0 := Fin.ext (by have := hex.choose_spec; dsimp [j0]; omega)
        have htf : fToff z1 ⟨q.val, by omega⟩ =
            xor (z1 ⟨q.val, by omega⟩) (z1 ⟨b0CopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ &&
              z1 ⟨gRawBase + hex.choose.val, by have := hex.choose.isLt; omega⟩) := dite_eq_left hex
        rw [h2_q, htf, hz1_q, show z1 ⟨b0CopyBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ = z1 ⟨b0CopyBase + j0.val, by omega⟩ from
            congrArg z1 (Fin.ext (by dsimp; rw [congrArg Fin.val hch])),
          show z1 ⟨gRawBase + hex.choose.val, by have := hex.choose.isLt; omega⟩ = z1 ⟨gRawBase + j0.val, by omega⟩ from
            congrArg z1 (Fin.ext (by dsimp; rw [congrArg Fin.val hch])),
          hz1_b0 j0, hz1_gRaw j0, congrArg x hfin.symm, hbc_eq]
        have h_el : Sum.elim bWord cWord ∘ Sum.inl = bWord := rfl
        have h_er : Sum.elim bWord cWord ∘ Sum.inr = cWord := rfl
        dsimp only [guardedMaskQuotient, Sum.elim_inl]; rw [h_el, h_er, hb0_lsb]
      · rw [dite_eq_right hlt3]
        have hq3 : q.val = threeN := by have := q.isLt; dsimp [dataW] at *; omega
        have h2_q : z2 ⟨q.val, by omega⟩ = xor (xor (z1 ⟨q.val, by omega⟩) (z1 ⟨0, by omega⟩)) true := by
          dsimp only [z2, fWrite, fRX, maskFlipWord, rejMaskFn]
          rw [decide_eq_true hq3]
          have hrc : ∃ _ : Fin 1, true = true ∧ threeN = q.val := ⟨⟨0, by decide⟩, rfl, hq3.symm⟩
          have hrc_eq : fRC (fToff z1) ⟨q.val, by omega⟩ = xor (fToff z1 ⟨q.val, by omega⟩) (fToff z1 ⟨0, by omega⟩) :=
            dite_eq_left hrc
          rw [hrc_eq, hfToff_out z1 _ (by dsimp; omega), hfToff_out z1 _ (by dsimp [twoN]; omega)]
        have hz1_0 : z1 ⟨0, by omega⟩ = x ⟨0, by omega⟩ :=
          hfPrep_out x ⟨0, by omega⟩ (Or.inl (by dsimp [dataW]; omega))
        rw [h2_q, hz1_q, hz1_0, congrArg x hfin.symm, hbc_eq]
        have h_el : Sum.elim bWord cWord ∘ Sum.inl = bWord := rfl
        dsimp only [guardedMaskQuotient, Sum.elim_inr]; rw [h_el, hb0_lsb]
        cases x (writePrefixLayout dataW W_raw fitsRaw (.inl q)) <;> cases x ⟨0, by omega⟩ <;> decide
    · change z3 ⟨q.val, by omega⟩ = _
      rw [hz3_out _ (by dsimp; omega)]
      dsimp only [guardedMaskQuotientWord]; rw [dite_eq_right hq]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitGuardedMaskQuotient_workspace (nQ : Query) :
    ∃ C, ∀ N, (emitGuardedMaskQuotient nQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitGuardedMaskQuotient nQ).workspaceBits_le⟩

end DepthReduction.Uniform.CatalyticQFTUniform
