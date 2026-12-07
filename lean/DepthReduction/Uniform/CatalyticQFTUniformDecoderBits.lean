module

public import DepthReduction.Uniform.CatalyticQFTUniformDecoderQuarter

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 3: Stage 2 — Winners to Decoded Bits (`emitWinnersToBits`) -/

/-- Flat-wire XOR bijection for Stage 2 on `Fin (4 * m + m)`:
when input wires `qFlags[j * 4 + l]` hold `decide (q j = l)`, XORs the decoded bits
`decodeBits_parallel` into output wires `[4 * m, 5 * m)`. -/
def winnersToBitsWord (m : ℕ) (x : Fin (4 * m + m) → Bool) : Fin (4 * m + m) → Bool :=
  fun q =>
    if 4 * m ≤ q.val then
      let b : Fin m := ⟨q.val - 4 * m, by have := q.isLt; omega⟩
      let contrib (t : Fin (2 * m)) : Bool :=
        let set := t.val / m
        let j : Fin m := ⟨t.val % m, Nat.mod_lt _ (by have := t.isLt; omega)⟩
        decide (j.val ≤ b.val ∧
          x ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
          (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
            x ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
            x ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false))
      xor (x q) (decide (Odd (Exact.WeightProbe.weight contrib)))
    else x q

/-- Constant-depth (`≤ H₀`), strict-logspace Stage 2 emitter mapping `4 * m` quarter winner flags
to the `m` decoded output bits via `emitConjunction (2 * m + 1)` and `emitParityFanin` (3 clocks!). -/
noncomputable def emitWinnersToBits (mQ : Query) : Transducer :=
  let m := constQ mQ
  let twoM := mulQ (smallQuery 2) m
  let twoM1 := addQ twoM (smallQuery 1)
  let fourM := mulQ (smallQuery 4) m
  let dataW := addQ fourM m
  let numC := mulQ m twoM
  let conjM := emitConjunction twoM1
  let conjScr := subQ (constQ (declaredCircuitWidth conjM)) (addQ twoM1 (smallQuery 1))
  let parM := emitParityFanin twoM1 twoM (smallQuery 0) twoM
  let qCopyLen := mulQ fourM numC
  let zeroLen := mulQ numC twoM1
  let oneLen := mulQ numC twoM
  let qCopyBase := dataW
  let zeroBase := addQ qCopyBase qCopyLen
  let oneBase := addQ zeroBase zeroLen
  let contribBase := addQ oneBase oneLen
  let conjScrBase := addQ contribBase numC
  let W := addQ conjScrBase (mulQ numC conjScr)
  -- Fan out each `qFlags[u]` (`u < 4 * m`) to `numC = 2 * m * m` copies
  let qFan := emitRangeFanout W fourM id (fun u => addQ qCopyBase (mulQ u numC)) (fun _ => numC)
  -- Flip:
  --   * `qCopy[u * numC + c]` iff `u % 4 = 1` OR `(u % 4 = 3 ∧ u / 4 ≠ c % m)`
  --   * all of `[oneBase, contribBase)` (sets clean zero wires to `true`!)
  let maskAct (g : Query) : Query :=
    chooseLtQ g qCopyBase (smallQuery 0)
      (chooseLtQ g zeroBase
        (let rel := subQ g qCopyBase
         let u := divQ rel numC
         let c := modQ rel numC
         let k := modQ u (smallQuery 4)
         chooseEqQ k (smallQuery 1) (smallQuery 1)
           (chooseEqQ k (smallQuery 3)
             (chooseEqQ (divQ u (smallQuery 4)) (modQ c m) (smallQuery 0) (smallQuery 1))
             (smallQuery 0)))
        (chooseLtQ g oneBase (smallQuery 0)
          (chooseLtQ g contribBase (smallQuery 1) (smallQuery 0))))
  let maskX := emitMaskX W maskAct
  -- Parallel `numC` conjunctions of arity `2 * m + 1` into `contribBase + c`
  let conjPort (c r : Query) : Query :=
    let b := divQ c twoM
    let tIdx := modQ c twoM
    let set := divQ tIdx m
    let j := modQ tIdx m
    let bLtJ := lessQuery b j
    chooseLtQ r twoM1
      (chooseEqQ bLtJ (smallQuery 0)
        -- `j ≤ b`:
        (chooseEqQ r twoM
          -- `r = 2 * m`: `qCopy[(j * 4 + (if set = 1 then 3 else 2)) * numC + c]`
          (let slot := chooseEqQ set (smallQuery 1) (smallQuery 3) (smallQuery 2)
           let u := addQ (mulQ j (smallQuery 4)) slot
           addQ qCopyBase (addQ (mulQ u numC) c))
          (chooseLtQ r m
            -- `r < m` (`l = r`): test `j < l ∧ l ≤ b` (i.e. `j < r ∧ ¬ (b < r)`)
            (chooseLtQ j r
              (chooseLtQ b r
                (addQ oneBase (addQ (mulQ c twoM) r))
                (addQ qCopyBase (addQ (mulQ (addQ (mulQ r (smallQuery 4)) (smallQuery 1)) numC) c)))
              (addQ oneBase (addQ (mulQ c twoM) r)))
            -- `m ≤ r < 2 * m` (`l = r - m`)
            (let l := subQ r m
             chooseLtQ j l
               (chooseLtQ b l
                 (addQ oneBase (addQ (mulQ c twoM) r))
                 (addQ qCopyBase (addQ (mulQ (addQ (mulQ l (smallQuery 4)) (smallQuery 3)) numC) c)))
               (addQ oneBase (addQ (mulQ c twoM) r)))))
        -- `b < j`: point to clean zero wire!
        (addQ zeroBase (addQ (mulQ c twoM1) r)))
      (chooseEqQ r twoM1
        (addQ contribBase c)
        (addQ conjScrBase (addQ (mulQ c conjScr) (subQ r (addQ twoM1 (smallQuery 1))))))
  let repConj := replicateCircuit numC conjM W conjPort
  -- Parallel `m` parity fan-ins (3 clocks!): `contrib[b * 2m .. (b+1) * 2m - 1]` → `out[b]`
  let parPort (b j : Query) : Query :=
    chooseLtQ j twoM (addQ contribBase (addQ (mulQ b twoM) j)) (addQ fourM b)
  let repPar := replicateCircuit m parM W parPort
  let prep := serialGen qFan (serialGen maskX repConj)
  let unprep := serialGen repConj (serialGen maskX qFan)
  MainUniform.compileStep.comp (serialGen prep (serialGen repPar unprep))

set_option maxHeartbeats 6000000 in
theorem emitWinnersToBits_exact (mQ : Query) (t : Input) {m : ℕ} (hm : mQ.eval t 0 = m) :
    ∃ (W : ℕ) (fits : 4 * m + m ≤ W) (p : Program (Fin W)),
      read ((emitWinnersToBits mQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitWinnersToBits mQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (4 * m + m)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ winnersToBitsWord m) := by
  let m_Q := constQ mQ
  let twoM_Q := mulQ (smallQuery 2) m_Q
  let twoM1_Q := addQ twoM_Q (smallQuery 1)
  let fourM_Q := mulQ (smallQuery 4) m_Q
  let dataW_Q := addQ fourM_Q m_Q
  let numC_Q := mulQ m_Q twoM_Q
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  let twoM := 2 * m
  let twoM1 := twoM + 1
  let fourM := 4 * m
  let dataW := fourM + m
  let numC := m * twoM
  have h2m' : twoM_Q.eval t 0 = twoM := by simp only [twoM_Q, mulQ_eval, smallQuery_eval, hm']; rfl
  have h2m1' : twoM1_Q.eval t 0 = twoM1 := by simp only [twoM1_Q, addQ_eval, smallQuery_eval, h2m']; rfl
  obtain ⟨W_conj, fitsConj, pConj, hConj_read, hConj_dep, hConj_deg, hConj_act⟩ :=
    emitConjunction_exact twoM1_Q t h2m1'
  obtain ⟨clConj, hbytesConj, hclConj_ok⟩ := decodedWidthSource (emitConjunction twoM1_Q) t pConj hConj_read
  have hWconj : (declaredCircuitWidth (emitConjunction twoM1_Q)).eval t 0 = W_conj :=
    declaredCircuitWidth_coded _ t ⟨W_conj, clConj⟩ hbytesConj 0
  obtain ⟨pPar, hPar_read, hPar_dep, hPar_deg, hPar_act⟩ :=
    emitParityFanin_read twoM1_Q twoM_Q (smallQuery 0) twoM_Q t h2m1' h2m'
      (smallQuery_eval 0 t 0) h2m' (Nat.lt_succ_self twoM) (by omega) (by omega)
  let conjScr := W_conj - (twoM1 + 1)
  let qCopyLen := fourM * numC
  let zeroLen := numC * twoM1
  let oneLen := numC * twoM
  let qCopyBase := dataW
  let zeroBase := qCopyBase + qCopyLen
  let oneBase := zeroBase + zeroLen
  let contribBase := oneBase + oneLen
  let conjScrBase := contribBase + numC
  let W_raw := conjScrBase + numC * conjScr
  let conjScr_Q := subQ (constQ (declaredCircuitWidth (emitConjunction twoM1_Q))) (addQ twoM1_Q (smallQuery 1))
  let qCopyLen_Q := mulQ fourM_Q numC_Q
  let zeroLen_Q := mulQ numC_Q twoM1_Q
  let oneLen_Q := mulQ numC_Q twoM_Q
  let zeroBase_Q := addQ dataW_Q qCopyLen_Q
  let oneBase_Q := addQ zeroBase_Q zeroLen_Q
  let contribBase_Q := addQ oneBase_Q oneLen_Q
  let conjScrBase_Q := addQ contribBase_Q numC_Q
  let W_raw_Q := addQ conjScrBase_Q (mulQ numC_Q conjScr_Q)
  have hQ_m (i : ℕ) : m_Q.eval t i = m := by rw [constQ_eval, hm]
  have hQ_2m (i : ℕ) : twoM_Q.eval t i = twoM := by simp only [twoM_Q, mulQ_eval, smallQuery_eval, hQ_m]; rfl
  have hQ_2m1 (i : ℕ) : twoM1_Q.eval t i = twoM1 := by simp only [twoM1_Q, addQ_eval, smallQuery_eval, hQ_2m]; rfl
  have hQ_4m (i : ℕ) : fourM_Q.eval t i = fourM := by simp only [fourM_Q, mulQ_eval, smallQuery_eval, hQ_m]; rfl
  have hQ_dataW (i : ℕ) : dataW_Q.eval t i = dataW := by simp only [dataW_Q, addQ_eval, hQ_4m, hQ_m]; rfl
  have hQ_numC (i : ℕ) : numC_Q.eval t i = numC := by simp only [numC_Q, mulQ_eval, hQ_m, hQ_2m]; rfl
  have hQ_conjScr (i : ℕ) : conjScr_Q.eval t i = conjScr := by
    simp only [conjScr_Q, subQ_eval, addQ_eval, constQ_eval, smallQuery_eval, hWconj, hQ_2m1]; rfl
  have hQ_qCopyLen (i : ℕ) : qCopyLen_Q.eval t i = qCopyLen := by simp only [qCopyLen_Q, mulQ_eval, hQ_4m, hQ_numC]; rfl
  have hQ_zeroLen (i : ℕ) : zeroLen_Q.eval t i = zeroLen := by simp only [zeroLen_Q, mulQ_eval, hQ_numC, hQ_2m1]; rfl
  have hQ_oneLen (i : ℕ) : oneLen_Q.eval t i = oneLen := by simp only [oneLen_Q, mulQ_eval, hQ_numC, hQ_2m]; rfl
  have hQ_zeroBase (i : ℕ) : zeroBase_Q.eval t i = zeroBase := by
    simp only [zeroBase_Q, addQ_eval, hQ_dataW, hQ_qCopyLen]; rfl
  have hQ_oneBase (i : ℕ) : oneBase_Q.eval t i = oneBase := by
    simp only [oneBase_Q, addQ_eval, hQ_zeroBase, hQ_zeroLen]; rfl
  have hQ_contribBase (i : ℕ) : contribBase_Q.eval t i = contribBase := by
    simp only [contribBase_Q, addQ_eval, hQ_oneBase, hQ_oneLen]; rfl
  have hQ_conjScrBase (i : ℕ) : conjScrBase_Q.eval t i = conjScrBase := by
    simp only [conjScrBase_Q, addQ_eval, hQ_contribBase, hQ_numC]; rfl
  have hQ_W (i : ℕ) : W_raw_Q.eval t i = W_raw := by
    simp only [W_raw_Q, addQ_eval, mulQ_eval, hQ_conjScrBase, hQ_numC, hQ_conjScr]; rfl
  -- Stage 1: `qFan`
  have hqFan_lt (u : ℕ) (hu : u < fourM) : qCopyBase + u * numC + numC ≤ zeroBase := by
    have hmul : (u + 1) * numC ≤ fourM * numC := Nat.mul_le_mul_right numC hu
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  obtain ⟨lQF, hQF_read, hQF_deg, hQF_act⟩ := emitRangeFanout_read W_raw_Q fourM_Q id
    (fun u => addQ dataW_Q (mulQ u numC_Q)) (fun _ => numC_Q) t
    id (fun u => qCopyBase + u * numC) (fun _ => numC)
    (hQ_W 0) (hQ_4m 0)
    (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, hQ_dataW, hQ_numC, qCopyBase])
    (fun _ i _ => hQ_numC i)
    (fun u hu => by dsimp; omega)
    (fun u hu => by have := hqFan_lt u hu; omega)
    (fun u _ => by dsimp; omega)
    (fun u1 u2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, fun q hq => by
      by_cases hlt : u1 < u2
      · have := Nat.mul_le_mul_right numC (show u1 + 1 ≤ u2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right numC (show u2 + 1 ≤ u1 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)
  -- Stage 2: `maskX`
  let flipMask : Fin W_raw → Bool := fun q =>
    if qCopyBase ≤ q.val ∧ q.val < zeroBase then
      let rel := q.val - qCopyBase
      let u := rel / numC; let c := rel % numC
      decide (u % 4 = 1 ∨ (u % 4 = 3 ∧ u / 4 ≠ c % m))
    else if oneBase ≤ q.val ∧ q.val < contribBase then true
    else false
  let maskActQ (g : Query) : Query :=
    chooseLtQ g dataW_Q (smallQuery 0)
      (chooseLtQ g zeroBase_Q
        (let rel := subQ g dataW_Q
         let u := divQ rel numC_Q
         let c := modQ rel numC_Q
         let k := modQ u (smallQuery 4)
         chooseEqQ k (smallQuery 1) (smallQuery 1)
           (chooseEqQ k (smallQuery 3)
             (chooseEqQ (divQ u (smallQuery 4)) (modQ c m_Q) (smallQuery 0) (smallQuery 1))
             (smallQuery 0)))
        (chooseLtQ g oneBase_Q (smallQuery 0)
          (chooseLtQ g contribBase_Q (smallQuery 1) (smallQuery 0))))
  obtain ⟨pMX, hMX_read, hMX_dep, hMX_deg, hMX_act⟩ := emitMaskX_read W_raw_Q maskActQ t flipMask
    (hQ_W 0) (fun gQ i hlt => by
      simp only [maskActQ, chooseLtQ_eval, chooseEqQ_eval, subQ_eval, divQ_eval, modQ_eval,
        smallQuery_eval, hQ_dataW, hQ_zeroBase, hQ_oneBase, hQ_contribBase, hQ_numC, hQ_m,
        flipMask, qCopyBase]
      by_cases h1 : gQ.eval t i < dataW
      · simp [h1, show ¬ (dataW ≤ gQ.eval t i ∧ gQ.eval t i < zeroBase) by omega,
          show ¬ (oneBase ≤ gQ.eval t i ∧ gQ.eval t i < contribBase) by omega]
      · by_cases h2 : gQ.eval t i < zeroBase
        · have hr : dataW ≤ gQ.eval t i ∧ gQ.eval t i < zeroBase := ⟨by omega, h2⟩
          simp only [h1, h2, hr, ↓reduceIte, and_self]
          by_cases hk1 : (gQ.eval t i - dataW) / numC % 4 = 1
          · simp [hk1]
          · by_cases hk3 : (gQ.eval t i - dataW) / numC % 4 = 3
            · by_cases hne : (gQ.eval t i - dataW) / numC / 4 = (gQ.eval t i - dataW) % numC % m <;>
                simp [hk3, hne]
            · simp [hk1, hk3]
        · by_cases h3 : gQ.eval t i < oneBase
          · simp [h1, h2, h3, show ¬ (oneBase ≤ gQ.eval t i ∧ gQ.eval t i < contribBase) by omega]
          · by_cases h4 : gQ.eval t i < contribBase
            · simp [h1, h2, h3, h4, show oneBase ≤ gQ.eval t i by omega]
            · simp [h1, h2, h3, h4])
  -- Stage 3: `repConj`
  let slotFn (set : ℕ) : ℕ := if set = 1 then 3 else 2
  have hslot_bd (set : ℕ) : 2 ≤ slotFn set ∧ slotFn set ≤ 3 := by dsimp [slotFn]; split_ifs <;> omega
  let conjAddr (c r : ℕ) : ℕ :=
    let b := c / twoM; let tIdx := c % twoM; let set := tIdx / m; let j := tIdx % m
    if r < twoM1 then
      if ¬ (b < j) then
        if r = twoM then qCopyBase + ((j * 4 + slotFn set) * numC + c)
        else if r < m then
          if j < r ∧ ¬ (b < r) then qCopyBase + ((r * 4 + 1) * numC + c)
          else oneBase + (c * twoM + r)
        else
          let l := r - m
          if j < l ∧ ¬ (b < l) then qCopyBase + ((l * 4 + 3) * numC + c)
          else oneBase + (c * twoM + r)
      else zeroBase + (c * twoM1 + r)
    else if r = twoM1 then contribBase + c
    else conjScrBase + (c * conjScr + (r - (twoM1 + 1)))
  have hconj_lt (c : Fin numC) (r : Fin W_conj) : conjAddr c.val r.val < W_raw := by
    have hc := c.isLt; have hr := r.isLt
    have hm_pos : 0 < m := by by_contra h0; simp [numC, twoM, show m = 0 by omega] at hc
    have hj_lt : c.val % twoM % m < m := Nat.mod_lt _ hm_pos
    have hq_ok (u : ℕ) (hu : u < fourM) : qCopyBase + (u * numC + c.val) < zeroBase := by
      have hmul : (u + 1) * numC ≤ fourM * numC := Nat.mul_le_mul_right numC hu
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hz_ok (r' : ℕ) (hr' : r' < twoM1) : zeroBase + (c.val * twoM1 + r') < oneBase := by
      have hmul : (c.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 hc
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have ho_ok (r' : ℕ) (hr' : r' < twoM) : oneBase + (c.val * twoM + r') < contribBase := by
      have hmul : (c.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM hc
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    dsimp only [conjAddr]
    by_cases h1 : r.val < twoM1
    · simp only [if_pos h1]
      by_cases h2 : ¬ (c.val / twoM < c.val % twoM % m)
      · simp only [if_pos h2]
        by_cases h3 : r.val = twoM
        · simp only [if_pos h3]
          have := hslot_bd (c.val % twoM / m)
          have := hq_ok (c.val % twoM % m * 4 + slotFn (c.val % twoM / m)) (by dsimp [fourM]; omega)
          omega
        · simp only [if_neg h3]
          by_cases h4 : r.val < m
          · simp only [if_pos h4]
            by_cases h5 : c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val)
            · simp only [if_pos h5]; have := hq_ok (r.val * 4 + 1) (by dsimp [fourM]; omega); omega
            · simp only [if_neg h5]; have := ho_ok r.val (by dsimp [twoM]; omega); omega
          · simp only [if_neg h4]
            by_cases h6 : c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m)
            · simp only [if_pos h6]
              have := hq_ok ((r.val - m) * 4 + 3) (by dsimp [fourM, twoM, twoM1] at *; omega); omega
            · simp only [if_neg h6]
              have := ho_ok r.val (by dsimp [twoM, twoM1] at *; omega); omega
      · simp only [if_neg h2]
        have := hz_ok r.val h1; omega
    · simp only [if_neg h1]
      by_cases h7 : r.val = twoM1
      · simp only [if_pos h7]; omega
      · simp only [if_neg h7]
        have hmul : (c.val + 1) * conjScr ≤ numC * conjScr := Nat.mul_le_mul_right conjScr hc
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hconj_inj_all : ∀ (c1 c2 : Fin numC) (r1 r2 : Fin W_conj),
      conjAddr c1.val r1.val = conjAddr c2.val r2.val → c1 = c2 ∧ r1 = r2 := by
    intro c1 c2 r1 r2 heq
    have hc1 := c1.isLt; have hc2 := c2.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
    have hm_pos : 0 < m := by by_contra h0; simp [numC, twoM, show m = 0 by omega] at hc1
    have hnumC_pos : 0 < numC := Nat.lt_of_le_of_lt (Nat.zero_le _) hc1
    have hq_dec (u1 u2 : ℕ) (h : u1 * numC + c1.val = u2 * numC + c2.val) : u1 = u2 ∧ c1.val = c2.val := by
      have hd := congrArg (· / numC) h; have hm := congrArg (· % numC) h
      rw [Nat.mul_comm _ numC, Nat.mul_add_div hnumC_pos, Nat.div_eq_of_lt hc1, Nat.add_zero,
          Nat.mul_comm _ numC, Nat.mul_add_div hnumC_pos, Nat.div_eq_of_lt hc2, Nat.add_zero] at hd
      rw [Nat.mul_comm _ numC, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1,
          Nat.mul_comm _ numC, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2] at hm
      exact ⟨hd, hm⟩
    have hz_dec (a1 a2 : ℕ) (ha1 : a1 < twoM1) (ha2 : a2 < twoM1)
        (h : c1.val * twoM1 + a1 = c2.val * twoM1 + a2) : c1.val = c2.val ∧ a1 = a2 := by
      have hpos : 0 < twoM1 := by omega
      have hd := congrArg (· / twoM1) h; have hm := congrArg (· % twoM1) h
      rw [Nat.mul_comm _ twoM1, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha1, Nat.add_zero,
          Nat.mul_comm _ twoM1, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha2, Nat.add_zero] at hd
      rw [Nat.mul_comm _ twoM1, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1,
          Nat.mul_comm _ twoM1, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2] at hm
      exact ⟨hd, hm⟩
    have ho_dec (a1 a2 : ℕ) (ha1 : a1 < twoM) (ha2 : a2 < twoM)
        (h : c1.val * twoM + a1 = c2.val * twoM + a2) : c1.val = c2.val ∧ a1 = a2 := by
      have hpos : 0 < twoM := by dsimp [twoM]; omega
      have hd := congrArg (· / twoM) h; have hm := congrArg (· % twoM) h
      rw [Nat.mul_comm _ twoM, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha1, Nat.add_zero,
          Nat.mul_comm _ twoM, Nat.mul_add_div hpos, Nat.div_eq_of_lt ha2, Nat.add_zero] at hd
      rw [Nat.mul_comm _ twoM, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1,
          Nat.mul_comm _ twoM, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2] at hm
      exact ⟨hd, hm⟩
    have hq_bd (u : ℕ) (hu : u < fourM) (c : Fin numC) : qCopyBase + (u * numC + c.val) < zeroBase := by
      have hmul : (u + 1) * numC ≤ fourM * numC := Nat.mul_le_mul_right numC hu
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hz_bd (c : Fin numC) (r' : ℕ) (hr' : r' < twoM1) : zeroBase + (c.val * twoM1 + r') < oneBase := by
      have hmul : (c.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 c.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have ho_bd (c : Fin numC) (r' : ℕ) (hr' : r' < twoM) : oneBase + (c.val * twoM + r') < contribBase := by
      have hmul : (c.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM c.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hj1_lt : c1.val % twoM % m < m := Nat.mod_lt _ hm_pos
    have hj2_lt : c2.val % twoM % m < m := Nat.mod_lt _ hm_pos
    have hsb1 := hslot_bd (c1.val % twoM / m)
    have hsb2 := hslot_bd (c2.val % twoM / m)
    -- Classify every (c, r) cleanly into its band [qCopy / zero / one / contrib / conjScr]!
    let bandOf (c : Fin numC) (r : Fin W_conj) : ℕ :=
      if r.val < twoM1 then
        if ¬ (c.val / twoM < c.val % twoM % m) then
          if r.val = twoM then 0
          else if r.val < m then
            if c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val) then 0 else 2
          else
            if c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m) then 0 else 2
        else 1
      else if r.val = twoM1 then 3 else 4
    have hband (c : Fin numC) (r : Fin W_conj) :
        (bandOf c r = 0 → qCopyBase ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < zeroBase) ∧
        (bandOf c r = 1 → zeroBase ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < oneBase) ∧
        (bandOf c r = 2 → oneBase ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < contribBase) ∧
        (bandOf c r = 3 → contribBase ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < conjScrBase) ∧
        (bandOf c r = 4 → conjScrBase ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < W_raw) := by
      have hc := c.isLt; have hr := r.isLt
      have hj_lt : c.val % twoM % m < m := Nat.mod_lt _ hm_pos
      have hsb := hslot_bd (c.val % twoM / m)
      dsimp only [bandOf, conjAddr]
      by_cases h1 : r.val < twoM1
      · simp only [if_pos h1]
        by_cases h2 : ¬ (c.val / twoM < c.val % twoM % m)
        · simp only [if_pos h2]
          by_cases h3 : r.val = twoM
          · simp only [if_pos h3]
            have := hq_bd (c.val % twoM % m * 4 + slotFn (c.val % twoM / m)) (by dsimp [fourM]; omega) c
            exact ⟨fun _ => ⟨by omega, this⟩, by omega, by omega, by omega, by omega⟩
          · simp only [if_neg h3]
            by_cases h4 : r.val < m
            · simp only [if_pos h4]
              by_cases h5 : c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val)
              · simp only [if_pos h5]
                have := hq_bd (r.val * 4 + 1) (by dsimp [fourM]; omega) c
                exact ⟨fun _ => ⟨by omega, this⟩, by omega, by omega, by omega, by omega⟩
              · simp only [if_neg h5]
                have := ho_bd c r.val (by dsimp [twoM]; omega)
                exact ⟨by omega, by omega, fun _ => ⟨by omega, this⟩, by omega, by omega⟩
            · simp only [if_neg h4]
              by_cases h6 : c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m)
              · simp only [if_pos h6]
                have := hq_bd ((r.val - m) * 4 + 3) (by dsimp [fourM, twoM, twoM1] at *; omega) c
                exact ⟨fun _ => ⟨by omega, this⟩, by omega, by omega, by omega, by omega⟩
              · simp only [if_neg h6]
                have := ho_bd c r.val (by dsimp [twoM, twoM1] at *; omega)
                exact ⟨by omega, by omega, fun _ => ⟨by omega, this⟩, by omega, by omega⟩
        · simp only [if_neg h2]
          have := hz_bd c r.val h1
          exact ⟨by omega, fun _ => ⟨by omega, this⟩, by omega, by omega, by omega⟩
      · simp only [if_neg h1]
        by_cases h7 : r.val = twoM1
        · simp only [if_pos h7]
          exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, by omega⟩
        · simp only [if_neg h7]
          have hmul : (c.val + 1) * conjScr ≤ numC * conjScr := Nat.mul_le_mul_right conjScr hc
          rw [Nat.add_mul, Nat.one_mul] at hmul
          exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
    have hband_lt (c : Fin numC) (r : Fin W_conj) : bandOf c r ≤ 4 := by dsimp [bandOf]; split_ifs <;> omega
    have hband_eq : bandOf c1 r1 = bandOf c2 r2 := by
      have hb1 := hband c1 r1; have hb2 := hband c2 r2
      have h1 := hband_lt c1 r1; have h2 := hband_lt c2 r2
      interval_cases (bandOf c1 r1) <;> interval_cases (bandOf c2 r2) <;>
        simp only [true_implies] at hb1 hb2 <;> try rfl
      all_goals omega
    have h1 := hband_lt c1 r1
    generalize hbv : bandOf c1 r1 = bv at h1 hband_eq
    have hbv2 : bandOf c2 r2 = bv := hband_eq.symm
    interval_cases bv
    · -- Band 0: both in `qCopyBase`
      have h0 (c : Fin numC) (r : Fin W_conj) (hb : bandOf c r = 0) :
          ∃ u, conjAddr c.val r.val = qCopyBase + (u * numC + c.val) ∧
            ((r.val = twoM ∧ u = c.val % twoM % m * 4 + slotFn (c.val % twoM / m)) ∨
             (r.val < m ∧ c.val % twoM % m < r.val ∧ u = r.val * 4 + 1) ∨
             (m ≤ r.val ∧ r.val < twoM ∧ c.val % twoM % m < r.val - m ∧ u = (r.val - m) * 4 + 3)) := by
        dsimp only [bandOf] at hb; dsimp only [conjAddr]
        by_cases g1 : r.val < twoM1
        · simp only [if_pos g1] at hb ⊢
          by_cases g2 : ¬ (c.val / twoM < c.val % twoM % m)
          · simp only [if_pos g2] at hb ⊢
            by_cases g3 : r.val = twoM
            · simp only [if_pos g3] at hb ⊢
              exact ⟨_, rfl, Or.inl ⟨g3, rfl⟩⟩
            · simp only [if_neg g3] at hb ⊢
              by_cases g4 : r.val < m
              · simp only [if_pos g4] at hb ⊢
                by_cases g5 : c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val)
                · simp only [if_pos g5] at hb ⊢
                  exact ⟨_, rfl, Or.inr (Or.inl ⟨g4, g5.1, rfl⟩)⟩
                · simp only [if_neg g5] at hb; omega
              · simp only [if_neg g4] at hb ⊢
                by_cases g6 : c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m)
                · simp only [if_pos g6] at hb ⊢
                  exact ⟨_, rfl, Or.inr (Or.inr ⟨by omega, by dsimp [twoM, twoM1] at *; omega, g6.1, rfl⟩)⟩
                · simp only [if_neg g6] at hb; omega
          · simp only [if_neg g2] at hb; omega
        · simp only [if_neg g1] at hb; split_ifs at hb <;> omega
      obtain ⟨u1, hu1, hc_case1⟩ := h0 c1 r1 hbv
      obtain ⟨u2, hu2, hc_case2⟩ := h0 c2 r2 hbv2
      rw [hu1, hu2] at heq
      obtain ⟨hu_eq, hc_eq⟩ := hq_dec u1 u2 (by omega)
      refine ⟨Fin.ext hc_eq, Fin.ext ?_⟩
      rcases hc_case1 with ⟨hr1', hu1'⟩ | ⟨hr1', hlt1, hu1'⟩ | ⟨hge1, hr1', hlt1, hu1'⟩ <;>
        rcases hc_case2 with ⟨hr2', hu2'⟩ | ⟨hr2', hlt2, hu2'⟩ | ⟨hge2, hr2', hlt2, hu2'⟩
      · omega
      · omega
      · rw [hc_eq] at hu1'; omega
      · omega
      · omega
      · omega
      · rw [hc_eq] at hlt1; omega
      · omega
      · omega
    · -- Band 1: both in `zeroBase`
      have h1_eq (c : Fin numC) (r : Fin W_conj) (hb : bandOf c r = 1) :
          r.val < twoM1 ∧ conjAddr c.val r.val = zeroBase + (c.val * twoM1 + r.val) := by
        dsimp only [bandOf] at hb; dsimp only [conjAddr]
        by_cases g1 : r.val < twoM1
        · simp only [ite_eq_left g1] at hb ⊢
          by_cases g2 : ¬ (c.val / twoM < c.val % twoM % m)
          · simp only [ite_eq_left g2] at hb; split_ifs at hb <;> omega
          · simp only [ite_eq_right g2] at hb ⊢; exact ⟨g1, trivial⟩
        · simp only [ite_eq_right g1] at hb; split_ifs at hb <;> omega
      obtain ⟨ha1, he1⟩ := h1_eq c1 r1 hbv
      obtain ⟨ha2, he2⟩ := h1_eq c2 r2 hbv2
      rw [he1, he2] at heq
      obtain ⟨hc_eq, hr_eq⟩ := hz_dec r1.val r2.val ha1 ha2 (by omega)
      exact ⟨Fin.ext hc_eq, Fin.ext hr_eq⟩
    · -- Band 2: both in `oneBase`
      have h2_eq (c : Fin numC) (r : Fin W_conj) (hb : bandOf c r = 2) :
          r.val < twoM ∧ conjAddr c.val r.val = oneBase + (c.val * twoM + r.val) := by
        dsimp only [bandOf] at hb; dsimp only [conjAddr]
        by_cases g1 : r.val < twoM1
        · simp only [ite_eq_left g1] at hb ⊢
          by_cases g2 : ¬ (c.val / twoM < c.val % twoM % m)
          · simp only [ite_eq_left g2] at hb ⊢
            by_cases g3 : r.val = twoM
            · simp only [ite_eq_left g3] at hb; omega
            · simp only [ite_eq_right g3] at hb ⊢
              by_cases g4 : r.val < m
              · simp only [ite_eq_left g4] at hb ⊢
                by_cases g5 : c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val)
                · simp only [ite_eq_left g5] at hb; omega
                · simp only [ite_eq_right g5] at hb ⊢; exact ⟨by dsimp [twoM]; omega, trivial⟩
              · simp only [ite_eq_right g4] at hb ⊢
                by_cases g6 : c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m)
                · simp only [ite_eq_left g6] at hb; omega
                · simp only [ite_eq_right g6] at hb ⊢; exact ⟨by dsimp [twoM, twoM1] at *; omega, trivial⟩
          · simp only [ite_eq_right g2] at hb; omega
        · simp only [ite_eq_right g1] at hb; split_ifs at hb <;> omega
      obtain ⟨ha1, he1⟩ := h2_eq c1 r1 hbv
      obtain ⟨ha2, he2⟩ := h2_eq c2 r2 hbv2
      rw [he1, he2] at heq
      obtain ⟨hc_eq, hr_eq⟩ := ho_dec r1.val r2.val ha1 ha2 (by omega)
      exact ⟨Fin.ext hc_eq, Fin.ext hr_eq⟩
    · -- Band 3: both in `contribBase`
      have h3_eq (c : Fin numC) (r : Fin W_conj) (hb : bandOf c r = 3) :
          r.val = twoM1 ∧ conjAddr c.val r.val = contribBase + c.val := by
        dsimp only [bandOf] at hb; dsimp only [conjAddr]
        by_cases g1 : r.val < twoM1
        · simp only [ite_eq_left g1] at hb; split_ifs at hb <;> omega
        · simp only [ite_eq_right g1] at hb ⊢
          by_cases g7 : r.val = twoM1
          · simp only [ite_eq_left g7] at hb ⊢; exact ⟨g7, trivial⟩
          · simp only [ite_eq_right g7] at hb; omega
      obtain ⟨ha1, he1⟩ := h3_eq c1 r1 hbv
      obtain ⟨ha2, he2⟩ := h3_eq c2 r2 hbv2
      rw [he1, he2] at heq
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · -- Band 4: both in `conjScrBase`
      have h4_eq (c : Fin numC) (r : Fin W_conj) (hb : bandOf c r = 4) :
          twoM1 + 1 ≤ r.val ∧ conjAddr c.val r.val = conjScrBase + (c.val * conjScr + (r.val - (twoM1 + 1))) := by
        dsimp only [bandOf] at hb; dsimp only [conjAddr]
        by_cases g1 : r.val < twoM1
        · simp only [ite_eq_left g1] at hb; split_ifs at hb <;> omega
        · simp only [ite_eq_right g1] at hb ⊢
          by_cases g7 : r.val = twoM1
          · simp only [ite_eq_left g7] at hb; omega
          · simp only [ite_eq_right g7] at hb ⊢; exact ⟨by omega, trivial⟩
      obtain ⟨ha1, he1⟩ := h4_eq c1 r1 hbv
      obtain ⟨ha2, he2⟩ := h4_eq c2 r2 hbv2
      rw [he1, he2] at heq
      have hc_eq : c1.val = c2.val := by
        by_contra hne
        by_cases hlt : c1.val < c2.val
        · have := Nat.mul_le_mul_right conjScr (show c1.val + 1 ≤ c2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have := Nat.mul_le_mul_right conjScr (show c2.val + 1 ≤ c1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hc_eq] at heq
      exact ⟨Fin.ext hc_eq, Fin.ext (by omega)⟩
  let eConj (c : Fin numC) : Fin W_conj ↪ Fin W_raw :=
    ⟨fun r => ⟨conjAddr c.val r.val, hconj_lt c r⟩,
      fun a b h => (hconj_inj_all c c a b (congrArg Fin.val h)).2⟩
  have heConj_disj : ∀ c1 c2 : Fin numC, c1 ≠ c2 → ∀ a b, eConj c1 a ≠ eConj c2 b :=
    fun c1 c2 hne a b h => hne (hconj_inj_all c1 c2 a b (congrArg Fin.val h)).1
  let conjPortQ (c r : Query) : Query :=
    let b := divQ c twoM_Q
    let tIdx := modQ c twoM_Q
    let set := divQ tIdx m_Q
    let j := modQ tIdx m_Q
    let bLtJ := lessQuery b j
    chooseLtQ r twoM1_Q
      (chooseEqQ bLtJ (smallQuery 0)
        (chooseEqQ r twoM_Q
          (let slot := chooseEqQ set (smallQuery 1) (smallQuery 3) (smallQuery 2)
           let u := addQ (mulQ j (smallQuery 4)) slot
           addQ dataW_Q (addQ (mulQ u numC_Q) c))
          (chooseLtQ r m_Q
            (chooseLtQ j r
              (chooseLtQ b r
                (addQ oneBase_Q (addQ (mulQ c twoM_Q) r))
                (addQ dataW_Q (addQ (mulQ (addQ (mulQ r (smallQuery 4)) (smallQuery 1)) numC_Q) c)))
              (addQ oneBase_Q (addQ (mulQ c twoM_Q) r)))
            (let l := subQ r m_Q
             chooseLtQ j l
               (chooseLtQ b l
                 (addQ oneBase_Q (addQ (mulQ c twoM_Q) r))
                 (addQ dataW_Q (addQ (mulQ (addQ (mulQ l (smallQuery 4)) (smallQuery 3)) numC_Q) c)))
               (addQ oneBase_Q (addQ (mulQ c twoM_Q) r)))))
        (addQ zeroBase_Q (addQ (mulQ c twoM1_Q) r)))
      (chooseEqQ r twoM1_Q
        (addQ contribBase_Q c)
        (addQ conjScrBase_Q (addQ (mulQ c conjScr_Q) (subQ r (addQ twoM1_Q (smallQuery 1))))))
  obtain ⟨hRepConj_read, hRepConj_deg⟩ := replicateCircuit_read_of_read numC_Q (emitConjunction twoM1_Q) W_raw_Q
    conjPortQ t conjAddr pConj eConj heConj_disj hConj_read (hQ_numC 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [conjPortQ, chooseLtQ_eval, chooseEqQ_eval, lessQuery_eval, addQ_eval, subQ_eval,
        mulQ_eval, divQ_eval, modQ_eval, smallQuery_eval, hQ_m, hQ_2m, hQ_2m1, hQ_dataW, hQ_numC,
        hQ_zeroBase, hQ_oneBase, hQ_contribBase, hQ_conjScrBase, hQ_conjScr, conjAddr, qCopyBase, slotFn]
      by_cases h1 : jQ'.eval t i < twoM1
      · simp only [h1, ↓reduceIte]
        by_cases h2 : sQ'.eval t i / twoM < sQ'.eval t i % twoM % m
        · simp [h2]
        · simp only [h2, decide_false, Bool.toNat_false, ↓reduceIte, not_false_eq_true]
          by_cases h3 : jQ'.eval t i = twoM
          · simp [h3]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : jQ'.eval t i < m
            · simp only [h4, ↓reduceIte]
              by_cases h5 : sQ'.eval t i % twoM % m < jQ'.eval t i <;>
                by_cases h6 : sQ'.eval t i / twoM < jQ'.eval t i <;> simp [h5, h6]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : sQ'.eval t i % twoM % m < jQ'.eval t i - m <;>
                by_cases h6 : sQ'.eval t i / twoM < jQ'.eval t i - m <;> simp [h5, h6]
      · simp only [h1, ↓reduceIte])
    (fun _ _ => rfl)
  -- Stage 4: `repPar`
  let parAddr (b j : ℕ) : ℕ :=
    if j < twoM then contribBase + (b * twoM + j) else fourM + b
  have hpar_lt (b : Fin m) (j : Fin twoM1) : parAddr b.val j.val < W_raw := by
    dsimp [parAddr]; split_ifs with h1
    · have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · omega
  let ePar (b : Fin m) : Fin twoM1 ↪ Fin W_raw :=
    ⟨fun j => ⟨parAddr b.val j.val, hpar_lt b j⟩, by
      intro x y hxy; have h := congrArg Fin.val hxy; dsimp [parAddr] at h
      have hx := x.isLt; have hy := y.isLt
      have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have hePar_disj : ∀ b1 b2 : Fin m, b1 ≠ b2 → ∀ x y, ePar b1 x ≠ ePar b2 y := by
    intro b1 b2 hne x y hxy
    have h := congrArg Fin.val hxy; dsimp [ePar, parAddr] at h
    have hb_ne : b1.val ≠ b2.val := fun e => hne (Fin.ext e)
    have h1 := b1.isLt; have h2 := b2.isLt
    split_ifs at h
    · by_cases hlt : b1.val < b2.val
      · have := Nat.mul_le_mul_right twoM (show b1.val + 1 ≤ b2.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right twoM (show b2.val + 1 ≤ b1.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have := Nat.mul_le_mul_right twoM h1; rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right twoM h2; rw [Nat.succ_mul] at this; omega
    · omega
  let parPortQ (b j : Query) : Query :=
    chooseLtQ j twoM_Q (addQ contribBase_Q (addQ (mulQ b twoM_Q) j)) (addQ fourM_Q b)
  obtain ⟨hRepPar_read, hRepPar_deg⟩ := replicateCircuit_read_of_read m_Q
    (emitParityFanin twoM1_Q twoM_Q (smallQuery 0) twoM_Q) W_raw_Q parPortQ t parAddr pPar ePar hePar_disj
    hPar_read (hQ_m 0) (hQ_W 0)
    (fun sQ' jQ' i _ => by
      simp only [parPortQ, chooseLtQ_eval, addQ_eval, mulQ_eval, hQ_2m, hQ_contribBase, hQ_4m, parAddr])
    (fun _ _ => rfl)
  -- Assemble full raw circuit and compile with `MainUniform.compileStep`
  let pRepConj := repProgram eConj heConj_disj pConj
  let pRepPar := repProgram ePar hePar_disj pPar
  let pPrep := [lQF] ++ (pMX ++ pRepConj)
  let pUnprep := pRepConj ++ (pMX ++ [lQF])
  let pRaw := pPrep ++ (pRepPar ++ pUnprep)
  have hPrep_read :
      read ((serialGen (emitRangeFanout W_raw_Q fourM_Q id (fun u => addQ dataW_Q (mulQ u numC_Q)) (fun _ => numC_Q))
        (serialGen (emitMaskX W_raw_Q maskActQ)
          (replicateCircuit numC_Q (emitConjunction twoM1_Q) W_raw_Q conjPortQ))).output t).toList =
      some ⟨W_raw, pPrep⟩ :=
    serialGen_read _ _ t W_raw _ _ hQF_read (serialGen_read _ _ t W_raw _ _ hMX_read hRepConj_read)
  have hUnprep_read :
      read ((serialGen (replicateCircuit numC_Q (emitConjunction twoM1_Q) W_raw_Q conjPortQ)
        (serialGen (emitMaskX W_raw_Q maskActQ)
          (emitRangeFanout W_raw_Q fourM_Q id (fun u => addQ dataW_Q (mulQ u numC_Q)) (fun _ => numC_Q)))).output t).toList =
      some ⟨W_raw, pUnprep⟩ :=
    serialGen_read _ _ t W_raw _ _ hRepConj_read (serialGen_read _ _ t W_raw _ _ hMX_read hQF_read)
  have hRaw_read : read ((serialGen _ (serialGen _ _)).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hPrep_read (serialGen_read _ _ t W_raw _ _ hRepPar_read hUnprep_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have d1 : depth pRepConj = depth pConj := repProgram_depth eConj heConj_disj pConj
    have d2 : depth pRepPar = depth pPar := repProgram_depth ePar hePar_disj pPar
    have hsum : depth pRaw = 2 * depth pConj + 13 := by
      simp only [pRaw, pPrep, pUnprep, depth, List.length_append, List.length_singleton]
      have a1 : pMX.length = 4 := hMX_dep
      have a2 : pRepConj.length = pConj.length := d1
      have a3 : pRepPar.length = 3 := d2.trans hPar_dep
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, hq_deg, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitWinnersToBits mQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitWinnersToBits, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitWinnersToBits mQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ winnersToBitsWord m) by
    rw [hRaw_act, cleanPrefix_trans]
  clear hq_act hq_deg hq_dep hq_read' hq_read fitsFin q W
    hRaw_dep hRaw_read hUnprep_read hPrep_read
    hRepPar_deg hRepPar_read parPortQ hRepConj_deg hRepConj_read conjPortQ
    hMX_deg hMX_dep hMX_read maskActQ hQF_deg hQF_read
    hQ_W hQ_conjScrBase hQ_contribBase hQ_oneBase hQ_zeroBase
    hQ_oneLen hQ_zeroLen hQ_qCopyLen hQ_conjScr hQ_numC hQ_dataW hQ_4m hQ_2m1 hQ_2m hQ_m
    W_raw_Q conjScrBase_Q contribBase_Q oneBase_Q zeroBase_Q
    oneLen_Q zeroLen_Q qCopyLen_Q conjScr_Q
  -- Define involutive bit-maps for `qFan`, `maskX`, `repConj`, `repPar`
  let fQF (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : ∃ u : Fin fourM, qCopyBase + u.val * numC ≤ q.val ∧ q.val < qCopyBase + u.val * numC + numC then
      xor (y q) (y ⟨h.choose.val, by have := h.choose.isLt; omega⟩)
    else y q
  let fMX := maskFlipWord flipMask
  let fConj (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : contribBase ≤ q.val ∧ q.val < conjScrBase then
      let c : Fin numC := ⟨q.val - contribBase, by dsimp [conjScrBase] at h; omega⟩
      xor (y q) (decide (∀ r : Fin twoM1, y (eConj c ⟨r.val, by omega⟩) = true))
    else y q
  let fPar (y : Fin W_raw → Bool) : Fin W_raw → Bool := fun q =>
    if h : fourM ≤ q.val ∧ q.val < dataW then
      let b : Fin m := ⟨q.val - fourM, by dsimp [dataW] at h; omega⟩
      let par := (List.finRange twoM).foldl (fun acc t =>
        xor acc (y ⟨contribBase + (b.val * twoM + t.val), by
          have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) false
      xor (y q) par
    else y q
  -- Establish `run pRepConj` and `run pRepPar`
  have hrun_repConj (ξ : Ket (Fin W_raw))
      (hcl : ∀ y : Fin W_raw → Bool, (∃ c : Fin numC, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c j) = true) → ξ y = 0) :
      run pRepConj ξ = ξ ∘ fConj := by
    rw [run_repProgram_eq_seq]
    have hrec : ∀ (cs : List (Fin numC)), cs.Nodup →
        ∀ χ : Ket (Fin W_raw),
          (∀ y : Fin W_raw → Bool, (∃ c ∈ cs, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c j) = true) → χ y = 0) →
          run (cs.flatMap fun c => pConj.map (Layer.rename (eConj c))) χ =
            fun y => χ (fun q =>
              if h : ∃ c ∈ cs, contribBase + c.val = q.val then
                xor (y q) (decide (∀ r : Fin twoM1, y (eConj h.choose ⟨r.val, by omega⟩) = true))
              else y q) := by
      intro cs hnd
      induction cs with
      | nil => intro χ _; funext y; simp [run_nil]
      | cons c rest ih =>
        obtain ⟨hc_not, hrest⟩ := List.nodup_cons.mp hnd
        intro χ hcl'
        rw [List.flatMap_cons, run_append]
        have hc_act : run (pConj.map (Layer.rename (eConj c))) χ =
            χ ∘ placedInvolutive fitsConj (eConj c) (conjunctionWord twoM1) :=
          placed_cleanPrefix_perm fitsConj (eConj c) pConj (conjunctionWord twoM1) hConj_act χ
            (fun y ⟨j, hj, hyt⟩ => hcl' y ⟨c, List.mem_cons_self, j, hj, hyt⟩)
        rw [hc_act]
        have hcl_rest : ∀ y : Fin W_raw → Bool,
            (∃ c' ∈ rest, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c' j) = true) →
            (χ ∘ placedInvolutive fitsConj (eConj c) (conjunctionWord twoM1)) y = 0 := by
          intro y ⟨c', hc', j, hj, hyt⟩
          apply hcl' _ ⟨c', List.mem_cons_of_mem _ hc', j, hj, ?_⟩
          have hout : eConj c' j ∉ Set.range (eConj c) := by
            rintro ⟨j', hj'⟩; exact heConj_disj c c' (fun h => hc_not (h ▸ hc')) j' j hj'
          rw [placedInvolutive_outside fitsConj (eConj c) _ y _ hout, hyt]
        rw [ih hrest _ hcl_rest]
        funext y; dsimp only [Function.comp_apply]; apply congrArg χ; funext q
        let inner (q' : Fin W_raw) : Bool :=
          if h : ∃ c' ∈ rest, contribBase + c'.val = q'.val then
            xor (y q') (decide (∀ r : Fin twoM1, y (eConj h.choose ⟨r.val, by omega⟩) = true))
          else y q'
        change placedInvolutive fitsConj (eConj c) (conjunctionWord twoM1) inner q = _
        have hinner_at_c (j : Fin W_conj) : inner (eConj c j) = y (eConj c j) := by
          have hno : ¬ ∃ c' ∈ rest, contribBase + c'.val = (eConj c j).val := by
            rintro ⟨c', hc', heq⟩
            have he2 : eConj c' ⟨twoM1, by omega⟩ = eConj c j := Fin.ext (by
              dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact heq)
            exact heConj_disj c c' (fun h => hc_not (h ▸ hc')) j ⟨twoM1, by omega⟩ he2.symm
          exact dite_eq_right hno
        by_cases hqc : contribBase + c.val = q.val
        · have heq_q : eConj c ⟨twoM1, by omega⟩ = q := Fin.ext (by
            dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact hqc)
          have hno_rest : ¬ ∃ c' ∈ rest, contribBase + c'.val = q.val := by
            rintro ⟨c', hc', heq⟩; have hc_eq : c' = c := Fin.ext (by omega); exact hc_not (hc_eq ▸ hc')
          have hex : ∃ c' ∈ c :: rest, contribBase + c'.val = q.val := ⟨c, List.mem_cons_self, hqc⟩
          have hch : hex.choose = c := by
            rcases List.mem_cons.mp hex.choose_spec.1 with h | h
            · exact h
            · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
          rw [← heq_q, placedInvolutive_at_data fitsConj (eConj c) _ inner ⟨twoM1, by omega⟩, heq_q]
          dsimp only [conjunctionWord]
          rw [ite_eq_left rfl, heq_q, show inner q = y q from dite_eq_right hno_rest, dite_eq_left hex, hch]
          apply congrArg (xor (y q))
          exact decide_eq_decide.mpr (forall_congr' fun r => by rw [hinner_at_c ⟨r.val, by omega⟩])
        · have hout_c : placedInvolutive fitsConj (eConj c) (conjunctionWord twoM1) inner q = inner q := by
            by_cases hmem : ∃ j : Fin (twoM1 + 1), eConj c ⟨j.val, j.isLt.trans_le fitsConj⟩ = q
            · obtain ⟨j, rfl⟩ := hmem
              by_cases hj : j.val = twoM1
              · exfalso; apply hqc; dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_left hj]
              · rw [placedInvolutive_at_data fitsConj (eConj c) _ inner j]
                dsimp [conjunctionWord]; rw [ite_eq_right hj]
            · dsimp only [placedInvolutive]; rw [dite_eq_right hmem]
          rw [hout_c]
          by_cases hrest_ex : ∃ c' ∈ rest, contribBase + c'.val = q.val
          · have hex : ∃ c' ∈ c :: rest, contribBase + c'.val = q.val := by
              obtain ⟨c', hc', h⟩ := hrest_ex; exact ⟨c', List.mem_cons_of_mem _ hc', h⟩
            have hch : hex.choose = hrest_ex.choose :=
              Fin.ext (by have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2; omega)
            dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex, hch]
          · have hno : ¬ ∃ c' ∈ c :: rest, contribBase + c'.val = q.val := by
              rintro ⟨c', hc', h⟩
              rcases List.mem_cons.mp hc' with rfl | hc'
              · exact hqc h
              · exact hrest_ex ⟨c', hc', h⟩
            dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
    rw [hrec (List.finRange numC) (List.nodup_finRange numC) ξ
      (fun y ⟨c, _, j, hj, hyt⟩ => hcl y ⟨c, j, hj, hyt⟩)]
    funext y; apply congrArg ξ; funext q
    by_cases hq : contribBase ≤ q.val ∧ q.val < conjScrBase
    · let c0 : Fin numC := ⟨q.val - contribBase, by dsimp [conjScrBase] at hq; omega⟩
      have hex : ∃ c ∈ List.finRange numC, contribBase + c.val = q.val := ⟨c0, List.mem_finRange c0, by dsimp [c0]; omega⟩
      have hch : hex.choose = c0 := Fin.ext (by have := hex.choose_spec.2; dsimp [c0]; omega)
      dsimp only [fConj]; rw [dite_eq_left hex, dite_eq_left hq, hch]
    · have hno : ¬ ∃ c ∈ List.finRange numC, contribBase + c.val = q.val := by
        rintro ⟨c, _, heq⟩; have := c.isLt; omega
      dsimp only [fConj]; rw [dite_eq_right hno, dite_eq_right hq]
  have hrun_repPar (ξ : Ket (Fin W_raw)) : run pRepPar ξ = ξ ∘ fPar := by
    rw [run_repProgram_eq_seq]
    let fParLocal (y : Fin twoM1 → Bool) : Fin twoM1 → Bool :=
      Function.update y ⟨twoM, Nat.lt_succ_self twoM⟩
        (xor (y ⟨twoM, Nat.lt_succ_self twoM⟩)
          ((List.finRange twoM).foldl (fun acc j => xor acc (y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) false))
    have hpPar_cp (φ0 : Ket (Fin twoM1)) :
        run pPar (cleanPrefix (le_refl twoM1) φ0) = cleanPrefix (le_refl twoM1) (φ0 ∘ fParLocal) := by
      have hcp (χ : Ket (Fin twoM1)) : cleanPrefix (le_refl twoM1) χ = χ := by
        funext y; simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply]
        rw [ite_eq_left (fun j : Fin (twoM1 - twoM1) => by have := j.isLt; omega)]
        exact congrArg χ (funext fun j => congrArg y (Fin.ext rfl))
      rw [hcp, hcp, hPar_act]
      funext y; exact congrArg φ0 (by
        funext j; dsimp [fParLocal]
        by_cases hj : j = ⟨twoM, Nat.lt_succ_self twoM⟩
        · subst hj; rw [Function.update_self, Function.update_self]; simp only [Nat.zero_add]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj])
    have hrec : ∀ (bs : List (Fin m)), bs.Nodup →
        ∀ χ : Ket (Fin W_raw),
          run (bs.flatMap fun b => pPar.map (Layer.rename (ePar b))) χ =
            fun y => χ (fun q =>
              if h : ∃ b ∈ bs, fourM + b.val = q.val then
                let b := h.choose
                let par := (List.finRange twoM).foldl (fun acc t =>
                  xor acc (y ⟨contribBase + (b.val * twoM + t.val), by
                    have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
                    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) false
                xor (y q) par
              else y q) := by
      intro bs hnd
      induction bs with
      | nil => intro χ; funext y; simp [run_nil]
      | cons b rest ih =>
        obtain ⟨hb_not, hrest⟩ := List.nodup_cons.mp hnd
        intro χ
        rw [List.flatMap_cons, run_append,
          placed_cleanPrefix_perm (le_refl twoM1) (ePar b) pPar fParLocal hpPar_cp χ (fun _ ⟨j, hj, _⟩ => by omega),
          ih hrest]
        funext y; dsimp only [Function.comp_apply]; apply congrArg χ; funext q
        let inner (q' : Fin W_raw) : Bool :=
          if h : ∃ b' ∈ rest, fourM + b'.val = q'.val then
            let b' := h.choose
            let par := (List.finRange twoM).foldl (fun acc t =>
              xor acc (y ⟨contribBase + (b'.val * twoM + t.val), by
                have hmul : (b'.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b'.isLt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) false
            xor (y q') par
          else y q'
        change placedInvolutive (le_refl twoM1) (ePar b) fParLocal inner q = _
        have hinner_at_b (j : Fin twoM1) : inner (ePar b j) = y (ePar b j) := by
          have hno : ¬ ∃ b' ∈ rest, fourM + b'.val = (ePar b j).val := by
            rintro ⟨b', hb', heq⟩
            have he2 : ePar b' ⟨twoM, Nat.lt_succ_self twoM⟩ = ePar b j := Fin.ext (by
              dsimp [ePar, parAddr]; rw [ite_eq_right (by omega)]; exact heq)
            exact hePar_disj b b' (fun h => hb_not (h ▸ hb')) j ⟨twoM, Nat.lt_succ_self twoM⟩ he2.symm
          exact dite_eq_right hno
        by_cases hqb : fourM + b.val = q.val
        · have heq_q : ePar b ⟨twoM, Nat.lt_succ_self twoM⟩ = q := Fin.ext (by
            dsimp [ePar, parAddr]; rw [ite_eq_right (by omega)]; exact hqb)
          have hno_rest : ¬ ∃ b' ∈ rest, fourM + b'.val = q.val := by
            rintro ⟨b', hb', heq⟩; have hb_eq : b' = b := Fin.ext (by omega); exact hb_not (hb_eq ▸ hb')
          have hex : ∃ b' ∈ b :: rest, fourM + b'.val = q.val := ⟨b, List.mem_cons_self, hqb⟩
          have hch : hex.choose = b := by
            rcases List.mem_cons.mp hex.choose_spec.1 with h | h
            · exact h
            · exact (hno_rest ⟨hex.choose, h, hex.choose_spec.2⟩).elim
          rw [← heq_q, placedInvolutive_at_data (le_refl twoM1) (ePar b) fParLocal inner ⟨twoM, Nat.lt_succ_self twoM⟩, heq_q]
          dsimp only [fParLocal]; rw [Function.update_self, heq_q, show inner q = y q from dite_eq_right hno_rest, dite_eq_left hex]
          apply congrArg (xor (y q))
          have hch_v : hex.choose.val = b.val := congrArg Fin.val hch
          have hstep : ∀ (ts : List (Fin twoM)) (init : Bool),
              ts.foldl (fun acc t => xor acc (inner (ePar b ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))) init =
              ts.foldl (fun acc t => xor acc (y ⟨contribBase + (hex.choose.val * twoM + t.val), by
                have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) init := by
            intro ts; induction ts with
            | nil => intro _; rfl
            | cons t' rest' iht =>
              intro init; simp only [List.foldl_cons]
              rw [hinner_at_b ⟨t'.val, Nat.lt_succ_of_lt t'.isLt⟩]
              have hfin_t : ePar b ⟨t'.val, Nat.lt_succ_of_lt t'.isLt⟩ =
                  ⟨contribBase + (hex.choose.val * twoM + t'.val), by
                    have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
                    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ := by
                apply Fin.ext; dsimp [ePar, parAddr]; rw [ite_eq_left t'.isLt, hch_v]
              rw [hfin_t]; exact iht _
          exact hstep (List.finRange twoM) false
        · have hout_b : placedInvolutive (le_refl twoM1) (ePar b) fParLocal inner q = inner q := by
            by_cases hmem : ∃ j : Fin twoM1, ePar b j = q
            · obtain ⟨j, rfl⟩ := hmem
              have hjne : j ≠ ⟨twoM, Nat.lt_succ_self twoM⟩ := fun h => by
                apply hqb; rw [h]; dsimp [ePar, parAddr]; rw [ite_eq_right (by omega)]
              rw [placedInvolutive_at_data (le_refl twoM1) (ePar b) fParLocal inner j]
              dsimp [fParLocal]; rw [Function.update_of_ne hjne]
            · dsimp only [placedInvolutive]; rw [dite_eq_right hmem]
          rw [hout_b]
          by_cases hrest_ex : ∃ b' ∈ rest, fourM + b'.val = q.val
          · have hex : ∃ b' ∈ b :: rest, fourM + b'.val = q.val := by
              obtain ⟨b', hb', h⟩ := hrest_ex; exact ⟨b', List.mem_cons_of_mem _ hb', h⟩
            have hch : hex.choose = hrest_ex.choose :=
              Fin.ext (by have h1 := hex.choose_spec.2; have h2 := hrest_ex.choose_spec.2; omega)
            dsimp only [inner]; rw [dite_eq_left hrest_ex, dite_eq_left hex]
            have hch_v : hex.choose.val = hrest_ex.choose.val := congrArg Fin.val hch
            apply congrArg (xor (y q))
            have hstep : ∀ (ts : List (Fin twoM)) (init : Bool),
                ts.foldl (fun acc t => xor acc (y ⟨contribBase + (hrest_ex.choose.val * twoM + t.val), by
                  have hmul : (hrest_ex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hrest_ex.choose.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) init =
                ts.foldl (fun acc t => xor acc (y ⟨contribBase + (hex.choose.val * twoM + t.val), by
                  have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) init := by
              intro ts; induction ts with
              | nil => intro _; rfl
              | cons t' rest' iht =>
                intro init; simp only [List.foldl_cons]
                rw [show y ⟨contribBase + (hrest_ex.choose.val * twoM + t'.val), by
                      have hmul : (hrest_ex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hrest_ex.choose.isLt
                      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
                    y ⟨contribBase + (hex.choose.val * twoM + t'.val), by
                      have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
                      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ from
                  congrArg y (Fin.ext (by dsimp; rw [hch_v]))]
                exact iht _
            exact hstep (List.finRange twoM) false
          · have hno : ¬ ∃ b' ∈ b :: rest, fourM + b'.val = q.val := by
              rintro ⟨b', hb', h⟩
              rcases List.mem_cons.mp hb' with rfl | hb'
              · exact hqb h
              · exact hrest_ex ⟨b', hb', h⟩
            dsimp only [inner]; rw [dite_eq_right hrest_ex, dite_eq_right hno]
    rw [hrec (List.finRange m) (List.nodup_finRange m) ξ]
    funext y; apply congrArg ξ; funext q
    by_cases hq : fourM ≤ q.val ∧ q.val < dataW
    · let b0 : Fin m := ⟨q.val - fourM, by dsimp [dataW] at hq; omega⟩
      have hex : ∃ b ∈ List.finRange m, fourM + b.val = q.val := ⟨b0, List.mem_finRange b0, by dsimp [b0]; omega⟩
      have hch_v : hex.choose.val = q.val - fourM := by have := hex.choose_spec.2; omega
      dsimp only [fPar]; rw [dite_eq_left hex, dite_eq_left hq]
      apply congrArg (xor (y q))
      have hstep : ∀ (ts : List (Fin twoM)) (init : Bool),
          ts.foldl (fun acc t => xor acc (y ⟨contribBase + (hex.choose.val * twoM + t.val), by
            have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) init =
          ts.foldl (fun acc t => xor acc (y ⟨contribBase + ((q.val - fourM) * twoM + t.val), by
            have hmul : (b0.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b0.isLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp [b0] at hmul; omega⟩)) init := by
        intro ts; induction ts with
        | nil => intro _; rfl
        | cons t' rest' iht =>
          intro init; simp only [List.foldl_cons]
          rw [show y ⟨contribBase + (hex.choose.val * twoM + t'.val), by
                have hmul : (hex.choose.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM hex.choose.isLt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
              y ⟨contribBase + ((q.val - fourM) * twoM + t'.val), by
                have hmul : (b0.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp [b0] at hmul; omega⟩ from
            congrArg y (Fin.ext (by dsimp; rw [hch_v]))]
          exact iht _
      exact hstep (List.finRange twoM) false
    · have hno : ¬ ∃ b ∈ List.finRange m, fourM + b.val = q.val := by
        rintro ⟨b, _, heq⟩; have := b.isLt; dsimp [dataW] at hq; omega
      dsimp only [fPar]; rw [dite_eq_right hno, dite_eq_right hq]
  -- Support disjointness and involutivity of `fQF`, `fMX`, `fConj`, `fPar`!
  have hfQF_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (qCopyBase ≤ q.val ∧ q.val < zeroBase)) : fQF y q = y q := by
    have hno : ¬ ∃ u : Fin fourM, qCopyBase + u.val * numC ≤ q.val ∧ q.val < qCopyBase + u.val * numC + numC := by
      rintro ⟨u, h1, h2⟩; have := hqFan_lt u.val u.isLt; omega
    exact dite_eq_right hno
  have hfMX_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq1 : ¬ (qCopyBase ≤ q.val ∧ q.val < zeroBase)) (hq2 : ¬ (oneBase ≤ q.val ∧ q.val < contribBase)) :
      fMX y q = y q := by
    dsimp [fMX, maskFlipWord, flipMask]; rw [ite_eq_right hq1, ite_eq_right hq2, Bool.xor_false]
  have hfConj_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (contribBase ≤ q.val ∧ q.val < conjScrBase)) : fConj y q = y q := dite_eq_right hq
  have hfPar_out (y : Fin W_raw → Bool) (q : Fin W_raw)
      (hq : ¬ (fourM ≤ q.val ∧ q.val < dataW)) : fPar y q = y q := dite_eq_right hq
  have hfConj_in_range (c : Fin numC) (r : Fin twoM1) :
      dataW ≤ (eConj c ⟨r.val, by omega⟩).val ∧ (eConj c ⟨r.val, by omega⟩).val < contribBase := by
    have hc := c.isLt; have hr := r.isLt
    have hm_pos : 0 < m := by by_contra h0; simp [numC, twoM, show m = 0 by omega] at hc
    have hj_lt : c.val % twoM % m < m := Nat.mod_lt _ hm_pos
    have hq_ok (u : ℕ) (hu : u < fourM) : qCopyBase + (u * numC + c.val) < zeroBase := by
      have hmul : (u + 1) * numC ≤ fourM * numC := Nat.mul_le_mul_right numC hu
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hz_ok (r' : ℕ) (hr' : r' < twoM1) : zeroBase + (c.val * twoM1 + r') < oneBase := by
      have hmul : (c.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 hc
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have ho_ok (r' : ℕ) (hr' : r' < twoM) : oneBase + (c.val * twoM + r') < contribBase := by
      have hmul : (c.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM hc
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    change dataW ≤ conjAddr c.val r.val ∧ conjAddr c.val r.val < contribBase
    dsimp only [conjAddr]
    rw [ite_eq_left hr]
    by_cases h1 : ¬ (c.val / twoM < c.val % twoM % m)
    · rw [ite_eq_left h1]
      by_cases h2 : r.val = twoM
      · rw [ite_eq_left h2]
        have := hslot_bd (c.val % twoM / m)
        have := hq_ok (c.val % twoM % m * 4 + slotFn (c.val % twoM / m)) (by dsimp [fourM]; omega)
        omega
      · rw [ite_eq_right h2]
        by_cases h3 : r.val < m
        · rw [ite_eq_left h3]
          by_cases h4 : c.val % twoM % m < r.val ∧ ¬ (c.val / twoM < r.val)
          · rw [ite_eq_left h4]; have := hq_ok (r.val * 4 + 1) (by dsimp [fourM]; omega); omega
          · rw [ite_eq_right h4]; have := ho_ok r.val (by dsimp [twoM]; omega); omega
        · rw [ite_eq_right h3]
          by_cases h5 : c.val % twoM % m < r.val - m ∧ ¬ (c.val / twoM < r.val - m)
          · rw [ite_eq_left h5]; have := hq_ok ((r.val - m) * 4 + 3) (by dsimp [fourM, twoM, twoM1] at *; omega); omega
          · rw [ite_eq_right h5]; have := ho_ok r.val (by dsimp [twoM, twoM1] at *; omega); omega
    · rw [ite_eq_right h1]; have := hz_ok r.val hr; omega
  have hcl0 : ∀ y : Fin W_raw → Bool, (∃ c : Fin numC, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c j) = true) →
      cleanPrefix fitsRaw φ y = 0 := by
    intro y ⟨c, j, hj, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : conjScrBase ≤ (eConj c j).val := by
      dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eConj c j) (by omega); rw [hyt] at this; cases this)]
  have hrun_all :
      run pRaw (cleanPrefix fitsRaw φ) =
        ((((((cleanPrefix fitsRaw φ ∘ fQF) ∘ fMX) ∘ fConj) ∘ fPar) ∘ fConj) ∘ fMX) ∘ fQF := by
    have hsQF (ξ : Ket (Fin W_raw)) : run [lQF] ξ = ξ ∘ fQF := hQF_act ξ
    have hsMX (ξ : Ket (Fin W_raw)) : run pMX ξ = ξ ∘ fMX := hMX_act ξ
    simp only [pRaw, pPrep, pUnprep, run_append]
    rw [hsQF (cleanPrefix fitsRaw φ), hsMX (cleanPrefix fitsRaw φ ∘ fQF)]
    have hc1 : ∀ y : Fin W_raw → Bool, (∃ c : Fin numC, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c j) = true) →
        ((cleanPrefix fitsRaw φ ∘ fQF) ∘ fMX) y = 0 := by
      intro y ⟨c, j, hj, hyt⟩
      have hge : conjScrBase ≤ (eConj c j).val := by
        dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl0 _ ⟨c, j, hj, ?_⟩
      rw [hfQF_out _ _ (by omega), hfMX_out _ _ (by omega) (by omega), hyt]
    rw [hrun_repConj _ hc1, hrun_repPar _]
    have hc2 : ∀ y : Fin W_raw → Bool, (∃ c : Fin numC, ∃ j : Fin W_conj, twoM1 + 1 ≤ j.val ∧ y (eConj c j) = true) →
        ((((cleanPrefix fitsRaw φ ∘ fQF) ∘ fMX) ∘ fConj) ∘ fPar) y = 0 := by
      intro y ⟨c, j, hj, hyt⟩
      have hge : conjScrBase ≤ (eConj c j).val := by
        dsimp [eConj, conjAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      apply hcl0 _ ⟨c, j, hj, ?_⟩
      rw [hfQF_out _ _ (by omega), hfMX_out _ _ (by omega) (by omega),
        hfConj_out _ _ (by omega), hfPar_out _ _ (by omega), hyt]
    rw [hrun_repConj _ hc2, hsMX, hsQF]
  rw [hrun_all]
  clear hrun_all hcl0 hrun_repPar hrun_repConj
    pRaw pUnprep pPrep pRepPar pRepConj
    hMX_act hQF_act hPar_act hConj_act
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fQF x
  let y2 := fMX y1
  let y3 := fConj y2
  let y4 := fPar y3
  let y5 := fConj y4
  let y6 := fMX y5
  let y7 := fQF y6
  -- Uncomputation of `y5, y6, y7` outside `[fourM, dataW)`!
  have hy4_eq (q : Fin W_raw) (hq : ¬ (fourM ≤ q.val ∧ q.val < dataW)) : y4 q = y3 q :=
    hfPar_out y3 q hq
  have hy5_eq (q : Fin W_raw) (hq : ¬ (fourM ≤ q.val ∧ q.val < dataW)) : y5 q = y2 q := by
    by_cases hcb : contribBase ≤ q.val ∧ q.val < conjScrBase
    · dsimp only [y5, fConj]; rw [dite_eq_left hcb]
      have hq4 : y4 q = y3 q := hy4_eq q (by omega)
      have hin4 : ∀ r : Fin twoM1, y4 (eConj ⟨q.val - contribBase, by dsimp [conjScrBase] at hcb; omega⟩ ⟨r.val, by omega⟩) =
          y2 (eConj ⟨q.val - contribBase, by dsimp [conjScrBase] at hcb; omega⟩ ⟨r.val, by omega⟩) := fun r => by
        have hbd := hfConj_in_range ⟨q.val - contribBase, by dsimp [conjScrBase] at hcb; omega⟩ r
        rw [hy4_eq _ (by omega)]; dsimp only [y3]; rw [hfConj_out y2 _ (by omega)]
      rw [hq4]; simp_rw [hin4]
      dsimp only [y3, fConj]; rw [dite_eq_left hcb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y5]; rw [hfConj_out y4 q hcb, hy4_eq q hq]; dsimp only [y3]; rw [hfConj_out y2 q hcb]
  have hy6_eq (q : Fin W_raw) (hq : ¬ (fourM ≤ q.val ∧ q.val < dataW)) : y6 q = y1 q := by
    dsimp only [y6, fMX, maskFlipWord]; rw [hy5_eq q hq]
    dsimp only [y2, fMX, maskFlipWord]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hy7_eq (q : Fin W_raw) (hq : ¬ (fourM ≤ q.val ∧ q.val < dataW)) : y7 q = x q := by
    by_cases hqc : ∃ u : Fin fourM, qCopyBase + u.val * numC ≤ q.val ∧ q.val < qCopyBase + u.val * numC + numC
    · have h7 : y7 q = xor (y6 q) (y6 ⟨hqc.choose.val, by have := hqc.choose.isLt; omega⟩) := dite_eq_left hqc
      have h1 : y1 q = xor (x q) (x ⟨hqc.choose.val, by have := hqc.choose.isLt; omega⟩) := dite_eq_left hqc
      have hsrc : y1 ⟨hqc.choose.val, by have := hqc.choose.isLt; omega⟩ =
          x ⟨hqc.choose.val, by have := hqc.choose.isLt; omega⟩ :=
        hfQF_out x _ (by have := hqc.choose.isLt; dsimp [qCopyBase, dataW]; omega)
      rw [h7, hy6_eq q hq, hy6_eq _ (by have := hqc.choose.isLt; dsimp; omega), h1, hsrc,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have h7 : y7 q = y6 q := dite_eq_right hqc
      have h1 : y1 q = x q := dite_eq_right hqc
      rw [h7, hy6_eq q hq, h1]
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y7 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy7_eq r (by omega)]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw i
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : fourM ≤ i.val
    · let b : Fin m := ⟨i.val - fourM, by have := i.isLt; dsimp [dataW] at *; omega⟩
      have hy7_out : y7 ⟨i.val, by omega⟩ = y4 ⟨i.val, by omega⟩ := by
        dsimp only [y7, y6, y5]
        rw [hfQF_out _ _ (by dsimp [qCopyBase]; omega),
          hfMX_out _ _ (by dsimp [qCopyBase]; omega) (by dsimp; omega),
          hfConj_out _ _ (by dsimp; omega)]
      have hy3_out : y3 ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := by
        dsimp only [y3, y2, y1]
        rw [hfConj_out _ _ (by dsimp; omega),
          hfMX_out _ _ (by dsimp [qCopyBase]; omega) (by dsimp; omega),
          hfQF_out _ _ (by dsimp [qCopyBase]; omega)]
      -- Compute `y3 ⟨contribBase + (b * twoM + t), _⟩` for every `t : Fin twoM`!
      have hy3_contrib (tIdx : Fin twoM) :
          y3 ⟨contribBase + (b.val * twoM + tIdx.val), by
            have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩ =
          let set := tIdx.val / m
          let j : Fin m := ⟨tIdx.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩
          decide (j.val ≤ b.val ∧
            x ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
            (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
              x ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
              x ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false)) := by
        have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
        have h2m_pos : 0 < twoM := by dsimp [twoM]; omega
        have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        let c0 : Fin numC := ⟨b.val * twoM + tIdx.val, by dsimp [numC]; omega⟩
        have hnumC_pos : 0 < numC := Nat.lt_of_le_of_lt (Nat.zero_le _) c0.isLt
        have hc_div : c0.val / twoM = b.val := by
          dsimp [c0]; rw [Nat.mul_comm _ twoM, Nat.mul_add_div h2m_pos, Nat.div_eq_of_lt tIdx.isLt, Nat.add_zero]
        have hc_mod : c0.val % twoM = tIdx.val := by
          dsimp [c0]; rw [Nat.mul_comm _ twoM, Nat.mul_add_mod, Nat.mod_eq_of_lt tIdx.isLt]
        have hc_mod_m : c0.val % m = tIdx.val % m := by
          have hdm := Nat.div_add_mod' c0.val twoM
          rw [hc_div, hc_mod] at hdm
          have : c0.val = (b.val * 2) * m + tIdx.val := by dsimp [twoM] at hdm; linarith
          rw [this, Nat.mul_comm _ m, Nat.mul_add_mod]
        let set := tIdx.val / m
        let j : Fin m := ⟨tIdx.val % m, Nat.mod_lt _ hm_pos⟩
        dsimp only [y3, fConj]
        rw [dite_eq_left (by dsimp [conjScrBase]; omega)]
        have hy2_0 : y2 ⟨contribBase + c0.val, by omega⟩ = false := by
          dsimp only [y2, y1]
          rw [hfMX_out _ _ (by dsimp; omega) (by dsimp; omega), hfQF_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hy2_0, Bool.false_xor]
        have hc_eq : (⟨contribBase + c0.val - contribBase, by omega⟩ : Fin numC) = c0 :=
          Fin.ext (by dsimp; omega)
        rw [hc_eq]
        -- Helper: evaluate `y2` on `qCopyBase + u * numC + c0`, `zeroBase + ...`, `oneBase + ...`!
        have hy2_qCopy (u : Fin fourM) :
            y2 ⟨qCopyBase + (u.val * numC + c0.val), by have := hqFan_lt u.val u.isLt; omega⟩ =
            xor (x ⟨u.val, by omega⟩) (decide (u.val % 4 = 1 ∨ (u.val % 4 = 3 ∧ u.val / 4 ≠ j.val))) := by
          have hdiv_u : (u.val * numC + c0.val) / numC = u.val := by
            rw [Nat.mul_comm _ numC, Nat.mul_add_div hnumC_pos, Nat.div_eq_of_lt c0.isLt, Nat.add_zero]
          have hmod_c : (u.val * numC + c0.val) % numC = c0.val := by
            rw [Nat.mul_comm _ numC, Nat.mul_add_mod, Nat.mod_eq_of_lt c0.isLt]
          have hex : ∃ u' : Fin fourM, qCopyBase + u'.val * numC ≤ qCopyBase + (u.val * numC + c0.val) ∧
              qCopyBase + (u.val * numC + c0.val) < qCopyBase + u'.val * numC + numC := ⟨u, by omega, by omega⟩
          have hch : hex.choose = u := by
            by_contra hne; have hs := hex.choose_spec
            have hv : hex.choose.val ≠ u.val := fun e => hne (Fin.ext e)
            by_cases hlt : hex.choose.val < u.val
            · have := Nat.mul_le_mul_right numC (show hex.choose.val + 1 ≤ u.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have := Nat.mul_le_mul_right numC (show u.val + 1 ≤ hex.choose.val by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only [y2, fMX, maskFlipWord, flipMask]
          rw [ite_eq_left (by have := hqFan_lt u.val u.isLt; omega),
            show qCopyBase + (u.val * numC + c0.val) - qCopyBase = u.val * numC + c0.val by omega,
            hdiv_u, hmod_c, hc_mod_m]
          dsimp only [y1, fQF]
          rw [dite_eq_left hex, hxc _ (by dsimp [qCopyBase]; omega), Bool.false_xor]
          exact congrArg (fun b' => xor b' _) (congrArg x (Fin.ext (by dsimp; rw [congrArg Fin.val hch])))
        have hy2_zero (r : Fin twoM1) :
            y2 ⟨zeroBase + (c0.val * twoM1 + r.val), by
              have hm1 : (c0.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 c0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩ = false := by
          have hm1 : (c0.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 c0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm1
          dsimp only [y2, y1]
          rw [hfMX_out _ _ (by dsimp; omega) (by dsimp; omega), hfQF_out _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have hy2_one (r : Fin twoM) :
            y2 ⟨oneBase + (c0.val * twoM + r.val), by
              have hm1 : (c0.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM c0.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩ = true := by
          have hm1 : (c0.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM c0.isLt
          rw [Nat.add_mul, Nat.one_mul] at hm1
          dsimp only [y2, fMX, maskFlipWord, flipMask]
          rw [ite_eq_right (by omega), ite_eq_left (by dsimp [contribBase, oneLen]; omega)]
          dsimp only [y1]; rw [hfQF_out _ _ (by dsimp; omega), hxc _ (by dsimp; omega)]; rfl
        apply decide_eq_decide.mpr
        change (∀ r : Fin twoM1, y2 (eConj c0 ⟨r.val, by omega⟩) = true) ↔
          (j.val ≤ b.val ∧
            x ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
            (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
              x ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
              x ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false))
        by_cases hjb : j.val ≤ b.val
        · have hnot : ¬ (b.val < j.val) := by omega
          simp only [hjb, true_and]
          constructor
          · intro hall
            have hself := hall ⟨twoM, Nat.lt_succ_self twoM⟩
            have he_self : eConj c0 ⟨twoM, by omega⟩ =
                ⟨qCopyBase + ((j.val * 4 + (if set = 1 then 3 else 2)) * numC + c0.val), by
                  have := hqFan_lt (j.val * 4 + (if set = 1 then 3 else 2)) (by have := j.isLt; split_ifs <;> dsimp [fourM] <;> omega)
                  omega⟩ := by
              apply Fin.ext; dsimp [eConj, conjAddr]; rw [ite_eq_left (by omega), hc_div, hc_mod, ite_eq_left hnot, ite_eq_left rfl]
            rw [he_self, hy2_qCopy ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> dsimp [fourM] <;> omega⟩] at hself
            have hnoflip : ¬ ((j.val * 4 + (if set = 1 then 3 else 2)) % 4 = 1 ∨
                ((j.val * 4 + (if set = 1 then 3 else 2)) % 4 = 3 ∧ (j.val * 4 + (if set = 1 then 3 else 2)) / 4 ≠ j.val)) := by
              split_ifs <;> omega
            rw [decide_eq_false hnoflip, Bool.xor_false] at hself
            refine ⟨hself, fun l hjl hlb => ⟨?_, ?_⟩⟩
            · have h1 := hall ⟨l.val, by have := l.isLt; dsimp [twoM1, twoM]; omega⟩
              have he1 : eConj c0 ⟨l.val, by have := l.isLt; omega⟩ =
                  ⟨qCopyBase + ((l.val * 4 + 1) * numC + c0.val), by
                    have := hqFan_lt (l.val * 4 + 1) (by have := l.isLt; dsimp [fourM]; omega); omega⟩ := by
                apply Fin.ext; dsimp [eConj, conjAddr]
                rw [ite_eq_left (by have := l.isLt; dsimp [twoM1, twoM]; omega), hc_div, hc_mod,
                  ite_eq_left hnot, ite_eq_right (by have := l.isLt; dsimp [twoM]; omega),
                  ite_eq_left l.isLt, ite_eq_left ⟨hjl, by omega⟩]
              rw [he1, hy2_qCopy ⟨l.val * 4 + 1, by have := l.isLt; dsimp [fourM]; omega⟩] at h1
              have hfl : (l.val * 4 + 1) % 4 = 1 ∨ ((l.val * 4 + 1) % 4 = 3 ∧ (l.val * 4 + 1) / 4 ≠ j.val) := Or.inl (by omega)
              rw [decide_eq_true hfl, Bool.xor_true] at h1
              cases hx' : x ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ <;> simp_all
            · have h3 := hall ⟨m + l.val, by have := l.isLt; dsimp [twoM1, twoM]; omega⟩
              have he3 : eConj c0 ⟨m + l.val, by have := l.isLt; omega⟩ =
                  ⟨qCopyBase + ((l.val * 4 + 3) * numC + c0.val), by
                    have := hqFan_lt (l.val * 4 + 3) (by have := l.isLt; dsimp [fourM]; omega); omega⟩ := by
                apply Fin.ext; dsimp [eConj, conjAddr]
                rw [ite_eq_left (by have := l.isLt; dsimp [twoM1, twoM]; omega), hc_div, hc_mod,
                  ite_eq_left hnot, ite_eq_right (by have := l.isLt; dsimp [twoM]; omega),
                  ite_eq_right (by omega), show m + l.val - m = l.val by omega, ite_eq_left ⟨hjl, by omega⟩]
              rw [he3, hy2_qCopy ⟨l.val * 4 + 3, by have := l.isLt; dsimp [fourM]; omega⟩] at h3
              have hfl : (l.val * 4 + 3) % 4 = 1 ∨ ((l.val * 4 + 3) % 4 = 3 ∧ (l.val * 4 + 3) / 4 ≠ j.val) :=
                Or.inr ⟨by omega, by omega⟩
              rw [decide_eq_true hfl, Bool.xor_true] at h3
              cases hx' : x ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ <;> simp_all
          · rintro ⟨hself, htail⟩ r
            by_cases hr2m : r.val = twoM
            · have he_self : eConj c0 ⟨r.val, by omega⟩ =
                  ⟨qCopyBase + ((j.val * 4 + (if set = 1 then 3 else 2)) * numC + c0.val), by
                    have := hqFan_lt (j.val * 4 + (if set = 1 then 3 else 2)) (by have := j.isLt; split_ifs <;> dsimp [fourM] <;> omega)
                    omega⟩ := by
                apply Fin.ext; dsimp [eConj, conjAddr]; rw [ite_eq_left r.isLt, hc_div, hc_mod, ite_eq_left hnot, ite_eq_left hr2m]
              rw [he_self, hy2_qCopy ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> dsimp [fourM] <;> omega⟩]
              have hnoflip : ¬ ((j.val * 4 + (if set = 1 then 3 else 2)) % 4 = 1 ∨
                  ((j.val * 4 + (if set = 1 then 3 else 2)) % 4 = 3 ∧ (j.val * 4 + (if set = 1 then 3 else 2)) / 4 ≠ j.val)) := by
                split_ifs <;> omega
              rw [decide_eq_false hnoflip, Bool.xor_false]; exact hself
            · by_cases hrm : r.val < m
              · by_cases hcond : j.val < r.val ∧ ¬ (b.val < r.val)
                · have he1 : eConj c0 ⟨r.val, by omega⟩ =
                      ⟨qCopyBase + ((r.val * 4 + 1) * numC + c0.val), by
                        have := hqFan_lt (r.val * 4 + 1) (by dsimp [fourM]; omega); omega⟩ := by
                    apply Fin.ext; dsimp [eConj, conjAddr]
                    rw [ite_eq_left r.isLt, hc_div, hc_mod, ite_eq_left hnot, ite_eq_right hr2m,
                      ite_eq_left hrm, ite_eq_left hcond]
                  rw [he1, hy2_qCopy ⟨r.val * 4 + 1, by dsimp [fourM]; omega⟩]
                  have hfl : (r.val * 4 + 1) % 4 = 1 ∨ ((r.val * 4 + 1) % 4 = 3 ∧ (r.val * 4 + 1) / 4 ≠ j.val) := Or.inl (by omega)
                  rw [decide_eq_true hfl, Bool.xor_true, (htail ⟨r.val, hrm⟩ hcond.1 (Nat.le_of_not_lt hcond.2)).1]; rfl
                · have heo : eConj c0 ⟨r.val, by omega⟩ =
                      ⟨oneBase + (c0.val * twoM + r.val), by
                        have hm1 : (c0.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM c0.isLt
                        rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩ := by
                    apply Fin.ext; dsimp [eConj, conjAddr]
                    rw [ite_eq_left r.isLt, hc_div, hc_mod, ite_eq_left hnot, ite_eq_right hr2m,
                      ite_eq_left hrm, ite_eq_right hcond]
                  rw [heo]; exact hy2_one ⟨r.val, by dsimp [twoM]; omega⟩
              · let lVal := r.val - m
                have hl_lt : lVal < m := by have := r.isLt; dsimp [twoM1, twoM] at *; omega
                by_cases hcond : j.val < lVal ∧ ¬ (b.val < lVal)
                · have he3 : eConj c0 ⟨r.val, by omega⟩ =
                      ⟨qCopyBase + ((lVal * 4 + 3) * numC + c0.val), by
                        have := hqFan_lt (lVal * 4 + 3) (by dsimp [fourM]; omega); omega⟩ := by
                    apply Fin.ext; dsimp [eConj, conjAddr]
                    rw [ite_eq_left r.isLt, hc_div, hc_mod, ite_eq_left hnot, ite_eq_right hr2m,
                      ite_eq_right hrm, ite_eq_left hcond]
                  rw [he3, hy2_qCopy ⟨lVal * 4 + 3, by dsimp [fourM]; omega⟩]
                  have hfl : (lVal * 4 + 3) % 4 = 1 ∨ ((lVal * 4 + 3) % 4 = 3 ∧ (lVal * 4 + 3) / 4 ≠ j.val) :=
                    Or.inr ⟨by omega, by omega⟩
                  rw [decide_eq_true hfl, Bool.xor_true, (htail ⟨lVal, hl_lt⟩ hcond.1 (Nat.le_of_not_lt hcond.2)).2]; rfl
                · have heo : eConj c0 ⟨r.val, by omega⟩ =
                      ⟨oneBase + (c0.val * twoM + r.val), by
                        have hm1 : (c0.val + 1) * twoM ≤ numC * twoM := Nat.mul_le_mul_right twoM c0.isLt
                        rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩ := by
                    apply Fin.ext; dsimp [eConj, conjAddr]
                    rw [ite_eq_left r.isLt, hc_div, hc_mod, ite_eq_left hnot, ite_eq_right hr2m,
                      ite_eq_right hrm, ite_eq_right hcond]
                  rw [heo]; exact hy2_one ⟨r.val, by have := r.isLt; dsimp [twoM1] at *; omega⟩
        · -- `b < j`: wire `r = 0` points to `zeroBase`, which is `false`!
          have hlt : b.val < j.val := by omega
          simp only [hjb, false_and, iff_false]
          intro hall
          have h0 := hall ⟨0, by omega⟩
          have he0 : eConj c0 ⟨0, by omega⟩ =
              ⟨zeroBase + (c0.val * twoM1 + 0), by
                have hm1 : (c0.val + 1) * twoM1 ≤ numC * twoM1 := Nat.mul_le_mul_right twoM1 c0.isLt
                rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩ := by
            apply Fin.ext; dsimp [eConj, conjAddr]
            rw [ite_eq_left (by omega), hc_div, hc_mod, ite_eq_right (not_not.mpr hlt)]
          rw [he0, hy2_zero ⟨0, by omega⟩] at h0
          cases h0
      -- Now match `y4 ⟨i.val, _⟩` with `winnersToBitsWord m` via `foldl_xor_eq_decide_odd_weight`!
      change y7 ⟨i.val, by omega⟩ = _
      rw [hy7_out]
      dsimp only [y4, fPar]
      rw [dite_eq_left (by have := i.isLt; dsimp [dataW] at *; omega), hy3_out]
      dsimp only [winnersToBitsWord]
      rw [ite_eq_left hi]
      have hfin_i : x (writePrefixLayout dataW W_raw fitsRaw (.inl i)) = x ⟨i.val, by omega⟩ :=
        congrArg x hfin
      change xor (x ⟨i.val, by omega⟩) _ = xor (x (writePrefixLayout dataW W_raw fitsRaw (.inl i))) _
      rw [hfin_i]
      apply congrArg (xor _)
      have hfold_eq :
          (List.finRange twoM).foldl (fun acc t =>
            xor acc (y3 ⟨contribBase + (b.val * twoM + t.val), by
              have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) false =
          (List.finRange twoM).foldl (fun acc t =>
            xor acc (let set := t.val / m
              let j : Fin m := ⟨t.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩
              decide (j.val ≤ b.val ∧
                ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
                (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
                  ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
                  ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false)))) false := by
        have hstep : ∀ (ts : List (Fin twoM)) (init : Bool),
            ts.foldl (fun acc t =>
              xor acc (y3 ⟨contribBase + (b.val * twoM + t.val), by
                have hmul : (b.val + 1) * twoM ≤ m * twoM := Nat.mul_le_mul_right twoM b.isLt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) init =
            ts.foldl (fun acc t =>
              xor acc (let set := t.val / m
                let j : Fin m := ⟨t.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩
                decide (j.val ≤ b.val ∧
                  ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
                  (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
                    ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
                    ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false)))) init := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons t' rest' iht =>
            intro init; simp only [List.foldl_cons]
            rw [hy3_contrib t']
            have hx_eq (u : Fin dataW) :
                ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) u = x ⟨u.val, u.isLt.trans_le fitsRaw⟩ :=
              congrArg x (Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw u))
            simp_rw [hx_eq]
            exact iht _
        exact hstep (List.finRange twoM) false
      rw [hfold_eq, foldl_xor_eq_decide_odd_weight]
    · change y7 ⟨i.val, by omega⟩ = _
      rw [hy7_eq _ (by dsimp; omega)]
      dsimp only [winnersToBitsWord]; rw [ite_eq_right hi]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]


end DepthReduction.Uniform.CatalyticQFTUniform
