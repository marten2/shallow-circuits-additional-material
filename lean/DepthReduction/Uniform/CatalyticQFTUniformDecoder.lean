module

public import DepthReduction.Uniform.CatalyticQFTUniformDecoderBits

/-! # Strict-Logspace Constant-Depth Readout Decoder (`emitReadoutDecoder`) -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 4: Stage 3 — Complete Readout Decoder (`emitReadoutDecoder`) -/

/-- Exact flat-wire XOR bijection for `decodeTranscript` on `Fin (m * (2 * s) + m)`. -/
def readoutDecoderWord (m s : ℕ) (x : Fin (m * (2 * s) + m) → Bool) : Fin (m * (2 * s) + m) → Bool :=
  fun q =>
    if m * (2 * s) ≤ q.val then
      let b : Fin m := ⟨q.val - m * (2 * s), by
        have hq := q.isLt
        have hm : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hq
        omega⟩
      let X : Fin m → Fin s → Bool := fun j i => x ⟨transcriptIndex s j.val false i.val,
        (transcriptIndex_lt j false i).trans_le (Nat.le_add_right _ _)⟩
      let Y : Fin m → Fin s → Bool := fun j i => x ⟨transcriptIndex s j.val true i.val,
        (transcriptIndex_lt j true i).trans_le (Nat.le_add_right _ _)⟩
      xor (x q) (decodeTranscript X Y b)
    else x q

/-- Algebraic bridge proving `winnersToBitsWord m` applied to `quarterWinnersWord` flags
produces the exact `decodeTranscript X Y b` bit via `Exact.CatalyticQFT.decodeBits_parallel`. -/
theorem winnersToBits_eq_decodeTranscript (m s : ℕ) (X Y : Fin m → Fin s → Bool) (b : Fin m) :
    let qWin (j : Fin m) : Fin 4 := winningQuarter (quarterCounts (X j) (Y j))
    let qFlags (u : Fin (4 * m)) : Bool :=
      decide (qWin ⟨u.val / 4, by have := u.isLt; omega⟩ = ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩)
    let contrib (t : Fin (2 * m)) : Bool :=
      let set := t.val / m
      let j : Fin m := ⟨t.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩
      decide (j.val ≤ b.val ∧
        qFlags ⟨j.val * 4 + (if set = 1 then 3 else 2), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
        (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
          qFlags ⟨l.val * 4 + 1, by have := l.isLt; omega⟩ = false ∧
          qFlags ⟨l.val * 4 + 3, by have := l.isLt; omega⟩ = false))
    decide (Odd (Exact.WeightProbe.weight contrib)) = decodeTranscript X Y b := by
  intro qWin qFlags contrib
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  let tr : Transcript m s → Bool := fun p => if p.2.1 then Y p.1 p.2.2 else X p.1 p.2.2
  have hwin_eq (j : Fin m) : winners m s tr j = qWin j := rfl
  have hqFlag_at (j : Fin m) (k : ℕ) (hk : k < 4) :
      qFlags ⟨j.val * 4 + k, by have := j.isLt; omega⟩ = decide (qWin j = ⟨k, hk⟩) := by
    dsimp [qFlags]
    have hd : (j.val * 4 + k) / 4 = j.val := by omega
    have hm : (j.val * 4 + k) % 4 = k := by omega
    have hj_fin : (⟨(j.val * 4 + k) / 4, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext hd
    have hk_fin : (⟨(j.val * 4 + k) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨k, hk⟩ := Fin.ext hm
    rw [hj_fin, hk_fin]
  let e2m : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
  have hwt_eq : Exact.WeightProbe.weight contrib =
      Exact.WeightProbe.weight (fun i : Fin (m + m) =>
        (contributorLayer m).value (fun o : QuarterFlag m => xor o.2.2 (decide (qWin o.1 = o.2.1)))
          (b, contributorOrder m i)) := by
    unfold Exact.WeightProbe.weight
    rw [← e2m.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    apply congrArg Bool.toNat
    have he2m_val : (e2m i).val = i.val := rfl
    by_cases him : i.val < m
    · have hord : contributorOrder m i = (⟨i.val, him⟩, false) := by
        dsimp [contributorOrder, finSumFinEquiv]
        simp [Fin.addCases, him]; rfl
      dsimp only
      rw [hord, contributorLayer_value]
      simp only [contrib, he2m_val]
      have hdiv : i.val / m = 0 := Nat.div_eq_of_lt him
      have hmod : i.val % m = i.val := Nat.mod_eq_of_lt him
      simp only [hdiv, hmod, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, Bool.false_eq_true]
      rw [hqFlag_at ⟨i.val, him⟩ 2 (by decide)]
      apply decide_eq_decide.mpr
      refine and_congr Iff.rfl (and_congr (by simp) (forall_congr' fun l => ?_))
      rw [hqFlag_at l 1 (by decide), hqFlag_at l 3 (by decide)]
      refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
      simp
    · have hord : contributorOrder m i = (⟨i.val - m, by have := i.isLt; omega⟩, true) := by
        dsimp [contributorOrder, finSumFinEquiv]
        simp [Fin.addCases, him]; rfl
      dsimp only
      rw [hord, contributorLayer_value]
      simp only [contrib, he2m_val]
      have hdiv : i.val / m = 1 := by
        have hlt2 : i.val < 2 * m := by have := i.isLt; omega
        have h1 := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega : 1 * m ≤ i.val)
        have h2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega : i.val < 2 * m)
        omega
      have hmod : i.val % m = i.val - m := by
        have hdm := Nat.div_add_mod' i.val m
        rw [hdiv, Nat.one_mul] at hdm; omega
      simp only [hdiv, hmod, ↓reduceIte]
      rw [hqFlag_at ⟨i.val - m, by have := i.isLt; omega⟩ 3 (by decide)]
      apply decide_eq_decide.mpr
      refine and_congr Iff.rfl (and_congr (by simp) (forall_congr' fun l => ?_))
      rw [hqFlag_at l 1 (by decide), hqFlag_at l 3 (by decide)]
      refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
      simp
  rw [hwt_eq, contributorWeight m qWin (transcriptQuarter m s tr)
    (fun j => by simp [transcriptQuarter, j.isLt, hwin_eq]), ← decodeBits_parallel]
  rfl

/-- Constant-depth (`≤ H₀`), strict-logspace readout decoder emitter on `Fin (m * (2 * s) + m)`:
`|x, out⟩ ↦ |x, out ⊕ decodeTranscript X Y⟩`. -/
noncomputable def emitReadoutDecoder (mQ sQ : Query) : Transducer :=
  let m := constQ mQ
  let s := constQ sQ
  let inW := mulQ m (mulQ (smallQuery 2) s)
  let fourM := mulQ (smallQuery 4) m
  let dataW := addQ inW m
  let qwM := emitQuarterWinners m s
  let wbM := emitWinnersToBits m
  let qwScr := subQ (constQ (declaredCircuitWidth qwM)) (addQ inW fourM)
  let wbScr := subQ (constQ (declaredCircuitWidth wbM)) (addQ fourM m)
  let flagsBase := dataW
  let qwScrBase := addQ flagsBase fourM
  let wbScrBase := addQ qwScrBase qwScr
  let W := addQ wbScrBase wbScr
  let qwPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' inW j'
        (chooseLtQ j' (addQ inW fourM) (addQ flagsBase (subQ j' inW))
          (addQ qwScrBase (subQ j' (addQ inW fourM))))) j
  let wbPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' fourM (addQ flagsBase j')
        (chooseLtQ j' (addQ fourM m) (addQ inW (subQ j' fourM))
          (addQ wbScrBase (subQ j' (addQ fourM m))))) j
  let tQW := routeCircuit qwM W qwPort
  let tWB := routeCircuit wbM W wbPort
  MainUniform.compileStep.comp (serialGen tQW (serialGen tWB tQW))

theorem emitReadoutDecoder_exact (mQ sQ : Query) (t : Input) {m s : ℕ}
    (hm : mQ.eval t 0 = m) (hs : sQ.eval t 0 = s) :
    ∃ (W : ℕ) (fits : m * (2 * s) + m ≤ W) (p : Program (Fin W)),
      read ((emitReadoutDecoder mQ sQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitReadoutDecoder mQ sQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m * (2 * s) + m)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ readoutDecoderWord m s) := by
  let m_Q := constQ mQ
  let s_Q := constQ sQ
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  have hs' : s_Q.eval t 0 = s := by rw [constQ_eval, hs]
  obtain ⟨W_qw, fitsQW, pQW, hQW_read, hQW_dep, _, hQW_act⟩ := emitQuarterWinners_exact m_Q s_Q t hm' hs'
  obtain ⟨W_wb, fitsWB, pWB, hWB_read, hWB_dep, _, hWB_act⟩ := emitWinnersToBits_exact m_Q t hm'
  obtain ⟨clQW, hbytesQW, _⟩ := decodedWidthSource (emitQuarterWinners m_Q s_Q) t pQW hQW_read
  have hWqw : (declaredCircuitWidth (emitQuarterWinners m_Q s_Q)).eval t 0 = W_qw :=
    declaredCircuitWidth_coded _ t ⟨W_qw, clQW⟩ hbytesQW 0
  obtain ⟨clWB, hbytesWB, _⟩ := decodedWidthSource (emitWinnersToBits m_Q) t pWB hWB_read
  have hWwb : (declaredCircuitWidth (emitWinnersToBits m_Q)).eval t 0 = W_wb :=
    declaredCircuitWidth_coded _ t ⟨W_wb, clWB⟩ hbytesWB 0
  let inW := m * (2 * s)
  let fourM := 4 * m
  let dataW := inW + m
  let qwScr := W_qw - (inW + fourM)
  let wbScr := W_wb - (fourM + m)
  let flagsBase := dataW
  let qwScrBase := flagsBase + fourM
  let wbScrBase := qwScrBase + qwScr
  let W_raw := wbScrBase + wbScr
  let inW_Q := mulQ m_Q (mulQ (smallQuery 2) s_Q)
  let fourM_Q := mulQ (smallQuery 4) m_Q
  let dataW_Q := addQ inW_Q m_Q
  let qwScr_Q := subQ (constQ (declaredCircuitWidth (emitQuarterWinners m_Q s_Q))) (addQ inW_Q fourM_Q)
  let wbScr_Q := subQ (constQ (declaredCircuitWidth (emitWinnersToBits m_Q))) (addQ fourM_Q m_Q)
  let qwScrBase_Q := addQ dataW_Q fourM_Q
  let wbScrBase_Q := addQ qwScrBase_Q qwScr_Q
  let W_raw_Q := addQ wbScrBase_Q wbScr_Q
  have hQ (i : ℕ) :
      m_Q.eval t i = m ∧ s_Q.eval t i = s ∧ inW_Q.eval t i = inW ∧ fourM_Q.eval t i = fourM ∧
      dataW_Q.eval t i = dataW ∧ qwScr_Q.eval t i = qwScr ∧ wbScr_Q.eval t i = wbScr ∧
      qwScrBase_Q.eval t i = qwScrBase ∧ wbScrBase_Q.eval t i = wbScrBase ∧ W_raw_Q.eval t i = W_raw := by
    have h1 : m_Q.eval t i = m := by rw [constQ_eval, hm]
    have h2 : s_Q.eval t i = s := by rw [constQ_eval, hs]
    have h3 : (constQ (declaredCircuitWidth (emitQuarterWinners m_Q s_Q))).eval t i = W_qw := by
      rw [constQ_eval, hWqw]
    have h4 : (constQ (declaredCircuitWidth (emitWinnersToBits m_Q))).eval t i = W_wb := by
      rw [constQ_eval, hWwb]
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [inW_Q, fourM_Q, dataW_Q, qwScr_Q, wbScr_Q, qwScrBase_Q, wbScrBase_Q, W_raw_Q,
      addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, h1, h2, h3, h4] <;> rfl
  have heQW_lt (j : Fin W_qw) :
      (if j.val < inW then j.val
       else if j.val < inW + fourM then flagsBase + (j.val - inW)
       else qwScrBase + (j.val - (inW + fourM))) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eQW : Fin W_qw ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < inW then j.val
      else if j.val < inW + fourM then flagsBase + (j.val - inW)
      else qwScrBase + (j.val - (inW + fourM)), heQW_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  have heWB_lt (j : Fin W_wb) :
      (if j.val < fourM then flagsBase + j.val
       else if j.val < fourM + m then inW + (j.val - fourM)
       else wbScrBase + (j.val - (fourM + m))) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eWB : Fin W_wb ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < fourM then flagsBase + j.val
      else if j.val < fourM + m then inW + (j.val - fourM)
      else wbScrBase + (j.val - (fourM + m)), heWB_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let qwPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' inW_Q j'
        (chooseLtQ j' (addQ inW_Q fourM_Q) (addQ dataW_Q (subQ j' inW_Q))
          (addQ qwScrBase_Q (subQ j' (addQ inW_Q fourM_Q))))) j
  let wbPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' fourM_Q (addQ dataW_Q j')
        (chooseLtQ j' (addQ fourM_Q m_Q) (addQ inW_Q (subQ j' fourM_Q))
          (addQ wbScrBase_Q (subQ j' (addQ fourM_Q m_Q))))) j
  have ⟨hTQW_read, _⟩ := routeCircuit_read_of_read (emitQuarterWinners m_Q s_Q) W_raw_Q qwPort t
    (fun j => let v := if j < inW then j else if j < inW + fourM then flagsBase + (j - inW)
      else qwScrBase + (j - (inW + fourM)); if v < W_raw then v else 0)
    pQW eQW hQW_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [qwPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eQW]; rw [ite_eq_left (heQW_lt j)])
    (fun j => clamp_le _ W_raw)
  have ⟨hTWB_read, _⟩ := routeCircuit_read_of_read (emitWinnersToBits m_Q) W_raw_Q wbPort t
    (fun j => let v := if j < fourM then flagsBase + j else if j < fourM + m then inW + (j - fourM)
      else wbScrBase + (j - (fourM + m)); if v < W_raw then v else 0)
    pWB eWB hWB_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [wbPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hq.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eWB]; rw [ite_eq_left (heWB_lt j)])
    (fun j => clamp_le _ W_raw)
  let pTQW := pQW.map (Layer.rename eQW)
  let pTWB := pWB.map (Layer.rename eWB)
  let pRaw := pTQW ++ (pTWB ++ pTQW)
  have hRaw_read : read ((serialGen _ (serialGen _ _)).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hTQW_read (serialGen_read _ _ t W_raw _ _ hTWB_read hTQW_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pQW + depth pWB := by
      simp only [pRaw, pTQW, pTWB, depth, List.length_append, List.length_map]
      have d1 : pQW.length = depth pQW := rfl
      have d2 : pWB.length = depth pWB := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitReadoutDecoder mQ sQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitReadoutDecoder, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : dataW ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitReadoutDecoder mQ sQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ readoutDecoderWord m s) by
    rw [hRaw_act, cleanPrefix_trans]
  let fQW := placedInvolutive fitsQW eQW (quarterWinnersWord m s)
  let fWB := placedInvolutive fitsWB eWB (winnersToBitsWord m)
  have hfQW_out (y : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (flagsBase ≤ r.val ∧ r.val < qwScrBase)) : fQW y r = y r := by
    by_cases hmem : ∃ j : Fin (inW + fourM), eQW ⟨j.val, j.isLt.trans_le fitsQW⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hj : j.val < inW
      · dsimp only [fQW]; rw [placedInvolutive_at_data fitsQW eQW _ y j]
        dsimp [quarterWinnersWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eQW]; rw [ite_eq_right hj, ite_eq_left j.isLt]; omega
    · dsimp only [fQW, placedInvolutive]; rw [dite_eq_right hmem]
  have hfWB_out (y : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (inW ≤ r.val ∧ r.val < dataW)) : fWB y r = y r := by
    by_cases hmem : ∃ j : Fin (fourM + m), eWB ⟨j.val, j.isLt.trans_le fitsWB⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hj : j.val < fourM
      · dsimp only [fWB]; rw [placedInvolutive_at_data fitsWB eWB _ y j]
        dsimp [winnersToBitsWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eWB]; rw [ite_eq_right hj, ite_eq_left j.isLt]; omega
    · dsimp only [fWB, placedInvolutive]; rw [dite_eq_right hmem]
  have hfQW_at_flag (y : Fin W_raw → Bool) (u : Fin fourM) :
      fQW y ⟨flagsBase + u.val, by omega⟩ =
        xor (y ⟨flagsBase + u.val, by omega⟩)
          (let j : Fin m := ⟨u.val / 4, by have := u.isLt; dsimp [fourM] at *; omega⟩
           let l : Fin 4 := ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩
           let Xj : Fin s → Bool := fun a => y ⟨transcriptIndex s j.val false a.val, (transcriptIndex_lt j false a).trans_le (by omega)⟩
           let Yj : Fin s → Bool := fun a => y ⟨transcriptIndex s j.val true a.val, (transcriptIndex_lt j true a).trans_le (by omega)⟩
           decide (winningQuarter (quarterCounts Xj Yj) = l)) := by
    have he : eQW ⟨inW + u.val, by omega⟩ = ⟨flagsBase + u.val, by omega⟩ := by
      apply Fin.ext; dsimp [eQW]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fQW]; rw [← he, placedInvolutive_at_data fitsQW eQW _ y ⟨inW + u.val, by omega⟩]
    dsimp only [quarterWinnersWord]
    rw [dite_eq_left (by omega), he]
    apply congrArg (xor _)
    have hrel : inW + u.val - m * (2 * s) = u.val := by dsimp [inW]; omega
    have he_in (k : ℕ) (hk : k < inW) : eQW ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
      apply Fin.ext; dsimp [eQW]; rw [ite_eq_left hk]
    simp_rw [hrel]
    let j : Fin m := ⟨u.val / 4, by have := u.isLt; dsimp [fourM] at *; omega⟩
    exact congrArg (fun p => decide (winningQuarter p = ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩))
      (congrArg₂ quarterCounts
        (funext fun a => congrArg y (he_in _ (transcriptIndex_lt j false a)))
        (funext fun a => congrArg y (he_in _ (transcriptIndex_lt j true a))))
  have hfWB_at_out (y : Fin W_raw → Bool) (b : Fin m) :
      fWB y ⟨inW + b.val, by omega⟩ =
        xor (y ⟨inW + b.val, by omega⟩)
          (decide (Odd (Exact.WeightProbe.weight (fun t : Fin (2 * m) =>
            let set := t.val / m
            let j : Fin m := ⟨t.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩
            decide (j.val ≤ b.val ∧
              y ⟨flagsBase + (j.val * 4 + (if set = 1 then 3 else 2)), by have := j.isLt; split_ifs <;> omega⟩ = true ∧
              (∀ l : Fin m, j.val < l.val → l.val ≤ b.val →
                y ⟨flagsBase + (l.val * 4 + 1), by have := l.isLt; omega⟩ = false ∧
                y ⟨flagsBase + (l.val * 4 + 3), by have := l.isLt; omega⟩ = false)))))) := by
    have he : eWB ⟨fourM + b.val, by omega⟩ = ⟨inW + b.val, by omega⟩ := by
      apply Fin.ext; dsimp [eWB]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fWB]; rw [← he, placedInvolutive_at_data fitsWB eWB _ y ⟨fourM + b.val, by omega⟩]
    dsimp only [winnersToBitsWord]
    rw [ite_eq_left (by omega), he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => decide (Odd k))
    apply congrArg (Exact.WeightProbe.weight : (Fin (2 * m) → Bool) → ℕ)
    funext tIdx
    have hrel : fourM + b.val - 4 * m = b.val := by dsimp [fourM]; omega
    have he_fl (k : ℕ) (hk : k < fourM) : eWB ⟨k, by omega⟩ = ⟨flagsBase + k, by omega⟩ := by
      apply Fin.ext; dsimp [eWB]; rw [ite_eq_left hk]
    simp_rw [hrel]
    apply decide_eq_decide.mpr
    refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun l => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
    · rw [he_fl _ (by have := Nat.mod_lt tIdx.val (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt); split_ifs <;> dsimp [fourM] <;> omega)]
    · rw [he_fl _ (by have := l.isLt; dsimp [fourM]; omega), he_fl _ (by have := l.isLt; dsimp [fourM]; omega)]
  have hrun_QW := fun ξ hξ => placed_cleanPrefix_perm fitsQW eQW pQW (quarterWinnersWord m s) hQW_act ξ hξ
  have hrun_WB := fun ξ hξ => placed_cleanPrefix_perm fitsWB eWB pWB (winnersToBitsWord m) hWB_act ξ hξ
  have hc1 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_qw, inW + fourM ≤ j.val ∧ y (eQW j) = true) →
      cleanPrefix fitsRaw φ y = 0 := by
    intro y ⟨j, hj, hyt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : qwScrBase ≤ (eQW j).val := by
      dsimp [eQW]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eQW j) (by omega); rw [hyt] at this; cases this)]
  have hc2 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_wb, fourM + m ≤ j.val ∧ y (eWB j) = true) →
      (cleanPrefix fitsRaw φ ∘ fQW) y = 0 := by
    intro y ⟨j, hj, hyt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : wbScrBase ≤ (eWB j).val := by
      dsimp [eWB]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eWB j) (by omega); rw [hfQW_out y _ (by omega), hyt] at this; cases this)]
  have hc3 : ∀ y : Fin W_raw → Bool, (∃ j : Fin W_qw, inW + fourM ≤ j.val ∧ y (eQW j) = true) →
      ((cleanPrefix fitsRaw φ ∘ fQW) ∘ fWB) y = 0 := by
    intro y ⟨j, hj, hyt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : qwScrBase ≤ (eQW j).val := by
      dsimp [eQW]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eQW j) (by omega)
      rw [hfQW_out _ _ (by omega), hfWB_out _ _ (by omega), hyt] at this; cases this)]
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = ((cleanPrefix fitsRaw φ ∘ fQW) ∘ fWB) ∘ fQW := by
    simp only [pRaw, run_append]
    rw [hrun_QW _ hc1, hrun_WB _ hc2, hrun_QW _ hc3]
  rw [hrun_all]
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fQW x
  let y2 := fWB y1
  let y3 := fQW y2
  have hy3_ge (r : Fin W_raw) (hr : dataW ≤ r.val) : y3 r = x r := by
    by_cases hfl : flagsBase ≤ r.val ∧ r.val < qwScrBase
    · let u : Fin fourM := ⟨r.val - flagsBase, by dsimp [qwScrBase] at hfl; omega⟩
      have hr_fin : r = ⟨flagsBase + u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
      rw [hr_fin]; dsimp only [y3]; rw [hfQW_at_flag y2 u]
      have hy2_in (q : Fin W_raw) (hq : q.val < inW) : y2 q = x q := by
        dsimp only [y2, y1]; rw [hfWB_out _ _ (by omega), hfQW_out _ _ (by omega)]
      let j : Fin m := ⟨u.val / 4, by have := u.isLt; dsimp [fourM] at *; omega⟩
      have hX_eq : (fun a : Fin s => y2 ⟨transcriptIndex s (u.val / 4) false a.val,
            (transcriptIndex_lt j false a).trans_le (by omega)⟩) =
          fun a : Fin s => x ⟨transcriptIndex s (u.val / 4) false a.val,
            (transcriptIndex_lt j false a).trans_le (by omega)⟩ :=
        funext fun a => hy2_in _ (transcriptIndex_lt j false a)
      have hY_eq : (fun a : Fin s => y2 ⟨transcriptIndex s (u.val / 4) true a.val,
            (transcriptIndex_lt j true a).trans_le (by omega)⟩) =
          fun a : Fin s => x ⟨transcriptIndex s (u.val / 4) true a.val,
            (transcriptIndex_lt j true a).trans_le (by omega)⟩ :=
        funext fun a => hy2_in _ (transcriptIndex_lt j true a)
      dsimp only
      rw [hX_eq, hY_eq]; dsimp only [y2]; rw [hfWB_out y1 _ (by omega)]
      dsimp only [y1]; rw [hfQW_at_flag x u]; dsimp only
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp only [y3, y2, y1]
      rw [hfQW_out _ r hfl, hfWB_out _ r (by omega), hfQW_out _ r hfl]
  have hclean_iff : (∀ r : Fin W_raw, dataW ≤ r.val → y3 r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    forall_congr' fun r => imp_congr_right fun hr => by rw [hy3_ge r hr]
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hval := writePrefixLayout_left_val dataW W_raw fitsRaw i
    have hfin : writePrefixLayout dataW W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : inW ≤ i.val
    · let b : Fin m := ⟨i.val - inW, by have := i.isLt; dsimp [dataW] at *; omega⟩
      have hfin_b : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨inW + b.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [hfin_b]
      change y3 ⟨inW + b.val, by omega⟩ = _
      dsimp only [y3]; rw [hfQW_out y2 _ (by dsimp; omega)]
      dsimp only [y2]; rw [hfWB_at_out y1 b]
      have hy1_out : y1 ⟨inW + b.val, by omega⟩ = x ⟨inW + b.val, by omega⟩ := by
        dsimp only [y1]; rw [hfQW_out x _ (by dsimp; omega)]
      rw [hy1_out]
      let X : Fin m → Fin s → Bool := fun j a =>
        ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl)
          ⟨transcriptIndex s j.val false a.val, (transcriptIndex_lt j false a).trans_le (Nat.le_add_right _ _)⟩
      let Y : Fin m → Fin s → Bool := fun j a =>
        ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl)
          ⟨transcriptIndex s j.val true a.val, (transcriptIndex_lt j true a).trans_le (Nat.le_add_right _ _)⟩
      have hy1_flag (u : Fin fourM) :
          y1 ⟨flagsBase + u.val, by omega⟩ =
            decide (winningQuarter (quarterCounts (X ⟨u.val / 4, by have := u.isLt; dsimp [fourM] at *; omega⟩)
              (Y ⟨u.val / 4, by have := u.isLt; dsimp [fourM] at *; omega⟩)) = ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩) := by
        dsimp only [y1]; rw [hfQW_at_flag x u, hxc _ (by dsimp; omega), Bool.false_xor]
        congr 1
      dsimp only [readoutDecoderWord]
      rw [ite_eq_left hi]
      change xor (x ⟨inW + b.val, by omega⟩) _ = xor (x (writePrefixLayout dataW W_raw fitsRaw (.inl i))) _
      rw [hfin, hfin_b]
      apply congrArg (xor _)
      have hwb_eq := winnersToBits_eq_decodeTranscript m s X Y b
      rw [← hwb_eq]
      apply congrArg (fun k : ℕ => decide (Odd k))
      apply congrArg (Exact.WeightProbe.weight : (Fin (2 * m) → Bool) → ℕ)
      funext tIdx
      apply decide_eq_decide.mpr
      refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun l => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
      · rw [hy1_flag ⟨(tIdx.val % m) * 4 + (if tIdx.val / m = 1 then 3 else 2), by
          have := Nat.mod_lt tIdx.val (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt); split_ifs <;> dsimp [fourM] <;> omega⟩]
      · rw [hy1_flag ⟨l.val * 4 + 1, by have := l.isLt; dsimp [fourM]; omega⟩,
          hy1_flag ⟨l.val * 4 + 3, by have := l.isLt; dsimp [fourM]; omega⟩]
    · change y3 ⟨i.val, by omega⟩ = _
      dsimp only [readoutDecoderWord]; rw [ite_eq_right hi]
      dsimp only [y3, y2, y1]
      rw [hfQW_out _ _ (by dsimp; omega), hfWB_out _ _ (by dsimp; omega), hfQW_out _ _ (by dsimp; omega)]
      exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitReadoutDecoder_workspace (mQ sQ : Query) :
    ∃ C, ∀ N, (emitReadoutDecoder mQ sQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitReadoutDecoder mQ sQ).workspaceBits_le⟩

end DepthReduction.Uniform.CatalyticQFTUniform
