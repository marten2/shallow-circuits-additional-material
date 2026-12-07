module

public import DepthReduction.Uniform.ArithmeticUniformManySum

/-! # Strict-Logspace Constant-Depth Arithmetic (`Phase 6B.3a`)

Public entry point exporting the complete suite of constant-depth (`≤ MainUniform.uniformDepthBound`),
polynomial-width, strict-`O(log N)`-space native quantum arithmetic primitives — both as
`Logspace.Query`-parameterized `emit*` combinators (for Wave 4 consumers) and as standalone
`Logspace.Transducer`s:

1. **Signed-coset bank & single sum-coset preparation:**
   - `emitCosetBank` / `uniformCosetBankTransducer` (`cosetBankKet u`)
   - `emitSumCoset` / `uniformSumCosetTransducer` (`Exact.SumCoset.signed (s + 1) k`, for ALL `s, k : ℕ`)
2. **All-zero test, conjunction, and equality:**
   - `emitZeroTest` / `uniformZeroTestTransducer` (`zeroTestWord m`)
   - `emitConjunction` / `uniformConjunctionTransducer` (`conjunctionWord m`)
   - `emitEquality` / `uniformEqualityTransducer` (`equalityWord w`)
3. **Out-of-place & in-place modular `2 ^ w` addition and subtraction:**
   - `emitAdder` / `uniformAdderTransducer` (`adderWord w`)
   - `emitSubtractor` / `uniformSubtractorTransducer` (`subtractorWord w`)
   - `emitInPlaceAdder` / `uniformInPlaceAdderTransducer` (`inPlaceAddInv w`)
   - `emitInPlaceSubtractor` / `uniformInPlaceSubtractorTransducer` (`inPlaceSubInv w`)
4. **Weight flags, exact threshold, and binary Hamming weight:**
   - `emitWeightFlags` / `uniformWeightFlagsTransducer` (`weightFlagsWord u`)
   - `emitExactThreshold` / `uniformExactThresholdTransducer` (`exactThresholdWord u j`)
   - `emitHammingWeight` / `uniformHammingWeightTransducer` (`hammingWeightWord u`)
5. **General `m`-row `n`-bit modular many-sum:**
   - `emitManySum` / `uniformManySumTransducer` (`sumTreeWord m n`, for ALL `m, n : ℕ`)

Every exported circuit has exact phase `+1`, clean zero-restored scratch, depth bounded by the
absolute constant `MainUniform.uniformDepthBound`, polynomial width, and strict `O(log N)` classical
transducer workspace. -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ContractingStack
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 1: Input-length query and derived Stage-B emitters -/

/-- Query returning `t.length` on every input `t` and position `i`. -/
def inputLengthQuery : Query := .counter ⟨0, 0, .set 0 .length⟩

theorem inputLengthQuery_eval (t : Input) (i : ℕ) :
    inputLengthQuery.eval t i = t.length := by
  change t.length % (t.length + 2) ^ 1 = t.length
  rw [pow_one]
  exact Nat.mod_eq_of_lt (by omega)

/-- Conjunction XOR bijection on `Fin (m + 1)`: `|x, y⟩ ↦ |x, y ⊕ [∀ i, x i = true]⟩`. -/
def conjunctionWord (m : ℕ) (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun q =>
    if q.val = m then
      xor (x q) (decide (∀ i : Fin m, x ⟨i.val, by omega⟩ = true))
    else x q

theorem conjunctionWord_involutive (m : ℕ) : Function.Involutive (conjunctionWord m) := by
  intro x; funext q
  by_cases hq : q.val = m
  · have harg : (fun i : Fin m => conjunctionWord m x ⟨i.val, by omega⟩) = fun i : Fin m => x ⟨i.val, by omega⟩ := by
      funext i; dsimp only [conjunctionWord]; rw [ite_eq_right (by omega)]
    simp only [conjunctionWord, hq, ↓reduceIte]
    change xor (xor (x q) (decide (∀ i : Fin m, x ⟨i.val, by omega⟩ = true)))
      (decide (∀ i : Fin m, conjunctionWord m x ⟨i.val, by omega⟩ = true)) = x q
    simp_rw [congrFun harg]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [conjunctionWord, hq, ↓reduceIte]

/-- Equality XOR bijection on `Fin (2 * w + 1)`: `|a, b, y⟩ ↦ |a, b, y ⊕ [a = b]⟩`. -/
def equalityWord (w : ℕ) (x : Fin (2 * w + 1) → Bool) : Fin (2 * w + 1) → Bool :=
  fun q =>
    if q.val = 2 * w then
      xor (x q) (decide (∀ i : Fin w, x ⟨i.val, by omega⟩ = x ⟨w + i.val, by omega⟩))
    else x q

theorem equalityWord_involutive (w : ℕ) : Function.Involutive (equalityWord w) := by
  intro x; funext q
  by_cases hq : q.val = 2 * w
  · have harg1 : (fun i : Fin w => equalityWord w x ⟨i.val, by omega⟩) = fun i : Fin w => x ⟨i.val, by omega⟩ := by
      funext i; dsimp only [equalityWord]; rw [ite_eq_right (by omega)]
    have harg2 : (fun i : Fin w => equalityWord w x ⟨w + i.val, by omega⟩) = fun i : Fin w => x ⟨w + i.val, by omega⟩ := by
      funext i; dsimp only [equalityWord]; rw [ite_eq_right (by omega)]
    simp only [equalityWord, hq, ↓reduceIte]
    change xor (xor (x q) (decide (∀ i : Fin w, x ⟨i.val, by omega⟩ = x ⟨w + i.val, by omega⟩)))
      (decide (∀ i : Fin w, equalityWord w x ⟨i.val, by omega⟩ = equalityWord w x ⟨w + i.val, by omega⟩)) = x q
    simp_rw [congrFun harg1, congrFun harg2]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [equalityWord, hq, ↓reduceIte]

private theorem le_stepDepthCap_of_linear {d h : ℕ} (hd : d ≤ 100 * h + 500) (hh : h = H₀) :
    d ≤ MainUniform.stepDepthCap := by
  subst hh; exact hd

/-- Constant-depth (`≤ H₀`), strict-logspace all-ones conjunction XOR emitter. -/
noncomputable def emitConjunction (mQ : Query) : Transducer :=
  let m := constQ mQ
  let zt := emitZeroTest m
  let W := constQ (declaredCircuitWidth zt)
  let mask := emitMaskX W (fun g => lessQuery g m)
  MainUniform.compileStep.comp (serialGen mask (serialGen zt mask))

theorem emitConjunction_exact (mQ : Query) (t : Input) {m : ℕ} (hm : mQ.eval t 0 = m) :
    ∃ (W : ℕ) (fits : m + 1 ≤ W) (p : Program (Fin W)),
      read ((emitConjunction mQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitConjunction mQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m + 1)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ conjunctionWord m) := by
  let m_Q := constQ mQ
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact m_Q t hm'
  obtain ⟨clZT, hbytesZT, _⟩ := decodedWidthSource (emitZeroTest m_Q) t pZT hZT_read
  have hWzt : (declaredCircuitWidth (emitZeroTest m_Q)).eval t 0 = W_zt :=
    declaredCircuitWidth_coded _ t ⟨W_zt, clZT⟩ hbytesZT 0
  let W_Q := constQ (declaredCircuitWidth (emitZeroTest m_Q))
  let maskFn : Fin W_zt → Bool := fun q => decide (q.val < m)
  obtain ⟨pM, hM_read, hM_dep, _, hM_act⟩ := emitMaskX_read W_Q (fun g => lessQuery g m_Q) t maskFn
    (by rw [constQ_eval, hWzt])
    (fun gQ i _ => by simp only [lessQuery_eval, m_Q, constQ_eval, hm, maskFn])
  let pRaw := pM ++ (pZT ++ pM)
  have hRaw_read : read ((serialGen (emitMaskX W_Q (fun g => lessQuery g m_Q))
      (serialGen (emitZeroTest m_Q) (emitMaskX W_Q (fun g => lessQuery g m_Q)))).output t).toList =
      some ⟨W_zt, pRaw⟩ :=
    serialGen_read _ _ t W_zt _ _ hM_read (serialGen_read _ _ t W_zt _ _ hZT_read hM_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = depth pZT + 8 := by
      simp only [pRaw, depth, List.length_append]
      have d1 : pM.length = 4 := hM_dep
      have d2 : pZT.length = depth pZT := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitConjunction mQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitConjunction, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, fitsZT.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitConjunction mQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsZT fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsZT φ) = cleanPrefix fitsZT (φ ∘ conjunctionWord m) by
    rw [hRaw_act, cleanPrefix_trans]
  let flipPre : (Fin (m + 1) → Bool) → Fin (m + 1) → Bool := fun v q =>
    if q.val < m then !v q else v q
  have hM_cp (ψ : Ket (Fin (m + 1))) :
      run pM (cleanPrefix fitsZT ψ) = cleanPrefix fitsZT (ψ ∘ flipPre) := by
    rw [hM_act]
    funext x; dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hc_iff : (∀ q : Fin W_zt, m + 1 ≤ q.val → maskFlipWord maskFn x q = false) ↔
        (∀ q : Fin W_zt, m + 1 ≤ q.val → x q = false) :=
      forall_congr' fun q => imp_congr_right fun hq => by
        dsimp [maskFlipWord, maskFn]; rw [decide_eq_false (by omega), Bool.xor_false]
    by_cases hxc : ∀ q : Fin W_zt, m + 1 ≤ q.val → x q = false
    · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
      apply congrArg ψ; funext i
      have hval := writePrefixLayout_left_val (m + 1) W_zt fitsZT i
      dsimp only [Function.comp_apply, maskFlipWord, maskFn, flipPre]
      rw [hval]
      by_cases hi : i.val < m
      · rw [decide_eq_true hi, Bool.xor_true, ite_eq_left hi]
      · rw [decide_eq_false hi, Bool.xor_false, ite_eq_right hi]
    · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]
  simp only [pRaw, run_append]
  rw [hM_cp φ, hZT_act (φ ∘ flipPre), hM_cp ((φ ∘ flipPre) ∘ zeroTestWord m)]
  apply congrArg (cleanPrefix fitsZT)
  funext x; dsimp only [Function.comp_apply]
  apply congrArg φ; funext i
  by_cases hi : i.val < m
  · have hine : i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    dsimp [flipPre, zeroTestWord, conjunctionWord]
    rw [ite_eq_left hi, Function.update_of_ne hine, ite_eq_left hi, ite_eq_right (by omega), Bool.not_not]
  · have him : i.val = m := by omega
    have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
    dsimp [flipPre, zeroTestWord, conjunctionWord]
    rw [hieq, ite_eq_right (by dsimp; omega), Function.update_self, ite_eq_right (by omega), ite_eq_left rfl]
    apply congrArg (xor _)
    have hiff : (∀ j : Fin m, (if j.val < m then !x ⟨j.val, by omega⟩ else x ⟨j.val, by omega⟩) = false) ↔
        (∀ j : Fin m, x ⟨j.val, by omega⟩ = true) :=
      forall_congr' fun j => by rw [ite_eq_left j.isLt]; cases x ⟨j.val, by omega⟩ <;> decide
    exact decide_eq_decide.mpr hiff

theorem emitConjunction_workspace (mQ : Query) :
    ∃ C, ∀ N, (emitConjunction mQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitConjunction mQ).workspaceBits_le⟩

/-- Constant-depth (`≤ H₀`), strict-logspace `w`-bit equality XOR emitter `|a, b, y⟩ ↦ |a, b, y ⊕ [a = b]⟩`. -/
noncomputable def emitEquality (wQ : Query) : Transducer :=
  let w := constQ wQ
  let zt := emitZeroTest w
  let W_zt := constQ (declaredCircuitWidth zt)
  let W := addQ w W_zt
  let cnotClk := emitCNOTClock W w id (fun j => addQ w j) (fun _ => smallQuery 1)
  let ztPort (j : Query) : Query := clampWireQ W (fun j' => addQ w j') j
  let tZT := routeCircuit zt W ztPort
  MainUniform.compileStep.comp (serialGen cnotClk (serialGen tZT cnotClk))

theorem emitEquality_exact (wQ : Query) (t : Input) {w : ℕ} (hw : wQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : 2 * w + 1 ≤ W) (p : Program (Fin W)),
      read ((emitEquality wQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitEquality wQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w + 1)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ equalityWord w) := by
  let w_Q := constQ wQ
  have hw' : w_Q.eval t 0 = w := by rw [constQ_eval, hw]
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact w_Q t hw'
  obtain ⟨clZT, hbytesZT, _⟩ := decodedWidthSource (emitZeroTest w_Q) t pZT hZT_read
  have hWzt : (declaredCircuitWidth (emitZeroTest w_Q)).eval t 0 = W_zt :=
    declaredCircuitWidth_coded _ t ⟨W_zt, clZT⟩ hbytesZT 0
  let W_raw := w + W_zt
  let W_raw_Q := addQ w_Q (constQ (declaredCircuitWidth (emitZeroTest w_Q)))
  have hW_e (i : ℕ) : W_raw_Q.eval t i = W_raw := by
    simp only [W_raw_Q, w_Q, addQ_eval, constQ_eval, hw, hWzt]; rfl
  let cnotClk := emitCNOTClock W_raw_Q w_Q id (fun j => addQ w_Q j) (fun _ => smallQuery 1)
  obtain ⟨pCN, hCN_read, hCN_dep, _, hCN_act⟩ := emitCNOTClock_action W_raw_Q w_Q id
    (fun j => addQ w_Q j) (fun _ => smallQuery 1) t id (fun j => w + j) (fun _ => true)
    (hW_e 0) hw' (fun _ _ _ => rfl) (fun gQ i _ => by simp only [w_Q, addQ_eval, constQ_eval, hw])
    (fun _ _ _ => smallQuery_eval 1 t _) (fun j hj => by dsimp; omega) (fun j hj => by omega)
    (fun j hj => by dsimp; omega) (fun j₁ j₂ hj₁ hj₂ hne => ⟨hne, by dsimp; omega, by dsimp; omega, by omega⟩)
  let eZT : Fin W_zt ↪ Fin W_raw := ⟨fun j => ⟨w + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let ztPort (j : Query) : Query := clampWireQ W_raw_Q (fun j' => addQ w_Q j') j
  have ⟨hTZT_read, _⟩ := routeCircuit_read_of_read (emitZeroTest w_Q) W_raw_Q ztPort t
    (fun j => if w + j < W_raw then w + j else 0) pZT eZT hZT_read hW_e
    (fun q i => by simp only [ztPort, clampWireQ, w_Q, chooseLtQ_eval, addQ_eval, constQ_eval, smallQuery_eval, hw, hW_e i])
    (fun j => by dsimp [eZT]; rw [ite_eq_left (by omega)])
    (fun j => by split_ifs <;> omega)
  let tZT := routeCircuit (emitZeroTest w_Q) W_raw_Q ztPort
  let pTZT := pZT.map (Layer.rename eZT)
  let pRaw := pCN ++ (pTZT ++ pCN)
  have hRaw_read : read ((serialGen cnotClk (serialGen tZT cnotClk)).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read cnotClk (serialGen tZT cnotClk) t W_raw pCN (pTZT ++ pCN) hCN_read
      (serialGen_read tZT cnotClk t W_raw pTZT pCN hTZT_read hCN_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = depth pZT + 2 := by
      simp only [pRaw, pTZT, depth, List.length_append, List.length_map]
      have d1 : pCN.length = 1 := hCN_dep
      have d2 : pZT.length = depth pZT := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitEquality wQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitEquality, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : 2 * w + 1 ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitEquality wQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ equalityWord w) by
    rw [hRaw_act, cleanPrefix_trans]
  let fCN : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x r =>
    if h : ∃ g : Fin w, true = true ∧ w + g.val = r.val then xor (x r) (x ⟨h.choose.val, by omega⟩) else x r
  let fZT := placedInvolutive fitsZT eZT (zeroTestWord w)
  have hfCN_at (x : Fin W_raw → Bool) (r : Fin W_raw) :
      fCN x r = if h : w ≤ r.val ∧ r.val < 2 * w then xor (x r) (x ⟨r.val - w, by omega⟩) else x r := by
    dsimp [fCN]; by_cases hr : w ≤ r.val ∧ r.val < 2 * w
    · have hex : ∃ g : Fin w, true = true ∧ w + g.val = r.val := ⟨⟨r.val - w, by omega⟩, rfl, by dsimp; omega⟩
      have hch : hex.choose.val = r.val - w := by have := hex.choose_spec.2; omega
      rw [dite_eq_left hex, dite_eq_left hr]; exact congrArg (xor (x r)) (congrArg x (Fin.ext hch))
    · have hno : ¬ ∃ g : Fin w, true = true ∧ w + g.val = r.val := by rintro ⟨g, _, heq⟩; have := g.isLt; omega
      rw [dite_eq_right hno, dite_eq_right hr]
  have hfZT_at_y (x : Fin W_raw → Bool) :
      fZT x ⟨2 * w, by omega⟩ =
        xor (x ⟨2 * w, by omega⟩) (decide (∀ i : Fin w, x ⟨w + i.val, by omega⟩ = false)) := by
    have he : eZT ⟨w, by omega⟩ = ⟨2 * w, by omega⟩ := Fin.ext (by dsimp [eZT]; omega)
    dsimp only [fZT]; rw [← he, placedInvolutive_at_data fitsZT eZT _ x ⟨w, by omega⟩]
    dsimp [zeroTestWord]; rw [Function.update_self, he]
    apply congrArg (xor _)
    exact decide_eq_decide.mpr (forall_congr' fun i => by rfl)
  have hfZT_outside_y (x : Fin W_raw → Bool) (r : Fin W_raw) (hr : r.val ≠ 2 * w) : fZT x r = x r := by
    by_cases hmem : ∃ j : Fin (w + 1), eZT ⟨j.val, j.isLt.trans_le fitsZT⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      dsimp only [fZT]; rw [placedInvolutive_at_data fitsZT eZT _ x j]
      dsimp [zeroTestWord]
      rw [Function.update_of_ne (fun h => hr (by rw [h]; dsimp [eZT]; omega))]
    · dsimp only [fZT, placedInvolutive]; rw [dite_eq_right hmem]
  have hrun_CN (ξ : Ket (Fin W_raw)) : run pCN ξ = ξ ∘ fCN := hCN_act ξ
  have hcZT : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_zt, w + 1 ≤ j.val ∧ x (eZT j) = true) →
      (cleanPrefix fitsRaw φ ∘ fCN) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    rw [ite_eq_right (fun h => by
      have h0 := h (eZT j) (by dsimp [eZT]; omega)
      rw [hfCN_at, dite_eq_right (by dsimp [eZT]; omega), hxt] at h0; cases h0)]
  have hs1 := hrun_CN (cleanPrefix fitsRaw φ)
  have hs2 := placed_cleanPrefix_perm fitsZT eZT pZT (zeroTestWord w) hZT_act (cleanPrefix fitsRaw φ ∘ fCN) hcZT
  have hs3 := hrun_CN ((cleanPrefix fitsRaw φ ∘ fCN) ∘ fZT)
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) = ((cleanPrefix fitsRaw φ ∘ fCN) ∘ fZT) ∘ fCN := by
    simp only [pRaw, run_append]; rw [hs1, hs2, hs3]
  rw [hrun_all]
  funext x; dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  have hge_eq (r : Fin W_raw) (hr : 2 * w + 1 ≤ r.val) : fCN (fZT (fCN x)) r = x r := by
    rw [hfCN_at, dite_eq_right (by omega), hfZT_outside_y _ r (by omega), hfCN_at, dite_eq_right (by omega)]
  have hc_iff : (∀ r : Fin W_raw, 2 * w + 1 ≤ r.val → fCN (fZT (fCN x)) r = false) ↔
      (∀ r : Fin W_raw, 2 * w + 1 ≤ r.val → x r = false) :=
    ⟨fun h r hr => by rw [← hge_eq r hr]; exact h r hr,
     fun h r hr => by rw [hge_eq r hr]; exact h r hr⟩
  by_cases hxc : ∀ r : Fin W_raw, 2 * w + 1 ≤ r.val → x r = false
  · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ; funext i
    have hval := writePrefixLayout_left_val (2 * w + 1) W_raw fitsRaw i
    have hfin : writePrefixLayout (2 * w + 1) W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]; rw [hfin]
    by_cases hi : i.val = 2 * w
    · dsimp [equalityWord]; rw [ite_eq_left hi]
      have hfin2w : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨2 * w, by omega⟩ := Fin.ext hi
      rw [hfin2w, hfCN_at, dite_eq_right (by dsimp; omega), hfZT_at_y, hfCN_at, dite_eq_right (by dsimp; omega), hfin, hfin2w]
      apply congrArg (xor _)
      have hiff : (∀ j : Fin w, fCN x ⟨w + j.val, by omega⟩ = false) ↔
          (∀ j : Fin w, x (writePrefixLayout (2 * w + 1) W_raw fitsRaw (.inl ⟨j.val, by omega⟩)) =
            x (writePrefixLayout (2 * w + 1) W_raw fitsRaw (.inl ⟨w + j.val, by omega⟩))) := by
        refine forall_congr' fun j => ?_
        rw [hfCN_at, dite_eq_left (by dsimp; omega)]
        have hsub : (⟨(⟨w + j.val, by omega⟩ : Fin W_raw).val - w, by omega⟩ : Fin W_raw) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
        have h1 : writePrefixLayout (2 * w + 1) W_raw fitsRaw (.inl ⟨j.val, by omega⟩) = ⟨j.val, by omega⟩ :=
          Fin.ext (writePrefixLayout_left_val (2 * w + 1) W_raw fitsRaw ⟨j.val, by omega⟩)
        have h2 : writePrefixLayout (2 * w + 1) W_raw fitsRaw (.inl ⟨w + j.val, by omega⟩) = ⟨w + j.val, by omega⟩ :=
          Fin.ext (writePrefixLayout_left_val (2 * w + 1) W_raw fitsRaw ⟨w + j.val, by omega⟩)
        rw [h1, h2]
        cases x ⟨w + j.val, by omega⟩ <;> cases x ⟨j.val, by omega⟩ <;> decide
      exact decide_eq_decide.mpr hiff
    · dsimp [equalityWord]; rw [ite_eq_right hi]
      by_cases hiw : i.val < w
      · rw [hfCN_at, dite_eq_right (by dsimp; omega), hfZT_outside_y _ _ (by dsimp; omega), hfCN_at, dite_eq_right (by dsimp; omega)]
        exact congrArg x hfin.symm
      · rw [hfCN_at, dite_eq_left (by dsimp; omega), hfZT_outside_y _ _ (by dsimp; omega),
          hfZT_outside_y _ _ (by dsimp; omega), hfCN_at, dite_eq_left (by dsimp; omega),
          hfCN_at, dite_eq_right (by dsimp; omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact congrArg x hfin.symm
  · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]

theorem emitEquality_workspace (wQ : Query) :
    ∃ C, ∀ N, (emitEquality wQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitEquality wQ).workspaceBits_le⟩

/-- Constant-depth (`≤ H₀`), strict-logspace out-of-place `w`-bit XOR subtractor emitter. -/
noncomputable def emitSubtractor (wQ : Query) : Transducer :=
  MainUniform.compileStep.comp (emitSubtractorFromAdder wQ (emitAdder wQ))

theorem emitSubtractor_exact (wQ : Query) (t : Input) {w : ℕ} (hw : wQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : 3 * w ≤ W) (p : Program (Fin W)),
      read ((emitSubtractor wQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitSubtractor wQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (3 * w)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ subtractorWord w) := by
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact wQ t hw
  obtain ⟨pRaw, hRaw_read, hRaw_dep, _, hRaw_act⟩ :=
    emitSubtractorFromAdder_read wQ (emitAdder wQ) t fitsAdd pAdd hw hAdd_read hAdd_act
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap := by
    rw [hRaw_dep]; exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hcap
  have hq_read' : read ((emitSubtractor wQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitSubtractor, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, fitsAdd.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitSubtractor wQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsAdd fitsFin φ, hq_act, hRaw_act φ, cleanPrefix_trans]

theorem emitSubtractor_workspace (wQ : Query) :
    ∃ C, ∀ N, (emitSubtractor wQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitSubtractor wQ).workspaceBits_le⟩

/-- Constant-depth (`≤ H₀`), strict-logspace in-place `w`-bit modular adder emitter. -/
noncomputable def emitInPlaceAdder (wQ : Query) : Transducer :=
  MainUniform.compileStep.comp (emitInPlaceAdderFromAdder wQ (emitAdder wQ))

theorem emitInPlaceAdder_exact (wQ : Query) (t : Input) {w : ℕ} (hw : wQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : 2 * w ≤ W) (p : Program (Fin W)),
      read ((emitInPlaceAdder wQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitInPlaceAdder wQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ inPlaceAddInv w) := by
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact wQ t hw
  obtain ⟨pRaw, hRaw_read, hRaw_dep, _, hRaw_act⟩ :=
    emitInPlaceAdderFromAdder_read wQ (emitAdder wQ) t fitsAdd pAdd hw hAdd_read hAdd_act
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap := by
    rw [hRaw_dep]; exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hcap
  have hq_read' : read ((emitInPlaceAdder wQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitInPlaceAdder, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, (show 2 * w ≤ W_add by omega).trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitInPlaceAdder wQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans (show 2 * w ≤ W_add by omega) fitsFin φ, hq_act, hRaw_act φ, cleanPrefix_trans]

theorem emitInPlaceAdder_workspace (wQ : Query) :
    ∃ C, ∀ N, (emitInPlaceAdder wQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitInPlaceAdder wQ).workspaceBits_le⟩

/-- Constant-depth (`≤ H₀`), strict-logspace in-place `w`-bit modular subtractor emitter. -/
noncomputable def emitInPlaceSubtractor (wQ : Query) : Transducer :=
  MainUniform.compileStep.comp (emitInPlaceSubtractorFromAdder wQ (emitAdder wQ))

theorem emitInPlaceSubtractor_exact (wQ : Query) (t : Input) {w : ℕ} (hw : wQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : 2 * w ≤ W) (p : Program (Fin W)),
      read ((emitInPlaceSubtractor wQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitInPlaceSubtractor wQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ inPlaceSubInv w) := by
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact wQ t hw
  obtain ⟨pRaw, hRaw_read, hRaw_dep, _, hRaw_act⟩ :=
    emitInPlaceSubtractorFromAdder_read wQ (emitAdder wQ) t fitsAdd pAdd hw hAdd_read hAdd_act
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap := by
    rw [hRaw_dep]; exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hcap
  have hq_read' : read ((emitInPlaceSubtractor wQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitInPlaceSubtractor, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, (show 2 * w ≤ W_add by omega).trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitInPlaceSubtractor wQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans (show 2 * w ≤ W_add by omega) fitsFin φ, hq_act, hRaw_act φ, cleanPrefix_trans]

theorem emitInPlaceSubtractor_workspace (wQ : Query) :
    ∃ C, ∀ N, (emitInPlaceSubtractor wQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitInPlaceSubtractor wQ).workspaceBits_le⟩

/-! ## Section 2: General Single Sum-Coset Emitter `emitSumCoset` (for ALL `s, k : ℕ`) -/

/-- Constant-depth (`≤ H₀`), polynomial-width, strict-logspace emitter preparing the exact signed
sum-coset state `Exact.SumCoset.signed (s + 1) k` (on `Fin ((s + 1) * (k + 1))` via `finProdFinEquiv`),
for ALL `s, k : ℕ`. -/
noncomputable def emitSumCoset (sQ kQ : Query) : Transducer :=
  let s := constQ sQ
  let k := constQ kQ
  let s1 := addQ s (smallQuery 1)
  let k1 := addQ k (smallQuery 1)
  let dataW := mulQ s1 k1
  let msM := emitManySum s k1
  let subM := emitInPlaceSubtractor k1
  let msDataW := addQ (mulQ s k1) k1
  let msScr := subQ (constQ (declaredCircuitWidth msM)) msDataW
  let subScr := subQ (constQ (declaredCircuitWidth subM)) (mulQ (smallQuery 2) k1)
  let tailSumBase := dataW
  let msScrBase := addQ tailSumBase k1
  let subScrBase := addQ msScrBase msScr
  let W := addQ subScrBase subScr
  let tSeed := padCircuitWidth (emitSingleCosetSeed s k) W
  let msPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' (mulQ s k1) (addQ k1 j')
        (chooseLtQ j' msDataW (addQ tailSumBase (subQ j' (mulQ s k1)))
          (addQ msScrBase (subQ j' msDataW)))) j
  let subPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' k1 (addQ tailSumBase j')
        (chooseLtQ j' (mulQ (smallQuery 2) k1) (subQ j' k1)
          (addQ subScrBase (subQ j' (mulQ (smallQuery 2) k1))))) j
  let tMS := routeCircuit msM W msPort
  let tSub := routeCircuit subM W subPort
  MainUniform.compileStep.comp (serialGen tSeed (serialGen tMS (serialGen tSub tMS)))

theorem emitSumCoset_exact (sQ kQ : Query) (t : Input) {s k : ℕ}
    (hs : sQ.eval t 0 = s) (hk : kQ.eval t 0 = k) :
    ∃ (W : ℕ) (fits : (s + 1) * (k + 1) ≤ W) (p : Program (Fin W)),
      read ((emitSumCoset sQ kQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitSumCoset sQ kQ).lengthQuery.outputDegree ∧
      run p (basis fun _ => false) =
        cleanPrefix fits (relabel finProdFinEquiv (Exact.SumCoset.signed (s + 1) k)) := by
  let s_Q := constQ sQ
  let k_Q := constQ kQ
  let s1_Q := addQ s_Q (smallQuery 1)
  let k1_Q := addQ k_Q (smallQuery 1)
  have hs' : s_Q.eval t 0 = s := by rw [constQ_eval, hs]
  have hk' : k_Q.eval t 0 = k := by rw [constQ_eval, hk]
  have hk1' : k1_Q.eval t 0 = k + 1 := by simp only [k1_Q, addQ_eval, smallQuery_eval, hk']
  obtain ⟨pSeed0, hSeed0_read, hSeed0_dep, _, hSeed0_act⟩ := emitSingleCosetSeed_read s_Q k_Q t hs' hk'
  obtain ⟨W_ms, fitsMS, pMS, hMS_read, hMS_dep, _, hMS_act⟩ := emitManySum_exact s_Q k1_Q t hs' hk1'
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, _, hSub_act⟩ := emitInPlaceSubtractor_exact k1_Q t hk1'
  obtain ⟨clMS, hbytesMS, _⟩ := decodedWidthSource (emitManySum s_Q k1_Q) t pMS hMS_read
  have hWms : (declaredCircuitWidth (emitManySum s_Q k1_Q)).eval t 0 = W_ms :=
    declaredCircuitWidth_coded _ t ⟨W_ms, clMS⟩ hbytesMS 0
  obtain ⟨clSub, hbytesSub, _⟩ := decodedWidthSource (emitInPlaceSubtractor k1_Q) t pSub hSub_read
  have hWsub : (declaredCircuitWidth (emitInPlaceSubtractor k1_Q)).eval t 0 = W_sub :=
    declaredCircuitWidth_coded _ t ⟨W_sub, clSub⟩ hbytesSub 0
  let dataW := (s + 1) * (k + 1)
  let msDataW := s * (k + 1) + (k + 1)
  let msScr := W_ms - msDataW
  let subScr := W_sub - 2 * (k + 1)
  let tailSumBase := dataW
  let msScrBase := tailSumBase + (k + 1)
  let subScrBase := msScrBase + msScr
  let W_raw := subScrBase + subScr
  have hdataW_eq : dataW = k + 1 + s * (k + 1) := by dsimp [dataW]; ring
  let dataW_Q := mulQ s1_Q k1_Q
  let msDataW_Q := addQ (mulQ s_Q k1_Q) k1_Q
  let msScr_Q := subQ (constQ (declaredCircuitWidth (emitManySum s_Q k1_Q))) msDataW_Q
  let subScr_Q := subQ (constQ (declaredCircuitWidth (emitInPlaceSubtractor k1_Q))) (mulQ (smallQuery 2) k1_Q)
  let msScrBase_Q := addQ dataW_Q k1_Q
  let subScrBase_Q := addQ msScrBase_Q msScr_Q
  let W_raw_Q := addQ subScrBase_Q subScr_Q
  have hQ (i : ℕ) :
      s_Q.eval t i = s ∧ k_Q.eval t i = k ∧ s1_Q.eval t i = s + 1 ∧ k1_Q.eval t i = k + 1 ∧
      dataW_Q.eval t i = dataW ∧ msDataW_Q.eval t i = msDataW ∧ msScr_Q.eval t i = msScr ∧
      subScr_Q.eval t i = subScr ∧ msScrBase_Q.eval t i = msScrBase ∧
      subScrBase_Q.eval t i = subScrBase ∧ W_raw_Q.eval t i = W_raw := by
    have h1 : s_Q.eval t i = s := by rw [constQ_eval, hs]
    have h2 : k_Q.eval t i = k := by rw [constQ_eval, hk]
    have h3 : s1_Q.eval t i = s + 1 := by simp only [s1_Q, addQ_eval, smallQuery_eval, h1]
    have h4 : k1_Q.eval t i = k + 1 := by simp only [k1_Q, addQ_eval, smallQuery_eval, h2]
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [dataW_Q, msDataW_Q, msScr_Q, subScr_Q, msScrBase_Q, subScrBase_Q, W_raw_Q,
      addQ_eval, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, h1, h3, h4, hWms, hWsub] <;> rfl
  have fitsRaw : dataW ≤ W_raw := by omega
  let tSeed := padCircuitWidth (emitSingleCosetSeed s_Q k_Q) W_raw_Q
  have ⟨hTSeed_read, _⟩ := padCircuitWidth_read_and_length (emitSingleCosetSeed s_Q k_Q) W_raw_Q t
    pSeed0 fitsRaw hSeed0_read (hQ 0).2.2.2.2.2.2.2.2.2.2
  have heMS_lt (j : Fin W_ms) :
      (if j.val < s * (k + 1) then (k + 1) + j.val
       else if j.val < msDataW then tailSumBase + (j.val - s * (k + 1))
       else msScrBase + (j.val - msDataW)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eMS : Fin W_ms ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < s * (k + 1) then (k + 1) + j.val
      else if j.val < msDataW then tailSumBase + (j.val - s * (k + 1))
      else msScrBase + (j.val - msDataW), heMS_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let msPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' => chooseLtQ j' (mulQ s_Q k1_Q) (addQ k1_Q j')
      (chooseLtQ j' msDataW_Q (addQ dataW_Q (subQ j' (mulQ s_Q k1_Q)))
        (addQ msScrBase_Q (subQ j' msDataW_Q)))) j
  have ⟨hTMS_read, _⟩ := routeCircuit_read_of_read (emitManySum s_Q k1_Q) W_raw_Q msPort
    t (fun j => let v := if j < s * (k + 1) then (k + 1) + j else if j < msDataW then tailSumBase + (j - s * (k + 1)) else msScrBase + (j - msDataW); if v < W_raw then v else 0)
    pMS eMS hMS_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [msPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        hq.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eMS]; rw [ite_eq_left (heMS_lt j)])
    (fun j => by have hWpos : 0 < W_raw := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos k)) (by omega); dsimp only; split_ifs <;> omega)
  have heSub_lt (j : Fin W_sub) :
      (if j.val < k + 1 then tailSumBase + j.val
       else if j.val < 2 * (k + 1) then j.val - (k + 1)
       else subScrBase + (j.val - 2 * (k + 1))) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eSub : Fin W_sub ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < k + 1 then tailSumBase + j.val
      else if j.val < 2 * (k + 1) then j.val - (k + 1)
      else subScrBase + (j.val - 2 * (k + 1)), heSub_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let subPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' => chooseLtQ j' k1_Q (addQ dataW_Q j')
      (chooseLtQ j' (mulQ (smallQuery 2) k1_Q) (subQ j' k1_Q)
        (addQ subScrBase_Q (subQ j' (mulQ (smallQuery 2) k1_Q))))) j
  have ⟨hTSub_read, _⟩ := routeCircuit_read_of_read (emitInPlaceSubtractor k1_Q) W_raw_Q subPort
    t (fun j => let v := if j < k + 1 then tailSumBase + j else if j < 2 * (k + 1) then j - (k + 1) else subScrBase + (j - 2 * (k + 1)); if v < W_raw then v else 0)
    pSub eSub hSub_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [subPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [eSub]; rw [ite_eq_left (heSub_lt j)])
    (fun j => by have hWpos : 0 < W_raw := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos k)) (by omega); dsimp only; split_ifs <;> omega)
  let tMS := routeCircuit (emitManySum s_Q k1_Q) W_raw_Q msPort
  let tSub := routeCircuit (emitInPlaceSubtractor k1_Q) W_raw_Q subPort
  let pSeed := pSeed0.map (Layer.rename (Fin.castLEEmb fitsRaw))
  let pTMS := pMS.map (Layer.rename eMS)
  let pTSub := pSub.map (Layer.rename eSub)
  let pRaw := pSeed ++ (pTMS ++ (pTSub ++ pTMS))
  have hRaw_read : read ((serialGen tSeed (serialGen tMS (serialGen tSub tMS))).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read tSeed (serialGen tMS (serialGen tSub tMS)) t W_raw pSeed (pTMS ++ (pTSub ++ pTMS)) hTSeed_read
      (serialGen_read tMS (serialGen tSub tMS) t W_raw pTMS (pTSub ++ pTMS) hTMS_read
        (serialGen_read tSub tMS t W_raw pTSub pTMS hTSub_read hTMS_read))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 3 + 2 * depth pMS + depth pSub := by
      simp only [pRaw, pSeed, pTMS, pTSub, depth, List.length_append, List.length_map]
      have d1 : pSeed0.length = 3 := hSeed0_dep
      have d2 : pMS.length = depth pMS := rfl
      have d3 : pSub.length = depth pSub := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitSumCoset sQ kQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitSumCoset, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitSumCoset sQ kQ) q hq_read', ?_⟩
  -- Reduce `basis 0` to `cleanPrefix fitsFin (basis 0)` and evaluate `pRaw`!
  have h0_fin : (basis (fun _ : Fin W => false) : Ket (Fin W)) =
      cleanPrefix fitsFin (basis fun _ : Fin W_raw => false) := by
    funext x; simp only [basis, cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    by_cases hx : x = fun _ => false
    · subst hx; simp
    · rw [ite_eq_right hx]
      by_cases hc : ∀ r : Fin W, W_raw ≤ r.val → x r = false
      · rw [ite_eq_left hc]
        have hne : ((x ∘ writePrefixLayout W_raw W fitsFin) ∘ Sum.inl) ≠ fun _ => false := by
          intro heq; apply hx; funext r
          by_cases hr : r.val < W_raw
          · exact (congrArg x (Fin.ext (writePrefixLayout_left_val W_raw W fitsFin ⟨r.val, hr⟩).symm)).trans
              (congrFun heq ⟨r.val, hr⟩)
          · exact hc r (by omega)
        rw [ite_eq_right hne]
      · rw [ite_eq_right hc]
  rw [h0_fin, hq_act]
  suffices hRaw_act : run pRaw (basis fun _ : Fin W_raw => false) =
      cleanPrefix fitsRaw (relabel finProdFinEquiv (Exact.SumCoset.signed (s + 1) k)) by
    rw [hRaw_act, cleanPrefix_trans]
  have h0_raw : (basis (fun _ : Fin W_raw => false) : Ket (Fin W_raw)) =
      cleanPrefix fitsRaw (basis fun _ : Fin dataW => false) := by
    funext x; simp only [basis, cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    by_cases hx : x = fun _ => false
    · subst hx; simp
    · rw [ite_eq_right hx]
      by_cases hc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
      · rw [ite_eq_left hc]
        have hne : ((x ∘ writePrefixLayout dataW W_raw fitsRaw) ∘ Sum.inl) ≠ fun _ => false := by
          intro heq; apply hx; funext r
          by_cases hr : r.val < dataW
          · exact (congrArg x (Fin.ext (writePrefixLayout_left_val dataW W_raw fitsRaw ⟨r.val, hr⟩).symm)).trans
              (congrFun heq ⟨r.val, hr⟩)
          · exact hc r (by omega)
        rw [ite_eq_right hne]
      · rw [ite_eq_right hc]
  -- Evaluate `pSeed`, `pTMS`, `pTSub`, `pTMS`!
  let fMS := placedInvolutive fitsMS eMS (sumTreeWord s (k + 1))
  have hbW (b : Fin (k + 1)) : tailSumBase + b.val < W_raw :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt tailSumBase)
      (Nat.le_trans (Nat.le_add_right _ msScr) (Nat.le_add_right _ subScr))
  have hfMS_at_tail (x : Fin W_raw → Bool) (b : Fin (k + 1)) :
      fMS x ⟨tailSumBase + b.val, hbW b⟩ =
        xor (x ⟨tailSumBase + b.val, hbW b⟩)
          ((∑ i : Fin s, wordVal (fun j : Fin (k + 1) =>
            x ⟨(k + 1) + (i.val * (k + 1) + j.val), by
              have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega⟩)).testBit b.val) := by
    have he : eMS ⟨s * (k + 1) + b.val, by omega⟩ = ⟨tailSumBase + b.val, hbW b⟩ := by
      apply Fin.ext; dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fMS]; rw [← he, placedInvolutive_at_data fitsMS eMS _ x ⟨s * (k + 1) + b.val, by omega⟩]
    dsimp [sumTreeWord]; rw [ite_eq_left (by omega), show s * (k + 1) + b.val - s * (k + 1) = b.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun n : ℕ => n.testBit b.val)
    apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext j
    apply congrArg x; apply Fin.ext; dsimp [eMS]
    have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this
    rw [ite_eq_left (by omega)]
  have hfMS_outside_tail (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (tailSumBase ≤ r.val ∧ r.val < msScrBase)) : fMS x r = x r := by
    by_cases hmem : ∃ j : Fin msDataW, eMS ⟨j.val, j.isLt.trans_le fitsMS⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hjs : j.val < s * (k + 1)
      · dsimp only [fMS]; rw [placedInvolutive_at_data fitsMS eMS _ x j]; dsimp [sumTreeWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eMS]; rw [ite_eq_right hjs, ite_eq_left j.isLt]; omega
    · dsimp only [fMS, placedInvolutive]; rw [dite_eq_right hmem]
  -- Action of `pTSub` via `placeProg` directly using `relabel (placeEquiv eSub)`!
  let fSub : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x r =>
    if h : r.val < k + 1 then
      (wordVal (fun j : Fin (k + 1) => x ⟨j.val, by omega⟩) +
       wordVal (fun j : Fin (k + 1) => x ⟨tailSumBase + j.val, hbW j⟩)).testBit r.val
    else x r
  have hpTSub_act (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_sub, 2 * (k + 1) ≤ j.val ∧ x (eSub j) = true) → ξ x = 0) :
      run pTSub ξ = ξ ∘ fSub := by
    classical
    let pe := Manuscript.Pair.placeEquiv eSub
    have hback : relabel pe (relabel pe.symm ξ) = ξ := by funext x; simp [relabel, Function.comp_def]
    dsimp only [pTSub]
    conv_lhs => rw [← hback, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg, rename_run]
    funext x
    change run (parallel pSub ([] : Program (Manuscript.Pair.PlaceOut eSub))) (relabel pe.symm ξ) (x ∘ pe) = _
    have hsplit : Sum.elim (x ∘ pe ∘ Sum.inl) (x ∘ pe ∘ Sum.inr) = x ∘ pe := by funext u; cases u <;> rfl
    rw [← hsplit]
    change Spectator.slice (run (parallel pSub ([] : Program (Manuscript.Pair.PlaceOut eSub)))
        (relabel pe.symm ξ)) (x ∘ pe ∘ Sum.inr) (x ∘ pe ∘ Sum.inl) = _
    rw [Spectator.parallel_slice pSub (relabel pe.symm ξ) (x ∘ pe ∘ Sum.inr)]
    let sliceKet : Ket (Fin (2 * (k + 1))) := fun v =>
      Spectator.slice (relabel pe.symm ξ) (x ∘ pe ∘ Sum.inr)
        (fun j => if hj : j.val < 2 * (k + 1) then v ⟨j.val, hj⟩ else false)
    have hslice_eq : Spectator.slice (relabel pe.symm ξ) (x ∘ pe ∘ Sum.inr) =
        cleanPrefix fitsSub sliceKet := by
      funext u
      simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, sliceKet, writePrefixClean_iff]
      by_cases hu : ∀ j : Fin W_sub, 2 * (k + 1) ≤ j.val → u j = false
      · rw [ite_eq_left hu]
        apply congrArg (Spectator.slice (relabel pe.symm ξ) (x ∘ pe ∘ Sum.inr))
        funext j
        by_cases hj : j.val < 2 * (k + 1)
        · rw [dite_eq_left hj]
          exact congrArg u (Fin.ext (writePrefixLayout_left_val (2 * (k + 1)) W_sub fitsSub ⟨j.val, hj⟩).symm)
        · rw [dite_eq_right hj]; exact hu j (by omega)
      · rw [ite_eq_right hu]
        have hex : ∃ j : Fin W_sub, 2 * (k + 1) ≤ j.val ∧ u j = true := by
          by_contra hall; apply hu; intro j hj
          cases hju : u j with
          | false => rfl
          | true => exact (hall ⟨j, hj, hju⟩).elim
        obtain ⟨j, hj, hju⟩ := hex
        change ξ (Sum.elim u (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = 0
        apply hξ _ ⟨j, hj, ?_⟩
        have hpe : pe (.inl j) = eSub j := Manuscript.Pair.placeEquiv_inl eSub j
        rw [← hpe]; simp [Function.comp_def, hju]
    rw [hslice_eq, hSub_act sliceKet]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, sliceKet]
    simp only [show (∀ a : Fin (W_sub - 2 * (k + 1)),
        x (pe (Sum.inl (writePrefixLayout (2 * (k + 1)) W_sub fitsSub (.inr a)))) = false) ↔
        ∀ j : Fin W_sub, 2 * (k + 1) ≤ j.val → (x ∘ pe ∘ Sum.inl) j = false from
      writePrefixClean_iff fitsSub (x ∘ pe ∘ Sum.inl)]
    by_cases hclean_u : ∀ j : Fin W_sub, 2 * (k + 1) ≤ j.val → (x ∘ pe ∘ Sum.inl) j = false
    · rw [ite_eq_left hclean_u]
      change ξ (Sum.elim _ (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = ξ (fSub x)
      apply congrArg ξ; funext r
      obtain ⟨u, rfl⟩ := pe.surjective r
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases u with j | ⟨q, hq⟩
      · have hpe : pe (.inl j) = eSub j := Manuscript.Pair.placeEquiv_inl eSub j
        rw [hpe]; dsimp only [Sum.elim_inl]
        by_cases hj : j.val < 2 * (k + 1)
        · rw [dite_eq_left hj]
          by_cases hjk : j.val < k + 1
          · dsimp [inPlaceSubInv]; rw [ite_eq_right (by omega)]
            have hval := writePrefixLayout_left_val (2 * (k + 1)) W_sub fitsSub ⟨j.val, hj⟩
            have he_val : (eSub j).val = tailSumBase + j.val := by dsimp [eSub]; rw [ite_eq_left hjk]
            dsimp [fSub]; rw [ite_eq_right (by omega)]
            have hpe_j : pe (.inl (writePrefixLayout (2 * (k + 1)) W_sub fitsSub (.inl ⟨j.val, hj⟩))) = eSub j := by
              rw [Manuscript.Pair.placeEquiv_inl]; exact congrArg eSub (Fin.ext hval)
            exact congrArg x hpe_j
          · dsimp [inPlaceSubInv]; rw [ite_eq_left (by omega)]
            have he_val : (eSub j).val = j.val - (k + 1) := by dsimp [eSub]; rw [ite_eq_right hjk, ite_eq_left hj]
            dsimp [fSub]; rw [ite_eq_left (by omega), he_val]
            apply congrArg (fun n : ℕ => n.testBit (j.val - (k + 1)))
            apply congrArg₂ (· + ·)
            · apply congrArg wordVal; funext b
              rw [Manuscript.Pair.placeEquiv_inl]
              apply congrArg x; apply Fin.ext
              dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
            · apply congrArg wordVal; funext b
              rw [Manuscript.Pair.placeEquiv_inl]
              apply congrArg x; apply Fin.ext
              dsimp [eSub]; rw [ite_eq_left b.isLt]
        · rw [dite_eq_right hj]
          have hge : 2 * (k + 1) ≤ j.val := by omega
          have he_val : (eSub j).val = subScrBase + (j.val - 2 * (k + 1)) := by
            dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right hj]
          dsimp [fSub]; rw [ite_eq_right (by omega)]
          have hx0 := hclean_u j hge
          dsimp only [Function.comp_apply] at hx0; rw [Manuscript.Pair.placeEquiv_inl] at hx0
          exact hx0.symm
      · have hpe : pe (.inr ⟨q, hq⟩) = q := Manuscript.Pair.placeEquiv_inr eSub ⟨q, hq⟩
        rw [hpe]; dsimp only [Sum.elim_inr, Function.comp_apply]; rw [hpe]
        have hqge : k + 1 ≤ q.val := by
          by_contra hlt; apply hq
          refine ⟨⟨k + 1 + q.val, by omega⟩, Fin.ext (by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega)⟩
        dsimp [fSub]; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hclean_u]
      have hex : ∃ j : Fin W_sub, 2 * (k + 1) ≤ j.val ∧ x (eSub j) = true := by
        by_contra hall; apply hclean_u; intro j hj
        dsimp only [Function.comp_apply]; rw [Manuscript.Pair.placeEquiv_inl]
        cases hxj : x (eSub j) with
        | false => rfl
        | true => exact (hall ⟨j, hj, hxj⟩).elim
      obtain ⟨j, hj, hxj⟩ := hex
      symm; apply hξ (fSub x) ⟨j, hj, ?_⟩
      have he_val : (eSub j).val = subScrBase + (j.val - 2 * (k + 1)) := by
        dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp [fSub]; rw [ite_eq_right (by omega)]; exact hxj
  -- Execute the 4 stages of `pRaw`!
  simp only [pRaw, run_append]
  rw [h0_raw, run_pad_cleanPrefix fitsRaw pSeed0, hSeed0_act]
  have hcMS1 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_ms, msDataW ≤ j.val ∧ x (eMS j) = true) →
      cleanPrefix fitsRaw (relabel finProdFinEquiv (Exact.SumCosetPrep.signedSeed s k)) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : dataW ≤ (eMS j).val := by dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eMS j) hge; rw [hxt] at this; cases this)]
  rw [placed_cleanPrefix_perm fitsMS eMS pMS (sumTreeWord s (k + 1)) hMS_act _ hcMS1]
  have hcSub : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_sub, 2 * (k + 1) ≤ j.val ∧ x (eSub j) = true) →
      (cleanPrefix fitsRaw (relabel finProdFinEquiv (Exact.SumCosetPrep.signedSeed s k)) ∘ fMS) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : subScrBase ≤ (eSub j).val := by dsimp [eSub]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eSub j) (by omega); rw [hfMS_outside_tail x _ (by omega), hxt] at this; cases this)]
  rw [hpTSub_act _ hcSub]
  have hcMS2 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_ms, msDataW ≤ j.val ∧ x (eMS j) = true) →
      ((cleanPrefix fitsRaw (relabel finProdFinEquiv (Exact.SumCosetPrep.signedSeed s k)) ∘ fMS) ∘ fSub) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : msScrBase ≤ (eMS j).val := by dsimp [eMS]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eMS j) (by omega)
      rw [hfMS_outside_tail _ _ (by omega)] at this
      dsimp [fSub] at this; rw [ite_eq_right (by omega), hxt] at this; cases this)]
  rw [placed_cleanPrefix_perm fitsMS eMS pMS (sumTreeWord s (k + 1)) hMS_act _ hcMS2]
  -- Pointwise check against `Exact.SumCosetPrep.prepare_signed s k`!
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y := fMS x
  let z := fSub y
  let w := fMS z
  have hge_eq (r : Fin W_raw) (hr : dataW ≤ r.val) : w r = x r := by
    by_cases htail : tailSumBase ≤ r.val ∧ r.val < msScrBase
    · let b : Fin (k + 1) := ⟨r.val - tailSumBase, by omega⟩
      have hr_fin : r = ⟨tailSumBase + b.val, hbW b⟩ := Fin.ext (by dsimp [b]; omega)
      rw [hr_fin]
      have hsame : (∑ i : Fin s, wordVal (fun j : Fin (k + 1) => z ⟨(k + 1) + (i.val * (k + 1) + j.val), by
            have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega⟩)) =
          ∑ i : Fin s, wordVal (fun j : Fin (k + 1) => x ⟨(k + 1) + (i.val * (k + 1) + j.val), by
            have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega⟩) := by
        apply Finset.sum_congr rfl; intro i _; apply congrArg wordVal; funext j
        dsimp [z, fSub]; rw [ite_eq_right (by omega)]
        exact hfMS_outside_tail x _ (by
          dsimp; have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega)
      dsimp [w]; rw [hfMS_at_tail z b, hsame]
      dsimp [z, fSub]; rw [ite_eq_right (by omega)]
      dsimp [y]; rw [hfMS_at_tail x b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp [w]; rw [hfMS_outside_tail z r htail]
      dsimp [z, fSub]; rw [ite_eq_right (by omega)]
      exact hfMS_outside_tail x r htail
  have hc_iff : (∀ r : Fin W_raw, dataW ≤ r.val → w r = false) ↔
      (∀ r : Fin W_raw, dataW ≤ r.val → x r = false) :=
    ⟨fun h r hr => by rw [← hge_eq r hr]; exact h r hr,
     fun h r hr => by rw [hge_eq r hr]; exact h r hr⟩
  by_cases hxc : ∀ r : Fin W_raw, dataW ≤ r.val → x r = false
  · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
    rw [← Exact.SumCosetPrep.prepare_signed s k]
    dsimp only [Function.comp_apply]
    apply congrArg (Exact.SumCosetPrep.signedSeed s k)
    funext ⟨row, b⟩
    have hidx : (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv (row, b)))).val =
        row.val * (k + 1) + b.val := by
      rw [writePrefixLayout_left_val]; exact finProdFinEquiv_val row b
    have hlt_dw : (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv (row, b)))).val < dataW := by
      rw [writePrefixLayout_left_val]; exact (finProdFinEquiv (row, b)).isLt
    have hw_z : w (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv (row, b)))) =
        z (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv (row, b)))) :=
      hfMS_outside_tail z _ (fun h => absurd h.1 (not_le.mpr hlt_dw))
    let xV : Fin (s + 1) × Fin (k + 1) → Bool := fun p =>
      x (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv p)))
    change w (writePrefixLayout dataW W_raw fitsRaw (.inl (finProdFinEquiv (row, b)))) =
      ((Exact.SumCosetPrep.perm s (k + 1)).symm xV) (row, b)
    rw [hw_z]
    have hperm_at : ((Exact.SumCosetPrep.perm s (k + 1)).symm xV) (row, b) =
        Catalyst.Encoding.binary (k + 1)
          ((Exact.SumCosetPrep.subtractTail s (k + 1)).symm (Exact.SumCoset.words (s + 1) (k + 1) xV) row) b := by
      simp [Exact.SumCosetPrep.perm, Exact.SumCoset.words]
    rw [hperm_at]
    cases row using Fin.cases with
    | zero =>
      -- Pivot row `row = 0`: `z` adds `tailSum` to row `0` mod `2^(k+1)`!
      dsimp [Exact.SumCosetPrep.subtractTail, z, fSub]
      rw [ite_eq_left (by rw [finProdFinEquiv_val]; dsimp; omega), finProdFinEquiv_val]
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Fin.cons_zero]
      have hbin_eq : ∀ u : ZMod (2 ^ (k + 1)), Catalyst.Encoding.binary (k + 1) u b = u.val.testBit b.val := by
        intro u; rw [← wordVal_testBit (Catalyst.Encoding.binary (k + 1) u) b, ← wordVal_eq_binary_val]
        simp
      rw [hbin_eq]
      have hw0 : (Exact.SumCoset.words (s + 1) (k + 1) xV 0) =
          (wordVal (fun j : Fin (k + 1) => y ⟨j.val, by omega⟩) : ZMod (2 ^ (k + 1))) := by
        simp only [Exact.SumCoset.words, Equiv.trans_apply, Equiv.piCongrRight_apply,
          Pi.map_apply, Equiv.curry_apply]
        rw [binary_symm_eq_natCast]
        apply congrArg (Nat.cast : ℕ → ZMod (2 ^ (k + 1))); apply congrArg wordVal; funext j
        dsimp [y, xV]
        rw [hfMS_outside_tail x _ (by dsimp; omega)]
        apply congrArg x; apply Fin.ext
        rw [writePrefixLayout_left_val, finProdFinEquiv_val]; simp
      have hwtail : (∑ i : Fin s, Exact.SumCoset.words (s + 1) (k + 1) xV i.succ) =
          (wordVal (fun j : Fin (k + 1) => y ⟨tailSumBase + j.val, hbW j⟩) : ZMod (2 ^ (k + 1))) := by
        have hsum_cast : (∑ i : Fin s, Exact.SumCoset.words (s + 1) (k + 1) xV i.succ) =
            ((∑ i : Fin s, wordVal (fun j : Fin (k + 1) =>
              x ⟨(k + 1) + (i.val * (k + 1) + j.val), by
                have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega⟩) : ℕ) : ZMod (2 ^ (k + 1))) := by
          rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro i _
          simp only [Exact.SumCoset.words, Equiv.trans_apply, Equiv.piCongrRight_apply,
            Pi.map_apply, Equiv.curry_apply]
          rw [binary_symm_eq_natCast]
          apply congrArg (Nat.cast : ℕ → ZMod (2 ^ (k + 1))); apply congrArg wordVal; funext j; dsimp [xV]
          apply congrArg x; apply Fin.ext
          rw [writePrefixLayout_left_val, finProdFinEquiv_val]; dsimp; ring
        rw [hsum_cast]; apply ZMod.val_injective
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt _)]
        have hbits : (fun j : Fin (k + 1) => y ⟨tailSumBase + j.val, hbW j⟩) =
            (fun j : Fin (k + 1) => (∑ i : Fin s, wordVal (fun r : Fin (k + 1) =>
              x ⟨(k + 1) + (i.val * (k + 1) + r.val), by
                have := Nat.mul_le_mul_right (k + 1) i.isLt; rw [Nat.succ_mul] at this; omega⟩)).testBit j.val) := by
          funext j; dsimp [y]; rw [hfMS_at_tail x j, hxc _ (by dsimp; omega), Bool.false_xor]
        rw [hbits, wordVal_of_testBit]
      rw [hw0, hwtail, ← Nat.cast_add, ZMod.val_natCast, Nat.testBit_mod_two_pow,
        decide_eq_true b.isLt, Bool.true_and]
    | succ i =>
      -- Nonpivot row `i.succ`: untouched by `fSub` and `fMS`!
      dsimp [Exact.SumCosetPrep.subtractTail, z, fSub]
      rw [ite_eq_right (by
        rw [finProdFinEquiv_val]; dsimp
        have h1 : k + 1 ≤ (i.val + 1) * (k + 1) := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (k + 1) (Nat.succ_pos i.val)
        omega)]
      simp only [Fin.cons_succ, Exact.SumCoset.words, Equiv.trans_apply, Equiv.piCongrRight_apply,
        Pi.map_apply, Equiv.apply_symm_apply, Equiv.curry_apply]
      exact hfMS_outside_tail x _ (fun h => absurd h.1 (not_le.mpr hlt_dw))
  · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]

theorem emitSumCoset_workspace (sQ kQ : Query) :
    ∃ C, ∀ N, (emitSumCoset sQ kQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitSumCoset sQ kQ).workspaceBits_le⟩

/-! ## Section 3: Standalone Constant-Depth Strict-Logspace Transducers & Exported Theorems -/

/-- 1a. Standalone constant-depth `CosetBank(u)` transducer (parameter `u = t.length`). -/
noncomputable def uniformCosetBankTransducer : Transducer :=
  emitCosetBank inputLengthQuery

theorem uniformCosetBank_exact (t : Input) :
    let u := t.length
    ∃ (W : ℕ) (fits : cosetBankWidth u ≤ W) (p : Program (Fin W)),
      read (uniformCosetBankTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (u + 2) ^ outExp ∧
      run p (basis fun _ => false) = cleanPrefix fits (cosetBankKet u) :=
  emitCosetBank_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformCosetBank_workspace :
    ∃ C, ∀ N, uniformCosetBankTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitCosetBank_workspace inputLengthQuery

/-- 1b. Standalone constant-depth single `SumCoset.signed (s + 1) k` transducer (on `headerInput s k`). -/
noncomputable def uniformSumCosetTransducer : Transducer :=
  emitSumCoset framedScaleQuery framedAuxQuery

theorem uniformSumCoset_exact (s k : ℕ) :
    let t := headerInput s k
    ∃ (W : ℕ) (fits : (s + 1) * (k + 1) ≤ W) (p : Program (Fin W)),
      read (uniformSumCosetTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (s + k + 4) ^ uniformSumCosetTransducer.lengthQuery.outputDegree ∧
      run p (basis fun _ => false) =
        cleanPrefix fits (relabel finProdFinEquiv (Exact.SumCoset.signed (s + 1) k)) := by
  have h := emitSumCoset_exact framedScaleQuery framedAuxQuery (headerInput s k)
    (framedScaleQuery_header s k 0) (framedAuxQuery_header s k 0)
  rw [headerInput_length, show s + k + 2 + 2 = s + k + 4 by omega] at h
  exact h

theorem uniformSumCoset_workspace :
    ∃ C, ∀ N, uniformSumCosetTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitSumCoset_workspace framedScaleQuery framedAuxQuery

/-- 2a. Standalone constant-depth all-zero XOR test transducer (parameter `m = t.length`). -/
noncomputable def uniformZeroTestTransducer : Transducer :=
  emitZeroTest inputLengthQuery

theorem uniformZeroTest_exact (t : Input) :
    let m := t.length
    ∃ (W : ℕ) (fits : m + 1 ≤ W) (p : Program (Fin W)),
      read (uniformZeroTestTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (scaleZT m + 2) ^ outExp ∧
      ∀ φ : Ket (Fin (m + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ zeroTestWord m) :=
  emitZeroTest_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformZeroTest_workspace :
    ∃ C, ∀ N, uniformZeroTestTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitZeroTest_workspace inputLengthQuery

/-- 2b. Standalone constant-depth conjunction XOR transducer (parameter `m = t.length`). -/
noncomputable def uniformConjunctionTransducer : Transducer :=
  emitConjunction inputLengthQuery

theorem uniformConjunction_exact (t : Input) :
    let m := t.length
    ∃ (W : ℕ) (fits : m + 1 ≤ W) (p : Program (Fin W)),
      read (uniformConjunctionTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (m + 2) ^ uniformConjunctionTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ conjunctionWord m) :=
  emitConjunction_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformConjunction_workspace :
    ∃ C, ∀ N, uniformConjunctionTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitConjunction_workspace inputLengthQuery

/-- 2c. Standalone constant-depth `w`-bit equality XOR transducer (parameter `w = t.length`). -/
noncomputable def uniformEqualityTransducer : Transducer :=
  emitEquality inputLengthQuery

theorem uniformEquality_exact (t : Input) :
    let w := t.length
    ∃ (W : ℕ) (fits : 2 * w + 1 ≤ W) (p : Program (Fin W)),
      read (uniformEqualityTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (w + 2) ^ uniformEqualityTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ equalityWord w) :=
  emitEquality_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformEquality_workspace :
    ∃ C, ∀ N, uniformEqualityTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitEquality_workspace inputLengthQuery

/-- 3a. Standalone constant-depth `w`-bit out-of-place XOR adder transducer (parameter `w = t.length`). -/
noncomputable def uniformAdderTransducer : Transducer :=
  emitAdder inputLengthQuery

theorem uniformAdder_exact (t : Input) :
    let w := t.length
    ∃ (W : ℕ) (fits : 3 * w ≤ W) (p : Program (Fin W)),
      read (uniformAdderTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (scaleAdd w + 2) ^ outExp ∧
      ∀ φ : Ket (Fin (3 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ adderWord w) :=
  emitAdder_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformAdder_workspace :
    ∃ C, ∀ N, uniformAdderTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitAdder_workspace inputLengthQuery

/-- 3b. Standalone constant-depth `w`-bit out-of-place XOR subtractor transducer (parameter `w = t.length`). -/
noncomputable def uniformSubtractorTransducer : Transducer :=
  emitSubtractor inputLengthQuery

theorem uniformSubtractor_exact (t : Input) :
    let w := t.length
    ∃ (W : ℕ) (fits : 3 * w ≤ W) (p : Program (Fin W)),
      read (uniformSubtractorTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (w + 2) ^ uniformSubtractorTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (3 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ subtractorWord w) :=
  emitSubtractor_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformSubtractor_workspace :
    ∃ C, ∀ N, uniformSubtractorTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitSubtractor_workspace inputLengthQuery

/-- 3c. Standalone constant-depth `w`-bit in-place modular adder transducer (parameter `w = t.length`). -/
noncomputable def uniformInPlaceAdderTransducer : Transducer :=
  emitInPlaceAdder inputLengthQuery

theorem uniformInPlaceAdder_exact (t : Input) :
    let w := t.length
    ∃ (W : ℕ) (fits : 2 * w ≤ W) (p : Program (Fin W)),
      read (uniformInPlaceAdderTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (w + 2) ^ uniformInPlaceAdderTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ inPlaceAddInv w) :=
  emitInPlaceAdder_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformInPlaceAdder_workspace :
    ∃ C, ∀ N, uniformInPlaceAdderTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitInPlaceAdder_workspace inputLengthQuery

/-- 3d. Standalone constant-depth `w`-bit in-place modular subtractor transducer (parameter `w = t.length`). -/
noncomputable def uniformInPlaceSubtractorTransducer : Transducer :=
  emitInPlaceSubtractor inputLengthQuery

theorem uniformInPlaceSubtractor_exact (t : Input) :
    let w := t.length
    ∃ (W : ℕ) (fits : 2 * w ≤ W) (p : Program (Fin W)),
      read (uniformInPlaceSubtractorTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (w + 2) ^ uniformInPlaceSubtractorTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (2 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ inPlaceSubInv w) :=
  emitInPlaceSubtractor_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformInPlaceSubtractor_workspace :
    ∃ C, ∀ N, uniformInPlaceSubtractorTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitInPlaceSubtractor_workspace inputLengthQuery

/-- 4. Standalone constant-depth weight-flags transducer (parameter `u = t.length`). -/
noncomputable def uniformWeightFlagsTransducer : Transducer :=
  emitWeightFlags inputLengthQuery

theorem uniformWeightFlags_exact (t : Input) :
    let u := t.length
    ∃ (W : ℕ) (fits : u + (u + 1) ≤ W) (p : Program (Fin W)),
      read (uniformWeightFlagsTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (u + 2) ^ uniformWeightFlagsTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + (u + 1))), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ weightFlagsWord u) :=
  emitWeightFlags_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformWeightFlags_workspace :
    ∃ C, ∀ N, uniformWeightFlagsTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitWeightFlags_workspace inputLengthQuery

/-- 5. Standalone constant-depth binary Hamming-weight transducer (parameter `u = t.length`). -/
noncomputable def uniformHammingWeightTransducer : Transducer :=
  emitHammingWeight inputLengthQuery

theorem uniformHammingWeight_exact (t : Input) :
    let u := t.length
    let K := Nat.clog 2 (u + 1)
    ∃ (W : ℕ) (fits : u + K ≤ W) (p : Program (Fin W)),
      read (uniformHammingWeightTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (u + 2) ^ uniformHammingWeightTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + K)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ hammingWeightWord u) :=
  emitHammingWeight_exact inputLengthQuery t (inputLengthQuery_eval t 0)

theorem uniformHammingWeight_workspace :
    ∃ C, ∀ N, uniformHammingWeightTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitHammingWeight_workspace inputLengthQuery

/-- 6. Standalone constant-depth exact-weight threshold transducer (on `headerInput u j`, `j ≤ u`). -/
noncomputable def uniformExactThresholdTransducer : Transducer :=
  emitExactThreshold framedScaleQuery framedAuxQuery

theorem uniformExactThreshold_exact (u j : ℕ) (hju : j ≤ u) :
    let t := headerInput u j
    ∃ (W : ℕ) (fits : u + 1 ≤ W) (p : Program (Fin W)),
      read (uniformExactThresholdTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (u + j + 4) ^ uniformExactThresholdTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ exactThresholdWord u j) := by
  have h := emitExactThreshold_exact framedScaleQuery framedAuxQuery (headerInput u j)
    (framedScaleQuery_header u j 0) (framedAuxQuery_header u j 0) hju
  rw [headerInput_length, show u + j + 2 + 2 = u + j + 4 by omega] at h
  exact h

theorem uniformExactThreshold_workspace :
    ∃ C, ∀ N, uniformExactThresholdTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitExactThreshold_workspace framedScaleQuery framedAuxQuery

/-- 7. Standalone constant-depth `m`-row `n`-bit modular many-sum transducer (on `headerInput m n`). -/
noncomputable def uniformManySumTransducer : Transducer :=
  emitManySum framedScaleQuery framedAuxQuery

theorem uniformManySum_exact (m n : ℕ) :
    let t := headerInput m n
    ∃ (W : ℕ) (fits : m * n + n ≤ W) (p : Program (Fin W)),
      read (uniformManySumTransducer.output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ MainUniform.uniformDepthBound ∧
      W < (m + n + 4) ^ uniformManySumTransducer.lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m * n + n)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ sumTreeWord m n) := by
  have h := emitManySum_exact framedScaleQuery framedAuxQuery (headerInput m n)
    (framedScaleQuery_header m n 0) (framedAuxQuery_header m n 0)
  rw [headerInput_length, show m + n + 2 + 2 = m + n + 4 by omega] at h
  exact h

theorem uniformManySum_workspace :
    ∃ C, ∀ N, uniformManySumTransducer.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  emitManySum_workspace framedScaleQuery framedAuxQuery

end DepthReduction.Uniform.ArithmeticUniform
