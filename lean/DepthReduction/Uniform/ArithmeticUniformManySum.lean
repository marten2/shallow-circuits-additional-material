module

public import DepthReduction.Uniform.ArithmeticUniformSystem

/-! # Stage B Core Emitters: Weight Flags, Exact Threshold, Hamming Weight, and Many-Sum

Builds the constant-depth (`≤ H₀`), polynomial-width, strict-logspace Stage-B arithmetic emitters
on top of the Stage-A mutual recursion `(emitCosetBank, emitZeroTest, emitAdder)`:
1. `emitWeightFlags`: computes all `u + 1` exact-weight flags `y_m ⊕= [weight(x) = m]` in parallel
   (`depth ≤ H₀`).
2. `emitExactThreshold`: tests `y ⊕= [weight(x) = j]` for any `j ≤ u` (`depth ≤ H₀`).
3. `emitHammingWeight`: computes the `Nat.clog 2 (u + 1)`-bit binary Hamming weight of `u` bits
   via `emitWeightFlags` + `emitCountDecode` (`depth ≤ H₀`).
4. `emitBlockSum`: sums `K = max 1 (Nat.clog 2 (m + 1))` words of width `2 * K` mod `2 ^ (2 * K)`
   using `emitSumTreeOnline 2` with radix `B = 2 ^ K ≤ 2 * (m + 1)` (`depth ≤ H₀`).
5. `emitManySum`: sums `m` arbitrary `n`-bit numbers mod `2 ^ n` for ALL `m, n : ℕ` via column
   Hamming weights + `K`-bit block-sum compression + even/odd word addition (`depth ≤ H₀`). -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ContractingStack
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: `emitWeightFlags` and `emitExactThreshold` -/

/-- Exact weight-flag XOR bijection on `Fin (u + (u + 1))`: preserves `x : Fin u` and XORs
`decide (weight x = m)` into target wire `u + m` for every `m < u + 1`. -/
def weightFlagsWord (u : ℕ) (x : Fin (u + (u + 1)) → Bool) : Fin (u + (u + 1)) → Bool :=
  fun q =>
    if h : u ≤ q.val then
      xor (x q) (decide (Exact.WeightProbe.weight (fun i : Fin u => x ⟨i.val, by omega⟩) = q.val - u))
    else x q

theorem weightFlagsWord_involutive (u : ℕ) : Function.Involutive (weightFlagsWord u) := by
  intro x; funext q
  by_cases hq : u ≤ q.val
  · simp only [weightFlagsWord, hq, ↓reduceDIte]
    have hx : (fun i : Fin u => weightFlagsWord u x ⟨i.val, by omega⟩) =
        (fun i : Fin u => x ⟨i.val, by omega⟩) := by
      funext i; dsimp only [weightFlagsWord]; rw [dite_eq_right (by omega)]
    change xor (xor (x q) _) (decide (Exact.WeightProbe.weight (fun i : Fin u => weightFlagsWord u x ⟨i.val, by omega⟩) = q.val - u)) = x q
    rw [hx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [weightFlagsWord, hq, ↓reduceDIte]

/-- Exact threshold XOR bijection on `Fin (u + 1)`: preserves `x : Fin u` and XORs
`decide (weight x = j)` into wire `u`. -/
def exactThresholdWord (u j : ℕ) (x : Fin (u + 1) → Bool) : Fin (u + 1) → Bool :=
  fun q =>
    if q.val = u then
      xor (x q) (decide (Exact.WeightProbe.weight (fun i : Fin u => x ⟨i.val, by omega⟩) = j))
    else x q

theorem exactThresholdWord_involutive (u j : ℕ) : Function.Involutive (exactThresholdWord u j) := by
  intro x; funext q
  by_cases hq : q.val = u
  · simp only [exactThresholdWord, hq, ↓reduceIte]
    have hx : (fun i : Fin u => exactThresholdWord u j x ⟨i.val, by omega⟩) =
        (fun i : Fin u => x ⟨i.val, by omega⟩) := by
      funext i; dsimp only [exactThresholdWord]; rw [ite_eq_right (by omega)]
    change xor (xor (x q) _) (decide (Exact.WeightProbe.weight (fun i : Fin u => exactThresholdWord u j x ⟨i.val, by omega⟩) = j)) = x q
    rw [hx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [exactThresholdWord, hq, ↓reduceIte]

private theorem le_stepDepthCap_of_linear {d h : ℕ} (hd : d ≤ 100 * h + 500) (hh : h = H₀) :
    d ≤ MainUniform.stepDepthCap := by
  subst hh; exact hd

private theorem weightBatchXor_id_eq_weightFlagsWord (u : ℕ) (φ : Ket (Fin (u + (u + 1)))) :
    relabel finSumFinEquiv.symm (φ ∘ weightFlagsWord u) =
      (relabel finSumFinEquiv.symm φ) ∘ weightBatchXor (u := u) (M := u + 1) id := by
  funext v
  simp only [relabel, Function.comp_apply]
  apply congrArg φ
  funext i
  by_cases hi : i.val < u
  · have hs : finSumFinEquiv.symm i = .inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    simp only [weightFlagsWord, show ¬ (u ≤ i.val) by omega, ↓reduceDIte, hs, weightBatchXor,
      Sum.elim_inl, Function.comp_apply]
  · have hs : finSumFinEquiv.symm i = .inr ⟨i.val - u, by omega⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]; omega
    simp only [weightFlagsWord, show u ≤ i.val by omega, ↓reduceDIte, Function.comp_apply,
      hs, weightBatchXor, Sum.elim_inr, id_eq]
    apply congrArg (xor _)
    apply congrArg (fun n => decide (n = i.val - u))
    apply congrArg (Exact.WeightProbe.weight : (Fin u → Bool) → ℕ)
    funext j
    have hsj : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (u + (u + 1))) = .inl j := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    exact congrArg v hsj

private theorem weightBatchXor_const_eq_exactThresholdWord (u j : ℕ) (φ : Ket (Fin (u + 1))) :
    relabel finSumFinEquiv.symm (φ ∘ exactThresholdWord u j) =
      (relabel finSumFinEquiv.symm φ) ∘ weightBatchXor (u := u) (M := 1) (fun _ => j) := by
  funext v
  simp only [relabel, Function.comp_apply]
  apply congrArg φ
  funext i
  by_cases hi : i.val < u
  · have hs : finSumFinEquiv.symm i = .inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    simp only [exactThresholdWord, show ¬ (i.val = u) by omega, ↓reduceIte, hs, weightBatchXor,
      Sum.elim_inl, Function.comp_apply]
  · have hiu : i.val = u := by omega
    have hs : finSumFinEquiv.symm i = .inr ⟨0, by decide⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]; omega
    simp only [exactThresholdWord, hiu, ↓reduceIte, Function.comp_apply, hs, weightBatchXor, Sum.elim_inr]
    apply congrArg (xor _)
    apply congrArg (fun n => decide (n = j))
    apply congrArg (Exact.WeightProbe.weight : (Fin u → Bool) → ℕ)
    funext r
    have hsr : finSumFinEquiv.symm (⟨r.val, by omega⟩ : Fin (u + 1)) = .inl r := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext rfl
    exact congrArg v hsr

/-- Constant-depth (`≤ H₀`), strict-logspace emitter for all `u + 1` exact-weight flags. -/
noncomputable def emitWeightFlags (uQ : Query) : Transducer :=
  let u := constQ uQ
  let u1 := addQ u (smallQuery 1)
  let K := clog2SuccQ u
  let online := emitWeightTestBatchOnline u u1 id (emitAdder K) (emitZeroTest K)
  let raw := wrapCatalyticBanks u u1 (addQ u u1) (emitCosetBank u) online
  MainUniform.compileStep.comp raw

theorem emitWeightFlags_exact (uQ : Query) (t : Input) {u : ℕ} (hu : uQ.eval t 0 = u) :
    ∃ (W : ℕ) (fits : u + (u + 1) ≤ W) (p : Program (Fin W)),
      read ((emitWeightFlags uQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitWeightFlags uQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + (u + 1))),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ weightFlagsWord u) := by
  let u_Q := constQ uQ
  let u1_Q := addQ u_Q (smallQuery 1)
  let K_Q := clog2SuccQ u_Q
  have hu' : u_Q.eval t 0 = u := by rw [constQ_eval, hu]
  have hu1' : u1_Q.eval t 0 = u + 1 := by simp only [u1_Q, addQ_eval, smallQuery_eval, hu']
  have hK' : K_Q.eval t 0 = Nat.clog 2 (u + 1) := by rw [clog2SuccQ_eval, hu']
  obtain ⟨W_bank, fitsBank, pBank, hBank_read, hBank_dep, _, hBank_act⟩ := emitCosetBank_exact u_Q t hu'
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact K_Q t hK'
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact K_Q t hK'
  obtain ⟨pOn, hpOn_read, hpOn_dep, _, hpOn_act⟩ :=
    emitWeightTestBatchOnline_read u_Q u1_Q id (emitAdder K_Q) (emitZeroTest K_Q) t
      fitsAdd fitsZT pAdd pZT id hu' hu1' (fun _ _ _ => rfl) (fun m hm => by dsimp only [id]; omega)
      hAdd_read hAdd_act hZT_read hZT_act
  have hlog : u + (u + 1) + (u + 1) * cosetBankWidth u ≤ weightBatchWidth u (u + 1) W_add W_zt :=
    weightBatchLogical_le_width u (u + 1) W_add W_zt
  obtain ⟨pRaw, hpRaw_read, hpRaw_dep, _, hpRaw_act⟩ :=
    wrapCatalyticBanks_read u_Q u1_Q (addQ u_Q u1_Q) (emitCosetBank u_Q)
      (emitWeightTestBatchOnline u_Q u1_Q id (emitAdder K_Q) (emitZeroTest K_Q)) t
      fitsBank hlog pBank pOn hu' hu1' (by simp only [addQ_eval, hu', hu1'])
      hBank_read hBank_act hpOn_read
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap :=
    le_stepDepthCap_of_linear (by rw [hpRaw_dep, hpOn_dep]; omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read hcap
  have hq_read' : read ((emitWeightFlags uQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitWeightFlags, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, (show u + (u + 1) ≤ _ by omega).trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitWeightFlags uQ) q hq_read', fun φ => ?_⟩
  have hOn_cat :
      run pOn (catalyticInputKet u (u + 1) (u + (u + 1)) (weightBatchWidth u (u + 1) W_add W_zt) hlog φ) =
        catalyticInputKet u (u + 1) (u + (u + 1)) (weightBatchWidth u (u + 1) W_add W_zt) hlog
          (φ ∘ weightFlagsWord u) := by
    rw [catalyticInputKet_eq_weightBatchInputKet hlog φ,
      hpOn_act (relabel finSumFinEquiv.symm φ),
      ← weightBatchXor_id_eq_weightFlagsWord u φ,
      ← catalyticInputKet_eq_weightBatchInputKet hlog (φ ∘ weightFlagsWord u)]
  rw [← cleanPrefix_trans (show u + (u + 1) ≤ _ by omega) fitsFin φ,
    hq_act, hpRaw_act φ (φ ∘ weightFlagsWord u) hOn_cat, cleanPrefix_trans]

theorem emitWeightFlags_workspace (uQ : Query) :
    ∃ C, ∀ N, (emitWeightFlags uQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitWeightFlags uQ).workspaceBits_le⟩

/-- Constant-depth (`≤ H₀`), strict-logspace exact-weight threshold emitter `|x, y⟩ ↦ |x, y ⊕ [weight(x) = j]⟩`. -/
noncomputable def emitExactThreshold (uQ jQ : Query) : Transducer :=
  let u := constQ uQ
  let K := clog2SuccQ u
  let online := emitWeightTestBatchOnline u (smallQuery 1) (fun _ => constQ jQ) (emitAdder K) (emitZeroTest K)
  let raw := wrapCatalyticBanks u (smallQuery 1) (addQ u (smallQuery 1)) (emitCosetBank u) online
  MainUniform.compileStep.comp raw

theorem emitExactThreshold_exact (uQ jQ : Query) (t : Input) {u j : ℕ}
    (hu : uQ.eval t 0 = u) (hj : jQ.eval t 0 = j) (hju : j ≤ u) :
    ∃ (W : ℕ) (fits : u + 1 ≤ W) (p : Program (Fin W)),
      read ((emitExactThreshold uQ jQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitExactThreshold uQ jQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + 1)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ exactThresholdWord u j) := by
  let u_Q := constQ uQ
  let K_Q := clog2SuccQ u_Q
  have hu' : u_Q.eval t 0 = u := by rw [constQ_eval, hu]
  have hK' : K_Q.eval t 0 = Nat.clog 2 (u + 1) := by rw [clog2SuccQ_eval, hu']
  obtain ⟨W_bank, fitsBank, pBank, hBank_read, hBank_dep, _, hBank_act⟩ := emitCosetBank_exact u_Q t hu'
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact K_Q t hK'
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact K_Q t hK'
  obtain ⟨pOn, hpOn_read, hpOn_dep, _, hpOn_act⟩ :=
    emitWeightTestBatchOnline_read u_Q (smallQuery 1) (fun _ => constQ jQ) (emitAdder K_Q) (emitZeroTest K_Q) t
      fitsAdd fitsZT pAdd pZT (fun _ => j) hu' (smallQuery_eval 1 t 0)
      (fun _ _ _ => by rw [constQ_eval, hj]) (fun _ _ => hju)
      hAdd_read hAdd_act hZT_read hZT_act
  have hlog : u + 1 + 1 * cosetBankWidth u ≤ weightBatchWidth u 1 W_add W_zt :=
    weightBatchLogical_le_width u 1 W_add W_zt
  obtain ⟨pRaw, hpRaw_read, hpRaw_dep, _, hpRaw_act⟩ :=
    wrapCatalyticBanks_read u_Q (smallQuery 1) (addQ u_Q (smallQuery 1)) (emitCosetBank u_Q)
      (emitWeightTestBatchOnline u_Q (smallQuery 1) (fun _ => constQ jQ) (emitAdder K_Q) (emitZeroTest K_Q)) t
      fitsBank hlog pBank pOn hu' (smallQuery_eval 1 t 0) (by simp only [addQ_eval, smallQuery_eval, hu'])
      hBank_read hBank_act hpOn_read
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap :=
    le_stepDepthCap_of_linear (by rw [hpRaw_dep, hpOn_dep]; omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read hcap
  have hq_read' : read ((emitExactThreshold uQ jQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitExactThreshold, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  refine ⟨W, (show u + 1 ≤ _ by omega).trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitExactThreshold uQ jQ) q hq_read', fun φ => ?_⟩
  have hOn_cat :
      run pOn (catalyticInputKet u 1 (u + 1) (weightBatchWidth u 1 W_add W_zt) hlog φ) =
        catalyticInputKet u 1 (u + 1) (weightBatchWidth u 1 W_add W_zt) hlog
          (φ ∘ exactThresholdWord u j) := by
    rw [catalyticInputKet_eq_weightBatchInputKet hlog φ,
      hpOn_act (relabel finSumFinEquiv.symm φ),
      ← weightBatchXor_const_eq_exactThresholdWord u j φ,
      ← catalyticInputKet_eq_weightBatchInputKet hlog (φ ∘ exactThresholdWord u j)]
  rw [← cleanPrefix_trans (show u + 1 ≤ _ by omega) fitsFin φ,
    hq_act, hpRaw_act φ (φ ∘ exactThresholdWord u j) hOn_cat, cleanPrefix_trans]

theorem emitExactThreshold_workspace (uQ jQ : Query) :
    ∃ C, ∀ N, (emitExactThreshold uQ jQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitExactThreshold uQ jQ).workspaceBits_le⟩

/-! ## Section 2: `emitHammingWeight` -/

/-- Exact binary Hamming-weight XOR bijection on `Fin (u + Nat.clog 2 (u + 1))`. -/
def hammingWeightWord (u : ℕ) (x : Fin (u + Nat.clog 2 (u + 1)) → Bool) :
    Fin (u + Nat.clog 2 (u + 1)) → Bool :=
  fun q =>
    if h : u ≤ q.val then
      xor (x q) ((Exact.WeightProbe.weight (fun i : Fin u => x ⟨i.val, by omega⟩)).testBit (q.val - u))
    else x q

theorem hammingWeightWord_involutive (u : ℕ) : Function.Involutive (hammingWeightWord u) := by
  intro x; funext q
  by_cases hq : u ≤ q.val
  · simp only [hammingWeightWord, hq, ↓reduceDIte]
    have hx : (fun i : Fin u => hammingWeightWord u x ⟨i.val, by omega⟩) =
        (fun i : Fin u => x ⟨i.val, by omega⟩) := by
      funext i; dsimp only [hammingWeightWord]; rw [dite_eq_right (by omega)]
    change xor (xor (x q) _) ((Exact.WeightProbe.weight (fun i : Fin u => hammingWeightWord u x ⟨i.val, by omega⟩)).testBit (q.val - u)) = x q
    rw [hx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [hammingWeightWord, hq, ↓reduceDIte]

private theorem weight_le_len {u : ℕ} (x : Fin u → Bool) : Exact.WeightProbe.weight x ≤ u := by
  unfold Exact.WeightProbe.weight
  calc
    ∑ i : Fin u, (x i).toNat ≤ ∑ _i : Fin u, 1 := Finset.sum_le_sum fun i _ => Bool.toNat_le (x i)
    _ = u := by simp

private theorem shorCountDecode_column_eq_testBit {u : ℕ} (w : ℕ) (hw : w ≤ u)
    (b : Fin (Nat.clog 2 (u + 1))) :
    ShorCountDecode.column (fun m : Fin (u + 1) => decide (w = m.val)) b = w.testBit b.val := by
  have hfn : (fun m : Fin (u + 1) => decide (w = m.val)) =
      Exact.WeightFlagDecoder.oneHot (⟨w, Nat.lt_succ_of_le hw⟩ : Fin (u + 1)) := by
    funext m
    simp only [Exact.WeightFlagDecoder.oneHot]
    by_cases h : w = m.val
    · have hm : m = ⟨w, Nat.lt_succ_of_le hw⟩ := Fin.ext h.symm
      rw [decide_eq_true h, decide_eq_true hm]
    · have hm : m ≠ ⟨w, Nat.lt_succ_of_le hw⟩ := fun e => h (congrArg Fin.val e).symm
      rw [decide_eq_false h, decide_eq_false hm]
  rw [hfn, ShorCountDecode.column_oneHot]

/-- Constant-depth (`≤ H₀`), strict-logspace Hamming weight emitter `|x, y⟩ ↦ |x, y ⊕ binary(weight(x))⟩`. -/
noncomputable def emitHammingWeight (uQ : Query) : Transducer :=
  let u := constQ uQ
  let u1 := addQ u (smallQuery 1)
  let K := clog2SuccQ u
  let wf := emitWeightFlags u
  let dec := emitCountDecode u1
  let wfW := constQ (declaredCircuitWidth wf)
  let wfScr := subQ wfW (addQ u u1)
  let decScr := mulQ u1 K
  let flagsBase := addQ u K
  let wfScrBase := addQ flagsBase u1
  let decScrBase := addQ wfScrBase wfScr
  let W := addQ decScrBase decScr
  let wfPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' u j'
        (chooseLtQ j' (addQ u u1) (addQ flagsBase (subQ j' u))
          (addQ wfScrBase (subQ j' (addQ u u1))))) j
  let decPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' u1 (addQ flagsBase j')
        (chooseLtQ j' (addQ u1 K) (addQ u (subQ j' u1))
          (addQ decScrBase (subQ j' (addQ u1 K))))) j
  let tWF := routeCircuit wf W wfPort
  let tDec := routeCircuit dec W decPort
  MainUniform.compileStep.comp (serialGen tWF (serialGen tDec tWF))

theorem emitHammingWeight_exact (uQ : Query) (t : Input) {u : ℕ} (hu : uQ.eval t 0 = u) :
    let K := Nat.clog 2 (u + 1)
    ∃ (W : ℕ) (fits : u + K ≤ W) (p : Program (Fin W)),
      read ((emitHammingWeight uQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitHammingWeight uQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (u + K)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ hammingWeightWord u) := by
  intro K
  let u_Q := constQ uQ
  let u1_Q := addQ u_Q (smallQuery 1)
  let K_Q := clog2SuccQ u_Q
  have hu' : u_Q.eval t 0 = u := by rw [constQ_eval, hu]
  have hu1' : u1_Q.eval t 0 = u + 1 := by simp only [u1_Q, addQ_eval, smallQuery_eval, hu']
  have hK' : K_Q.eval t 0 = K := by rw [clog2SuccQ_eval, hu']
  obtain ⟨W_wf, fitsWF, pWF, hWF_read, hWF_dep, _, hWF_act⟩ := emitWeightFlags_exact u_Q t hu'
  obtain ⟨clWF, hbytesWF, _⟩ := decodedWidthSource (emitWeightFlags u_Q) t pWF hWF_read
  have hWwf : (declaredCircuitWidth (emitWeightFlags u_Q)).eval t 0 = W_wf :=
    declaredCircuitWidth_coded _ t ⟨W_wf, clWF⟩ hbytesWF 0
  obtain ⟨pDec, hDec_read, hDec_dep, hDec_act⟩ := emitCountDecode_read u1_Q t hu1'
  let wfScr := W_wf - (u + (u + 1))
  let decScr := (u + 1) * K
  let flagsBase := u + K
  let wfScrBase := flagsBase + (u + 1)
  let decScrBase := wfScrBase + wfScr
  let W_raw := decScrBase + decScr
  let wfScr_Q := subQ (constQ (declaredCircuitWidth (emitWeightFlags u_Q))) (addQ u_Q u1_Q)
  let decScr_Q := mulQ u1_Q K_Q
  let flagsBase_Q := addQ u_Q K_Q
  let wfScrBase_Q := addQ flagsBase_Q u1_Q
  let decScrBase_Q := addQ wfScrBase_Q wfScr_Q
  let W_raw_Q := addQ decScrBase_Q decScr_Q
  have hQ (i : ℕ) :
      u_Q.eval t i = u ∧ u1_Q.eval t i = u + 1 ∧ K_Q.eval t i = K ∧
      wfScr_Q.eval t i = wfScr ∧ decScr_Q.eval t i = decScr ∧
      flagsBase_Q.eval t i = flagsBase ∧ wfScrBase_Q.eval t i = wfScrBase ∧
      decScrBase_Q.eval t i = decScrBase ∧ W_raw_Q.eval t i = W_raw := by
    have h1 : u_Q.eval t i = u := by rw [constQ_eval, hu]
    have h2 : u1_Q.eval t i = u + 1 := by simp only [u1_Q, addQ_eval, smallQuery_eval, h1]
    have h3 : K_Q.eval t i = K := by rw [clog2SuccQ_eval, hu']
    have h4 : (constQ (declaredCircuitWidth (emitWeightFlags u_Q))).eval t i = W_wf := by rw [constQ_eval, hWwf]
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [wfScr_Q, decScr_Q, flagsBase_Q, wfScrBase_Q, decScrBase_Q, W_raw_Q,
      addQ_eval, subQ_eval, mulQ_eval, h1, h2, h3, h4] <;> rfl
  -- Embeddings `eWF : Fin W_wf ↪ Fin W_raw` and `eDec : Fin (countDecodeWidth (u + 1)) ↪ Fin W_raw`
  let addrWF (j : ℕ) : ℕ :=
    let v := if j < u then j else if j < u + (u + 1) then flagsBase + (j - u) else wfScrBase + (j - (u + (u + 1)))
    if v < W_raw then v else 0
  let addrDec (j : ℕ) : ℕ :=
    let v := if j < u + 1 then flagsBase + j else if j < u + 1 + K then u + (j - (u + 1)) else decScrBase + (j - (u + 1 + K))
    if v < W_raw then v else 0
  have heWF_lt (j : Fin W_wf) :
      (if j.val < u then j.val else if j.val < u + (u + 1) then flagsBase + (j.val - u)
        else wfScrBase + (j.val - (u + (u + 1)))) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  have heDec_lt (j : Fin (countDecodeWidth (u + 1))) :
      (if j.val < u + 1 then flagsBase + j.val else if j.val < u + 1 + K then u + (j.val - (u + 1))
        else decScrBase + (j.val - (u + 1 + K))) < W_raw := by
    have hj : j.val < u + 1 + K + (u + 1) * K := j.isLt
    split_ifs <;> omega
  let eWF : Fin W_wf ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < u then j.val else if j.val < u + (u + 1) then flagsBase + (j.val - u)
      else wfScrBase + (j.val - (u + (u + 1))), heWF_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let eDec : Fin (countDecodeWidth (u + 1)) ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < u + 1 then flagsBase + j.val else if j.val < u + 1 + K then u + (j.val - (u + 1))
      else decScrBase + (j.val - (u + 1 + K)), heDec_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let wfPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' => chooseLtQ j' u_Q j'
      (chooseLtQ j' (addQ u_Q u1_Q) (addQ flagsBase_Q (subQ j' u_Q))
        (addQ wfScrBase_Q (subQ j' (addQ u_Q u1_Q))))) j
  let decPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' => chooseLtQ j' u1_Q (addQ flagsBase_Q j')
      (chooseLtQ j' (addQ u1_Q K_Q) (addQ u_Q (subQ j' u1_Q))
        (addQ decScrBase_Q (subQ j' (addQ u1_Q K_Q))))) j
  have ⟨hTWF_read, _⟩ := routeCircuit_read_of_read (emitWeightFlags u_Q) W_raw_Q wfPort
    t addrWF pWF eWF hWF_read (fun i => (hQ i).2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [wfPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hq.1, hq.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [addrWF, eWF]; rw [ite_eq_left (heWF_lt j)])
    (fun j => by dsimp [addrWF]; split_ifs <;> omega)
  have ⟨hTDec_read, _⟩ := routeCircuit_read_of_read (emitCountDecode u1_Q) W_raw_Q decPort
    t addrDec pDec eDec hDec_read (fun i => (hQ i).2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [decPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, smallQuery_eval,
        hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [addrDec, eDec]; rw [ite_eq_left (heDec_lt j)])
    (fun j => by dsimp [addrDec]; split_ifs <;> omega)
  let tWF := routeCircuit (emitWeightFlags u_Q) W_raw_Q wfPort
  let tDec := routeCircuit (emitCountDecode u1_Q) W_raw_Q decPort
  let pTWF := pWF.map (Layer.rename eWF)
  let pTDec := pDec.map (Layer.rename eDec)
  let pRaw := pTWF ++ (pTDec ++ pTWF)
  have hRaw_read : read ((serialGen tWF (serialGen tDec tWF)).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read tWF (serialGen tDec tWF) t W_raw pTWF (pTDec ++ pTWF) hTWF_read
      (serialGen_read tDec tWF t W_raw pTDec pTWF hTDec_read hTWF_read)
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pWF + 5 := by
      simp only [pRaw, pTWF, pTDec, depth, List.length_append, List.length_map]
      have d1 : pDec.length = 5 := hDec_dep
      have d2 : pWF.length = depth pWF := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitHammingWeight uQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitHammingWeight, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : u + K ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitHammingWeight uQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ hammingWeightWord u) by
    rw [hRaw_act, cleanPrefix_trans]
  have fitsDec : u + 1 + K ≤ countDecodeWidth (u + 1) := by unfold countDecodeWidth; omega
  let fWF := placedInvolutive fitsWF eWF (weightFlagsWord u)
  let fDec := placedInvolutive fitsDec eDec (countDecodeWord (u + 1))
  have hfWF_eq : ∀ ξ : Ket (Fin W_raw),
      (∀ x : Fin W_raw → Bool, (∃ j : Fin W_wf, u + (u + 1) ≤ j.val ∧ x (eWF j) = true) → ξ x = 0) →
      run pTWF ξ = ξ ∘ fWF := fun ξ hξ =>
    placed_cleanPrefix_perm fitsWF eWF pWF (weightFlagsWord u) hWF_act ξ hξ
  have hfDec_eq : ∀ ξ : Ket (Fin W_raw),
      (∀ x : Fin W_raw → Bool, (∃ j : Fin (countDecodeWidth (u + 1)), u + 1 + K ≤ j.val ∧ x (eDec j) = true) → ξ x = 0) →
      run pTDec ξ = ξ ∘ fDec := fun ξ hξ =>
    placed_cleanPrefix_perm fitsDec eDec pDec (countDecodeWord (u + 1)) hDec_act ξ hξ
  have hfWF_at_x (x : Fin W_raw → Bool) (i : Fin u) :
      fWF x ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := by
    have he : eWF ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by apply Fin.ext; dsimp [eWF]; rw [ite_eq_left i.isLt]
    dsimp only [fWF]; rw [← he, placedInvolutive_at_data fitsWF eWF _ x ⟨i.val, by omega⟩]
    dsimp [weightFlagsWord]; rw [ite_eq_right (by have := i.isLt; omega)]
  have hmW (m : Fin (u + 1)) : flagsBase + m.val < W_raw :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left m.isLt flagsBase)
      (Nat.le_trans (Nat.le_add_right _ wfScr) (Nat.le_add_right _ decScr))
  have hfWF_at_flag (x : Fin W_raw → Bool) (m : Fin (u + 1)) :
      fWF x ⟨flagsBase + m.val, hmW m⟩ =
        xor (x ⟨flagsBase + m.val, hmW m⟩)
          (decide (Exact.WeightProbe.weight (fun i : Fin u => x ⟨i.val, by omega⟩) = m.val)) := by
    have he : eWF ⟨u + m.val, by omega⟩ = ⟨flagsBase + m.val, hmW m⟩ := by
      apply Fin.ext; dsimp [eWF]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fWF]; rw [← he, placedInvolutive_at_data fitsWF eWF _ x ⟨u + m.val, by omega⟩]
    dsimp [weightFlagsWord]; rw [ite_eq_left (by omega)]
    rw [show u + m.val - u = m.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun n => decide (n = m.val))
    apply congrArg (Exact.WeightProbe.weight : (Fin u → Bool) → ℕ)
    funext i; apply congrArg x; apply Fin.ext
    dsimp [eWF]; rw [ite_eq_left i.isLt]
  have hfWF_outside_flags (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (flagsBase ≤ r.val ∧ r.val < flagsBase + (u + 1))) : fWF x r = x r := by
    by_cases hmem : ∃ j : Fin (u + (u + 1)), eWF ⟨j.val, j.isLt.trans_le fitsWF⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hju : j.val < u
      · dsimp only [fWF]; rw [placedInvolutive_at_data fitsWF eWF _ x j]; dsimp [weightFlagsWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eWF]; rw [ite_eq_right hju, ite_eq_left j.isLt]; omega
    · dsimp only [fWF, placedInvolutive]; rw [dite_eq_right hmem]
  have hfDec_at_y (x : Fin W_raw → Bool) (b : Fin K) :
      fDec x ⟨u + b.val, by omega⟩ =
        xor (x ⟨u + b.val, by omega⟩)
          (ShorCountDecode.column (fun m : Fin (u + 1) => x ⟨flagsBase + m.val, by omega⟩) b) := by
    have hbu : u + 1 + b.val < countDecodeWidth (u + 1) := by unfold countDecodeWidth; omega
    have he : eDec ⟨u + 1 + b.val, hbu⟩ = ⟨u + b.val, by omega⟩ := by
      apply Fin.ext; dsimp [eDec]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fDec]; rw [← he, placedInvolutive_at_data fitsDec eDec _ x ⟨u + 1 + b.val, by omega⟩]
    dsimp [countDecodeWord]; rw [dite_eq_left (by omega), he]
    apply congrArg (xor _)
    refine congr (congrArg ShorCountDecode.column ?_) (Fin.ext (by dsimp; omega))
    funext m
    apply congrArg x; apply Fin.ext; dsimp [eDec]; rw [ite_eq_left m.isLt]
  have hfDec_outside_y (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (u ≤ r.val ∧ r.val < u + K)) : fDec x r = x r := by
    by_cases hmem : ∃ j : Fin (u + 1 + K), eDec ⟨j.val, j.isLt.trans_le fitsDec⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hju : j.val < u + 1
      · dsimp only [fDec]; rw [placedInvolutive_at_data fitsDec eDec _ x j]; dsimp [countDecodeWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eDec]; rw [ite_eq_right hju, ite_eq_left j.isLt]; omega
    · dsimp only [fDec, placedInvolutive]; rw [dite_eq_right hmem]
  -- Execute the 3 stages!
  simp only [pRaw, run_append]
  have hc1 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_wf, u + (u + 1) ≤ j.val ∧ x (eWF j) = true) →
      cleanPrefix fitsRaw φ x = 0 := by
    intro x ⟨j, hj, hxt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : u + K ≤ (eWF j).val := by dsimp [eWF]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by have := h (eWF j) hge; rw [hxt] at this; cases this)]
  rw [hfWF_eq _ hc1]
  have hc2 : ∀ x : Fin W_raw → Bool, (∃ j : Fin (countDecodeWidth (u + 1)), u + 1 + K ≤ j.val ∧ x (eDec j) = true) →
      (cleanPrefix fitsRaw φ ∘ fWF) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : decScrBase ≤ (eDec j).val := by
      dsimp [eDec]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eDec j) (by omega); rw [hfWF_outside_flags x _ (by omega), hxt] at this; cases this)]
  rw [hfDec_eq _ hc2]
  have hc3 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_wf, u + (u + 1) ≤ j.val ∧ x (eWF j) = true) →
      ((cleanPrefix fitsRaw φ ∘ fWF) ∘ fDec) x = 0 := by
    intro x ⟨j, hj, hxt⟩
    dsimp only [Function.comp_apply]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    have hge : wfScrBase ≤ (eWF j).val := by
      dsimp [eWF]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [ite_eq_right (fun h => by
      have := h (eWF j) (by omega)
      rw [hfWF_outside_flags _ _ (by omega), hfDec_outside_y _ _ (by omega), hxt] at this; cases this)]
  rw [hfWF_eq _ hc3]
  -- Pointwise check on `x : Fin W_raw → Bool`
  funext x
  dsimp only [Function.comp_apply]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  let y1 := fWF x
  let y2 := fDec y1
  let y3 := fWF y2
  have hge_eq (r : Fin W_raw) (hr : u + K ≤ r.val) : y3 r = x r := by
    by_cases hfl : flagsBase ≤ r.val ∧ r.val < flagsBase + (u + 1)
    · let m : Fin (u + 1) := ⟨r.val - flagsBase, by omega⟩
      have hr_fin : r = ⟨flagsBase + m.val, by omega⟩ := Fin.ext (by dsimp [m]; omega)
      rw [hr_fin]
      have hx2 : (fun i : Fin u => y2 ⟨i.val, by omega⟩) = fun i : Fin u => x ⟨i.val, by omega⟩ := by
        funext i; have hi := i.isLt; dsimp [y2, y1]; rw [hfDec_outside_y _ _ (by dsimp; omega), hfWF_at_x x i]
      dsimp [y3]; rw [hfWF_at_flag y2 m, hx2]
      dsimp [y2]; rw [hfDec_outside_y y1 _ (by omega)]
      dsimp [y1]; rw [hfWF_at_flag x m, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · dsimp [y3, y2, y1]
      rw [hfWF_outside_flags _ r hfl, hfDec_outside_y _ r (by omega), hfWF_outside_flags _ r hfl]
  have hclean_iff : (∀ r : Fin W_raw, u + K ≤ r.val → y3 r = false) ↔
      (∀ r : Fin W_raw, u + K ≤ r.val → x r = false) :=
    ⟨fun h r hr => by rw [← hge_eq r hr]; exact h r hr,
     fun h r hr => by rw [hge_eq r hr]; exact h r hr⟩
  by_cases hxc : ∀ r : Fin W_raw, u + K ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ
    funext i
    have hval := writePrefixLayout_left_val (u + K) W_raw fitsRaw i
    have hfin : writePrefixLayout (u + K) W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]
    rw [hfin]
    by_cases hi : i.val < u
    · dsimp [hammingWeightWord]; rw [dite_eq_right (by omega)]
      rw [hfWF_at_x _ ⟨i.val, hi⟩, hfDec_outside_y _ _ (by dsimp; omega), hfWF_at_x x ⟨i.val, hi⟩]
      exact congrArg x hfin.symm
    · dsimp [hammingWeightWord]; rw [dite_eq_left (by omega)]
      let b : Fin K := ⟨i.val - u, by omega⟩
      have hfin_b : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨u + b.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [hfin_b]
      rw [hfWF_outside_flags _ _ (by dsimp; omega), hfDec_at_y _ b, hfWF_outside_flags _ _ (by dsimp; omega)]
      have hfl_eq : (fun m : Fin (u + 1) => fWF x ⟨flagsBase + m.val, hmW m⟩) =
          (fun m : Fin (u + 1) => decide (Exact.WeightProbe.weight (fun r : Fin u => x ⟨r.val, by omega⟩) = m.val)) := by
        funext m; rw [hfWF_at_flag x m, hxc ⟨flagsBase + m.val, hmW m⟩ (by dsimp; omega), Bool.false_xor]
      rw [hfl_eq, shorCountDecode_column_eq_testBit _ (weight_le_len _) b, hfin, hfin_b]
      apply congrArg (xor _)
      apply congrArg (fun n : ℕ => n.testBit b.val)
      apply congrArg (Exact.WeightProbe.weight : (Fin u → Bool) → ℕ)
      funext r
      exact congrArg x (Fin.ext (writePrefixLayout_left_val (u + K) W_raw fitsRaw ⟨r.val, by omega⟩).symm)
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitHammingWeight_workspace (uQ : Query) :
    ∃ C, ∀ N, (emitHammingWeight uQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitHammingWeight uQ).workspaceBits_le⟩

/-! ## Section 3: `emitBlockSum` (constant-depth `K`-row `(2 * K)`-bit sum for `K = max 1 (clog 2 (m + 1))`) -/

/-- Block word-count `blockK m = max 1 (Nat.clog 2 (m + 1))`. -/
def blockK (m : ℕ) : ℕ := max 1 (Nat.clog 2 (m + 1))

/-- Block radix `blockB m = 2 ^ blockK m ≤ 2 * (m + 1)`. -/
def blockB (m : ℕ) : ℕ := 2 ^ blockK m

theorem blockK_pos (m : ℕ) : 1 ≤ blockK m := le_max_left 1 _

theorem clog_le_blockK (m : ℕ) : Nat.clog 2 (m + 1) ≤ blockK m := le_max_right 1 _

theorem blockB_le (m : ℕ) : blockB m ≤ 2 * (m + 1) := by
  unfold blockB blockK
  cases m with
  | zero => decide
  | succ m' =>
    have hKpos : 1 ≤ Nat.clog 2 (m' + 2) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
    rw [max_eq_right hKpos]
    have hlt : 2 ^ (Nat.clog 2 (m' + 2) - 1) < m' + 2 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [show Nat.clog 2 (m' + 2) = (Nat.clog 2 (m' + 2) - 1) + 1 by omega, pow_succ]
    omega

/-- Static depth cap for `emitSumTreeOnline 2` with depth-`≤ H₀` children (`148 * H₀ + 1817`). -/
noncomputable def D_blockSum : ℕ := sealNat (148 * H₀ + 1817)

theorem D_blockSum_eq : D_blockSum = 148 * H₀ + 1817 := sealNat_eq _

/-- Constant-depth (`≤ H₀`), strict-logspace block-sum emitter summing `blockK m` numbers of width
`2 * blockK m` modulo `2 ^ (2 * blockK m)`. -/
noncomputable def emitBlockSum (mQ : Query) : Transducer :=
  let m := constQ mQ
  let K := maxQ (smallQuery 1) (clog2SuccQ m)
  let twoK := mulQ (smallQuery 2) K
  let bound := mulQ (smallQuery 2) (addQ m (smallQuery 1))
  let B := twoPowBoundedQ bound K
  let B2 := mulQ B B
  let uc := subQ B2 (smallQuery 1)
  let S := mulQ B (mulQ (smallQuery 2) B2)
  let dataW := addQ (mulQ K twoK) twoK
  let add2K := emitAdder twoK
  let zt2K := emitZeroTest twoK
  let onlineRaw := emitSumTreeOnline 2 K K B twoK add2K zt2K add2K
  let online := (MainUniform.compileToConstDepth D_blockSum).comp onlineRaw
  let wrapped := wrapCatalyticBanks uc S dataW (emitCosetBank uc) online
  MainUniform.compileStep.comp wrapped

theorem emitBlockSum_exact (mQ : Query) (t : Input) {m : ℕ} (hm : mQ.eval t 0 = m) :
    let K := blockK m
    ∃ (W : ℕ) (fits : K * (2 * K) + 2 * K ≤ W) (p : Program (Fin W)),
      read ((emitBlockSum mQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitBlockSum mQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (K * (2 * K) + 2 * K)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ sumTreeWord K (2 * K)) := by
  intro K
  let B := blockB m
  have hK1 : 1 ≤ K := blockK_pos m
  have hBle : B ≤ 2 * (m + 1) := blockB_le m
  let m_Q := constQ mQ
  let K_Q := maxQ (smallQuery 1) (clog2SuccQ m_Q)
  let twoK_Q := mulQ (smallQuery 2) K_Q
  let bound_Q := mulQ (smallQuery 2) (addQ m_Q (smallQuery 1))
  let B_Q := twoPowBoundedQ bound_Q K_Q
  let B2_Q := mulQ B_Q B_Q
  let uc_Q := subQ B2_Q (smallQuery 1)
  let S_Q := mulQ B_Q (mulQ (smallQuery 2) B2_Q)
  let dataW_Q := addQ (mulQ K_Q twoK_Q) twoK_Q
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  have hK' : K_Q.eval t 0 = K := by simp only [K_Q, maxQ_eval, smallQuery_eval, clog2SuccQ_eval, hm']; rfl
  have h2K' : twoK_Q.eval t 0 = 2 * K := by simp only [twoK_Q, mulQ_eval, smallQuery_eval, hK']
  have hbound' : bound_Q.eval t 0 = 2 * (m + 1) := by simp only [bound_Q, mulQ_eval, addQ_eval, smallQuery_eval, hm']
  have hB' : B_Q.eval t 0 = B := by
    dsimp only [B_Q]
    rw [twoPowBoundedQ_eval bound_Q K_Q t 0 (by rw [hK', hbound']; exact hBle.trans (by omega)), hK']; rfl
  have huc' : uc_Q.eval t 0 = B * B - 1 := by simp only [uc_Q, B2_Q, subQ_eval, mulQ_eval, smallQuery_eval, hB']
  have hS' : S_Q.eval t 0 = sumTreeBanks 2 B := by
    simp only [S_Q, B2_Q, mulQ_eval, smallQuery_eval, hB', sumTreeBanks, radixNodeBanks, Nat.reduceSub, pow_one]
  have hdataW' : dataW_Q.eval t 0 = sumTreeDataWidth K (2 * K) := by
    simp only [dataW_Q, addQ_eval, mulQ_eval, hK', h2K', sumTreeDataWidth]
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact twoK_Q t h2K'
  obtain ⟨W_zt, fitsZT, pZT, hZT_read, hZT_dep, _, hZT_act⟩ := emitZeroTest_exact twoK_Q t h2K'
  obtain ⟨W_bank, fitsBank, pBank, hBank_read, hBank_dep, _, hBank_act⟩ := emitCosetBank_exact uc_Q t huc'
  have hKleB2 : K ≤ B ^ 2 := by
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : 2 ^ K ≤ (2 ^ K) ^ 2 := by
      calc 2 ^ K = (2 ^ K) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ K) ^ 2 := Nat.pow_le_pow_right (Nat.two_pow_pos K) (by decide)
    exact h1.le.trans h2
  obtain ⟨pOnRaw, hpOnRaw_read, hpOnRaw_dep, hpOnRaw_act⟩ :=
    emitSumTreeOnline_read 2 K_Q K_Q B_Q twoK_Q (emitAdder twoK_Q) (emitZeroTest twoK_Q) (emitAdder twoK_Q) t
      (by decide) hK1 rfl hKleB2 le_rfl fitsAdd fitsZT fitsAdd pAdd pZT pAdd
      hK' hK' hB' h2K' hAdd_read hAdd_act hZT_read hZT_act hAdd_read hAdd_act
  have hpOnRaw_dep_le : depth pOnRaw ≤ D_blockSum := by
    rw [hpOnRaw_dep, D_blockSum_eq]; generalize H₀ = Hv at *; omega
  obtain ⟨W_on, fitsOn, pOn, hpOn_read, hpOn_dep, hpOn_act⟩ :=
    MainUniform.compileToConstDepth_exact_accepted D_blockSum pOnRaw hpOnRaw_read hpOnRaw_dep_le
  have hpOn_read' : read (((MainUniform.compileToConstDepth D_blockSum).comp
      (emitSumTreeOnline 2 K_Q K_Q B_Q twoK_Q (emitAdder twoK_Q) (emitZeroTest twoK_Q) (emitAdder twoK_Q))).output t).toList =
      some ⟨W_on, pOn⟩ := by
    rw [Transducer.comp_output]; simpa only [Input.ofList_toList] using hpOn_read
  have hlog : sumTreeDataWidth K (2 * K) + sumTreeBanks 2 B * cosetBankWidth (B * B - 1) ≤ W_on :=
    (sumTreeLogical_le_width 2 K K B (2 * K) W_add W_zt W_add).trans fitsOn
  obtain ⟨pRaw, hpRaw_read, hpRaw_dep, _, hpRaw_act⟩ :=
    wrapCatalyticBanks_read uc_Q S_Q dataW_Q (emitCosetBank uc_Q)
      ((MainUniform.compileToConstDepth D_blockSum).comp
        (emitSumTreeOnline 2 K_Q K_Q B_Q twoK_Q (emitAdder twoK_Q) (emitZeroTest twoK_Q) (emitAdder twoK_Q)))
      t fitsBank hlog pBank pOn huc' hS' hdataW' hBank_read hBank_act hpOn_read'
  have hcap : depth pRaw ≤ MainUniform.stepDepthCap := by
    change depth pOn ≤ H₀ at hpOn_dep
    exact le_stepDepthCap_of_linear (by rw [hpRaw_dep]; omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read hcap
  have hq_read' : read ((emitBlockSum mQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitBlockSum, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have hfits_raw : K * (2 * K) + 2 * K ≤ W_on + sumTreeBanks 2 B * (W_bank - cosetBankWidth (B * B - 1)) := by
    change sumTreeDataWidth K (2 * K) ≤ _; omega
  refine ⟨W, hfits_raw.trans fitsFin, q,
    hq_read', hq_dep, read_width_lt_transducer_deg (emitBlockSum mQ) q hq_read', fun φ => ?_⟩
  have hOn_cat :
      run pOn (catalyticInputKet (B * B - 1) (sumTreeBanks 2 B) (sumTreeDataWidth K (2 * K)) W_on hlog φ) =
        catalyticInputKet (B * B - 1) (sumTreeBanks 2 B) (sumTreeDataWidth K (2 * K)) W_on hlog
          (φ ∘ sumTreeWord K (2 * K)) := by
    dsimp only [B, blockB] at hlog ⊢
    rw [← catalyticInputKet_cleanPrefix (sumTreeLogical_le_width 2 K K (2 ^ K) (2 * K) W_add W_zt W_add) fitsOn,
      hpOn_act, hpOnRaw_act φ, catalyticInputKet_cleanPrefix]
  have hraw_eq : run pRaw (cleanPrefix hfits_raw φ) = cleanPrefix hfits_raw (φ ∘ sumTreeWord K (2 * K)) :=
    hpRaw_act φ (φ ∘ sumTreeWord K (2 * K)) hOn_cat
  rw [← cleanPrefix_trans hfits_raw fitsFin φ, hq_act, hraw_eq, cleanPrefix_trans]

/-! ## Section 4: `emitManySum` (constant-depth `m`-row `n`-bit sum for ALL `m, n : ℕ`) -/

/-- Pure arithmetic identity for the 2-stage column-weight + `K`-bit block-sum compression modulo `2 ^ n`. -/
private theorem manySum_block_compress_mod {m n : ℕ}
    (xRow : Fin m → Fin n → Bool) :
    let K_raw := Nat.clog 2 (m + 1)
    let K := blockK m
    let Q := (n + K - 1) / K
    let cVal (p : Fin n) : ℕ := Exact.WeightProbe.weight (fun i : Fin m => xRow i p)
    let zWord (q : Fin Q) (r : Fin K) : Fin (2 * K) → Bool := fun b =>
      if h1 : b.val < K ∧ q.val * K + b.val < n ∧ r.val ≤ q.val * K + b.val ∧ r.val < K_raw then
        (cVal ⟨q.val * K + b.val - r.val, by omega⟩).testBit r.val
      else false
    let SVal (q : Fin Q) : ℕ := ∑ r : Fin K, wordVal (zWord q r)
    let EWord : Fin n → Bool := fun j =>
      if h : (j.val / K) % 2 = 0 then
        (SVal ⟨j.val / K, by
          have hK1 := blockK_pos m
          have h1 : j.val < Q * K := by
            have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
            rw [Nat.mul_add, Nat.mul_one, mul_comm K, show (n + K - 1) / K = Q from rfl] at hh
            have := j.isLt; omega
          exact (Nat.div_lt_iff_lt_mul hK1).mpr h1⟩).testBit (j.val % K)
      else if h2 : 1 ≤ j.val / K then
        (SVal ⟨j.val / K - 1, by
          have hK1 := blockK_pos m
          have h1 : j.val < Q * K := by
            have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
            rw [Nat.mul_add, Nat.mul_one, mul_comm K, show (n + K - 1) / K = Q from rfl] at hh
            have := j.isLt; omega
          have hq : j.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr h1
          omega⟩).testBit (K + j.val % K)
      else false
    let OWord : Fin n → Bool := fun j =>
      if h : (j.val / K) % 2 = 1 then
        (SVal ⟨j.val / K, by
          have hK1 := blockK_pos m
          have h1 : j.val < Q * K := by
            have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
            rw [Nat.mul_add, Nat.mul_one, mul_comm K, show (n + K - 1) / K = Q from rfl] at hh
            have := j.isLt; omega
          exact (Nat.div_lt_iff_lt_mul hK1).mpr h1⟩).testBit (j.val % K)
      else if h2 : 1 ≤ j.val / K then
        (SVal ⟨j.val / K - 1, by
          have hK1 := blockK_pos m
          have h1 : j.val < Q * K := by
            have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
            rw [Nat.mul_add, Nat.mul_one, mul_comm K, show (n + K - 1) / K = Q from rfl] at hh
            have := j.isLt; omega
          have hq : j.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr h1
          omega⟩).testBit (K + j.val % K)
      else false
    (wordVal EWord + wordVal OWord) % 2 ^ n = (∑ i : Fin m, wordVal (xRow i)) % 2 ^ n := by
  intro K_raw K Q cVal zWord SVal EWord OWord
  have hK1 : 1 ≤ K := blockK_pos m
  have hn_le_QK : n ≤ Q * K := by
    have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
    rw [Nat.mul_add, Nat.mul_one, mul_comm K, show (n + K - 1) / K = Q from rfl] at hh
    omega
  -- 1. Each `zWord q r` has value `< 2 ^ K`, so `SVal q < 2 ^ (2 * K)`.
  have hz_lt (q : Fin Q) (r : Fin K) : wordVal (zWord q r) < 2 ^ K := by
    unfold wordVal
    have hsplit : ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ b.val =
        ∑ b : Fin K, (zWord q r ⟨b.val, by omega⟩).toNat * 2 ^ b.val := by
      have h1 : ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ b.val =
          ∑ j ∈ Finset.range (2 * K), if h : j < 2 * K then (zWord q r ⟨j, h⟩).toNat * 2 ^ j else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro b _; simp [b.isLt]
      have h2 : ∑ b : Fin K, (zWord q r ⟨b.val, by omega⟩).toNat * 2 ^ b.val =
          ∑ j ∈ Finset.range K, if h : j < 2 * K then (zWord q r ⟨j, h⟩).toNat * 2 ^ j else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro b _; simp [show b.val < 2 * K by omega]
      rw [h1, h2]
      have hrange : Finset.range (2 * K) = Finset.range (K + K) := by congr 1; omega
      rw [hrange, Finset.sum_range_add]
      suffices hz : ∑ x ∈ Finset.range K, (if h : K + x < 2 * K then (zWord q r ⟨K + x, h⟩).toNat * 2 ^ (K + x) else 0) = 0 by omega
      apply Finset.sum_eq_zero; intro x _
      split_ifs with h
      · have : zWord q r ⟨K + x, h⟩ = false := by dsimp [zWord]; rw [dite_eq_right (by omega)]
        simp [this]
      · rfl
    rw [hsplit]
    exact wordVal_lt (fun b : Fin K => zWord q r ⟨b.val, by omega⟩)
  have hS_lt (q : Fin Q) : SVal q < 2 ^ (2 * K) := by
    have h1 : SVal q ≤ ∑ _r : Fin K, (2 ^ K - 1) :=
      Finset.sum_le_sum fun r _ => Nat.le_sub_one_of_lt (hz_lt q r)
    have h2 : ∑ _r : Fin K, (2 ^ K - 1) = K * (2 ^ K - 1) := by simp
    have h3 : K * (2 ^ K - 1) < 2 ^ K * 2 ^ K :=
      (Nat.mul_le_mul_left K (Nat.sub_le _ _)).trans_lt
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos K))
    rw [two_mul, pow_add]; omega
  -- 2. Rewrite `wordVal EWord + wordVal OWord` as `∑ q : Fin Q, SVal q * 2 ^ (q * K)` mod `2 ^ n`!
  have hEO_mod : (wordVal EWord + wordVal OWord) % 2 ^ n = (∑ q : Fin Q, SVal q * 2 ^ (q.val * K)) % 2 ^ n := by
    have hE_eq : wordVal EWord = ∑ q : Fin Q, if q.val % 2 = 0 then
        ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0 := by
      unfold wordVal
      -- Each `j < n` hits a unique even `q` (`j / K` if even, or `j / K - 1` if odd and `≥ 1`)!
      have hswap : ∀ j : Fin n,
          (EWord j).toNat * 2 ^ j.val =
          ∑ q : Fin Q, if q.val % 2 = 0 then
            ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 := by
        intro j
        have hqlt : j.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr (j.isLt.trans_le hn_le_QK)
        by_cases heven : (j.val / K) % 2 = 0
        · rw [Finset.sum_eq_single ⟨j.val / K, hqlt⟩]
          · rw [ite_eq_left heven, Finset.sum_eq_single ⟨j.val % K, (Nat.mod_lt _ hK1).trans (by omega)⟩]
            · have hdm := Nat.div_add_mod' j.val K
              rw [ite_eq_left hdm]; dsimp [EWord]; rw [ite_eq_left heven]
            · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext (by have := Nat.div_add_mod' j.val K; dsimp at h ⊢; omega)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro q _ hq
            by_cases hqe : q.val % 2 = 0
            · rw [ite_eq_left hqe]; apply Finset.sum_eq_zero; intro b _
              rw [ite_eq_right (fun h => by
                have hdm := Nat.div_add_mod' j.val K
                have hqne : q.val ≠ j.val / K := fun e => hq (Fin.ext e)
                have hdiv : q.val * K + b.val < (q.val + 2) * K := by rw [Nat.add_mul]; omega
                by_cases hlt : q.val < j.val / K
                · have h2 : q.val + 2 ≤ j.val / K := by omega
                  have : (q.val + 2) * K ≤ (j.val / K) * K := Nat.mul_le_mul_right K h2
                  omega
                · have : (j.val / K + 1) * K ≤ q.val * K := Nat.mul_le_mul_right K (by omega)
                  have : (j.val / K) * K + j.val % K < (j.val / K + 1) * K := by
                    rw [Nat.add_mul, Nat.one_mul]; have := Nat.mod_lt j.val hK1; omega
                  omega)]
            · rw [ite_eq_right hqe]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hge1 : 1 ≤ j.val / K := by
            by_contra h0
            have hz : j.val / K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
            rw [hz] at heven; exact heven rfl
          rw [Finset.sum_eq_single ⟨j.val / K - 1, by omega⟩]
          · rw [ite_eq_left (by dsimp; omega), Finset.sum_eq_single ⟨K + j.val % K, by have := Nat.mod_lt j.val hK1; omega⟩]
            · have hdm := Nat.div_add_mod' j.val K
              have heq : (j.val / K - 1) * K + (K + j.val % K) = j.val := by
                have : (j.val / K - 1) * K + K = (j.val / K) * K := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
                omega
              rw [ite_eq_left heq]; dsimp [EWord]; simp only [heven, hge1, ↓reduceIte, ↓reduceDIte]
            · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext (by
                have hdm := Nat.div_add_mod' j.val K
                have : (j.val / K - 1) * K + K = (j.val / K) * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
                dsimp at h ⊢; omega)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro q _ hq
            by_cases hqe : q.val % 2 = 0
            · rw [ite_eq_left hqe]; apply Finset.sum_eq_zero; intro b _
              rw [ite_eq_right (fun h => by
                have hdm := Nat.div_add_mod' j.val K
                have hqne : q.val ≠ j.val / K - 1 := fun e => hq (Fin.ext e)
                have hdiv : q.val * K + b.val < (q.val + 2) * K := by rw [Nat.add_mul]; omega
                by_cases hlt : q.val < j.val / K - 1
                · have h2 : q.val + 2 ≤ j.val / K := by omega
                  have : (q.val + 2) * K ≤ (j.val / K) * K := Nat.mul_le_mul_right K h2
                  omega
                · have hge : j.val / K + 1 ≤ q.val := by omega
                  have : (j.val / K + 1) * K ≤ q.val * K := Nat.mul_le_mul_right K hge
                  have : (j.val / K) * K + j.val % K < (j.val / K + 1) * K := by
                    rw [Nat.add_mul, Nat.one_mul]; have := Nat.mod_lt j.val hK1; omega
                  omega)]
            · rw [ite_eq_right hqe]
          · intro h; exact (h (Finset.mem_univ _)).elim
      calc
        ∑ j : Fin n, (EWord j).toNat * 2 ^ j.val
            = ∑ j : Fin n, ∑ q : Fin Q, if q.val % 2 = 0 then
                ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 :=
          Finset.sum_congr rfl fun j _ => hswap j
        _ = ∑ q : Fin Q, ∑ j : Fin n, if q.val % 2 = 0 then
              ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 :=
          Finset.sum_comm
        _ = ∑ q : Fin Q, if q.val % 2 = 0 then
              ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0 := by
          apply Finset.sum_congr rfl; intro q _
          by_cases hqe : q.val % 2 = 0
          · simp only [hqe, ↓reduceIte]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            by_cases hlt : q.val * K + b.val < n
            · rw [ite_eq_left hlt, Finset.sum_eq_single ⟨q.val * K + b.val, hlt⟩]
              · simp
              · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext h.symm))]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [ite_eq_right hlt]; apply Finset.sum_eq_zero; intro j _
              rw [ite_eq_right (by omega)]
          · simp [hqe]
    have hO_eq : wordVal OWord = ∑ q : Fin Q, if q.val % 2 = 1 then
        ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0 := by
      unfold wordVal
      have hswap : ∀ j : Fin n,
          (OWord j).toNat * 2 ^ j.val =
          ∑ q : Fin Q, if q.val % 2 = 1 then
            ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 := by
        intro j
        have hqlt : j.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr (j.isLt.trans_le hn_le_QK)
        by_cases hodd : (j.val / K) % 2 = 1
        · rw [Finset.sum_eq_single ⟨j.val / K, hqlt⟩]
          · rw [ite_eq_left hodd, Finset.sum_eq_single ⟨j.val % K, (Nat.mod_lt _ hK1).trans (by omega)⟩]
            · have hdm := Nat.div_add_mod' j.val K
              rw [ite_eq_left hdm]; dsimp [OWord]; simp only [hodd, ↓reduceIte, ↓reduceDIte]
            · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext (by have := Nat.div_add_mod' j.val K; dsimp at h ⊢; omega)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro q _ hq
            by_cases hqo : q.val % 2 = 1
            · rw [ite_eq_left hqo]; apply Finset.sum_eq_zero; intro b _
              rw [ite_eq_right (fun h => by
                have hdm := Nat.div_add_mod' j.val K
                have hqne : q.val ≠ j.val / K := fun e => hq (Fin.ext e)
                have hdiv : q.val * K + b.val < (q.val + 2) * K := by rw [Nat.add_mul]; omega
                by_cases hlt : q.val < j.val / K
                · have h2 : q.val + 2 ≤ j.val / K := by omega
                  have : (q.val + 2) * K ≤ (j.val / K) * K := Nat.mul_le_mul_right K h2
                  omega
                · have : (j.val / K + 1) * K ≤ q.val * K := Nat.mul_le_mul_right K (by omega)
                  have : (j.val / K) * K + j.val % K < (j.val / K + 1) * K := by
                    rw [Nat.add_mul, Nat.one_mul]; have := Nat.mod_lt j.val hK1; omega
                  omega)]
            · rw [ite_eq_right hqo]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases hge1 : 1 ≤ j.val / K
          · rw [Finset.sum_eq_single ⟨j.val / K - 1, by omega⟩]
            · rw [ite_eq_left (by dsimp; omega), Finset.sum_eq_single ⟨K + j.val % K, by have := Nat.mod_lt j.val hK1; omega⟩]
              · have hdm := Nat.div_add_mod' j.val K
                have heq : (j.val / K - 1) * K + (K + j.val % K) = j.val := by
                  have : (j.val / K - 1) * K + K = (j.val / K) * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
                  omega
                rw [ite_eq_left heq]; dsimp [OWord]; simp only [hodd, hge1, ↓reduceIte, ↓reduceDIte]
              · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext (by
                  have hdm := Nat.div_add_mod' j.val K
                  have : (j.val / K - 1) * K + K = (j.val / K) * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
                  dsimp at h ⊢; omega)))]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro q _ hq
              by_cases hqo : q.val % 2 = 1
              · rw [ite_eq_left hqo]; apply Finset.sum_eq_zero; intro b _
                rw [ite_eq_right (fun h => by
                  have hdm := Nat.div_add_mod' j.val K
                  have hqne : q.val ≠ j.val / K - 1 := fun e => hq (Fin.ext e)
                  have hdiv : q.val * K + b.val < (q.val + 2) * K := by rw [Nat.add_mul]; omega
                  by_cases hlt : q.val < j.val / K - 1
                  · have h2 : q.val + 2 ≤ j.val / K := by omega
                    have : (q.val + 2) * K ≤ (j.val / K) * K := Nat.mul_le_mul_right K h2
                    omega
                  · have hge : j.val / K + 1 ≤ q.val := by omega
                    have : (j.val / K + 1) * K ≤ q.val * K := Nat.mul_le_mul_right K hge
                    have : (j.val / K) * K + j.val % K < (j.val / K + 1) * K := by
                      rw [Nat.add_mul, Nat.one_mul]; have := Nat.mod_lt j.val hK1; omega
                    omega)]
              · rw [ite_eq_right hqo]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · -- `j / K = 0`: no odd `q` satisfies `q * K + b = j < K`!
            have h0 : OWord j = false := by dsimp [OWord]; simp only [hodd, hge1, ↓reduceIte, ↓reduceDIte]
            rw [h0, Bool.toNat_false, Nat.zero_mul]
            symm; apply Finset.sum_eq_zero; intro q _
            by_cases hqo : q.val % 2 = 1
            · rw [ite_eq_left hqo]; apply Finset.sum_eq_zero; intro b _
              have : 1 ≤ q.val := by omega
              have hjk : j.val < K := by
                have hdiv0 : j.val / K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hge1)
                have hdm := Nat.div_add_mod' j.val K
                rw [hdiv0, Nat.zero_mul, Nat.zero_add] at hdm
                have := Nat.mod_lt j.val hK1; omega
              have : K ≤ q.val * K := by calc K = 1 * K := (Nat.one_mul K).symm
                                              _ ≤ q.val * K := Nat.mul_le_mul_right K this
              rw [ite_eq_right (by omega)]
            · rw [ite_eq_right hqo]
      calc
        ∑ j : Fin n, (OWord j).toNat * 2 ^ j.val
            = ∑ j : Fin n, ∑ q : Fin Q, if q.val % 2 = 1 then
                ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 :=
          Finset.sum_congr rfl fun j _ => hswap j
        _ = ∑ q : Fin Q, ∑ j : Fin n, if q.val % 2 = 1 then
              ∑ b : Fin (2 * K), if q.val * K + b.val = j.val then ((SVal q).testBit b.val).toNat * 2 ^ j.val else 0 else 0 :=
          Finset.sum_comm
        _ = ∑ q : Fin Q, if q.val % 2 = 1 then
              ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0 := by
          apply Finset.sum_congr rfl; intro q _
          by_cases hqo : q.val % 2 = 1
          · simp only [hqo, ↓reduceIte]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            by_cases hlt : q.val * K + b.val < n
            · rw [ite_eq_left hlt, Finset.sum_eq_single ⟨q.val * K + b.val, hlt⟩]
              · simp
              · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext h.symm))]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [ite_eq_right hlt]; apply Finset.sum_eq_zero; intro j _
              rw [ite_eq_right (by omega)]
          · simp [hqo]
    rw [hE_eq, hO_eq, ← Finset.sum_add_distrib]
    have hcomb : ∀ q : Fin Q,
        (if q.val % 2 = 0 then
          ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0) +
        (if q.val % 2 = 1 then
          ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 else 0) =
        ∑ b : Fin (2 * K), if q.val * K + b.val < n then ((SVal q).testBit b.val).toNat * 2 ^ (q.val * K + b.val) else 0 := by
      intro q; rcases Nat.mod_two_eq_zero_or_one q.val with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun q _ => hcomb q)]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply Finset.sum_congr rfl; intro q _
    have hS_bin : SVal q = ∑ b : Fin (2 * K), ((SVal q).testBit b.val).toNat * 2 ^ b.val := by
      have h := wordVal_of_testBit (2 * K) (SVal q)
      rw [Nat.mod_eq_of_lt (hS_lt q)] at h; exact h.symm
    conv_rhs => rw [hS_bin, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply Finset.sum_congr rfl; intro b _
    rw [mul_assoc, ← pow_add, Nat.add_comm b.val]
    by_cases hlt : q.val * K + b.val < n
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt, Nat.zero_mod]
      have hdvd : 2 ^ n ∣ 2 ^ (q.val * K + b.val) := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)).symm
  -- 3. Expand `∑ q, SVal q * 2 ^ (q * K)` mod `2 ^ n` back to `∑ i, wordVal (xRow i)` mod `2 ^ n`!
  rw [hEO_mod]
  have hS_expand : (∑ q : Fin Q, SVal q * 2 ^ (q.val * K)) % 2 ^ n =
      (∑ p : Fin n, cVal p * 2 ^ p.val) % 2 ^ n := by
    have h1 : ∑ q : Fin Q, SVal q * 2 ^ (q.val * K) =
        ∑ r : Fin K, ∑ q : Fin Q, ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ (q.val * K + b.val) := by
      calc
        ∑ q : Fin Q, SVal q * 2 ^ (q.val * K)
            = ∑ q : Fin Q, ∑ r : Fin K, wordVal (zWord q r) * 2 ^ (q.val * K) := by
          apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_mul]
        _ = ∑ r : Fin K, ∑ q : Fin Q, wordVal (zWord q r) * 2 ^ (q.val * K) := Finset.sum_comm
        _ = ∑ r : Fin K, ∑ q : Fin Q, ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ (q.val * K + b.val) := by
          apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro q _
          unfold wordVal; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
          rw [mul_assoc, ← pow_add, Nat.add_comm b.val]
    have h2 : ∀ r : Fin K,
        (∑ q : Fin Q, ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ (q.val * K + b.val)) =
        if h : r.val < K_raw then
          ∑ p : Fin n, if p.val + r.val < n then ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0
        else 0 := by
      intro r
      by_cases hr : r.val < K_raw
      · rw [dite_eq_left hr]
        -- Bijection `(q, b)` with `b < K, q*K + b < n, r ≤ q*K + b` ↔ `p = q*K + b - r` with `p + r < n`!
        have hinner : ∑ q : Fin Q, ∑ b : Fin (2 * K), (zWord q r b).toNat * 2 ^ (q.val * K + b.val) =
            ∑ p : Fin n, ∑ q : Fin Q, ∑ b : Fin (2 * K),
              if p.val + r.val < n ∧ b.val < K ∧ q.val * K + b.val = p.val + r.val then
                ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0 := by
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q _
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          by_cases hcond : b.val < K ∧ q.val * K + b.val < n ∧ r.val ≤ q.val * K + b.val ∧ r.val < K_raw
          · dsimp [zWord]; rw [dite_eq_left hcond]
            rw [Finset.sum_eq_single ⟨q.val * K + b.val - r.val, by omega⟩]
            · simp [hcond.1, show q.val * K + b.val - r.val + r.val = q.val * K + b.val by omega, hcond.2.1]
            · intro p _ hp; rw [ite_eq_right (fun h => hp (Fin.ext (by dsimp only; omega)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · dsimp [zWord]; rw [dite_eq_right hcond, Bool.toNat_false, Nat.zero_mul]
            symm; apply Finset.sum_eq_zero; intro p _
            by_cases hpr : p.val + r.val < n ∧ b.val < K ∧ q.val * K + b.val = p.val + r.val
            · exfalso; apply hcond; exact ⟨hpr.2.1, by omega, by omega, hr⟩
            · rw [ite_eq_right hpr]
        rw [hinner]
        apply Finset.sum_congr rfl; intro p _
        by_cases hpr : p.val + r.val < n
        · rw [ite_eq_left hpr]
          have hqlt : (p.val + r.val) / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr (hpr.trans_le hn_le_QK)
          rw [Finset.sum_eq_single ⟨(p.val + r.val) / K, hqlt⟩]
          · rw [Finset.sum_eq_single ⟨(p.val + r.val) % K, (Nat.mod_lt _ hK1).trans (by omega)⟩]
            · simp [hpr, Nat.mod_lt _ hK1, Nat.div_add_mod' (p.val + r.val) K]
            · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext (by have := Nat.div_add_mod' (p.val + r.val) K; dsimp at h ⊢; omega)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro q _ hq; apply Finset.sum_eq_zero; intro b _
            rw [ite_eq_right (fun ⟨_, hbK, heq⟩ => hq (Fin.ext (by
              have hq1 : (q.val * K + b.val) / K = q.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hK1, Nat.div_eq_of_lt hbK, Nat.add_zero]
              rw [heq] at hq1; exact hq1.symm)))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [ite_eq_right hpr]; apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro b _
          rw [ite_eq_right (fun h => hpr h.1)]
      · rw [dite_eq_right hr]; apply Finset.sum_eq_zero; intro q _; apply Finset.sum_eq_zero; intro b _
        have : zWord q r b = false := by dsimp [zWord]; rw [dite_eq_right (by omega)]
        simp [this]
    rw [h1, Finset.sum_congr rfl (fun r _ => h2 r)]
    have hswap_rp :
        (∑ r : Fin K, if h : r.val < K_raw then
            ∑ p : Fin n, if p.val + r.val < n then ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0
          else 0) =
        ∑ p : Fin n, ∑ r : Fin K,
          if r.val < K_raw ∧ p.val + r.val < n then ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0 := by
      have hl : ∀ r : Fin K,
          (if h : r.val < K_raw then
            ∑ p : Fin n, if p.val + r.val < n then ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0
          else 0) =
          ∑ p : Fin n, if r.val < K_raw ∧ p.val + r.val < n then ((cVal p).testBit r.val).toNat * 2 ^ (p.val + r.val) else 0 := by
        intro r; by_cases hr : r.val < K_raw
        · rw [dite_eq_left hr]; apply Finset.sum_congr rfl; intro p _; simp [hr]
        · rw [dite_eq_right hr]; symm; apply Finset.sum_eq_zero; intro p _; simp [hr]
      rw [Finset.sum_congr rfl (fun r _ => hl r), Finset.sum_comm]
    rw [hswap_rp]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply Finset.sum_congr rfl; intro p _
    have hc_lt : cVal p < 2 ^ K_raw :=
      (Nat.lt_succ_of_le (weight_le_len _)).trans_le (Nat.le_pow_clog (by decide) (m + 1))
    have hc_bin : cVal p = ∑ r : Fin K, if r.val < K_raw then ((cVal p).testBit r.val).toNat * 2 ^ r.val else 0 := by
      have hK_ge : K_raw ≤ K := clog_le_blockK m
      have hw := wordVal_of_testBit K (cVal p)
      have hc_ltK : cVal p < 2 ^ K := hc_lt.trans_le (Nat.pow_le_pow_right (by decide) hK_ge)
      rw [Nat.mod_eq_of_lt hc_ltK] at hw
      conv_lhs => rw [← hw]
      unfold wordVal
      apply Finset.sum_congr rfl; intro r _
      by_cases hr : r.val < K_raw
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hlt2 : cVal p < 2 ^ r.val := hc_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt2]; simp
    conv_rhs => rw [hc_bin, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1; apply Finset.sum_congr rfl; intro r _
    by_cases hr : r.val < K_raw
    · simp only [hr, true_and, ↓reduceIte, mul_assoc, ← pow_add, Nat.add_comm r.val]
      by_cases hpr : p.val + r.val < n
      · rw [ite_eq_left hpr]
      · rw [ite_eq_right hpr, Nat.zero_mod]
        have hdvd : 2 ^ n ∣ 2 ^ (p.val + r.val) := Nat.pow_dvd_pow 2 (by omega)
        exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)).symm
    · simp [hr]
  rw [hS_expand]
  have hcol_eq : ∑ p : Fin n, cVal p * 2 ^ p.val = ∑ i : Fin m, wordVal (xRow i) := by
    calc
      ∑ p : Fin n, cVal p * 2 ^ p.val
          = ∑ p : Fin n, ∑ i : Fin m, (xRow i p).toNat * 2 ^ p.val := by
        apply Finset.sum_congr rfl; intro p _; unfold cVal Exact.WeightProbe.weight; rw [Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ p : Fin n, (xRow i p).toNat * 2 ^ p.val := Finset.sum_comm
      _ = ∑ i : Fin m, wordVal (xRow i) := rfl
  rw [hcol_eq]

/-- Constant-depth (`≤ H₀`), polynomial-width, strict-logspace emitter summing `m` arbitrary `n`-bit
words modulo `2 ^ n` into a dirty `n`-bit target (`sumTreeWord m n`), valid for ALL `m, n : ℕ`. -/
noncomputable def emitManySum (mQ nQ : Query) : Transducer :=
  let m := constQ mQ
  let n := constQ nQ
  let K_raw := clog2SuccQ m
  let K := maxQ (smallQuery 1) K_raw
  let twoK := mulQ (smallQuery 2) K
  let K2K := mulQ K twoK
  let Q := divQ (subQ (addQ n K) (smallQuery 1)) K
  let Q1 := addQ Q (smallQuery 1)
  let eoLen := mulQ (addQ Q (smallQuery 2)) K
  let hwM := emitHammingWeight m
  let blkM := emitBlockSum m
  let addM := emitAdder n
  let hwScr := subQ (constQ (declaredCircuitWidth hwM)) (addQ m K_raw)
  let blkScr := subQ (constQ (declaredCircuitWidth blkM)) (addQ K2K twoK)
  let addScr := subQ (constQ (declaredCircuitWidth addM)) (mulQ (smallQuery 3) n)
  let colSumBase := addQ (mulQ m n) n
  let blockInBase := addQ colSumBase (mulQ n K_raw)
  let blockOutBase := addQ blockInBase (mulQ Q1 K2K)
  let evenBase := addQ blockOutBase (mulQ Q twoK)
  let oddBase := addQ evenBase eoLen
  let hwScrBase := addQ oddBase eoLen
  let blkScrBase := addQ hwScrBase (mulQ n hwScr)
  let addScrBase := addQ blkScrBase (mulQ Q blkScr)
  let W := addQ addScrBase addScr
  let hwPort (p j : Query) : Query :=
    chooseLtQ j m (addQ (mulQ j n) p)
      (chooseLtQ j (addQ m K_raw)
        (addQ colSumBase (addQ (mulQ p K_raw) (subQ j m)))
        (addQ hwScrBase (addQ (mulQ p hwScr) (subQ j (addQ m K_raw)))))
  let tHW := replicateCircuit n hwM W hwPort
  let tScatter := emitCNOTClock W (mulQ n K_raw)
    (fun g => addQ colSumBase g)
    (fun g =>
      let p := divQ g K_raw
      let r := modQ g K_raw
      let j := addQ p r
      addQ blockInBase (addQ (mulQ (divQ j K) K2K) (addQ (mulQ r twoK) (modQ j K))))
    (fun g => lessQuery (addQ (divQ g K_raw) (modQ g K_raw)) n)
  let blkPort (q j : Query) : Query :=
    chooseLtQ j K2K (addQ blockInBase (addQ (mulQ q K2K) j))
      (chooseLtQ j (addQ K2K twoK)
        (addQ blockOutBase (addQ (mulQ q twoK) (subQ j K2K)))
        (addQ blkScrBase (addQ (mulQ q blkScr) (subQ j (addQ K2K twoK)))))
  let tBlk := replicateCircuit Q blkM W blkPort
  let tEvenOdd := emitCNOTClock W (mulQ Q twoK)
    (fun g => addQ blockOutBase g)
    (fun g =>
      let q := divQ g twoK
      let b := modQ g twoK
      let pos := addQ (mulQ q K) b
      chooseEqQ (modQ q (smallQuery 2)) (smallQuery 0) (addQ evenBase pos) (addQ oddBase pos))
    (fun g => lessQuery (addQ (mulQ (divQ g twoK) K) (modQ g twoK)) n)
  let addPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n (addQ evenBase j')
        (chooseLtQ j' (mulQ (smallQuery 2) n) (addQ oddBase (subQ j' n))
          (chooseLtQ j' (mulQ (smallQuery 3) n) (addQ (mulQ m n) (subQ j' (mulQ (smallQuery 2) n)))
            (addQ addScrBase (subQ j' (mulQ (smallQuery 3) n)))))) j
  let tAdd := routeCircuit addM W addPort
  let raw :=
    serialGen tHW <|
    serialGen tScatter <|
    serialGen tBlk <|
    serialGen tEvenOdd <|
    serialGen tAdd <|
    serialGen tEvenOdd <|
    serialGen tBlk <|
    serialGen tScatter tHW
  MainUniform.compileStep.comp raw

set_option maxHeartbeats 1600000 in
theorem emitManySum_exact (mQ nQ : Query) (t : Input) {m n : ℕ}
    (hm : mQ.eval t 0 = m) (hn : nQ.eval t 0 = n) :
    ∃ (W : ℕ) (fits : m * n + n ≤ W) (p : Program (Fin W)),
      read ((emitManySum mQ nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitManySum mQ nQ).lengthQuery.outputDegree ∧
      ∀ φ : Ket (Fin (m * n + n)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ sumTreeWord m n) := by
  let K_raw := Nat.clog 2 (m + 1)
  let K := blockK m
  let twoK := 2 * K
  let K2K := K * twoK
  let Q := (n + K - 1) / K
  let eoLen := (Q + 2) * K
  have hK1 : 1 ≤ K := blockK_pos m
  have hKraw_le : K_raw ≤ K := clog_le_blockK m
  have hn_le_QK : n ≤ Q * K := by
    have hh := Nat.lt_mul_div_succ (n + K - 1) hK1
    rw [Nat.mul_add, Nat.mul_one, mul_comm K] at hh
    dsimp only [Q]; omega
  have hn_le_eo : n ≤ eoLen := by
    have : Q * K ≤ (Q + 2) * K := Nat.mul_le_mul_right K (by omega)
    omega
  let m_Q := constQ mQ
  let n_Q := constQ nQ
  let K_raw_Q := clog2SuccQ m_Q
  let K_Q := maxQ (smallQuery 1) K_raw_Q
  let twoK_Q := mulQ (smallQuery 2) K_Q
  let K2K_Q := mulQ K_Q twoK_Q
  let Q_Q := divQ (subQ (addQ n_Q K_Q) (smallQuery 1)) K_Q
  let Q1_Q := addQ Q_Q (smallQuery 1)
  let eoLen_Q := mulQ (addQ Q_Q (smallQuery 2)) K_Q
  have hm' : m_Q.eval t 0 = m := by rw [constQ_eval, hm]
  have hn' : n_Q.eval t 0 = n := by rw [constQ_eval, hn]
  obtain ⟨W_hw, fitsHW, pHW, hHW_read, hHW_dep, _, hHW_act⟩ := emitHammingWeight_exact m_Q t hm'
  obtain ⟨W_blk, fitsBlk, pBlk, hBlk_read, hBlk_dep, _, hBlk_act⟩ := emitBlockSum_exact m_Q t hm'
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitAdder_exact n_Q t hn'
  obtain ⟨clHW, hbytesHW, _⟩ := decodedWidthSource (emitHammingWeight m_Q) t pHW hHW_read
  have hWhw : (declaredCircuitWidth (emitHammingWeight m_Q)).eval t 0 = W_hw :=
    declaredCircuitWidth_coded _ t ⟨W_hw, clHW⟩ hbytesHW 0
  obtain ⟨clBlk, hbytesBlk, _⟩ := decodedWidthSource (emitBlockSum m_Q) t pBlk hBlk_read
  have hWblk : (declaredCircuitWidth (emitBlockSum m_Q)).eval t 0 = W_blk :=
    declaredCircuitWidth_coded _ t ⟨W_blk, clBlk⟩ hbytesBlk 0
  obtain ⟨clAdd, hbytesAdd, _⟩ := decodedWidthSource (emitAdder n_Q) t pAdd hAdd_read
  have hWadd : (declaredCircuitWidth (emitAdder n_Q)).eval t 0 = W_add :=
    declaredCircuitWidth_coded _ t ⟨W_add, clAdd⟩ hbytesAdd 0
  let hwScr := W_hw - (m + K_raw)
  let blkScr := W_blk - (K2K + twoK)
  let addScr := W_add - 3 * n
  let colSumBase := m * n + n
  let blockInBase := colSumBase + n * K_raw
  let blockOutBase := blockInBase + (Q + 1) * K2K
  let evenBase := blockOutBase + Q * twoK
  let oddBase := evenBase + eoLen
  let hwScrBase := oddBase + eoLen
  let blkScrBase := hwScrBase + n * hwScr
  let addScrBase := blkScrBase + Q * blkScr
  let W_raw := addScrBase + addScr
  -- Matching Query subexpressions
  let hwScr_Q := subQ (constQ (declaredCircuitWidth (emitHammingWeight m_Q))) (addQ m_Q K_raw_Q)
  let blkScr_Q := subQ (constQ (declaredCircuitWidth (emitBlockSum m_Q))) (addQ K2K_Q twoK_Q)
  let addScr_Q := subQ (constQ (declaredCircuitWidth (emitAdder n_Q))) (mulQ (smallQuery 3) n_Q)
  let colSumBase_Q := addQ (mulQ m_Q n_Q) n_Q
  let blockInBase_Q := addQ colSumBase_Q (mulQ n_Q K_raw_Q)
  let blockOutBase_Q := addQ blockInBase_Q (mulQ Q1_Q K2K_Q)
  let evenBase_Q := addQ blockOutBase_Q (mulQ Q_Q twoK_Q)
  let oddBase_Q := addQ evenBase_Q eoLen_Q
  let hwScrBase_Q := addQ oddBase_Q eoLen_Q
  let blkScrBase_Q := addQ hwScrBase_Q (mulQ n_Q hwScr_Q)
  let addScrBase_Q := addQ blkScrBase_Q (mulQ Q_Q blkScr_Q)
  let W_raw_Q := addQ addScrBase_Q addScr_Q
  have hQ (i : ℕ) :
      m_Q.eval t i = m ∧ n_Q.eval t i = n ∧ K_raw_Q.eval t i = K_raw ∧ K_Q.eval t i = K ∧
      twoK_Q.eval t i = twoK ∧ K2K_Q.eval t i = K2K ∧ Q_Q.eval t i = Q ∧ eoLen_Q.eval t i = eoLen ∧
      hwScr_Q.eval t i = hwScr ∧ blkScr_Q.eval t i = blkScr ∧ addScr_Q.eval t i = addScr ∧
      colSumBase_Q.eval t i = colSumBase ∧ blockInBase_Q.eval t i = blockInBase ∧
      blockOutBase_Q.eval t i = blockOutBase ∧ evenBase_Q.eval t i = evenBase ∧
      oddBase_Q.eval t i = oddBase ∧ hwScrBase_Q.eval t i = hwScrBase ∧
      blkScrBase_Q.eval t i = blkScrBase ∧ addScrBase_Q.eval t i = addScrBase ∧
      W_raw_Q.eval t i = W_raw := by
    have h1 : m_Q.eval t i = m := by rw [constQ_eval, hm]
    have h2 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h3 : K_raw_Q.eval t i = K_raw := by rw [clog2SuccQ_eval, hm']
    have h4 : K_Q.eval t i = K := by simp only [K_Q, maxQ_eval, smallQuery_eval, h3]; rfl
    have h5 : twoK_Q.eval t i = twoK := by simp only [twoK_Q, mulQ_eval, smallQuery_eval, h4]; rfl
    have h6 : K2K_Q.eval t i = K2K := by simp only [K2K_Q, mulQ_eval, h4, h5]; rfl
    have h7 : Q_Q.eval t i = Q := by simp only [Q_Q, divQ_eval, subQ_eval, addQ_eval, smallQuery_eval, h2, h4]; rfl
    have h8 : eoLen_Q.eval t i = eoLen := by simp only [eoLen_Q, mulQ_eval, addQ_eval, smallQuery_eval, h7, h4]; rfl
    have h9 : hwScr_Q.eval t i = hwScr := by simp only [hwScr_Q, subQ_eval, addQ_eval, constQ_eval, hWhw, h1, h3]; rfl
    have h10 : blkScr_Q.eval t i = blkScr := by simp only [blkScr_Q, subQ_eval, addQ_eval, constQ_eval, hWblk, h6, h5]; rfl
    have h11 : addScr_Q.eval t i = addScr := by simp only [addScr_Q, subQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hWadd, h2]; rfl
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [colSumBase_Q, blockInBase_Q, blockOutBase_Q, evenBase_Q, oddBase_Q,
      hwScrBase_Q, blkScrBase_Q, addScrBase_Q, W_raw_Q, Q1_Q,
      addQ_eval, mulQ_eval, smallQuery_eval, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11] <;> rfl
  -- Stage 1: `tHW` (`n` copies of `emitHammingWeight m`)
  let hwAddr (p j : ℕ) : ℕ :=
    if j < m then j * n + p
    else if j < m + K_raw then colSumBase + (p * K_raw + (j - m))
    else hwScrBase + (p * hwScr + (j - (m + K_raw)))
  have hhwAddr_lt (p : Fin n) (j : Fin W_hw) : hwAddr p.val j.val < W_raw := by
    have hj := j.isLt; dsimp [hwAddr]; split_ifs with h1 h2
    · have : (j.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, Nat.one_mul] at this; have := p.isLt; omega
    · have : (p.val + 1) * K_raw ≤ n * K_raw := Nat.mul_le_mul_right K_raw p.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (p.val + 1) * hwScr ≤ n * hwScr := Nat.mul_le_mul_right hwScr p.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hhwAddr_inj (p₁ p₂ : Fin n) (j₁ j₂ : Fin W_hw) (heq : hwAddr p₁.val j₁.val = hwAddr p₂.val j₂.val) :
      p₁ = p₂ ∧ j₁ = j₂ := by
    have hb (p : Fin n) (j : Fin W_hw) :
        (j.val < m → hwAddr p.val j.val < m * n) ∧
        (m ≤ j.val ∧ j.val < m + K_raw → colSumBase + p.val * K_raw ≤ hwAddr p.val j.val ∧
          hwAddr p.val j.val < colSumBase + (p.val + 1) * K_raw ∧ hwAddr p.val j.val < blockInBase) ∧
        (m + K_raw ≤ j.val → hwScrBase + p.val * hwScr ≤ hwAddr p.val j.val ∧
          hwAddr p.val j.val < hwScrBase + (p.val + 1) * hwScr) := by
      refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
      · dsimp [hwAddr]; rw [ite_eq_left h1]
        have : (j.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
        rw [Nat.add_mul, Nat.one_mul] at this; have := p.isLt; omega
      · dsimp [hwAddr]; rw [ite_eq_right (by omega), ite_eq_left h2]
        have : (p.val + 1) * K_raw ≤ n * K_raw := Nat.mul_le_mul_right K_raw p.isLt
        rw [Nat.add_mul, Nat.one_mul] at this ⊢; omega
      · dsimp [hwAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have := j.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
    by_cases h1 : j₁.val < m
    · have b1 := (hb p₁ j₁).1 h1
      by_cases h2 : j₂.val < m
      · dsimp [hwAddr] at heq; rw [ite_eq_left h1, ite_eq_left h2] at heq
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₁.isLt
        have hd1 : (j₁.val * n + p₁.val) / n = j₁.val := by
          rw [mul_comm j₁.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p₁.isLt, Nat.add_zero]
        have hd2 : (j₂.val * n + p₂.val) / n = j₂.val := by
          rw [mul_comm j₂.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p₂.isLt, Nat.add_zero]
        have hj : j₁.val = j₂.val := by rw [← hd1, heq, hd2]
        exact ⟨Fin.ext (by rw [hj] at heq; omega), Fin.ext hj⟩
      · by_cases h2' : j₂.val < m + K_raw
        · have b2 := (hb p₂ j₂).2.1 ⟨by omega, h2'⟩; omega
        · have b2 := (hb p₂ j₂).2.2 (by omega); omega
    · by_cases h1' : j₁.val < m + K_raw
      · have b1 := (hb p₁ j₁).2.1 ⟨by omega, h1'⟩
        by_cases h2 : j₂.val < m
        · have b2 := (hb p₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < m + K_raw
          · have b2 := (hb p₂ j₂).2.1 ⟨by omega, h2'⟩
            have hp : p₁ = p₂ := by
              by_contra hne; rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (p₁.val + 1) * K_raw ≤ p₂.val * K_raw := Nat.mul_le_mul_right K_raw hlt; omega
              · have : (p₂.val + 1) * K_raw ≤ p₁.val * K_raw := Nat.mul_le_mul_right K_raw hgt; omega
            subst hp; dsimp [hwAddr] at heq; rw [ite_eq_right h1, ite_eq_left h1', ite_eq_right h2, ite_eq_left h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
          · have b2 := (hb p₂ j₂).2.2 (by omega); omega
      · have b1 := (hb p₁ j₁).2.2 (by omega)
        by_cases h2 : j₂.val < m
        · have b2 := (hb p₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < m + K_raw
          · have b2 := (hb p₂ j₂).2.1 ⟨by omega, h2'⟩; omega
          · have b2 := (hb p₂ j₂).2.2 (by omega)
            have hp : p₁ = p₂ := by
              by_contra hne; rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (p₁.val + 1) * hwScr ≤ p₂.val * hwScr := Nat.mul_le_mul_right hwScr hlt; omega
              · have : (p₂.val + 1) * hwScr ≤ p₁.val * hwScr := Nat.mul_le_mul_right hwScr hgt; omega
            subst hp; dsimp [hwAddr] at heq; rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
  let eHW : Fin n → (Fin W_hw ↪ Fin W_raw) := fun p =>
    ⟨fun j => ⟨hwAddr p.val j.val, hhwAddr_lt p j⟩,
     fun a b h => (hhwAddr_inj p p a b (congrArg Fin.val h)).2⟩
  have heHW_disj : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ a b, eHW p₁ a ≠ eHW p₂ b :=
    fun p₁ p₂ hne a b heq => hne (hhwAddr_inj p₁ p₂ a b (congrArg Fin.val heq)).1
  let hwPort (p j : Query) : Query :=
    chooseLtQ j m_Q (addQ (mulQ j n_Q) p)
      (chooseLtQ j (addQ m_Q K_raw_Q)
        (addQ colSumBase_Q (addQ (mulQ p K_raw_Q) (subQ j m_Q)))
        (addQ hwScrBase_Q (addQ (mulQ p hwScr_Q) (subQ j (addQ m_Q K_raw_Q)))))
  have ⟨hTHW_read, _⟩ := replicateCircuit_read_of_read n_Q (emitHammingWeight m_Q) W_raw_Q hwPort
    t hwAddr pHW eHW heHW_disj hHW_read hn' (hQ 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (fun pQ jQ i _ => by
      have hq := hQ i
      simp only [hwPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, hq.1, hq.2.1, hq.2.2.1,
        hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun _ _ => rfl)
  -- Stage 2: `tScatter` (`emitCNOTClock`, `n * K_raw` gates)
  let scCtrl (g : ℕ) : ℕ := colSumBase + g
  let scTgt (g : ℕ) : ℕ :=
    let p := g / K_raw; let r := g % K_raw; let j := p + r
    blockInBase + ((j / K) * K2K + (r * twoK + j % K))
  let scAct (g : ℕ) : Bool := decide (g / K_raw + g % K_raw < n)
  have hsc_lt : ∀ g < n * K_raw, scCtrl g < W_raw ∧ scTgt g < W_raw ∧ scCtrl g ≠ scTgt g := by
    intro g hg
    have hKr_pos : 0 < K_raw := repRow_nonempty hg
    have hp : g / K_raw < n := (Nat.div_lt_iff_lt_mul hKr_pos).mpr hg
    have hr : g % K_raw < K_raw := Nat.mod_lt _ hKr_pos
    have hj_lt : g / K_raw + g % K_raw < (Q + 1) * K := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hq_lt : (g / K_raw + g % K_raw) / K < Q + 1 := (Nat.div_lt_iff_lt_mul hK1).mpr hj_lt
    have hb_lt : (g / K_raw + g % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
    have h1 : ((g / K_raw + g % K_raw) / K + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K hq_lt
    have h2 : (g % K_raw + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK (hr.trans_le hKraw_le)
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    dsimp [scCtrl, scTgt]
    omega
  have hsc_disj : ∀ g₁ g₂, g₁ < n * K_raw → g₂ < n * K_raw → g₁ ≠ g₂ →
      scCtrl g₁ ≠ scCtrl g₂ ∧ scCtrl g₁ ≠ scTgt g₂ ∧ scTgt g₁ ≠ scCtrl g₂ ∧ scTgt g₁ ≠ scTgt g₂ := by
    intro g₁ g₂ hg₁ hg₂ hne
    have hKr_pos : 0 < K_raw := repRow_nonempty hg₁
    refine ⟨by dsimp [scCtrl]; omega, by dsimp [scCtrl, scTgt]; omega, by dsimp [scCtrl, scTgt]; omega, ?_⟩
    intro heq
    dsimp [scTgt] at heq
    have hsub : ((g₁ / K_raw + g₁ % K_raw) / K) * K2K + ((g₁ % K_raw) * twoK + (g₁ / K_raw + g₁ % K_raw) % K) =
        ((g₂ / K_raw + g₂ % K_raw) / K) * K2K + ((g₂ % K_raw) * twoK + (g₂ / K_raw + g₂ % K_raw) % K) := by omega
    have htwoK_pos : 0 < twoK := by dsimp [twoK]; omega
    have hK2K_pos : 0 < K2K := Nat.mul_pos hK1 htwoK_pos
    have hrem (g : ℕ) (hg : g < n * K_raw) : (g % K_raw) * twoK + (g / K_raw + g % K_raw) % K < K2K := by
      have hr : g % K_raw < K := (Nat.mod_lt _ hKr_pos).trans_le hKraw_le
      have hb : (g / K_raw + g % K_raw) % K < K := Nat.mod_lt _ hK1
      have : (g % K_raw + 1) * twoK ≤ K * twoK := Nat.mul_le_mul_right twoK hr
      rw [Nat.add_mul, Nat.one_mul] at this; dsimp [K2K, twoK] at this ⊢; omega
    have hq_eq : (g₁ / K_raw + g₁ % K_raw) / K = (g₂ / K_raw + g₂ % K_raw) / K := by
      have d1 := Nat.mul_add_div hK2K_pos ((g₁ / K_raw + g₁ % K_raw) / K) ((g₁ % K_raw) * twoK + (g₁ / K_raw + g₁ % K_raw) % K)
      have d2 := Nat.mul_add_div hK2K_pos ((g₂ / K_raw + g₂ % K_raw) / K) ((g₂ % K_raw) * twoK + (g₂ / K_raw + g₂ % K_raw) % K)
      rw [Nat.mul_comm] at d1 d2
      rw [Nat.div_eq_of_lt (hrem g₁ hg₁), Nat.add_zero] at d1
      rw [Nat.div_eq_of_lt (hrem g₂ hg₂), Nat.add_zero] at d2
      rw [← d1, hsub, d2]
    have hsub2 : (g₁ % K_raw) * twoK + (g₁ / K_raw + g₁ % K_raw) % K =
        (g₂ % K_raw) * twoK + (g₂ / K_raw + g₂ % K_raw) % K := by rw [hq_eq] at hsub; omega
    have hr_eq : g₁ % K_raw = g₂ % K_raw := by
      have hb1 : (g₁ / K_raw + g₁ % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
      have hb2 : (g₂ / K_raw + g₂ % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
      have d1 := Nat.mul_add_div htwoK_pos (g₁ % K_raw) ((g₁ / K_raw + g₁ % K_raw) % K)
      have d2 := Nat.mul_add_div htwoK_pos (g₂ % K_raw) ((g₂ / K_raw + g₂ % K_raw) % K)
      rw [Nat.mul_comm] at d1 d2
      rw [Nat.div_eq_of_lt hb1, Nat.add_zero] at d1
      rw [Nat.div_eq_of_lt hb2, Nat.add_zero] at d2
      rw [← d1, hsub2, d2]
    have hb_eq : (g₁ / K_raw + g₁ % K_raw) % K = (g₂ / K_raw + g₂ % K_raw) % K := by
      have hmul : (g₁ % K_raw) * twoK = (g₂ % K_raw) * twoK := congrArg (· * twoK) hr_eq
      omega
    have hj_eq : g₁ / K_raw + g₁ % K_raw = g₂ / K_raw + g₂ % K_raw := by
      rw [← Nat.div_add_mod' (g₁ / K_raw + g₁ % K_raw) K, ← Nat.div_add_mod' (g₂ / K_raw + g₂ % K_raw) K,
        hq_eq, hb_eq]
    have hp_eq : g₁ / K_raw = g₂ / K_raw := by omega
    exact hne (by rw [← Nat.div_add_mod' g₁ K_raw, ← Nat.div_add_mod' g₂ K_raw, hp_eq, hr_eq])
  let tScatter := emitCNOTClock W_raw_Q (mulQ n_Q K_raw_Q)
    (fun g => addQ colSumBase_Q g)
    (fun g =>
      let p := divQ g K_raw_Q
      let r := modQ g K_raw_Q
      let j := addQ p r
      addQ blockInBase_Q (addQ (mulQ (divQ j K_Q) K2K_Q) (addQ (mulQ r twoK_Q) (modQ j K_Q))))
    (fun g => lessQuery (addQ (divQ g K_raw_Q) (modQ g K_raw_Q)) n_Q)
  have ⟨pSc, hSc_read, hSc_dep, _, hSc_act⟩ := emitCNOTClock_action W_raw_Q (mulQ n_Q K_raw_Q)
    (fun g => addQ colSumBase_Q g)
    (fun g =>
      let p := divQ g K_raw_Q
      let r := modQ g K_raw_Q
      let j := addQ p r
      addQ blockInBase_Q (addQ (mulQ (divQ j K_Q) K2K_Q) (addQ (mulQ r twoK_Q) (modQ j K_Q))))
    (fun g => lessQuery (addQ (divQ g K_raw_Q) (modQ g K_raw_Q)) n_Q)
    t scCtrl scTgt scAct (hQ 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by simp only [mulQ_eval, (hQ 0).2.1, (hQ 0).2.2.1])
    (fun gQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun gQ i _ => by
      have hq := hQ i
      simp only [addQ_eval, mulQ_eval, divQ_eval, modQ_eval, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
        hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun gQ i _ => by
      have hq := hQ i
      simp only [lessQuery_eval, addQ_eval, divQ_eval, modQ_eval, hq.2.1, hq.2.2.1]; rfl)
    (fun g hg => (hsc_lt g hg).1) (fun g hg => (hsc_lt g hg).2.1) (fun g hg => (hsc_lt g hg).2.2) hsc_disj
  -- Stage 3: `tBlk` (`Q` copies of `emitBlockSum m`)
  let blkAddr (q j : ℕ) : ℕ :=
    if j < K2K then blockInBase + (q * K2K + j)
    else if j < K2K + twoK then blockOutBase + (q * twoK + (j - K2K))
    else blkScrBase + (q * blkScr + (j - (K2K + twoK)))
  have hblkAddr_lt (q : Fin Q) (j : Fin W_blk) : blkAddr q.val j.val < W_raw := by
    have hj := j.isLt; dsimp [blkAddr]; split_ifs with h1 h2
    · have : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (q.val + 1) * twoK ≤ Q * twoK := Nat.mul_le_mul_right twoK q.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (q.val + 1) * blkScr ≤ Q * blkScr := Nat.mul_le_mul_right blkScr q.isLt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hblkAddr_inj (q₁ q₂ : Fin Q) (j₁ j₂ : Fin W_blk) (heq : blkAddr q₁.val j₁.val = blkAddr q₂.val j₂.val) :
      q₁ = q₂ ∧ j₁ = j₂ := by
    have hb (q : Fin Q) (j : Fin W_blk) :
        (j.val < K2K → blockInBase + q.val * K2K ≤ blkAddr q.val j.val ∧
          blkAddr q.val j.val < blockInBase + (q.val + 1) * K2K ∧ blkAddr q.val j.val < blockOutBase) ∧
        (K2K ≤ j.val ∧ j.val < K2K + twoK → blockOutBase + q.val * twoK ≤ blkAddr q.val j.val ∧
          blkAddr q.val j.val < blockOutBase + (q.val + 1) * twoK ∧ blkAddr q.val j.val < evenBase) ∧
        (K2K + twoK ≤ j.val → blkScrBase + q.val * blkScr ≤ blkAddr q.val j.val ∧
          blkAddr q.val j.val < blkScrBase + (q.val + 1) * blkScr) := by
      refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
      · dsimp [blkAddr]; rw [ite_eq_left h1]
        have : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this ⊢; omega
      · dsimp [blkAddr]; rw [ite_eq_right (by omega), ite_eq_left h2]
        have : (q.val + 1) * twoK ≤ Q * twoK := Nat.mul_le_mul_right twoK q.isLt
        rw [Nat.add_mul, Nat.one_mul] at this ⊢; omega
      · dsimp [blkAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have := j.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
    by_cases h1 : j₁.val < K2K
    · have b1 := (hb q₁ j₁).1 h1
      by_cases h2 : j₂.val < K2K
      · have b2 := (hb q₂ j₂).1 h2
        have hq : q₁ = q₂ := by
          by_contra hne; rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
          · have : (q₁.val + 1) * K2K ≤ q₂.val * K2K := Nat.mul_le_mul_right K2K hlt; omega
          · have : (q₂.val + 1) * K2K ≤ q₁.val * K2K := Nat.mul_le_mul_right K2K hgt; omega
        subst hq; dsimp [blkAddr] at heq; rw [ite_eq_left h1, ite_eq_left h2] at heq
        exact ⟨rfl, Fin.ext (by omega)⟩
      · by_cases h2' : j₂.val < K2K + twoK
        · have b2 := (hb q₂ j₂).2.1 ⟨by omega, h2'⟩; omega
        · have b2 := (hb q₂ j₂).2.2 (by omega); omega
    · by_cases h1' : j₁.val < K2K + twoK
      · have b1 := (hb q₁ j₁).2.1 ⟨by omega, h1'⟩
        by_cases h2 : j₂.val < K2K
        · have b2 := (hb q₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < K2K + twoK
          · have b2 := (hb q₂ j₂).2.1 ⟨by omega, h2'⟩
            have hq : q₁ = q₂ := by
              by_contra hne; rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (q₁.val + 1) * twoK ≤ q₂.val * twoK := Nat.mul_le_mul_right twoK hlt; omega
              · have : (q₂.val + 1) * twoK ≤ q₁.val * twoK := Nat.mul_le_mul_right twoK hgt; omega
            subst hq; dsimp [blkAddr] at heq; rw [ite_eq_right h1, ite_eq_left h1', ite_eq_right h2, ite_eq_left h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
          · have b2 := (hb q₂ j₂).2.2 (by omega); omega
      · have b1 := (hb q₁ j₁).2.2 (by omega)
        by_cases h2 : j₂.val < K2K
        · have b2 := (hb q₂ j₂).1 h2; omega
        · by_cases h2' : j₂.val < K2K + twoK
          · have b2 := (hb q₂ j₂).2.1 ⟨by omega, h2'⟩; omega
          · have b2 := (hb q₂ j₂).2.2 (by omega)
            have hq : q₁ = q₂ := by
              by_contra hne; rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
              · have : (q₁.val + 1) * blkScr ≤ q₂.val * blkScr := Nat.mul_le_mul_right blkScr hlt; omega
              · have : (q₂.val + 1) * blkScr ≤ q₁.val * blkScr := Nat.mul_le_mul_right blkScr hgt; omega
            subst hq; dsimp [blkAddr] at heq; rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2'] at heq
            exact ⟨rfl, Fin.ext (by omega)⟩
  let eBlk : Fin Q → (Fin W_blk ↪ Fin W_raw) := fun q =>
    ⟨fun j => ⟨blkAddr q.val j.val, hblkAddr_lt q j⟩,
     fun a b h => (hblkAddr_inj q q a b (congrArg Fin.val h)).2⟩
  have heBlk_disj : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ a b, eBlk q₁ a ≠ eBlk q₂ b :=
    fun q₁ q₂ hne a b heq => hne (hblkAddr_inj q₁ q₂ a b (congrArg Fin.val heq)).1
  let blkPort (q j : Query) : Query :=
    chooseLtQ j K2K_Q (addQ blockInBase_Q (addQ (mulQ q K2K_Q) j))
      (chooseLtQ j (addQ K2K_Q twoK_Q)
        (addQ blockOutBase_Q (addQ (mulQ q twoK_Q) (subQ j K2K_Q)))
        (addQ blkScrBase_Q (addQ (mulQ q blkScr_Q) (subQ j (addQ K2K_Q twoK_Q)))))
  have ⟨hTBlk_read, _⟩ := replicateCircuit_read_of_read Q_Q (emitBlockSum m_Q) W_raw_Q blkPort
    t blkAddr pBlk eBlk heBlk_disj hBlk_read (hQ 0).2.2.2.2.2.2.1 (hQ 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (fun qQ jQ i _ => by
      have hq := hQ i
      simp only [blkPort, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun _ _ => rfl)
  -- Stage 4: `tEvenOdd` (`emitCNOTClock`, `Q * twoK` gates)
  let eoCtrl (g : ℕ) : ℕ := blockOutBase + g
  let eoTgt (g : ℕ) : ℕ :=
    let q := g / twoK; let b := g % twoK; let pos := q * K + b
    if q % 2 = 0 then evenBase + pos else oddBase + pos
  let eoAct (g : ℕ) : Bool := decide ((g / twoK) * K + g % twoK < n)
  have heo_lt : ∀ g < Q * twoK, eoCtrl g < W_raw ∧ eoTgt g < W_raw ∧ eoCtrl g ≠ eoTgt g := by
    intro g hg
    have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
    have hq : g / twoK < Q := (Nat.div_lt_iff_lt_mul h2K_pos).mpr hg
    have hb : g % twoK < twoK := Nat.mod_lt _ h2K_pos
    have hpos : (g / twoK) * K + g % twoK < eoLen := by
      have : (g / twoK + 2) * K ≤ (Q + 2) * K := Nat.mul_le_mul_right K (by omega)
      dsimp [eoLen, twoK] at this hb ⊢; nlinarith
    dsimp [eoCtrl, eoTgt]; split_ifs <;> omega
  have heo_disj : ∀ g₁ g₂, g₁ < Q * twoK → g₂ < Q * twoK → g₁ ≠ g₂ →
      eoCtrl g₁ ≠ eoCtrl g₂ ∧ eoCtrl g₁ ≠ eoTgt g₂ ∧ eoTgt g₁ ≠ eoCtrl g₂ ∧ eoTgt g₁ ≠ eoTgt g₂ := by
    intro g₁ g₂ hg₁ hg₂ hne
    have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
    have hpos (g : ℕ) (hg : g < Q * twoK) : (g / twoK) * K + g % twoK < eoLen := by
      have hq : g / twoK < Q := (Nat.div_lt_iff_lt_mul h2K_pos).mpr hg
      have hb : g % twoK < twoK := Nat.mod_lt _ h2K_pos
      have : (g / twoK + 2) * K ≤ (Q + 2) * K := Nat.mul_le_mul_right K (by omega)
      dsimp [eoLen, twoK] at this hb ⊢; nlinarith
    refine ⟨by dsimp [eoCtrl]; omega,
      by dsimp [eoCtrl, eoTgt]; split_ifs <;> omega,
      by dsimp [eoCtrl, eoTgt]; split_ifs <;> omega, ?_⟩
    intro heq
    dsimp [eoTgt] at heq
    have hp1 := hpos g₁ hg₁; have hp2 := hpos g₂ hg₂
    have hb1 : g₁ % twoK < twoK := Nat.mod_lt _ h2K_pos
    have hb2 : g₂ % twoK < twoK := Nat.mod_lt _ h2K_pos
    split_ifs at heq with he1 he2 he2
    · -- Both even: `q₁ = 2t₁, q₂ = 2t₂`, `q₁*K + b₁ = q₂*K + b₂` with `b < 2K`!
      have hsub : (g₁ / twoK) * K + g₁ % twoK = (g₂ / twoK) * K + g₂ % twoK := by omega
      have hq_eq : g₁ / twoK = g₂ / twoK := by
        by_contra hqne; rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have h2 : g₁ / twoK + 2 ≤ g₂ / twoK := by omega
          have hm : (g₁ / twoK + 2) * K ≤ (g₂ / twoK) * K := Nat.mul_le_mul_right K h2
          rw [Nat.add_mul] at hm; have hb1' : g₁ % twoK < 2 * K := hb1; omega
        · have h2 : g₂ / twoK + 2 ≤ g₁ / twoK := by omega
          have hm : (g₂ / twoK + 2) * K ≤ (g₁ / twoK) * K := Nat.mul_le_mul_right K h2
          rw [Nat.add_mul] at hm; have hb2' : g₂ % twoK < 2 * K := hb2; omega
      have hb_eq : g₁ % twoK = g₂ % twoK := by rw [hq_eq] at hsub; exact Nat.add_left_cancel hsub
      exact hne (by rw [← Nat.div_add_mod' g₁ twoK, ← Nat.div_add_mod' g₂ twoK, hq_eq, hb_eq])
    · omega
    · omega
    · -- Both odd: `q₁ = 2t₁ + 1, q₂ = 2t₂ + 1`!
      have hsub : (g₁ / twoK) * K + g₁ % twoK = (g₂ / twoK) * K + g₂ % twoK := by omega
      have hq_eq : g₁ / twoK = g₂ / twoK := by
        by_contra hqne; rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have h2 : g₁ / twoK + 2 ≤ g₂ / twoK := by omega
          have hm : (g₁ / twoK + 2) * K ≤ (g₂ / twoK) * K := Nat.mul_le_mul_right K h2
          rw [Nat.add_mul] at hm; have hb1' : g₁ % twoK < 2 * K := hb1; omega
        · have h2 : g₂ / twoK + 2 ≤ g₁ / twoK := by omega
          have hm : (g₂ / twoK + 2) * K ≤ (g₁ / twoK) * K := Nat.mul_le_mul_right K h2
          rw [Nat.add_mul] at hm; have hb2' : g₂ % twoK < 2 * K := hb2; omega
      have hb_eq : g₁ % twoK = g₂ % twoK := by rw [hq_eq] at hsub; exact Nat.add_left_cancel hsub
      exact hne (by rw [← Nat.div_add_mod' g₁ twoK, ← Nat.div_add_mod' g₂ twoK, hq_eq, hb_eq])
  let tEvenOdd := emitCNOTClock W_raw_Q (mulQ Q_Q twoK_Q)
    (fun g => addQ blockOutBase_Q g)
    (fun g =>
      let q := divQ g twoK_Q
      let b := modQ g twoK_Q
      let pos := addQ (mulQ q K_Q) b
      chooseEqQ (modQ q (smallQuery 2)) (smallQuery 0) (addQ evenBase_Q pos) (addQ oddBase_Q pos))
    (fun g => lessQuery (addQ (mulQ (divQ g twoK_Q) K_Q) (modQ g twoK_Q)) n_Q)
  have ⟨pEO, hEO_read, hEO_dep, _, hEO_act⟩ := emitCNOTClock_action W_raw_Q (mulQ Q_Q twoK_Q)
    (fun g => addQ blockOutBase_Q g)
    (fun g =>
      let q := divQ g twoK_Q
      let b := modQ g twoK_Q
      let pos := addQ (mulQ q K_Q) b
      chooseEqQ (modQ q (smallQuery 2)) (smallQuery 0) (addQ evenBase_Q pos) (addQ oddBase_Q pos))
    (fun g => lessQuery (addQ (mulQ (divQ g twoK_Q) K_Q) (modQ g twoK_Q)) n_Q)
    t eoCtrl eoTgt eoAct (hQ 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (by simp only [mulQ_eval, (hQ 0).2.2.2.2.1, (hQ 0).2.2.2.2.2.2.1])
    (fun gQ i _ => by simp only [addQ_eval, (hQ i).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun gQ i _ => by
      have hq := hQ i
      simp only [chooseEqQ_eval, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, smallQuery_eval,
        hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun gQ i _ => by
      have hq := hQ i
      simp only [lessQuery_eval, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1]; rfl)
    (fun g hg => (heo_lt g hg).1) (fun g hg => (heo_lt g hg).2.1) (fun g hg => (heo_lt g hg).2.2) heo_disj
  -- Stage 5: `tAdd` (`routeCircuit (emitAdder n)`)
  let addAddr (j : ℕ) : ℕ :=
    let v := if j < n then evenBase + j else if j < 2 * n then oddBase + (j - n)
      else if j < 3 * n then m * n + (j - 2 * n) else addScrBase + (j - 3 * n)
    if v < W_raw then v else 0
  have heAdd_lt (j : Fin W_add) :
      (if j.val < n then evenBase + j.val else if j.val < 2 * n then oddBase + (j.val - n)
        else if j.val < 3 * n then m * n + (j.val - 2 * n) else addScrBase + (j.val - 3 * n)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eAdd : Fin W_add ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < n then evenBase + j.val else if j.val < 2 * n then oddBase + (j.val - n)
      else if j.val < 3 * n then m * n + (j.val - 2 * n) else addScrBase + (j.val - 3 * n), heAdd_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let addPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' => chooseLtQ j' n_Q (addQ evenBase_Q j')
      (chooseLtQ j' (mulQ (smallQuery 2) n_Q) (addQ oddBase_Q (subQ j' n_Q))
        (chooseLtQ j' (mulQ (smallQuery 3) n_Q) (addQ (mulQ m_Q n_Q) (subQ j' (mulQ (smallQuery 2) n_Q)))
          (addQ addScrBase_Q (subQ j' (mulQ (smallQuery 3) n_Q)))))) j
  have ⟨hTAdd_read, _⟩ := routeCircuit_read_of_read (emitAdder n_Q) W_raw_Q addPort
    t addAddr pAdd eAdd hAdd_read (fun i => (hQ i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [addPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        hq.1, hq.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by dsimp [addAddr, eAdd]; rw [ite_eq_left (heAdd_lt j)])
    (fun j => by dsimp [addAddr]; split_ifs <;> omega)
  -- Assemble raw 9-stage circuit and compile with `MainUniform.compileStep`
  let tHW := replicateCircuit n_Q (emitHammingWeight m_Q) W_raw_Q hwPort
  let tBlk := replicateCircuit Q_Q (emitBlockSum m_Q) W_raw_Q blkPort
  let tAdd := routeCircuit (emitAdder n_Q) W_raw_Q addPort
  let rawT :=
    serialGen tHW <|
    serialGen tScatter <|
    serialGen tBlk <|
    serialGen tEvenOdd <|
    serialGen tAdd <|
    serialGen tEvenOdd <|
    serialGen tBlk <|
    serialGen tScatter tHW
  let pTHW := repProgram eHW heHW_disj pHW
  let pTBlk := repProgram eBlk heBlk_disj pBlk
  let pTAdd := pAdd.map (Layer.rename eAdd)
  let pRaw := pTHW ++ (pSc ++ (pTBlk ++ (pEO ++ (pTAdd ++ (pEO ++ (pTBlk ++ (pSc ++ pTHW)))))))
  have hRaw_read : read (rawT.output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hTHW_read <|
    serialGen_read _ _ t W_raw _ _ hSc_read <|
    serialGen_read _ _ t W_raw _ _ hTBlk_read <|
    serialGen_read _ _ t W_raw _ _ hEO_read <|
    serialGen_read _ _ t W_raw _ _ hTAdd_read <|
    serialGen_read _ _ t W_raw _ _ hEO_read <|
    serialGen_read _ _ t W_raw _ _ hTBlk_read <|
    serialGen_read _ _ t W_raw _ _ hSc_read hTHW_read
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pHW + 2 * depth pBlk + depth pAdd + 4 := by
      have d1 : (repProgram eHW heHW_disj pHW).length = pHW.length := repProgram_depth eHW heHW_disj pHW
      have d2 : (repProgram eBlk heBlk_disj pBlk).length = pBlk.length := repProgram_depth eBlk heBlk_disj pBlk
      have d3 : pSc.length = 1 := hSc_dep
      have d4 : pEO.length = 1 := hEO_dep
      dsimp only [pRaw, pTHW, pTBlk, pTAdd, depth]
      simp only [List.length_append, List.length_map]
      rw [d1, d2, d3, d4]
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitManySum mQ nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitManySum, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : m * n + n ≤ W_raw := by omega
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitManySum mQ nQ) q hq_read', fun φ => ?_⟩
  rw [← cleanPrefix_trans fitsRaw fitsFin φ, hq_act]
  suffices hRaw_act : run pRaw (cleanPrefix fitsRaw φ) = cleanPrefix fitsRaw (φ ∘ sumTreeWord m n) by
    rw [hRaw_act, cleanPrefix_trans]
  -- Define the 5 involutive stage permutations on `Fin W_raw → Bool`
  let fHW := repPlacedInvolutive fitsHW eHW (hammingWeightWord m)
  let fSc : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x r =>
    if h : ∃ g : Fin (n * K_raw), scAct g.val = true ∧ scTgt g.val = r.val then
      xor (x r) (x ⟨scCtrl h.choose.val, (hsc_lt h.choose.val h.choose.isLt).1⟩)
    else x r
  let fBlk := repPlacedInvolutive fitsBlk eBlk (sumTreeWord K twoK)
  let fEO : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x r =>
    if h : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = r.val then
      xor (x r) (x ⟨eoCtrl h.choose.val, (heo_lt h.choose.val h.choose.isLt).1⟩)
    else x r
  let fAdd := placedInvolutive fitsAdd eAdd (adderWord n)
  -- Coordinate action helpers for each of the 5 stages
  have hfHW_at_col (x : Fin W_raw → Bool) (p : Fin n) (r : Fin K_raw) :
      fHW x ⟨colSumBase + p.val * K_raw + r.val, by
        have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩ =
      xor (x ⟨colSumBase + p.val * K_raw + r.val, by
        have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩)
        ((Exact.WeightProbe.weight (fun i : Fin m => x ⟨i.val * n + p.val, by
          have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega⟩)).testBit r.val) := by
    have he : eHW p ⟨m + r.val, by omega⟩ = ⟨colSumBase + p.val * K_raw + r.val, by
        have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
      apply Fin.ext; dsimp [eHW, hwAddr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fHW]; rw [← he, repPlacedInvolutive_at_data fitsHW eHW heHW_disj _ x p ⟨m + r.val, by omega⟩]
    dsimp [hammingWeightWord]; rw [dite_eq_left (by omega), show m + r.val - m = r.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun n : ℕ => n.testBit r.val)
    apply congrArg (Exact.WeightProbe.weight : (Fin m → Bool) → ℕ)
    funext i; apply congrArg x; apply Fin.ext
    dsimp [eHW, hwAddr]; rw [ite_eq_left i.isLt]
  have hfHW_outside_col (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (colSumBase ≤ r.val ∧ r.val < blockInBase)) : fHW x r = x r := by
    by_cases hmem : ∃ (p : Fin n) (j : Fin (m + K_raw)), eHW p ⟨j.val, j.isLt.trans_le fitsHW⟩ = r
    · obtain ⟨p, j, rfl⟩ := hmem
      by_cases hjm : j.val < m
      · dsimp only [fHW]; rw [repPlacedInvolutive_at_data fitsHW eHW heHW_disj _ x p j]
        dsimp [hammingWeightWord]; rw [dite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eHW, hwAddr]; rw [ite_eq_right hjm, ite_eq_left j.isLt]
        have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega
    · exact repPlacedInvolutive_outside fitsHW eHW _ x r (fun p j h => hmem ⟨p, j, h⟩)
  have hfSc_outside_blkIn (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (blockInBase ≤ r.val ∧ r.val < blockOutBase)) : fSc x r = x r := by
    dsimp [fSc]
    have hno : ¬ ∃ g : Fin (n * K_raw), scAct g.val = true ∧ scTgt g.val = r.val := by
      rintro ⟨g, _, heq⟩
      have hKr_pos : 0 < K_raw := repRow_nonempty g.isLt
      have hp : g.val / K_raw < n := (Nat.div_lt_iff_lt_mul hKr_pos).mpr g.isLt
      have hr' : g.val % K_raw < K_raw := Nat.mod_lt _ hKr_pos
      have hj_lt : g.val / K_raw + g.val % K_raw < (Q + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq_lt : (g.val / K_raw + g.val % K_raw) / K < Q + 1 := (Nat.div_lt_iff_lt_mul hK1).mpr hj_lt
      have h1 : ((g.val / K_raw + g.val % K_raw) / K + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K hq_lt
      have h2 : (g.val % K_raw + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK (hr'.trans_le hKraw_le)
      have hb : (g.val / K_raw + g.val % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
      rw [Nat.add_mul, Nat.one_mul] at h1 h2; dsimp [scTgt] at heq; omega
    rw [dite_eq_right hno]
  have hfBlk_at_out (x : Fin W_raw → Bool) (q : Fin Q) (b : Fin twoK) :
      fBlk x ⟨blockOutBase + q.val * twoK + b.val, by
        have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ =
      xor (x ⟨blockOutBase + q.val * twoK + b.val, by
        have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩)
        ((∑ r : Fin K, wordVal (fun b' : Fin twoK =>
          x ⟨blockInBase + q.val * K2K + r.val * twoK + b'.val, by
            have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
            have h2 : (r.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩)).testBit b.val) := by
    have hb_fit : K2K + b.val < W_blk := (Nat.add_lt_add_left b.isLt K2K).trans_le fitsBlk
    have he : eBlk q ⟨K2K + b.val, hb_fit⟩ = ⟨blockOutBase + q.val * twoK + b.val, by
        have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
      apply Fin.ext; dsimp [eBlk, blkAddr]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fBlk]; rw [← he, repPlacedInvolutive_at_data fitsBlk eBlk heBlk_disj _ x q ⟨K2K + b.val, Nat.add_lt_add_left b.isLt K2K⟩]
    dsimp [sumTreeWord]; rw [ite_eq_left (by omega), show K2K + b.val - K2K = b.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => k.testBit b.val)
    apply Finset.sum_congr rfl; intro r _; apply congrArg wordVal; funext b'
    apply congrArg x; apply Fin.ext; dsimp [eBlk, blkAddr]
    have h2 : (r.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r.isLt
    rw [Nat.add_mul, Nat.one_mul] at h2; rw [ite_eq_left (by omega)]; omega
  have hfBlk_outside_out (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (blockOutBase ≤ r.val ∧ r.val < evenBase)) : fBlk x r = x r := by
    by_cases hmem : ∃ (q : Fin Q) (j : Fin (K2K + twoK)), eBlk q ⟨j.val, j.isLt.trans_le fitsBlk⟩ = r
    · obtain ⟨q, j, rfl⟩ := hmem
      by_cases hjk : j.val < K2K
      · dsimp only [fBlk]; rw [repPlacedInvolutive_at_data fitsBlk eBlk heBlk_disj _ x q j]
        dsimp [sumTreeWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eBlk, blkAddr]; rw [ite_eq_right hjk, ite_eq_left j.isLt]
        have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega
    · exact repPlacedInvolutive_outside fitsBlk eBlk _ x r (fun q j h => hmem ⟨q, j, h⟩)
  have hfEO_outside_eo (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (evenBase ≤ r.val ∧ r.val < hwScrBase)) : fEO x r = x r := by
    dsimp [fEO]
    have hno : ¬ ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = r.val := by
      rintro ⟨g, _, heq⟩
      have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
      have hq : g.val / twoK < Q := (Nat.div_lt_iff_lt_mul h2K_pos).mpr g.isLt
      have hb : g.val % twoK < twoK := Nat.mod_lt _ h2K_pos
      have hpos : (g.val / twoK) * K + g.val % twoK < eoLen := by
        have : (g.val / twoK + 2) * K ≤ (Q + 2) * K := Nat.mul_le_mul_right K (by omega)
        dsimp [eoLen, twoK] at this hb ⊢; nlinarith
      dsimp [eoTgt] at heq; split_ifs at heq <;> omega
    rw [dite_eq_right hno]
  have hfAdd_at_y (x : Fin W_raw → Bool) (j : Fin n) :
      fAdd x ⟨m * n + j.val, by omega⟩ =
        xor (x ⟨m * n + j.val, by omega⟩)
          ((wordVal (fun r : Fin n => x ⟨evenBase + r.val, by omega⟩) +
            wordVal (fun r : Fin n => x ⟨oddBase + r.val, by omega⟩)).testBit j.val) := by
    have he : eAdd ⟨2 * n + j.val, by omega⟩ = ⟨m * n + j.val, by omega⟩ := by
      apply Fin.ext; dsimp [eAdd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    dsimp only [fAdd]; rw [← he, placedInvolutive_at_data fitsAdd eAdd _ x ⟨2 * n + j.val, by omega⟩]
    dsimp [adderWord]; rw [ite_eq_left (by omega), show 2 * n + j.val - 2 * n = j.val by omega, he]
    apply congrArg (xor _)
    apply congrArg (fun k : ℕ => k.testBit j.val)
    apply congrArg₂ (· + ·)
    · apply congrArg wordVal; funext r; dsimp [wordA]; apply congrArg x; apply Fin.ext
      dsimp [eAdd]; rw [ite_eq_left r.isLt]
    · apply congrArg wordVal; funext r; dsimp [wordB]; apply congrArg x; apply Fin.ext
      dsimp [eAdd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  have hfAdd_outside_y (x : Fin W_raw → Bool) (r : Fin W_raw)
      (hr : ¬ (m * n ≤ r.val ∧ r.val < colSumBase)) : fAdd x r = x r := by
    by_cases hmem : ∃ j : Fin (3 * n), eAdd ⟨j.val, j.isLt.trans_le fitsAdd⟩ = r
    · obtain ⟨j, rfl⟩ := hmem
      by_cases hj2 : j.val < 2 * n
      · dsimp only [fAdd]; rw [placedInvolutive_at_data fitsAdd eAdd _ x j]
        dsimp [adderWord]; rw [ite_eq_right (by omega)]
      · exfalso; apply hr; dsimp [eAdd]
        rw [ite_eq_right (by omega), ite_eq_right hj2, ite_eq_left j.isLt]; omega
    · dsimp only [fAdd, placedInvolutive]; rw [dite_eq_right hmem]
  -- Action wrappers for `pTHW`, `pSc`, `pTBlk`, `pEO`, `pTAdd` (scratch wires `[hwScrBase, W_raw)` are untouched!)
  have hrun_HW (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      run pTHW ξ = ξ ∘ fHW :=
    run_repProgram_cleanPrefix_perm fitsHW eHW heHW_disj pHW (hammingWeightWord m)
      hHW_act ξ (fun x ⟨p, j, hj, hxt⟩ =>
        hξ x ⟨eHW p j, by dsimp [eHW, hwAddr]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega, hxt⟩)
  have hrun_Sc (ξ : Ket (Fin W_raw)) : run pSc ξ = ξ ∘ fSc := hSc_act ξ
  have hrun_Blk (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      run pTBlk ξ = ξ ∘ fBlk :=
    run_repProgram_cleanPrefix_perm fitsBlk eBlk heBlk_disj pBlk (sumTreeWord K twoK)
      hBlk_act ξ (fun x ⟨q, j, hj, hxt⟩ =>
        hξ x ⟨eBlk q j, by
          have h1 : ¬ j.val < K2K := Nat.not_lt.mpr (le_trans (Nat.le_add_right _ twoK) hj)
          have h2 : ¬ j.val < K2K + twoK := Nat.not_lt.mpr hj
          dsimp [eBlk, blkAddr]
          rw [ite_eq_right h1, ite_eq_right h2]
          omega, hxt⟩)
  have hrun_EO (ξ : Ket (Fin W_raw)) : run pEO ξ = ξ ∘ fEO := hEO_act ξ
  have hrun_Add (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      run pTAdd ξ = ξ ∘ fAdd :=
    placed_cleanPrefix_perm fitsAdd eAdd pAdd (adderWord n) hAdd_act ξ
      (fun x ⟨j, hj, hxt⟩ =>
        hξ x ⟨eAdd j, by dsimp [eAdd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega, hxt⟩)
  -- Preservation of `[hwScrBase, W_raw)` cleanliness by all 5 stages!
  have hpres_HW (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → (ξ ∘ fHW) x = 0 :=
    fun x ⟨r, hr, hxt⟩ => hξ (fHW x) ⟨r, hr, by rw [hfHW_outside_col x r (by omega)]; exact hxt⟩
  have hpres_Sc (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → (ξ ∘ fSc) x = 0 :=
    fun x ⟨r, hr, hxt⟩ => hξ (fSc x) ⟨r, hr, by rw [hfSc_outside_blkIn x r (by omega)]; exact hxt⟩
  have hpres_Blk (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → (ξ ∘ fBlk) x = 0 :=
    fun x ⟨r, hr, hxt⟩ => hξ (fBlk x) ⟨r, hr, by rw [hfBlk_outside_out x r (by omega)]; exact hxt⟩
  have hpres_EO (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → (ξ ∘ fEO) x = 0 :=
    fun x ⟨r, hr, hxt⟩ => hξ (fEO x) ⟨r, hr, by rw [hfEO_outside_eo x r (by omega)]; exact hxt⟩
  have hpres_Add (ξ : Ket (Fin W_raw))
      (hξ : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → ξ x = 0) :
      ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) → (ξ ∘ fAdd) x = 0 :=
    fun x ⟨r, hr, hxt⟩ => hξ (fAdd x) ⟨r, hr, by rw [hfAdd_outside_y x r (by omega)]; exact hxt⟩
  have hclean0 : ∀ x : Fin W_raw → Bool, (∃ r : Fin W_raw, hwScrBase ≤ r.val ∧ x r = true) →
      cleanPrefix fitsRaw φ x = 0 := by
    intro x ⟨r, hr, hxt⟩
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
    rw [ite_eq_right (fun h => by have := h r (by omega); rw [hxt] at this; cases this)]
  -- Unfold `run pRaw (cleanPrefix fitsRaw φ)` stage by stage!
  have hs1 := hrun_HW (cleanPrefix fitsRaw φ) hclean0
  have hs2 := hrun_Sc (cleanPrefix fitsRaw φ ∘ fHW)
  have hc2 := hpres_Sc _ (hpres_HW _ hclean0)
  have hs3 := hrun_Blk _ hc2
  have hs4 := hrun_EO (((cleanPrefix fitsRaw φ ∘ fHW) ∘ fSc) ∘ fBlk)
  have hc4 := hpres_EO _ (hpres_Blk _ hc2)
  have hs5 := hrun_Add _ hc4
  have hs6 := hrun_EO (((((cleanPrefix fitsRaw φ ∘ fHW) ∘ fSc) ∘ fBlk) ∘ fEO) ∘ fAdd)
  have hc6 := hpres_EO _ (hpres_Add _ hc4)
  have hs7 := hrun_Blk _ hc6
  have hs8 := hrun_Sc (((((((cleanPrefix fitsRaw φ ∘ fHW) ∘ fSc) ∘ fBlk) ∘ fEO) ∘ fAdd) ∘ fEO) ∘ fBlk)
  have hc8 := hpres_Sc _ (hpres_Blk _ hc6)
  have hs9 := hrun_HW _ hc8
  have hrun_all : run pRaw (cleanPrefix fitsRaw φ) =
      ((((((((cleanPrefix fitsRaw φ ∘ fHW) ∘ fSc) ∘ fBlk) ∘ fEO) ∘ fAdd) ∘ fEO) ∘ fBlk) ∘ fSc) ∘ fHW := by
    simp only [pRaw, run_append]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
  rw [hrun_all]
  -- Now evaluate the palindromic composition `fHW ∘ fSc ∘ fBlk ∘ fEO ∘ fAdd ∘ fEO ∘ fBlk ∘ fSc ∘ fHW`!
  -- Notice: `fAdd` ONLY modifies `[m*n, colSumBase)` (y), and NONE of `fHW, fSc, fBlk, fEO` read or write `y`!
  have hcomm_y (x x' : Fin W_raw → Bool) (hsame : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x r = x' r) :
      (∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → fEO x r = fEO x' r) ∧
      (∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → fBlk x r = fBlk x' r) ∧
      (∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → fSc x r = fSc x' r) ∧
      (∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → fHW x r = fHW x' r) := by
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · dsimp [fEO]; split_ifs with h
      · rw [hsame r hr, hsame ⟨eoCtrl h.choose.val, _⟩ (by dsimp [eoCtrl]; omega)]
      · exact hsame r hr
    · by_cases hout : blockOutBase ≤ r.val ∧ r.val < evenBase
      · have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
        let q : Fin Q := ⟨(r.val - blockOutBase) / twoK, (Nat.div_lt_iff_lt_mul h2K_pos).mpr (by omega)⟩
        let b : Fin twoK := ⟨(r.val - blockOutBase) % twoK, Nat.mod_lt _ h2K_pos⟩
        have hr_fin : r = ⟨blockOutBase + q.val * twoK + b.val, by
            have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
          apply Fin.ext; dsimp [q, b]; have := Nat.div_add_mod' (r.val - blockOutBase) twoK; omega
        rw [hr_fin, hfBlk_at_out x q b, hfBlk_at_out x' q b, hsame _ (by dsimp; omega)]
        apply congrArg (xor _)
        apply congrArg (fun k : ℕ => k.testBit b.val)
        apply Finset.sum_congr rfl; intro r' _; apply congrArg wordVal; funext b'
        exact hsame _ (by dsimp; omega)
      · rw [hfBlk_outside_out x r hout, hfBlk_outside_out x' r hout, hsame r hr]
    · dsimp [fSc]; split_ifs with h
      · rw [hsame r hr, hsame ⟨scCtrl h.choose.val, _⟩ (by dsimp [scCtrl]; omega)]
      · exact hsame r hr
    · by_cases hcol : colSumBase ≤ r.val ∧ r.val < blockInBase
      · have hKr_pos : 0 < K_raw := repRow_nonempty (by omega : r.val - colSumBase < n * K_raw)
        let p : Fin n := ⟨(r.val - colSumBase) / K_raw, (Nat.div_lt_iff_lt_mul hKr_pos).mpr (by omega)⟩
        let b : Fin K_raw := ⟨(r.val - colSumBase) % K_raw, Nat.mod_lt _ hKr_pos⟩
        have hr_fin : r = ⟨colSumBase + p.val * K_raw + b.val, by
            have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
          apply Fin.ext; dsimp [p, b]; have := Nat.div_add_mod' (r.val - colSumBase) K_raw; omega
        rw [hr_fin, hfHW_at_col x p b, hfHW_at_col x' p b, hsame _ (by dsimp; omega)]
        apply congrArg (xor _)
        apply congrArg (fun k : ℕ => k.testBit b.val)
        apply congrArg (Exact.WeightProbe.weight : (Fin m → Bool) → ℕ)
        funext i
        exact hsame _ (by dsimp; have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega)
      · rw [hfHW_outside_col x r hcol, hfHW_outside_col x' r hcol, hsame r hr]
  -- Involution helpers for `fEO`, `fBlk`, `fSc`, `fHW`
  have hfEO_inv (x : Fin W_raw → Bool) : fEO (fEO x) = x := by
    funext r; dsimp [fEO]; by_cases h : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = r.val
    · rw [dite_eq_left h, dite_eq_left h]
      have hno : ¬ ∃ g' : Fin (Q * twoK), eoAct g'.val = true ∧ eoTgt g'.val = eoCtrl h.choose.val :=
        fun ⟨g', _, heq⟩ => (heo_lt g'.val g'.isLt).2.2 (by
          dsimp [eoCtrl, eoTgt] at heq ⊢; split_ifs at heq ⊢ <;> omega)
      rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [dite_eq_right h, dite_eq_right h]
  have hfSc_inv (x : Fin W_raw → Bool) : fSc (fSc x) = x := by
    funext r; dsimp [fSc]; by_cases h : ∃ g : Fin (n * K_raw), scAct g.val = true ∧ scTgt g.val = r.val
    · rw [dite_eq_left h, dite_eq_left h]
      have hno : ¬ ∃ g' : Fin (n * K_raw), scAct g'.val = true ∧ scTgt g'.val = scCtrl h.choose.val :=
        fun ⟨g', _, heq⟩ => (hsc_lt g'.val g'.isLt).2.2 (by dsimp [scCtrl, scTgt] at heq ⊢; omega)
      rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [dite_eq_right h, dite_eq_right h]
  have hfBlk_inv (x : Fin W_raw → Bool) : fBlk (fBlk x) = x := by
    funext r
    by_cases hout : blockOutBase ≤ r.val ∧ r.val < evenBase
    · have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
      let q : Fin Q := ⟨(r.val - blockOutBase) / twoK, (Nat.div_lt_iff_lt_mul h2K_pos).mpr (by omega)⟩
      let b : Fin twoK := ⟨(r.val - blockOutBase) % twoK, Nat.mod_lt _ h2K_pos⟩
      have hr_fin : r = ⟨blockOutBase + q.val * twoK + b.val, by
          have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
        apply Fin.ext; dsimp [q, b]; have := Nat.div_add_mod' (r.val - blockOutBase) twoK; omega
      rw [hr_fin, hfBlk_at_out (fBlk x) q b, hfBlk_at_out x q b]
      have hsame_in : (∑ r' : Fin K, wordVal (fun b' : Fin twoK => fBlk x ⟨blockInBase + q.val * K2K + r'.val * twoK + b'.val, by
            have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
            have h2 : (r'.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r'.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩)) =
          ∑ r' : Fin K, wordVal (fun b' : Fin twoK => x ⟨blockInBase + q.val * K2K + r'.val * twoK + b'.val, by
            have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
            have h2 : (r'.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r'.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩) := by
        apply Finset.sum_congr rfl; intro r' _; apply congrArg wordVal; funext b'
        have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
        have h2 : (r'.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r'.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1 h2
        exact hfBlk_outside_out x _ (by dsimp; omega)
      rw [hsame_in, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hfBlk_outside_out _ r hout, hfBlk_outside_out _ r hout]
  have hfHW_inv (x : Fin W_raw → Bool) : fHW (fHW x) = x := by
    funext r
    by_cases hcol : colSumBase ≤ r.val ∧ r.val < blockInBase
    · have hKr_pos : 0 < K_raw := repRow_nonempty (by omega : r.val - colSumBase < n * K_raw)
      let p : Fin n := ⟨(r.val - colSumBase) / K_raw, (Nat.div_lt_iff_lt_mul hKr_pos).mpr (by omega)⟩
      let b : Fin K_raw := ⟨(r.val - colSumBase) % K_raw, Nat.mod_lt _ hKr_pos⟩
      have hr_fin : r = ⟨colSumBase + p.val * K_raw + b.val, by
          have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩ := by
        apply Fin.ext; dsimp [p, b]; have := Nat.div_add_mod' (r.val - colSumBase) K_raw; omega
      rw [hr_fin, hfHW_at_col (fHW x) p b, hfHW_at_col x p b]
      have hsame_x : (fun i : Fin m => fHW x ⟨i.val * n + p.val, by
            have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega⟩) =
          fun i : Fin m => x ⟨i.val * n + p.val, by
            have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega⟩ := by
        funext i; exact hfHW_outside_col x _ (by
          dsimp; have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega)
      rw [hsame_x, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hfHW_outside_col _ r hcol, hfHW_outside_col _ r hcol]
  -- Pointwise equality on `x : Fin W_raw → Bool`!
  funext x
  dsimp only [Function.comp_apply]
  let x1 := fHW x
  let x2 := fSc x1
  let x3 := fBlk x2
  let x4 := fEO x3
  let x5 := fAdd x4
  let x6 := fEO x5
  let x7 := fBlk x6
  let x8 := fSc x7
  let x9 := fHW x8
  change cleanPrefix fitsRaw φ x9 = cleanPrefix fitsRaw (φ ∘ sumTreeWord m n) x
  -- Outside `y`, `x5` agrees with `x4`, so uncomputing `fEO ∘ fBlk ∘ fSc ∘ fHW` cancels to `x`!
  have h54 : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x5 r = x4 r :=
    fun r hr => hfAdd_outside_y x4 r hr
  have h63 : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x6 r = x3 r := by
    intro r hr; rw [show x6 r = fEO x5 r from rfl, (hcomm_y x5 x4 h54).1 r hr, show fEO x4 = x3 from hfEO_inv x3]
  have h72 : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x7 r = x2 r := by
    intro r hr; rw [show x7 r = fBlk x6 r from rfl, (hcomm_y x6 x3 h63).2.1 r hr, show fBlk x3 = x2 from hfBlk_inv x2]
  have h81 : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x8 r = x1 r := by
    intro r hr; rw [show x8 r = fSc x7 r from rfl, (hcomm_y x7 x2 h72).2.2.1 r hr, show fSc x2 = x1 from hfSc_inv x1]
  have h90 : ∀ r : Fin W_raw, ¬ (m * n ≤ r.val ∧ r.val < colSumBase) → x9 r = x r := by
    intro r hr; rw [show x9 r = fHW x8 r from rfl, (hcomm_y x8 x1 h81).2.2.2 r hr, show fHW x1 = x from hfHW_inv x]
  simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  have hclean_iff : (∀ r : Fin W_raw, m * n + n ≤ r.val → x9 r = false) ↔
      (∀ r : Fin W_raw, m * n + n ≤ r.val → x r = false) :=
    ⟨fun h r hr => by rw [← h90 r (by omega)]; exact h r hr,
     fun h r hr => by rw [h90 r (by omega)]; exact h r hr⟩
  by_cases hxc : ∀ r : Fin W_raw, m * n + n ≤ r.val → x r = false
  · rw [ite_eq_left (hclean_iff.mpr hxc), ite_eq_left hxc]
    apply congrArg φ
    funext i
    have hval := writePrefixLayout_left_val (m * n + n) W_raw fitsRaw i
    have hfin : writePrefixLayout (m * n + n) W_raw fitsRaw (.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
    dsimp only [Function.comp_apply]
    rw [hfin]
    by_cases himn : i.val < m * n
    · dsimp [sumTreeWord]; rw [ite_eq_right (by omega)]
      exact (h90 ⟨i.val, by omega⟩ (by dsimp; omega)).trans (congrArg x hfin.symm)
    · dsimp [sumTreeWord]; rw [ite_eq_left (by omega)]
      let j : Fin n := ⟨i.val - m * n, by omega⟩
      have hfin_j : (⟨i.val, by omega⟩ : Fin W_raw) = ⟨m * n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hfin_j]
      -- `y` is untouched by `fHW, fSc, fBlk, fEO`, and XORed by `fAdd` with `(wordVal E + wordVal O).testBit j`!
      have hy_out (z : Fin W_raw → Bool) :
          fHW z ⟨m * n + j.val, by omega⟩ = z ⟨m * n + j.val, by omega⟩ ∧
          fSc z ⟨m * n + j.val, by omega⟩ = z ⟨m * n + j.val, by omega⟩ ∧
          fBlk z ⟨m * n + j.val, by omega⟩ = z ⟨m * n + j.val, by omega⟩ ∧
          fEO z ⟨m * n + j.val, by omega⟩ = z ⟨m * n + j.val, by omega⟩ :=
        ⟨hfHW_outside_col z _ (by dsimp; omega), hfSc_outside_blkIn z _ (by dsimp; omega),
         hfBlk_outside_out z _ (by dsimp; omega), hfEO_outside_eo z _ (by dsimp; omega)⟩
      rw [show x9 _ = fHW x8 _ from rfl, (hy_out x8).1,
          show x8 _ = fSc x7 _ from rfl, (hy_out x7).2.1,
          show x7 _ = fBlk x6 _ from rfl, (hy_out x6).2.2.1,
          show x6 _ = fEO x5 _ from rfl, (hy_out x5).2.2.2,
          show x5 _ = fAdd x4 _ from rfl, hfAdd_at_y x4 j,
          show x4 _ = fEO x3 _ from rfl, (hy_out x3).2.2.2,
          show x3 _ = fBlk x2 _ from rfl, (hy_out x2).2.2.1,
          show x2 _ = fSc x1 _ from rfl, (hy_out x1).2.1,
          show x1 _ = fHW x _ from rfl, (hy_out x).1, hfin, hfin_j]
      apply congrArg (xor _)
      -- Identify `E` and `O` in `x4` with `EWord` and `OWord` of `manySum_block_compress_mod`!
      let xRow : Fin m → Fin n → Bool := fun r p =>
        x ⟨r.val * n + p.val, by
          have := Nat.mul_le_mul_right n r.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega⟩
      let cVal (p : Fin n) : ℕ := Exact.WeightProbe.weight (fun r : Fin m => xRow r p)
      let zWord (q : Fin Q) (r : Fin K) : Fin twoK → Bool := fun b =>
        if h1 : b.val < K ∧ q.val * K + b.val < n ∧ r.val ≤ q.val * K + b.val ∧ r.val < K_raw then
          (cVal ⟨q.val * K + b.val - r.val, by omega⟩).testBit r.val
        else false
      let SVal (q : Fin Q) : ℕ := ∑ r : Fin K, wordVal (zWord q r)
      have hx1_col (p : Fin n) (r : Fin K_raw) :
          x1 ⟨colSumBase + p.val * K_raw + r.val, by
            have := Nat.mul_le_mul_right K_raw p.isLt; rw [Nat.succ_mul] at this; omega⟩ =
          (cVal p).testBit r.val := by
        dsimp [x1]; rw [hfHW_at_col x p r, hxc _ (by dsimp; omega), Bool.false_xor]
      have hx2_blkIn (q : Fin Q) (r : Fin K) (b : Fin twoK) :
          x2 ⟨blockInBase + q.val * K2K + r.val * twoK + b.val, by
            have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
            have h2 : (r.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩ = zWord q r b := by
        dsimp [x2, fSc]
        have hx1_0 : x1 ⟨blockInBase + q.val * K2K + r.val * twoK + b.val, by
            have h1 : (q.val + 1) * K2K ≤ (Q + 1) * K2K := Nat.mul_le_mul_right K2K (by omega)
            have h2 : (r.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩ = false := by
          dsimp [x1]; rw [hfHW_outside_col x _ (by dsimp; omega)]; exact hxc _ (by dsimp; omega)
        by_cases hcond : b.val < K ∧ q.val * K + b.val < n ∧ r.val ≤ q.val * K + b.val ∧ r.val < K_raw
        · have hKr_pos : 0 < K_raw := by omega
          let pVal := q.val * K + b.val - r.val
          have hp_lt : pVal < n := by omega
          have hg_lt : pVal * K_raw + r.val < n * K_raw := by
            have : (pVal + 1) * K_raw ≤ n * K_raw := Nat.mul_le_mul_right K_raw hp_lt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hdiv : (pVal * K_raw + r.val) / K_raw = pVal := by
            rw [mul_comm pVal K_raw, Nat.mul_add_div hKr_pos, Nat.div_eq_of_lt hcond.2.2.2, Nat.add_zero]
          have hmod : (pVal * K_raw + r.val) % K_raw = r.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcond.2.2.2]
          have hq_div : (q.val * K + b.val) / K = q.val := by
            rw [mul_comm q.val K, Nat.mul_add_div hK1, Nat.div_eq_of_lt hcond.1, Nat.add_zero]
          have hb_mod : (q.val * K + b.val) % K = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcond.1]
          have hex : ∃ g : Fin (n * K_raw), scAct g.val = true ∧ scTgt g.val = blockInBase + q.val * K2K + r.val * twoK + b.val :=
            ⟨⟨pVal * K_raw + r.val, hg_lt⟩,
             by dsimp [scAct]; rw [hdiv, hmod]; exact decide_eq_true (by omega),
             by dsimp [scTgt]; rw [hdiv, hmod, show pVal + r.val = q.val * K + b.val by omega, hq_div, hb_mod]; omega⟩
          have hch : hex.choose.val = pVal * K_raw + r.val := by
            by_contra hne
            exact (hsc_disj hex.choose.val (pVal * K_raw + r.val) hex.choose.isLt hg_lt hne).2.2.2
              (hex.choose_spec.2.trans (by
                dsimp [scTgt]; rw [hdiv, hmod, show pVal + r.val = q.val * K + b.val by omega, hq_div, hb_mod]; omega))
          rw [dite_eq_left hex, hx1_0, Bool.false_xor]
          dsimp [zWord]; rw [dite_eq_left hcond]
          have hfin_c : (⟨scCtrl hex.choose.val, (hsc_lt hex.choose.val hex.choose.isLt).1⟩ : Fin W_raw) =
              ⟨colSumBase + pVal * K_raw + r.val, by
                have := Nat.mul_le_mul_right K_raw hp_lt; rw [Nat.succ_mul] at this; omega⟩ := by
            apply Fin.ext; dsimp [scCtrl]; rw [hch]; omega
          rw [hfin_c]; exact hx1_col ⟨pVal, hp_lt⟩ ⟨r.val, hcond.2.2.2⟩
        · have hno : ¬ ∃ g : Fin (n * K_raw), scAct g.val = true ∧ scTgt g.val = blockInBase + q.val * K2K + r.val * twoK + b.val := by
            rintro ⟨g, hact, heq⟩
            have hKr_pos : 0 < K_raw := repRow_nonempty g.isLt
            have hlt_n : g.val / K_raw + g.val % K_raw < n := of_decide_eq_true hact
            have hr' : g.val % K_raw < K_raw := Nat.mod_lt _ hKr_pos
            have hrem1 : (g.val % K_raw) * twoK + (g.val / K_raw + g.val % K_raw) % K < K2K := by
              have hle2 : (g.val % K_raw + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK (hr'.trans_le hKraw_le)
              have hmodb : (g.val / K_raw + g.val % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
              rw [Nat.add_mul, Nat.one_mul] at hle2; omega
            have hrem2 : r.val * twoK + b.val < K2K := by
              have hle2 : (r.val + 1) * twoK ≤ K2K := Nat.mul_le_mul_right twoK r.isLt
              rw [Nat.add_mul, Nat.one_mul] at hle2; omega
            dsimp [scTgt] at heq
            have hsub : ((g.val / K_raw + g.val % K_raw) / K) * K2K + ((g.val % K_raw) * twoK + (g.val / K_raw + g.val % K_raw) % K) =
                q.val * K2K + (r.val * twoK + b.val) := by omega
            have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
            have hK2K_pos : 0 < K2K := Nat.mul_pos hK1 h2K_pos
            have hq_eq : (g.val / K_raw + g.val % K_raw) / K = q.val := by
              have d1 := Nat.mul_add_div hK2K_pos ((g.val / K_raw + g.val % K_raw) / K) ((g.val % K_raw) * twoK + (g.val / K_raw + g.val % K_raw) % K)
              have d2 := Nat.mul_add_div hK2K_pos q.val (r.val * twoK + b.val)
              rw [Nat.mul_comm] at d1 d2
              rw [Nat.div_eq_of_lt hrem1, Nat.add_zero] at d1
              rw [Nat.div_eq_of_lt hrem2, Nat.add_zero] at d2
              rw [← d1, hsub, d2]
            have hsub2 : (g.val % K_raw) * twoK + (g.val / K_raw + g.val % K_raw) % K = r.val * twoK + b.val := by
              rw [hq_eq] at hsub; exact Nat.add_left_cancel hsub
            have hr_eq : g.val % K_raw = r.val := by
              have hb1 : (g.val / K_raw + g.val % K_raw) % K < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
              have d1 := Nat.mul_add_div h2K_pos (g.val % K_raw) ((g.val / K_raw + g.val % K_raw) % K)
              have d2 := Nat.mul_add_div h2K_pos r.val b.val
              rw [Nat.mul_comm] at d1 d2
              rw [Nat.div_eq_of_lt hb1, Nat.add_zero] at d1
              rw [Nat.div_eq_of_lt b.isLt, Nat.add_zero] at d2
              rw [← d1, hsub2, d2]
            have hb_eq : (g.val / K_raw + g.val % K_raw) % K = b.val := by
              have h' : (g.val % K_raw) * twoK + (g.val / K_raw + g.val % K_raw) % K = (g.val % K_raw) * twoK + b.val :=
                hsub2.trans (by rw [hr_eq])
              exact Nat.add_left_cancel h'
            have hb_lt : b.val < K := by rw [← hb_eq]; exact Nat.mod_lt _ hK1
            have hdm := Nat.div_add_mod' (g.val / K_raw + g.val % K_raw) K
            rw [hq_eq, hb_eq] at hdm
            exact hcond ⟨hb_lt, hdm.symm ▸ hlt_n, by rw [hr_eq] at hdm; exact hdm.symm ▸ Nat.le_add_left r.val _, by rw [← hr_eq]; exact hr'⟩
          rw [dite_eq_right hno, hx1_0]; dsimp [zWord]; rw [dite_eq_right hcond]
      have hx3_out (q : Fin Q) (b : Fin twoK) :
          x3 ⟨blockOutBase + q.val * twoK + b.val, by
            have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ =
          (SVal q).testBit b.val := by
        dsimp [x3]; rw [hfBlk_at_out x2 q b]
        have hx2_0 : x2 ⟨blockOutBase + q.val * twoK + b.val, by
            have := Nat.mul_le_mul_right twoK q.isLt; rw [Nat.succ_mul] at this; omega⟩ = false := by
          dsimp [x2, x1]; rw [hfSc_outside_blkIn _ _ (by dsimp; omega), hfHW_outside_col _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        rw [hx2_0, Bool.false_xor]
        apply congrArg (fun k : ℕ => k.testBit b.val)
        apply Finset.sum_congr rfl; intro r _; apply congrArg wordVal; funext b'
        exact hx2_blkIn q r b'
      have hx4_E (p : Fin n) :
          x4 ⟨evenBase + p.val, by omega⟩ =
          if h : (p.val / K) % 2 = 0 then
            (SVal ⟨p.val / K, (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK)⟩).testBit (p.val % K)
          else if h2 : 1 ≤ p.val / K then
            (SVal ⟨p.val / K - 1, by have := (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK); omega⟩).testBit (K + p.val % K)
          else false := by
        dsimp [x4, fEO]
        have hx3_0 : x3 ⟨evenBase + p.val, by omega⟩ = false := by
          dsimp [x3, x2, x1]
          rw [hfBlk_outside_out _ _ (by dsimp; omega), hfSc_outside_blkIn _ _ (by dsimp; omega), hfHW_outside_col _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
        have hqlt : p.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK)
        by_cases he : (p.val / K) % 2 = 0
        · rw [ite_eq_left he]
          let q0 := p.val / K; let b0 := p.val % K
          have hb0 : b0 < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
          have hg_lt : q0 * twoK + b0 < Q * twoK :=
            (Nat.add_lt_add_left hb0 (q0 * twoK)).trans_le
              (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right twoK (show q0 < Q from hqlt))
          have hdiv : (q0 * twoK + b0) / twoK = q0 := by rw [mul_comm q0 twoK, Nat.mul_add_div h2K_pos, Nat.div_eq_of_lt hb0, Nat.add_zero]
          have hmod : (q0 * twoK + b0) % twoK = b0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
          have hdm : q0 * K + b0 = p.val := Nat.div_add_mod' p.val K
          have hex : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = evenBase + p.val :=
            ⟨⟨q0 * twoK + b0, hg_lt⟩, by dsimp [eoAct]; rw [hdiv, hmod, hdm]; exact decide_eq_true p.isLt,
             by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_left he, hdm]⟩
          have hch : hex.choose.val = q0 * twoK + b0 := by
            by_contra hne
            exact (heo_disj hex.choose.val (q0 * twoK + b0) hex.choose.isLt hg_lt hne).2.2.2
              (hex.choose_spec.2.trans (by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_left he, hdm]))
          rw [dite_eq_left hex, hx3_0, Bool.false_xor]
          have hfin_c : (⟨eoCtrl hex.choose.val, (heo_lt hex.choose.val hex.choose.isLt).1⟩ : Fin W_raw) =
              ⟨blockOutBase + q0 * twoK + b0, by omega⟩ := by
            apply Fin.ext; dsimp [eoCtrl]; rw [hch]; omega
          rw [hfin_c]; exact hx3_out ⟨q0, hqlt⟩ ⟨b0, hb0⟩
        · have hge1 : 1 ≤ p.val / K := by
            by_contra h0; have hz : p.val / K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
            rw [hz] at he; exact he rfl
          rw [ite_eq_right he, dite_eq_left hge1]
          let q0 := p.val / K - 1; let b0 := K + p.val % K
          have hb0 : b0 < twoK := by have := Nat.mod_lt p.val hK1; dsimp [b0, twoK]; omega
          have hq0_lt : q0 < Q := by omega
          have hg_lt : q0 * twoK + b0 < Q * twoK :=
            (Nat.add_lt_add_left hb0 (q0 * twoK)).trans_le
              (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right twoK hq0_lt)
          have hdiv : (q0 * twoK + b0) / twoK = q0 := by rw [mul_comm q0 twoK, Nat.mul_add_div h2K_pos, Nat.div_eq_of_lt hb0, Nat.add_zero]
          have hmod : (q0 * twoK + b0) % twoK = b0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
          have hdm : q0 * K + b0 = p.val := by
            have h1 : q0 * K + K = (p.val / K) * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
            have h2 := Nat.div_add_mod' p.val K; dsimp [b0]; omega
          have hq0_even : q0 % 2 = 0 := by dsimp [q0]; omega
          have hex : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = evenBase + p.val :=
            ⟨⟨q0 * twoK + b0, hg_lt⟩, by dsimp [eoAct]; rw [hdiv, hmod, hdm]; exact decide_eq_true p.isLt,
             by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_left hq0_even, hdm]⟩
          have hch : hex.choose.val = q0 * twoK + b0 := by
            by_contra hne
            exact (heo_disj hex.choose.val (q0 * twoK + b0) hex.choose.isLt hg_lt hne).2.2.2
              (hex.choose_spec.2.trans (by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_left hq0_even, hdm]))
          rw [dite_eq_left hex, hx3_0, Bool.false_xor]
          have hfin_c : (⟨eoCtrl hex.choose.val, (heo_lt hex.choose.val hex.choose.isLt).1⟩ : Fin W_raw) =
              ⟨blockOutBase + q0 * twoK + b0, by omega⟩ := by
            apply Fin.ext; dsimp [eoCtrl]; rw [hch]; omega
          rw [hfin_c]; exact hx3_out ⟨q0, hq0_lt⟩ ⟨b0, hb0⟩
      have hx4_O (p : Fin n) :
          x4 ⟨oddBase + p.val, by omega⟩ =
          if h : (p.val / K) % 2 = 1 then
            (SVal ⟨p.val / K, (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK)⟩).testBit (p.val % K)
          else if h2 : 1 ≤ p.val / K then
            (SVal ⟨p.val / K - 1, by have := (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK); omega⟩).testBit (K + p.val % K)
          else false := by
        dsimp [x4, fEO]
        have hx3_0 : x3 ⟨oddBase + p.val, by omega⟩ = false := by
          dsimp [x3, x2, x1]
          rw [hfBlk_outside_out _ _ (by dsimp; omega), hfSc_outside_blkIn _ _ (by dsimp; omega), hfHW_outside_col _ _ (by dsimp; omega)]
          exact hxc _ (by dsimp; omega)
        have h2K_pos : 0 < twoK := by dsimp [twoK]; omega
        have hqlt : p.val / K < Q := (Nat.div_lt_iff_lt_mul hK1).mpr (p.isLt.trans_le hn_le_QK)
        by_cases ho : (p.val / K) % 2 = 1
        · rw [ite_eq_left ho]
          let q0 := p.val / K; let b0 := p.val % K
          have hb0 : b0 < twoK := (Nat.mod_lt _ hK1).trans (by dsimp [twoK]; omega)
          have hg_lt : q0 * twoK + b0 < Q * twoK :=
            (Nat.add_lt_add_left hb0 (q0 * twoK)).trans_le
              (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right twoK (show q0 < Q from hqlt))
          have hdiv : (q0 * twoK + b0) / twoK = q0 := by rw [mul_comm q0 twoK, Nat.mul_add_div h2K_pos, Nat.div_eq_of_lt hb0, Nat.add_zero]
          have hmod : (q0 * twoK + b0) % twoK = b0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
          have hdm : q0 * K + b0 = p.val := Nat.div_add_mod' p.val K
          have hne0 : q0 % 2 ≠ 0 := by omega
          have hex : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = oddBase + p.val :=
            ⟨⟨q0 * twoK + b0, hg_lt⟩, by dsimp [eoAct]; rw [hdiv, hmod, hdm]; exact decide_eq_true p.isLt,
             by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_right hne0, hdm]⟩
          have hch : hex.choose.val = q0 * twoK + b0 := by
            by_contra hne
            exact (heo_disj hex.choose.val (q0 * twoK + b0) hex.choose.isLt hg_lt hne).2.2.2
              (hex.choose_spec.2.trans (by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_right hne0, hdm]))
          rw [dite_eq_left hex, hx3_0, Bool.false_xor]
          have hfin_c : (⟨eoCtrl hex.choose.val, (heo_lt hex.choose.val hex.choose.isLt).1⟩ : Fin W_raw) =
              ⟨blockOutBase + q0 * twoK + b0, by omega⟩ := by
            apply Fin.ext; dsimp [eoCtrl]; rw [hch]; omega
          rw [hfin_c]; exact hx3_out ⟨q0, hqlt⟩ ⟨b0, hb0⟩
        · by_cases hge1 : 1 ≤ p.val / K
          · rw [ite_eq_right ho, dite_eq_left hge1]
            let q0 := p.val / K - 1; let b0 := K + p.val % K
            have hb0 : b0 < twoK := by have := Nat.mod_lt p.val hK1; dsimp [b0, twoK]; omega
            have hq0_lt : q0 < Q := by omega
            have hg_lt : q0 * twoK + b0 < Q * twoK :=
              (Nat.add_lt_add_left hb0 (q0 * twoK)).trans_le
                (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right twoK hq0_lt)
            have hdiv : (q0 * twoK + b0) / twoK = q0 := by rw [mul_comm q0 twoK, Nat.mul_add_div h2K_pos, Nat.div_eq_of_lt hb0, Nat.add_zero]
            have hmod : (q0 * twoK + b0) % twoK = b0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
            have hdm : q0 * K + b0 = p.val := by
              have h1 : q0 * K + K = (p.val / K) * K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hge1]
              have h2 := Nat.div_add_mod' p.val K; dsimp [b0]; omega
            have hq0_ne : q0 % 2 ≠ 0 := by dsimp [q0]; omega
            have hex : ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = oddBase + p.val :=
              ⟨⟨q0 * twoK + b0, hg_lt⟩, by dsimp [eoAct]; rw [hdiv, hmod, hdm]; exact decide_eq_true p.isLt,
               by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_right hq0_ne, hdm]⟩
            have hch : hex.choose.val = q0 * twoK + b0 := by
              by_contra hne
              exact (heo_disj hex.choose.val (q0 * twoK + b0) hex.choose.isLt hg_lt hne).2.2.2
                (hex.choose_spec.2.trans (by dsimp [eoTgt]; rw [hdiv, hmod, ite_eq_right hq0_ne, hdm]))
            rw [dite_eq_left hex, hx3_0, Bool.false_xor]
            have hfin_c : (⟨eoCtrl hex.choose.val, (heo_lt hex.choose.val hex.choose.isLt).1⟩ : Fin W_raw) =
                ⟨blockOutBase + q0 * twoK + b0, by omega⟩ := by
              apply Fin.ext; dsimp [eoCtrl]; rw [hch]; omega
            rw [hfin_c]; exact hx3_out ⟨q0, hq0_lt⟩ ⟨b0, hb0⟩
          · rw [ite_eq_right ho, dite_eq_right hge1]
            have hno : ¬ ∃ g : Fin (Q * twoK), eoAct g.val = true ∧ eoTgt g.val = oddBase + p.val := by
              rintro ⟨g, _, heq⟩
              have hp_ltK : p.val < K := by
                have hz : p.val / K = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hge1)
                have hdm := Nat.div_add_mod' p.val K
                rw [hz, Nat.zero_mul, Nat.zero_add] at hdm
                have := Nat.mod_lt p.val hK1; omega
              dsimp [eoTgt] at heq
              by_cases hg0 : (g.val / twoK) % 2 = 0
              · rw [ite_eq_left hg0] at heq
                have hq : g.val / twoK < Q := (Nat.div_lt_iff_lt_mul h2K_pos).mpr g.isLt
                have hb : g.val % twoK < twoK := Nat.mod_lt _ h2K_pos
                have : (g.val / twoK + 2) * K ≤ (Q + 2) * K := Nat.mul_le_mul_right K (by omega)
                dsimp [oddBase, eoLen, twoK] at heq this hb ⊢; nlinarith
              · rw [ite_eq_right hg0] at heq
                have hq1 : 1 ≤ g.val / twoK := by
                  by_contra h0; have hz : g.val / twoK = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)
                  rw [hz] at hg0; exact hg0 rfl
                have : K ≤ (g.val / twoK) * K := by
                  calc K = 1 * K := (Nat.one_mul K).symm
                  _ ≤ (g.val / twoK) * K := Nat.mul_le_mul_right K hq1
                omega
            rw [dite_eq_right hno, hx3_0]
      have hmod_eq := manySum_block_compress_mod xRow
      have hE_eq := funext hx4_E
      have hO_eq := funext hx4_O
      rw [hE_eq, hO_eq]
      have htb (a : ℕ) : (a % 2 ^ n).testBit j.val = a.testBit j.val := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
      rw [← htb, hmod_eq, htb]
      apply congrArg (fun k : ℕ => k.testBit j.val)
      apply Finset.sum_congr rfl; intro r _; apply congrArg wordVal; funext p
      dsimp [xRow]; apply congrArg x; apply Fin.ext
      exact (writePrefixLayout_left_val (m * n + n) W_raw fitsRaw ⟨r.val * n + p.val, by
        have := Nat.mul_le_mul_right n r.isLt; rw [Nat.succ_mul] at this; have := p.isLt; omega⟩).symm
  · rw [ite_eq_right (fun h => hxc (hclean_iff.mp h)), ite_eq_right hxc]

theorem emitManySum_workspace (mQ nQ : Query) :
    ∃ C, ∀ N, (emitManySum mQ nQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitManySum mQ nQ).workspaceBits_le⟩

end DepthReduction.Uniform.ArithmeticUniform

