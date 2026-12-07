module

public import DepthReduction.Bounds
public import DepthReduction.Uniform.FlagNativeUniform
public import DepthReduction.Uniform.NativeSeedUniform
public import DepthReduction.Uniform.CliffordFixedUniform
public import DepthReduction.Uniform.InversePaddedNativeDecoded
public import DepthReduction.Exact.MagicNormalization
public import DepthReduction.Manuscript.Source

/-! # Strict-logspace fixed-depth uniform native compiler

Combines the four uniform building blocks of Phase 6B.2:
1. `FlagNativeUniform.flagNativeTransducer` and `cliffordPartTransducer`;
2. `NativeSeedUniform.nativeRelayCompile`;
3. `CliffordFixedUniform.compileFixedClifford`;
4. `InversePaddedNative.emit`

together with a strict-logspace validated-circuit canonicalizer `canonicalizeTransducer`
and a 4-clock driver-flip emitter `emitDriverX`, to construct:
- a one-shot clean phase-1 fixed-depth native compiler `compileFixedNativeOnce D`;
- an absolute constant depth bound `uniformDepthBound` (`H₀`) and roomy step cap
  `stepDepthCap = 100 * H₀ + 500`;
- the single-step compiler `compileStep := compileFixedNativeOnce stepDepthCap`;
- the iterated constant-depth compiler `compileToConstDepth D` reducing arbitrary fixed
  depth `D` to depth `≤ uniformDepthBound` independent of `D` and `n`;
- the headline uniform theorems `compiler_fixed_step`, `fixed_depth_native_uniform`,
  `shallow_ordinary_uniform`, and `const_t_uniform`.
-/

@[expose] public section

namespace DepthReduction.Uniform.MainUniform

open Circuit CircuitCode SerializedScan SerializedCircuitSerial
open ShorParityEmit (serialGen)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open TerminalSeedSerialize (smallQuery smallQuery_eval sourceWidthQuery sourceHeader_eval)
open TerminalMergeReceiver (cleanPrefix cleanPrefix_trans cleanPrefix_lift
  withTranscript run_withTranscript declaredCircuitWidth declaredCircuitWidth_eval
  decodedWidthSource maximumSerialCircuitEmitter maximumSerialCircuitEmitter_read
  writePrefixLayout writePrefixLayout_numbered_clean writePrefixClean_iff
  writePrefixLayout_left_val)
open FlagNativeUniform (dataWire drvWire flagWire scratchWire auxWire dataEmb
  flagTargets flagNative flagNative_depth flagNative_sector flagInput
  flagNativeCode flagNativeTransducer flagNativeTransducer_output_code
  cliffordPartTransducer cliffordPartTransducer_output cliffordPart_length
  cliffordPart_isClifford fanoutFlagsRow hScratchRow encFanout0Row encFanout1Row
  encFanout2Row tAll7Row sAux3Row tScratchRow toffoliCodeRows flagRowCodes
  fanoutFlagsLayer cliffordLayer hScratchLayer encFanoutLayer tAll7Layer
  sAux3Layer tScratchLayer toffoliProgram flagLayer encFanoutGate tAll7Gates sAux3Gates)
open NativeSeedUniform (nativeRelayDepth nativeRelayCompile nativeRelayCompile_exact)
open CliffordFixedUniform (cliffordFixedDepth compileFixedClifford compileFixedClifford_exact)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Monotonicity of `pairCount`/`passes` and fixed-point depth constants -/

theorem pairCount_mono {a b : ℕ} (h : a ≤ b) :
    DepthReduction.pairCount a ≤ DepthReduction.pairCount b := by
  unfold DepthReduction.pairCount
  omega

theorem pairCount_iter_mono (j : ℕ) {a b : ℕ} (h : a ≤ b) :
    DepthReduction.pairCount^[j] a ≤ DepthReduction.pairCount^[j] b := by
  induction j generalizing a b with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (pairCount_mono h)

theorem passes_mono {a b : ℕ} (h : a ≤ b) :
    DepthReduction.passes a ≤ DepthReduction.passes b := by
  induction a using DepthReduction.passes.induct generalizing b with
  | case1 a ha =>
    rw [DepthReduction.passes, ite_eq_left ha]
    exact Nat.zero_le _
  | case2 a ha ih =>
    have hb : ¬ b ≤ 4 := by omega
    conv_lhs => rw [DepthReduction.passes, ite_eq_right ha]
    conv_rhs => rw [DepthReduction.passes, ite_eq_right hb]
    exact Nat.succ_le_succ (ih (pairCount_mono h))

/-- Exact value of the arity-12 catalyst preparation depth constant. -/
theorem catDepth_twelve : Manuscript.Pair.catDepth 12 = 2489693034 := by
  norm_num [Manuscript.Pair.catDepth, Manuscript.CatalystSplitting.prepWires]

/-- Output depth bound after a single clean native reduction pass at depth budget `D`. -/
def onceDepthBound (D : ℕ) : ℕ :=
  1328 + 5 * (90 + Manuscript.Pair.catDepth 12) * DepthReduction.passes (26 * D + 3)

/-- Absolute constant output depth bound `H₀`, independent of both `D` and `n`. -/
def uniformDepthBound : ℕ :=
  100 * (5 * (90 + Manuscript.Pair.catDepth 12))

theorem uniformDepthBound_pos : 0 < uniformDepthBound := by
  unfold uniformDepthBound
  rw [catDepth_twelve]
  omega

/-- Single-step input depth budget with large headroom above `uniformDepthBound`. -/
def stepDepthCap : ℕ :=
  100 * uniformDepthBound + 500

theorem onceDepthBound_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    onceDepthBound D₁ ≤ onceDepthBound D₂ := by
  unfold onceDepthBound
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (passes_mono (by omega))) _

theorem onceDepthBound_stepCap : onceDepthBound stepDepthCap ≤ uniformDepthBound := by
  have hc : Manuscript.Pair.catDepth 12 = 2489693034 := catDepth_twelve
  have hpow := DepthReduction.passes_power (26 * stepDepthCap + 3)
  have hlt : DepthReduction.passes (26 * stepDepthCap + 3) < 52 := by
    by_contra hge
    have hle : 52 ≤ DepthReduction.passes (26 * stepDepthCap + 3) := Nat.le_of_not_gt hge
    have h2 : 2 ^ 52 ≤ 2 ^ DepthReduction.passes (26 * stepDepthCap + 3) :=
      Nat.pow_le_pow_right (by decide) hle
    have hcap : max 1 (26 * stepDepthCap + 3 - 3) < 2 ^ 52 := by
      unfold stepDepthCap uniformDepthBound
      rw [hc]
      omega
    omega
  unfold onceDepthBound uniformDepthBound
  rw [hc]
  omega

private theorem exp_dominates_once (k : ℕ) (hk : 100 ≤ k) :
    26 * (1328 + 5 * (90 + Manuscript.Pair.catDepth 12) * k) < 2 ^ k := by
  have hc : Manuscript.Pair.catDepth 12 = 2489693034 := catDepth_twelve
  rw [hc]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have hstep : 26 * (5 * (90 + 2489693034)) ≤ 26 * (1328 + 5 * (90 + 2489693034) * k) := by
      have hk1 : 1 ≤ k := by omega
      have hmul := Nat.mul_le_mul_left (5 * (90 + 2489693034)) hk1
      omega
    have hexpand :
        26 * (1328 + 5 * (90 + 2489693034) * (k + 1)) =
          26 * (1328 + 5 * (90 + 2489693034) * k) + 26 * (5 * (90 + 2489693034)) := by
      ring
    omega

theorem onceDepthBound_lt (D : ℕ) (h : uniformDepthBound < D) :
    onceDepthBound D < D := by
  have hc : Manuscript.Pair.catDepth 12 = 2489693034 := catDepth_twelve
  set k := DepthReduction.passes (26 * D + 3)
  by_cases hk : k ≤ 99
  · have hle : onceDepthBound D ≤ uniformDepthBound := by
      unfold onceDepthBound uniformDepthBound
      change 1328 + 5 * (90 + Manuscript.Pair.catDepth 12) * k ≤ _
      rw [hc]
      omega
    exact lt_of_le_of_lt hle h
  · have hk100 : 100 ≤ k := by omega
    have hdom := exp_dominates_once k hk100
    have hpow : 2 ^ k ≤ max 1 (26 * D + 3 - 3) := DepthReduction.passes_power (26 * D + 3)
    have hDpos : 0 < D := lt_trans uniformDepthBound_pos h
    have hmax : max 1 (26 * D + 3 - 3) = 26 * D := by omega
    rw [hmax] at hpow
    have h26 : 26 * onceDepthBound D < 26 * D := lt_of_lt_of_le hdom hpow
    omega

/-! ## Section 2: `flagNativeTransducer` preserves canonical `CircuitCode.encode` -/

private theorem pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: as, b :: bs, h1, h2, hmem => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h1
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h2
    have hab : a = b := by
      have ha2 : a = b ∨ a ∈ bs := by simpa using (hmem a).mp List.mem_cons_self
      have hb1 : b = a ∨ b ∈ as := by simpa using (hmem b).mpr List.mem_cons_self
      rcases ha2 with rfl | h_abs
      · rfl
      · rcases hb1 with rfl | h_bas
        · rfl
        · have hba := hb a h_abs
          have hab' := ha b h_bas
          omega
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff has hbs fun x => ?_
    have hne_as : a ∉ as := fun h => Nat.lt_irrefl a (ha a h)
    have hne_bs : a ∉ bs := fun h => Nat.lt_irrefl a (hb a h)
    constructor
    · intro hx
      have hne : x ≠ a := fun e => hne_as (e ▸ hx)
      have h' := (hmem x).mp (List.mem_cons_of_mem _ hx)
      simpa [hne] using h'
    · intro hx
      have hne : x ≠ a := fun e => hne_bs (e ▸ hx)
      have h' := (hmem x).mpr (List.mem_cons_of_mem _ hx)
      simpa [hne] using h'

private theorem finRange_filter_map_val {W : ℕ} (S : Finset (Fin W)) (xs : List ℕ)
    (hxs : xs.Pairwise (· < ·))
    (hbound : ∀ a ∈ xs, a < W)
    (hmem : ∀ i : Fin W, i ∈ S ↔ i.val ∈ xs) :
    ((List.finRange W).filter (fun i => decide (i ∈ S))).map Fin.val = xs := by
  have hfin_lt : ((List.finRange W).map Fin.val).Pairwise (· < ·) := by
    rw [List.map_coe_finRange_eq_range]
    exact List.pairwise_lt_range
  have hfilt_lt : (((List.finRange W).filter (fun i => decide (i ∈ S))).map Fin.val).Pairwise (· < ·) :=
    hfin_lt.sublist ((List.filter_sublist).map Fin.val)
  refine pairwise_lt_eq_of_mem_iff hfilt_lt hxs fun a => ?_
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hiS : i ∈ S := of_decide_eq_true (List.mem_filter.mp hi).2
    exact (hmem i).mp hiS
  · intro ha
    have hlt : a < W := hbound a ha
    let i : Fin W := ⟨a, hlt⟩
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
    exact decide_eq_true ((hmem i).mpr ha)

private theorem fanoutFlagsRow_eq_encode (n : ℕ) :
    fanoutFlagsRow n = (fanoutFlagsLayer n).gates.map GateCode.encode := by
  simp only [fanoutFlagsRow, fanoutFlagsLayer, List.map_cons, List.map_nil, GateCode.encode, drvWire]
  congr 2
  symm
  refine finRange_filter_map_val (flagTargets n) ((List.range n).map (fun q => n + 1 + q)) ?_ ?_ ?_
  · exact List.pairwise_lt_range.map (fun q => n + 1 + q) (fun a b hab => by omega)
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hq
    omega
  · intro i
    rw [FlagNativeUniform.mem_flagTargets_iff]
    constructor
    · rintro ⟨q, rfl⟩
      exact List.mem_map.mpr ⟨q.val, List.mem_range.mpr q.isLt, rfl⟩
    · intro hi
      obtain ⟨q, hq, hval⟩ := List.mem_map.mp hi
      exact ⟨⟨q, List.mem_range.mp hq⟩, Fin.ext hval⟩

private theorem pairwise_lt_triple {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ([a, b, c] : List ℕ).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx; exact hbc

private theorem encode_encFanoutGate_eq {n : ℕ} (q : Fin n) :
    GateCode.encode (encFanoutGate 0 q) =
      GateCode.fanout (n + 1 + q.val)
        [3 * n + 1 + 4 * q.val, 3 * n + 1 + 4 * q.val + 1, 3 * n + 1 + 4 * q.val + 3] ∧
    GateCode.encode (encFanoutGate 1 q) =
      GateCode.fanout q.val
        [3 * n + 1 + 4 * q.val, 3 * n + 1 + 4 * q.val + 2, 3 * n + 1 + 4 * q.val + 3] ∧
    GateCode.encode (encFanoutGate 2 q) =
      GateCode.fanout (2 * n + 1 + q.val)
        [3 * n + 1 + 4 * q.val + 1, 3 * n + 1 + 4 * q.val + 2, 3 * n + 1 + 4 * q.val + 3] := by
  have hq := q.isLt
  refine ⟨?_, ?_, ?_⟩
  · simp only [encFanoutGate, Fin.val_zero, GateCode.encode, flagWire]
    congr 1
    apply finRange_filter_map_val
    · exact pairwise_lt_triple (by omega) (by omega)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · intro i
      simp [auxWire, Fin.ext_iff]
  · simp only [encFanoutGate, Fin.val_one, GateCode.encode, dataWire]
    congr 1
    apply finRange_filter_map_val
    · exact pairwise_lt_triple (by omega) (by omega)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · intro i
      simp [auxWire, Fin.ext_iff]
  · simp only [encFanoutGate, GateCode.encode, scratchWire]
    congr 1
    apply finRange_filter_map_val
    · exact pairwise_lt_triple (by omega) (by omega)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · intro i
      simp [auxWire, Fin.ext_iff]

private theorem encode_gate_rename_dataEmb {n : ℕ} (g : Gate (Fin n)) :
    GateCode.encode (g.rename (dataEmb n)) = GateCode.encode g := by
  cases g with
  | H q | S q | T q => rfl
  | cnot c t h => rfl
  | fanout c ts h =>
    simp only [Gate.rename, GateCode.encode, dataEmb]
    congr 1
    have hlt_orig : (((List.finRange n).filter (fun i => decide (i ∈ ts))).map Fin.val).Pairwise (· < ·) := by
      have hfin : ((List.finRange n).map Fin.val).Pairwise (· < ·) := by
        rw [List.map_coe_finRange_eq_range]; exact List.pairwise_lt_range
      exact hfin.sublist ((List.filter_sublist).map Fin.val)
    refine finRange_filter_map_val (ts.map (Fin.castLEEmb (by omega))) _ hlt_orig ?_ ?_
    · intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      omega
    · intro i
      constructor
      · intro hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hi
        exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩,
          congrArg Fin.val hij⟩
      · intro hi
        obtain ⟨j, hj, hval⟩ := List.mem_map.mp hi
        have hjts : j ∈ ts := of_decide_eq_true (List.mem_filter.mp hj).2
        exact Finset.mem_map.mpr ⟨j, hjts, Fin.ext hval⟩

private theorem encode_cliffordLayer_eq {n : ℕ} (l : Layer (Fin n)) :
    (l.gates.map GateCode.encode).filter (fun g => g.tWire.isNone) =
      (cliffordLayer l).gates.map GateCode.encode := by
  simp only [cliffordLayer, FlagEncoding.selected, Layer.rename, List.map_map, Function.comp_def]
  have hcong : ∀ gs : List (Gate (Fin n)),
      (gs.map GateCode.encode).filter (fun g => g.tWire.isNone) =
        (gs.filter (FlagEncoding.keep (fun _ => false))).map (fun g => GateCode.encode (g.rename (dataEmb n))) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g with
      | H q =>
        have h1 : (GateCode.encode (Gate.H q)).tWire.isNone = true := rfl
        have h2 : FlagEncoding.keep (fun _ => false) (Gate.H q) = true := rfl
        simp only [List.map_cons, List.filter_cons, h1, h2, ite_true, ih, encode_gate_rename_dataEmb]
      | S q =>
        have h1 : (GateCode.encode (Gate.S q)).tWire.isNone = true := rfl
        have h2 : FlagEncoding.keep (fun _ => false) (Gate.S q) = true := rfl
        simp only [List.map_cons, List.filter_cons, h1, h2, ite_true, ih, encode_gate_rename_dataEmb]
      | cnot c t h =>
        have h1 : (GateCode.encode (Gate.cnot c t h)).tWire.isNone = true := rfl
        have h2 : FlagEncoding.keep (fun _ => false) (Gate.cnot c t h) = true := rfl
        simp only [List.map_cons, List.filter_cons, h1, h2, ite_true, ih, encode_gate_rename_dataEmb]
      | fanout c ts h =>
        have h1 : (GateCode.encode (Gate.fanout c ts h)).tWire.isNone = true := rfl
        have h2 : FlagEncoding.keep (fun _ => false) (Gate.fanout c ts h) = true := rfl
        simp only [List.map_cons, List.filter_cons, h1, h2, ite_true, ih, encode_gate_rename_dataEmb]
      | T q =>
        have h1 : (GateCode.encode (Gate.T q)).tWire.isNone = false := rfl
        have h2 : FlagEncoding.keep (fun _ => false) (Gate.T q) = false := rfl
        simp only [List.map_cons, List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, ih]
  exact hcong l.gates

private theorem filterMap_tWire_map_encode {n : ℕ} (l : Layer (Fin n)) :
    (l.gates.map GateCode.encode).filterMap GateCode.tWire = (FlagEncoding.ts l).map Fin.val := by
  exact FlagNativeUniform.filterMap_tWire_of_decodeClock (CircuitCode.decodeClock_encode l)

theorem flagNativeCode_encode {n : ℕ} (p : Program (Fin n)) :
    flagNativeCode (CircuitCode.encode p) = CircuitCode.encode (flagNative p) := by
  have htof (qs : List (Fin n)) (hq : qs.Nodup) :
      toffoliCodeRows n (qs.map Fin.val) =
        (toffoliProgram qs hq).map (fun l => l.gates.map GateCode.encode) := by
    have hH : hScratchRow n (qs.map Fin.val) = (hScratchLayer qs hq).gates.map GateCode.encode := by
      simp [hScratchRow, hScratchLayer, List.map_map, Function.comp_def, GateCode.encode, scratchWire]
    have hF0 : encFanout0Row n (qs.map Fin.val) = (encFanoutLayer 0 qs hq).gates.map GateCode.encode := by
      simp only [encFanout0Row, encFanoutLayer, List.map_map, Function.comp_def]
      exact List.map_congr_left fun q _ => (encode_encFanoutGate_eq q).1.symm
    have hF1 : encFanout1Row n (qs.map Fin.val) = (encFanoutLayer 1 qs hq).gates.map GateCode.encode := by
      simp only [encFanout1Row, encFanoutLayer, List.map_map, Function.comp_def]
      exact List.map_congr_left fun q _ => (encode_encFanoutGate_eq q).2.1.symm
    have hF2 : encFanout2Row n (qs.map Fin.val) = (encFanoutLayer 2 qs hq).gates.map GateCode.encode := by
      simp only [encFanout2Row, encFanoutLayer, List.map_map, Function.comp_def]
      exact List.map_congr_left fun q _ => (encode_encFanoutGate_eq q).2.2.symm
    have hT7 : tAll7Row n (qs.map Fin.val) = (tAll7Layer qs hq).gates.map GateCode.encode := by
      simp [tAll7Row, tAll7Layer, tAll7Gates, List.flatMap_map, List.map_flatMap,
        GateCode.encode, flagWire, dataWire, scratchWire, auxWire]
    have hS3 : sAux3Row n (qs.map Fin.val) = (sAux3Layer qs hq).gates.map GateCode.encode := by
      simp [sAux3Row, sAux3Layer, sAux3Gates, List.flatMap_map, List.map_flatMap,
        GateCode.encode, auxWire]
    simp only [toffoliCodeRows, toffoliProgram, List.map_cons, List.map_nil,
      hH, hF0, hF1, hF2, hT7, hS3]
  have hrow (l : Layer (Fin n)) :
      flagRowCodes n (l.gates.map GateCode.encode) =
        (flagLayer l).map (fun c => c.gates.map GateCode.encode) := by
    have hts := filterMap_tWire_map_encode l
    have hTscr : tScratchRow n ((FlagEncoding.ts l).map Fin.val) =
        (tScratchLayer (FlagEncoding.ts l) (FlagNativeUniform.ts_nodup l)).gates.map GateCode.encode := by
      simp [tScratchRow, tScratchLayer, List.map_map, Function.comp_def, GateCode.encode, scratchWire]
    simp only [flagRowCodes, hts, flagLayer, List.map_append, List.map_cons, List.map_nil,
      encode_cliffordLayer_eq l, htof _ (FlagNativeUniform.ts_nodup l), hTscr]
  simp only [flagNativeCode, CircuitCode.encode, flagNative, List.flatMap_map, List.map_append,
    List.map_cons, List.map_nil, List.map_flatMap, fanoutFlagsRow_eq_encode]
  congr 3
  exact List.flatMap_congr fun l _ => hrow l

theorem flagNativeTransducer_output_encode {n : ℕ} (p : Program (Fin n)) :
    flagNativeTransducer.output (Input.ofList (CircuitCode.encode p).bits) =
      Input.ofList (CircuitCode.encode (flagNative p)).bits := by
  rw [flagNativeTransducer_output_code (CircuitCode.encode p)
      (FlagNativeUniform.tWire_lt_width_of_decode (CircuitCode.decode_encode p)),
    flagNativeCode_encode p]

/-! ## Section 3: Strict-logspace validated-circuit canonicalizer -/

/-- Canonicalize a gate record on width `w` by sorting and deduplicating fanout targets in `0..w-1`. -/
def canonicalizeGate (w : ℕ) : GateCode → GateCode
  | .fanout c ts => .fanout c ((List.range w).filter (fun v => decide (v ∈ ts)))
  | g => g

/-- Canonicalize all gate records of a `CircuitCode`. -/
def canonicalizeCode (c : CircuitCode) : CircuitCode :=
  ⟨c.width, c.clocks.map (List.map (canonicalizeGate c.width))⟩

private theorem mapM_decodeWire_map_val {w : ℕ} (ts : List ℕ) (us : List (Fin w))
    (h : ts.mapM (GateCode.decodeWire w) = some us) :
    us.map Fin.val = ts := by
  induction ts generalizing us with
  | nil => simp at h; subst us; rfl
  | cons t ts ih =>
    cases ht : GateCode.decodeWire w t with
    | none => simp [ht] at h
    | some u =>
      cases hrest : ts.mapM (GateCode.decodeWire w) with
      | none => simp [ht, hrest] at h
      | some rest =>
        simp [ht, hrest] at h
        subst us
        unfold GateCode.decodeWire at ht
        split at ht
        · simp only [Option.some.injEq] at ht
          subst u
          simp [ih rest hrest]
        · simp at ht

private theorem canonicalizeGate_eq_encode {w : ℕ} {g : GateCode} {a : Gate (Fin w)}
    (ok : g.decode w = some a) :
    canonicalizeGate w g = GateCode.encode a := by
  cases g with
  | H q =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨u, hu, rfl⟩ := ok
    unfold GateCode.decodeWire at hu
    split at hu
    · simp only [Option.some.injEq] at hu; subst u; rfl
    · simp at hu
  | S q =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨u, hu, rfl⟩ := ok
    unfold GateCode.decodeWire at hu
    split at hu
    · simp only [Option.some.injEq] at hu; subst u; rfl
    · simp at hu
  | T q =>
    simp only [GateCode.decode, Option.map_eq_some_iff] at ok
    obtain ⟨u, hu, rfl⟩ := ok
    unfold GateCode.decodeWire at hu
    split at hu
    · simp only [Option.some.injEq] at hu; subst u; rfl
    · simp at hu
  | cnot c t =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode, hc] at ok
    | some uc =>
      cases ht : GateCode.decodeWire w t with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some ut =>
        simp only [GateCode.decode, hc, ht, bind, Option.bind] at ok
        split at ok
        · simp only [Option.some.injEq] at ok; subst a
          unfold GateCode.decodeWire at hc ht
          split at hc <;> [skip; simp at hc]
          split at ht <;> [skip; simp at ht]
          simp only [Option.some.injEq] at hc ht; subst uc ut; rfl
        · simp at ok
  | fanout c ts =>
    cases hc : GateCode.decodeWire w c with
    | none => simp [GateCode.decode, hc] at ok
    | some uc =>
      cases ht : ts.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode, hc, ht] at ok
      | some us =>
        simp only [GateCode.decode, hc, ht, bind, Option.bind] at ok
        split at ok
        · simp only [Option.some.injEq] at ok; subst a
          unfold GateCode.decodeWire at hc
          split at hc <;> [skip; simp at hc]
          simp only [Option.some.injEq] at hc; subst uc
          have hval := mapM_decodeWire_map_val ts us ht
          simp only [canonicalizeGate, GateCode.encode]
          congr 1
          symm
          refine finRange_filter_map_val us.toFinset _ ?_ ?_ ?_
          · exact List.pairwise_lt_range.sublist List.filter_sublist
          · intro x hx
            exact List.mem_range.mp (List.mem_filter.mp hx).1
          · intro i
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, i.isLt, true_and,
              decide_eq_true_eq, ← hval, List.mem_map]
            constructor
            · intro hi; exact ⟨i, hi, rfl⟩
            · rintro ⟨u, hu, heq⟩; exact (Fin.ext heq) ▸ hu
        · simp at ok

theorem canonicalizeCode_eq_encode {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    canonicalizeCode c = CircuitCode.encode p := by
  have hclocks : ∀ (rows : List (List GateCode)) (ps : Program (Fin c.width)),
      rows.mapM (decodeClock c.width) = some ps →
      rows.map (List.map (canonicalizeGate c.width)) =
        ps.map (fun l => l.gates.map GateCode.encode) := by
    intro rows ps hmap
    induction rows generalizing ps with
    | nil => simp at hmap; subst ps; rfl
    | cons gs rows ih =>
      cases hgs : decodeClock c.width gs with
      | none => simp [hgs] at hmap
      | some l =>
        cases hrest : rows.mapM (decodeClock c.width) with
        | none => simp [hgs, hrest] at hmap
        | some rest =>
          simp [hgs, hrest] at hmap
          subst ps
          simp only [List.map_cons, ih rest hrest]
          congr 1
          unfold decodeClock at hgs
          cases hm : gs.mapM (GateCode.decode c.width) with
          | none => simp [hm] at hgs
          | some as =>
            simp only [hm, bind, Option.bind] at hgs
            split at hgs
            · simp only [Option.some.injEq] at hgs; subst l
              have hrow : ∀ (gs' : List GateCode) (as' : List (Gate (Fin c.width))),
                  gs'.mapM (GateCode.decode c.width) = some as' →
                  gs'.map (canonicalizeGate c.width) = as'.map GateCode.encode := by
                intro gs'
                induction gs' with
                | nil => intro as' h; simp at h; subst as'; rfl
                | cons g gs' ihg =>
                  intro as' h
                  cases hg : g.decode c.width with
                  | none => simp [hg] at h
                  | some a =>
                    cases hgt : gs'.mapM (GateCode.decode c.width) with
                    | none => simp [hg, hgt] at h
                    | some tail =>
                      simp [hg, hgt] at h; subst as'
                      simp only [List.map_cons, canonicalizeGate_eq_encode hg, ihg tail hgt]
              exact hrow gs as hm
            · simp at hgs
  simp only [canonicalizeCode, CircuitCode.encode, hclocks c.clocks p ok]

private theorem mapM_length_eq {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht] at h
      | some zs => simp [hx, ht] at h; subst ys; simp [ih zs ht]

private theorem sum_gate_counts_of_decode {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    p.length = c.clocks.length ∧
      (p.map fun l => l.gates.length).sum = (c.clocks.map List.length).sum := by
  have h : ∀ (rows : List (List GateCode)) (ps : Program (Fin c.width)),
      rows.mapM (decodeClock c.width) = some ps →
      ps.length = rows.length ∧ (ps.map fun l => l.gates.length).sum = (rows.map List.length).sum := by
    intro rows ps hmap
    induction rows generalizing ps with
    | nil => simp at hmap; subst ps; simp
    | cons gs rows ih =>
      cases hgs : decodeClock c.width gs with
      | none => simp [hgs] at hmap
      | some l =>
        cases hrest : rows.mapM (decodeClock c.width) with
        | none => simp [hgs, hrest] at hmap
        | some rest =>
          simp [hgs, hrest] at hmap
          subst ps
          obtain ⟨hlen, hsum⟩ := ih rest hrest
          have hlg : l.gates.length = gs.length := by
            unfold decodeClock at hgs
            cases hm : gs.mapM (GateCode.decode c.width) with
            | none => simp [hm] at hgs
            | some as =>
              simp only [hm, bind, Option.bind] at hgs
              split at hgs
              · simp only [Option.some.injEq] at hgs; subst l
                exact mapM_length_eq (GateCode.decode c.width) gs as hm
              · simp at hgs
          simp [List.length_cons, List.map_cons, List.sum_cons, hlen, hsum, hlg]
  exact h c.clocks p ok

private theorem rows_sum_length_le_bits (rows : List (List GateCode)) :
    (rows.map List.length).sum ≤ (rows.flatMap (putList putGate)).length := by
  induction rows with
  | nil => simp
  | cons gs rows ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, putList, putNat,
      List.length_replicate, List.length_singleton]
    omega

theorem canonicalizeCode_bits_length_lt {c : CircuitCode} {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    (canonicalizeCode c).bits.length < (c.bits.length + 2) ^ 4 := by
  rw [canonicalizeCode_eq_encode ok]
  set L := c.bits.length
  obtain ⟨hpLen, hpSum⟩ := sum_gate_counts_of_decode ok
  have hL_eq : L = (c.width + 1) + (c.clocks.length + 1) +
      (c.clocks.flatMap (putList putGate)).length := by
    simp only [L, CircuitCode.bits, putList, putNat, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hw_le : c.width ≤ L := by omega
  have hD_le : p.length ≤ L := by omega
  have hS_le : (p.map fun l => l.gates.length).sum ≤ L := by
    rw [hpSum]
    exact (rows_sum_length_le_bits c.clocks).trans (by omega)
  have henc := CircuitCode.bits_encode_length_le p
  have hmul : (p.map fun l => l.gates.length).sum * (c.width * c.width + 2 * c.width + 7) ≤
      L * (L * L + 2 * L + 7) := by
    refine Nat.mul_le_mul hS_le ?_
    have hsq : c.width * c.width ≤ L * L := Nat.mul_le_mul hw_le hw_le
    omega
  have hpoly : L + 2 + 2 * L + L * (L * L + 2 * L + 7) < (L + 2) ^ 4 := by
    have : (L + 2) ^ 4 = L ^ 4 + 8 * L ^ 3 + 24 * L ^ 2 + 32 * L + 16 := by ring
    nlinarith [Nat.zero_le (L ^ 4)]
  omega

/-! ### 17-register counter machine streaming `(canonicalizeCode c).bits` -/

def low12C : Fin 12 ↪ Fin 17 := Fin.castLEEmb (by decide)

private def Captured17 {cap : ℕ} (front : List Bool) (pos : ℕ) (s : Fin 17 → Fin cap) : Prop :=
  CounterEmission.Captured front pos (s ∘ low12C)

def emitVal17 (e : Expr 17) : Code 17 :=
  .seq (.set 10 e) (CounterEmission.emitUnary.place low12C)

def emitConst17 (v : ℕ) : Code 17 :=
  emitVal17 (.const v)

def scanGate17 : Code 17 := SerializedScan.scanGate.place low12C
def emitRaw17 : Code 17 := CounterEmission.emitRaw.place low12C

private theorem emitVal17_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 17 → Fin cap)
    (e : Expr 17) (front : List Bool) (v : ℕ)
    (captured : Captured17 front pos s)
    (he : (e.eval (by omega : 0 < cap) input pos s).val = v)
    (room : front.length + (putNat v).length < cap) :
    let t := (emitVal17 e).run (by omega : 0 < cap) input pos s
    Captured17 (front ++ putNat v) pos t ∧ ∀ k : Fin 17, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  have hpos : 0 < cap := by omega
  let u := Function.update s 10 (e.eval hpos input pos s)
  have hu_cap : CounterEmission.Captured front pos (u ∘ low12C) := by
    obtain ⟨h5, h7⟩ := captured
    exact ⟨by simpa [u, low12C] using h5, by simpa [u, low12C] using h7⟩
  have hu10 : ((u ∘ low12C) 10).val = v := by simpa [u, low12C] using he
  obtain ⟨agree, off⟩ := Code.run_place low12C hpos input pos u CounterEmission.emitUnary
  obtain ⟨ok, frame⟩ := CounterEmission.emitUnary_correct input pos hcap hp (u ∘ low12C) front
    hu_cap (by simpa only [hu10] using room)
  simp only [emitVal17, Code.run]
  refine ⟨?_, ?_⟩
  · unfold Captured17
    rw [agree]
    simpa only [hu10] using ok
  · intro k hk5 hk7 hk10
    by_cases hlt : k.val < 12
    · let j : Fin 12 := ⟨k.val, hlt⟩
      have hjeq : low12C j = k := Fin.ext rfl
      have hj5 : j ≠ 5 := fun h => hk5 (by rw [← hjeq, h]; rfl)
      have hj7 : j ≠ 7 := fun h => hk7 (by rw [← hjeq, h]; rfl)
      calc
        (CounterEmission.emitUnary.place low12C).run hpos input pos u k
            = ((CounterEmission.emitUnary.place low12C).run hpos input pos u ∘ low12C) j := by
                simp [hjeq]
        _ = CounterEmission.emitUnary.run hpos input pos (u ∘ low12C) j := congrFun agree j
        _ = (u ∘ low12C) j := frame j hj5 hj7
        _ = u k := by simp [hjeq]
        _ = s k := Function.update_of_ne hk10 _ _
    · exact (off k fun ⟨j, hj⟩ => hlt ((congrArg Fin.val hj) ▸ j.isLt)).trans
        (Function.update_of_ne hk10 _ _)

private theorem scanGate17_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 17 → Fin cap) (g : GateCode) (before after : List Bool)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length) :
    let t := scanGate17.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      (t 1).val = opcode g ∧ (t 2).val = primary g ∧
      ∀ j : Fin 17, 5 ≤ j.val → t j = s j := by
  have hpos : 0 < cap := by omega
  obtain ⟨agree, off⟩ := Code.run_place low12C hpos input pos s SerializedScan.scanGate
  obtain ⟨h0, h1, h2, hfr⟩ := SerializedScan.scanGate_correct input pos hcap (s ∘ low12C) g before
    after tape fits start
  refine ⟨(congrArg Fin.val (congrFun agree 0)).trans h0,
    (congrArg Fin.val (congrFun agree 1)).trans h1,
    (congrArg Fin.val (congrFun agree 2)).trans h2, fun j hj => ?_⟩
  by_cases hlt : j.val < 12
  · let i : Fin 12 := ⟨j.val, hlt⟩
    have hieq : low12C i = j := Fin.ext rfl
    calc
      scanGate17.run hpos input pos s j = (scanGate17.run hpos input pos s ∘ low12C) i := by simp [hieq]
      _ = SerializedScan.scanGate.run hpos input pos (s ∘ low12C) i := congrFun agree i
      _ = (s ∘ low12C) i := hfr i hj
      _ = s j := by simp [hieq]
  · exact off j fun ⟨i, hi⟩ => hlt ((congrArg Fin.val hi) ▸ i.isLt)

private theorem emitRaw17_correct_on_append {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 1 < cap) (hp : pos < cap) (s : Fin 17 → Fin cap)
    (front before chunk after : List Bool)
    (tape : input = Input.ofList (before ++ chunk ++ after))
    (captured : Captured17 front pos s) (left : (s 8).val = before.length)
    (right : (s 0).val = before.length + chunk.length)
    (room : front.length + chunk.length < cap) :
    let t := emitRaw17.run (by omega : 0 < cap) input pos s
    Captured17 (front ++ chunk) pos t ∧ ∀ k : Fin 17, k ≠ 5 → k ≠ 7 → t k = s k := by
  have hpos : 0 < cap := by omega
  obtain ⟨agree, off⟩ := Code.run_place low12C hpos input pos s CounterEmission.emitRaw
  obtain ⟨ok, frame⟩ := CounterEmission.emitRaw_correct_on_append input pos hcap hp (s ∘ low12C)
    front before chunk after tape captured left right room
  refine ⟨?_, fun k hk5 hk7 => ?_⟩
  · unfold Captured17 emitRaw17
    rw [agree]
    exact ok
  · by_cases hlt : k.val < 12
    · let j : Fin 12 := ⟨k.val, hlt⟩
      have hjeq : low12C j = k := Fin.ext rfl
      have hj5 : j ≠ 5 := fun h => hk5 (by rw [← hjeq, h]; rfl)
      have hj7 : j ≠ 7 := fun h => hk7 (by rw [← hjeq, h]; rfl)
      calc
        emitRaw17.run hpos input pos s k = (emitRaw17.run hpos input pos s ∘ low12C) j := by simp [hjeq]
        _ = CounterEmission.emitRaw.run hpos input pos (s ∘ low12C) j := congrFun agree j
        _ = (s ∘ low12C) j := frame j hj5 hj7
        _ = s k := by simp [hjeq]
    · exact off k fun ⟨j, hj⟩ => hlt ((congrArg Fin.val hj) ▸ j.isLt)

def skipTargetStep : Code 17 := unary 0 3

def checkTargetStep : Code 17 :=
  .seq (unary 0 3)
    (.branch (.arith .add (.arith .less (.reg 3) (.reg 14)) (.arith .less (.reg 14) (.reg 3)))
      .skip (.set 15 (.const 1)))

def checkInTs : Code 17 :=
  .seq (.set 0 (.reg 9))
    (.seq (.set 15 (.const 0))
      (.repeat (.reg 4) checkTargetStep))

def countCanonStep : Code 17 :=
  .seq checkInTs (.seq (.branch (.reg 15) (bump 16) .skip) (bump 14))

def emitCanonStep : Code 17 :=
  .seq checkInTs (.seq (.branch (.reg 15) (emitVal17 (.reg 14)) .skip) (bump 14))

def emitCanonicalFanoutBody : Code 17 :=
  .seq (unary 0 2)
    (.seq (unary 0 4)
      (.seq (.set 9 (.reg 0))
        (.seq (.repeat (.reg 4) skipTargetStep)
          (.seq (.set 11 (.reg 0))
            (.seq (.set 16 (.const 0))
              (.seq (.set 14 (.const 0))
                (.seq (.repeat (.reg 12) countCanonStep)
                  (.seq (emitConst17 4)
                    (.seq (emitVal17 (.reg 2))
                      (.seq (emitVal17 (.reg 16))
                        (.seq (.set 14 (.const 0))
                          (.seq (.repeat (.reg 12) emitCanonStep)
                            (.set 0 (.reg 11))))))))))))))

def emitCanonicalGate : Code 17 :=
  .seq (.set 8 (.reg 0))
    (.seq (unary 0 1)
      (.branch (.arith .less (.reg 1) (.const 4))
        (.seq (.set 0 (.reg 8)) (.seq scanGate17 emitRaw17))
        emitCanonicalFanoutBody))

def emitCanonicalClock : Code 17 :=
  .seq (unary 0 6)
    (.seq (emitVal17 (.reg 6))
      (.repeat (.reg 6) emitCanonicalGate))

def emitCanonicalProgram : Code 17 :=
  .seq (unary 0 12)
    (.seq (unary 0 13)
      (.seq (emitVal17 (.reg 12))
        (.seq (emitVal17 (.reg 13))
          (.repeat (.reg 13) emitCanonicalClock))))

private theorem skipTargets_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 1 < cap)
    (s : Fin 17 → Fin cap) (ts : List ℕ) (before after : List Bool)
    (tape : input = Input.ofList (before ++ ts.flatMap putNat ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length) :
    let t := (skipTargetStep.run (by omega : 0 < cap) input pos)^[ts.length] s
    (t 0).val = before.length + (ts.flatMap putNat).length ∧
      ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → t k = s k := by
  induction ts generalizing s before with
  | nil => exact ⟨by simpa using start, fun _ _ _ => rfl⟩
  | cons x ts ih =>
    have t1 : input = Input.ofList (before ++ putNat x ++ (ts.flatMap putNat ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨u0, _, ufr⟩ := unary_correct input pos hcap s 0 3 (by decide) before
      (ts.flatMap putNat ++ after) x t1 fits start
    have hu0 : (skipTargetStep.run (by omega) input pos s 0).val =
        (before ++ putNat x).length := by
      rw [List.length_append]
      exact u0
    have t2 : input = Input.ofList ((before ++ putNat x) ++ ts.flatMap putNat ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p0, pfr⟩ := ih (skipTargetStep.run (by omega) input pos s) (before ++ putNat x) t2 hu0
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using p0,
      fun k h0 h3 => (pfr k h0 h3).trans (ufr k h0 h3)⟩

private theorem checkTargets_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 17 → Fin cap) (ts : List ℕ) (before after : List Bool) (v : ℕ) (flag0 : Bool)
    (tape : input = Input.ofList (before ++ ts.flatMap putNat ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (h14 : (s 14).val = v) (h15 : (s 15).val = flag0.toNat) :
    let t := (checkTargetStep.run (by omega : 0 < cap) input pos)^[ts.length] s
    (t 0).val = before.length + (ts.flatMap putNat).length ∧
      (t 15).val = (flag0 || decide (v ∈ ts)).toNat ∧
      ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 15 → t k = s k := by
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  induction ts generalizing s before flag0 with
  | nil =>
    refine ⟨by simpa using start, ?_, fun _ _ _ _ => rfl⟩
    simpa using h15
  | cons x ts ih =>
    have t1 : input = Input.ofList (before ++ putNat x ++ (ts.flatMap putNat ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    let u := (unary 0 3).run hp input pos s
    obtain ⟨u0, u3, ufr⟩ := unary_correct input pos h1 s 0 3 (by decide) before
      (ts.flatMap putNat ++ after) x t1 fits start
    have hu0 : (u 0).val = before.length + (putNat x).length := u0
    have hu3 : (u 3).val = x := u3
    have hufr : ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → u k = s k := ufr
    have hu14 : (u 14).val = v := (congrArg Fin.val (hufr 14 (by decide) (by decide))).trans h14
    have hu15 : (u 15).val = flag0.toNat := (congrArg Fin.val (hufr 15 (by decide) (by decide))).trans h15
    have htest :
        ((Expr.arith .add (.arith .less (.reg 3) (.reg 14))
          (.arith .less (.reg 14) (.reg 3)) : Expr 17).eval hp input pos u).val =
          (decide (x ≠ v)).toNat := by
      simp only [Expr.eval, Arith.eval, hu3, hu14]
      by_cases hxv : x = v
      · subst hxv; simp
      · rcases Nat.lt_or_gt_of_ne hxv with hlt | hgt
        · have hnot : ¬ v < x := Nat.not_lt_of_gt hlt
          simp [hlt, hnot, hxv, Nat.mod_eq_of_lt h1]
        · have hnot : ¬ x < v := Nat.not_lt_of_gt hgt
          simp [hgt, hnot, hxv, Nat.mod_eq_of_lt h1]
    let w := checkTargetStep.run hp input pos s
    have hw_spec : (w 0).val = before.length + (putNat x).length ∧
        (w 15).val = (flag0 || decide (v = x)).toNat ∧
        ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 15 → w k = s k := by
      simp only [w, checkTargetStep, Code.run]
      change let z := if ((Expr.arith .add (.arith .less (.reg 3) (.reg 14))
          (.arith .less (.reg 14) (.reg 3)) : Expr 17).eval hp input pos u).val = 0
        then Function.update u 15 ((Expr.const 1).eval hp input pos u) else u
        (z 0).val = _ ∧ (z 15).val = _ ∧ ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 15 → z k = s k
      rw [htest]
      by_cases hxv : x = v
      · subst hxv
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.toNat_false, ite_true,
          Function.update_of_ne (by decide : (0 : Fin 17) ≠ 15), Function.update_self,
          Expr.eval, Nat.mod_eq_of_lt h1, decide_true, Bool.or_true, Bool.toNat_true]
        exact ⟨hu0, trivial, fun k h0 h3 h15 => (Function.update_of_ne h15 _ _).trans (hufr k h0 h3)⟩
      · have hvx : v ≠ x := Ne.symm hxv
        simp only [hxv, hvx, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true,
          Nat.one_ne_zero, ite_false, decide_false, Bool.or_false]
        exact ⟨hu0, hu15, fun k h0 h3 _ => hufr k h0 h3⟩
    obtain ⟨w0, w15, wfr⟩ := hw_spec
    have t2 : input = Input.ofList ((before ++ putNat x) ++ ts.flatMap putNat ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p0, p15, pfr⟩ := ih w (before ++ putNat x) (flag0 || decide (v = x)) t2
      (by simpa only [List.length_append] using w0)
      ((congrArg Fin.val (wfr 14 (by decide) (by decide) (by decide))).trans h14) w15
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    refine ⟨by simpa only [List.length_append, Nat.add_assoc] using p0, ?_,
      fun k h0 h3 h15 => (pfr k h0 h3 h15).trans (wfr k h0 h3 h15)⟩
    rw [p15]
    congr 1
    cases flag0 <;> by_cases h1' : v = x <;> by_cases h2' : v ∈ ts <;> simp [h1', h2']

private theorem checkInTs_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 17 → Fin cap) (ts : List ℕ) (before after : List Bool) (v : ℕ)
    (tape : input = Input.ofList (before ++ ts.flatMap putNat ++ after))
    (fits : input.length < cap)
    (h4 : (s 4).val = ts.length) (h9 : (s 9).val = before.length) (h14 : (s 14).val = v) :
    let t := checkInTs.run (by omega : 0 < cap) input pos s
    (t 15).val = (decide (v ∈ ts)).toNat ∧
      ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 15 → t k = s k := by
  have hp : 0 < cap := by omega
  let s1 := Function.update s 0 (s 9)
  let s2 := Function.update s1 15 ⟨0, hp⟩
  have hs2_0 : (s2 0).val = before.length := by
    simp only [s2, s1, Function.update_of_ne (by decide : (0 : Fin 17) ≠ 15),
      Function.update_self, h9]
  have hs2_4 : (s2 4).val = ts.length := by
    simp only [s2, s1, Function.update_of_ne (by decide : (4 : Fin 17) ≠ 15),
      Function.update_of_ne (by decide : (4 : Fin 17) ≠ 0), h4]
  have hs2_14 : (s2 14).val = v := by
    simp only [s2, s1, Function.update_of_ne (by decide : (14 : Fin 17) ≠ 15),
      Function.update_of_ne (by decide : (14 : Fin 17) ≠ 0), h14]
  have hs2_15 : (s2 15).val = false.toNat := by simp [s2]
  obtain ⟨_, t15, tfr⟩ := checkTargets_correct input pos hcap s2 ts before after v false
    tape fits hs2_0 hs2_14 hs2_15
  simp only [checkInTs, Code.run, Expr.eval]
  change let t := (checkTargetStep.run hp input pos)^[(s2 4).val] s2
    (t 15).val = _ ∧ ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 15 → t k = s k
  rw [hs2_4]
  refine ⟨by simpa using t15, fun k h0 h3 h15 => ?_⟩
  exact (tfr k h0 h3 h15).trans ((Function.update_of_ne h15 _ _).trans (Function.update_of_ne h0 _ _))

private theorem countCanonLoop_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 17 → Fin cap) (ts : List ℕ) (before after : List Bool) (m : ℕ)
    (tape : input = Input.ofList (before ++ ts.flatMap putNat ++ after))
    (fits : input.length < cap)
    (h4 : (s 4).val = ts.length) (h9 : (s 9).val = before.length)
    (h14 : (s 14).val = 0) (h16 : (s 16).val = 0) (hm : m < cap) :
    let t := (countCanonStep.run (by omega : 0 < cap) input pos)^[m] s
    (t 14).val = m ∧
      (t 16).val = ((List.range m).filter (fun v => decide (v ∈ ts))).length ∧
      ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 14 → k ≠ 15 → k ≠ 16 → t k = s k := by
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  induction m with
  | zero => exact ⟨h14, by simpa using h16, fun _ _ _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨u14, u16, ufr⟩ := ih (by omega)
    let u := (countCanonStep.run hp input pos)^[m] s
    have hu4 : (u 4).val = ts.length :=
      (congrArg Fin.val (ufr 4 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h4
    have hu9 : (u 9).val = before.length :=
      (congrArg Fin.val (ufr 9 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h9
    let a := checkInTs.run hp input pos u
    obtain ⟨a15, afr⟩ := checkInTs_correct input pos hcap u ts before after m tape fits hu4 hu9 u14
    have ha14 : (a 14).val = m := (congrArg Fin.val (afr 14 (by decide) (by decide) (by decide))).trans u14
    have ha16 : (a 16).val = ((List.range m).filter (fun v => decide (v ∈ ts))).length :=
      (congrArg Fin.val (afr 16 (by decide) (by decide) (by decide))).trans u16
    have hcnt_le : ((List.range m).filter (fun v => decide (v ∈ ts))).length ≤ m := by
      exact (List.length_filter_le _ _).trans (by simp)
    rw [Function.iterate_succ_apply']
    simp only [countCanonStep, Code.run]
    change let b := if (a 15).val = 0 then a else (bump 16).run hp input pos a
      let t := (bump 14).run hp input pos b
      (t 14).val = m + 1 ∧
        (t 16).val = ((List.range (m + 1)).filter (fun v => decide (v ∈ ts))).length ∧
        ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 14 → k ≠ 15 → k ≠ 16 → t k = s k
    rw [a15, List.range_succ, List.filter_append]
    by_cases hmem : m ∈ ts
    · simp only [hmem, decide_true, Bool.toNat_true, Nat.one_ne_zero, ite_false,
        bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt h1,
        Function.update_self, Function.update_of_ne (by decide : (14 : Fin 17) ≠ 16),
        Function.update_of_ne (by decide : (16 : Fin 17) ≠ 14),
        ha14, ha16, List.filter_cons, ite_true, List.filter_nil, List.length_append,
        List.length_singleton]
      refine ⟨Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega), fun k h0 h3 h14k h15 h16k => ?_⟩
      exact (Function.update_of_ne h14k _ _).trans
        ((Function.update_of_ne h16k _ _).trans ((afr k h0 h3 h15).trans (ufr k h0 h3 h14k h15 h16k)))
    · simp only [hmem, decide_false, Bool.toNat_false, ite_true,
        bump, Code.run, Expr.eval, Arith.eval, Nat.mod_eq_of_lt h1,
        Function.update_self, Function.update_of_ne (by decide : (16 : Fin 17) ≠ 14),
        ha14, ha16, List.filter_cons, Bool.false_eq_true, ite_false, List.filter_nil,
        List.append_nil]
      refine ⟨Nat.mod_eq_of_lt hm, trivial, fun k h0 h3 h14k h15 h16k => ?_⟩
      exact (Function.update_of_ne h14k _ _).trans ((afr k h0 h3 h15).trans (ufr k h0 h3 h14k h15 h16k))

private theorem captured17_congr {cap : ℕ} {front : List Bool} {pos : ℕ}
    {s t : Fin 17 → Fin cap} (h : Captured17 front pos s) (h5 : t 5 = s 5) (h7 : t 7 = s 7) :
    Captured17 front pos t := by
  obtain ⟨hc5, hc7⟩ := h
  refine ⟨?_, ?_⟩
  · change (t 5).val = front.length
    rw [h5]; exact hc5
  · intro hlt
    change (t 7).val = ((Input.ofList front).read pos).toNat
    rw [h7]; exact hc7 hlt

private theorem emitCanonLoop_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 17 → Fin cap) (ts : List ℕ) (before after out : List Bool) (m : ℕ)
    (tape : input = Input.ofList (before ++ ts.flatMap putNat ++ after))
    (fits : input.length < cap)
    (h4 : (s 4).val = ts.length) (h9 : (s 9).val = before.length)
    (h14 : (s 14).val = 0) (hm : m < cap)
    (captured : Captured17 out pos s)
    (room : (out ++ ((List.range m).filter (fun v => decide (v ∈ ts))).flatMap putNat).length < cap) :
    let t := (emitCanonStep.run (by omega : 0 < cap) input pos)^[m] s
    (t 14).val = m ∧
      Captured17 (out ++ ((List.range m).filter (fun v => decide (v ∈ ts))).flatMap putNat) pos t ∧
      ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → k ≠ 14 → k ≠ 15 → t k = s k := by
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  induction m with
  | zero => exact ⟨h14, by simpa using captured, fun _ _ _ _ _ _ _ _ => rfl⟩
  | succ m ih =>
    have hstep_split :
        ((List.range (m + 1)).filter (fun v => decide (v ∈ ts))).flatMap putNat =
          ((List.range m).filter (fun v => decide (v ∈ ts))).flatMap putNat ++
            if m ∈ ts then putNat m else [] := by
      rw [List.range_succ, List.filter_append, List.flatMap_append]
      by_cases hmem : m ∈ ts <;> simp [hmem]
    rw [hstep_split] at room ⊢
    obtain ⟨u14, ucap, ufr⟩ := ih (by omega) (by simp only [List.length_append] at room ⊢; omega)
    let u := (emitCanonStep.run hp input pos)^[m] s
    let outM := out ++ ((List.range m).filter (fun v => decide (v ∈ ts))).flatMap putNat
    have hucap : Captured17 outM pos u := ucap
    have hu4 : (u 4).val = ts.length :=
      (congrArg Fin.val (ufr 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h4
    have hu9 : (u 9).val = before.length :=
      (congrArg Fin.val (ufr 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans h9
    let a := checkInTs.run hp input pos u
    obtain ⟨a15, afr⟩ := checkInTs_correct input pos hcap u ts before after m tape fits hu4 hu9 u14
    have ha14 : (a 14).val = m := (congrArg Fin.val (afr 14 (by decide) (by decide) (by decide))).trans u14
    have ha_cap : Captured17 outM pos a :=
      captured17_congr hucap (afr 5 (by decide) (by decide) (by decide))
        (afr 7 (by decide) (by decide) (by decide))
    rw [Function.iterate_succ_apply']
    simp only [emitCanonStep, Code.run]
    change let b := if (a 15).val = 0 then a else (emitVal17 (.reg 14)).run hp input pos a
      let t := (bump 14).run hp input pos b
      (t 14).val = m + 1 ∧
        Captured17 (out ++ (((List.range m).filter (fun v => decide (v ∈ ts))).flatMap putNat ++
          if m ∈ ts then putNat m else [])) pos t ∧
        ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → k ≠ 14 → k ≠ 15 → t k = s k
    rw [a15]
    by_cases hmem : m ∈ ts
    · simp only [hmem, decide_true, Bool.toNat_true, Nat.one_ne_zero, ite_false, ite_true] at room ⊢
      let b := (emitVal17 (.reg 14)).run hp input pos a
      obtain ⟨bcap, bfr⟩ := emitVal17_correct input pos h1 posFit a (.reg 14) outM m ha_cap ha14
        (by simp only [outM, List.length_append] at room ⊢; omega)
      have hbcap : Captured17 (outM ++ putNat m) pos b := bcap
      have hb14 : (b 14).val = m := (congrArg Fin.val (bfr 14 (by decide) (by decide) (by decide))).trans ha14
      refine ⟨?_, ?_, fun k h0 h3 h5 h7 h10 h14k h15 => ?_⟩
      · change ((bump 14).run hp input pos b 14).val = m + 1
        simp only [bump, Code.run, Expr.eval, Arith.eval, Function.update_self, hb14,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hm]
      · rw [← List.append_assoc]
        exact captured17_congr hbcap (Function.update_of_ne (by decide) _ _)
          (Function.update_of_ne (by decide) _ _)
      · exact (Function.update_of_ne h14k _ _).trans
          ((bfr k h5 h7 h10).trans ((afr k h0 h3 h15).trans (ufr k h0 h3 h5 h7 h10 h14k h15)))
    · simp only [hmem, decide_false, Bool.toNat_false, ite_true, ite_false, List.append_nil]
      refine ⟨?_, ?_, fun k h0 h3 h5 h7 h10 h14k h15 => ?_⟩
      · simp only [bump, Code.run, Expr.eval, Arith.eval, Function.update_self, ha14,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hm]
      · exact captured17_congr ha_cap (Function.update_of_ne (by decide) _ _)
          (Function.update_of_ne (by decide) _ _)
      · exact (Function.update_of_ne h14k _ _).trans
          ((afr k h0 h3 h15).trans (ufr k h0 h3 h5 h7 h10 h14k h15))

private theorem emitCanonicalGate_nonFanout {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 17 → Fin cap) (g : GateCode) (before after out : List Bool) (w : ℕ)
    (htag_lt : opcode g < 4)
    (hcan : canonicalizeGate w g = g)
    (hput_head : ∃ tail, putGate g = putNat (opcode g) ++ tail)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (captured : Captured17 out pos s)
    (room : (out ++ putGate (canonicalizeGate w g)).length < cap) :
    let t := emitCanonicalGate.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      Captured17 (out ++ putGate (canonicalizeGate w g)) pos t ∧
      t 6 = s 6 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  rw [hcan] at room ⊢
  let a := Function.update s 8 (s 0)
  have ha0 : (a 0).val = before.length := by simpa [a] using start
  have ha8 : (a 8).val = before.length := by simpa [a] using start
  have ha_cap : Captured17 out pos a :=
    captured17_congr captured (Function.update_of_ne (by decide) _ _)
      (Function.update_of_ne (by decide) _ _)
  have ha6 : a 6 = s 6 := Function.update_of_ne (by decide) _ _
  have ha12 : a 12 = s 12 := Function.update_of_ne (by decide) _ _
  have ha13 : a 13 = s 13 := Function.update_of_ne (by decide) _ _
  obtain ⟨tail, htail⟩ := hput_head
  have htape1 : input = Input.ofList (before ++ putNat (opcode g) ++ (tail ++ after)) := by
    simpa only [htail, List.append_assoc] using tape
  let b := (unary 0 1).run hp input pos a
  obtain ⟨_, b1, bfr⟩ := unary_correct input pos h1 a 0 1 (by decide) before (tail ++ after)
    (opcode g) htape1 fits ha0
  have hb1 : (b 1).val = opcode g := b1
  have hbfr : ∀ k : Fin 17, k ≠ 0 → k ≠ 1 → b k = a k := bfr
  have hcond : ((Expr.arith .less (.reg 1) (.const 4) : Expr 17).eval hp input pos b).val = 1 := by
    simp [Expr.eval, Arith.eval, hb1, htag_lt, Nat.mod_eq_of_lt hcap, Nat.mod_eq_of_lt h1]
  let c0 := Function.update b 0 (b 8)
  have hc0_0 : (c0 0).val = before.length := by
    simp only [c0, Function.update_self]
    exact (congrArg Fin.val (hbfr 8 (by decide) (by decide))).trans ha8
  have hc0_8 : (c0 8).val = before.length := by
    simp only [c0, Function.update_of_ne (by decide : (8 : Fin 17) ≠ 0)]
    exact (congrArg Fin.val (hbfr 8 (by decide) (by decide))).trans ha8
  have hc0_cap : Captured17 out pos c0 :=
    captured17_congr ha_cap
      ((Function.update_of_ne (by decide) _ _).trans (hbfr 5 (by decide) (by decide)))
      ((Function.update_of_ne (by decide) _ _).trans (hbfr 7 (by decide) (by decide)))
  let d := scanGate17.run hp input pos c0
  obtain ⟨d0, _, _, dfr⟩ := scanGate17_correct input pos hcap c0 g before after tape fits hc0_0
  have hd0 : (d 0).val = before.length + (putGate g).length := d0
  have hdfr : ∀ j : Fin 17, 5 ≤ j.val → d j = c0 j := dfr
  have hd8 : (d 8).val = before.length := (congrArg Fin.val (hdfr 8 (by decide))).trans hc0_8
  have hd_cap : Captured17 out pos d :=
    captured17_congr hc0_cap (hdfr 5 (by decide)) (hdfr 7 (by decide))
  obtain ⟨ecap, efr⟩ := emitRaw17_correct_on_append input pos h1 posFit d out before (putGate g) after
    tape hd_cap hd8 hd0 (by simpa only [List.length_append] using room)
  simp only [emitCanonicalGate, Code.run]
  change let z := if ((Expr.arith .less (.reg 1) (.const 4) : Expr 17).eval hp input pos b).val = 0
      then emitCanonicalFanoutBody.run hp input pos b
      else emitRaw17.run hp input pos d
    (z 0).val = _ ∧ Captured17 _ pos z ∧ z 6 = s 6 ∧ z 12 = s 12 ∧ z 13 = s 13
  rw [hcond]
  simp only [Nat.one_ne_zero, ite_false]
  refine ⟨(congrArg Fin.val (efr 0 (by decide) (by decide))).trans hd0, ecap, ?_, ?_, ?_⟩
  · exact (efr 6 (by decide) (by decide)).trans ((hdfr 6 (by decide)).trans
      ((Function.update_of_ne (by decide) _ _).trans ((hbfr 6 (by decide) (by decide)).trans ha6)))
  · exact (efr 12 (by decide) (by decide)).trans ((hdfr 12 (by decide)).trans
      ((Function.update_of_ne (by decide) _ _).trans ((hbfr 12 (by decide) (by decide)).trans ha12)))
  · exact (efr 13 (by decide) (by decide)).trans ((hdfr 13 (by decide)).trans
      ((Function.update_of_ne (by decide) _ _).trans ((hbfr 13 (by decide) (by decide)).trans ha13)))

private theorem emitCanonicalGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 17 → Fin cap) (g : GateCode) (before after out : List Bool) (w : ℕ)
    (tape : input = Input.ofList (before ++ putGate g ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hw : (s 12).val = w) (hwlt : w < cap)
    (captured : Captured17 out pos s)
    (room : (out ++ putGate (canonicalizeGate w g)).length < cap) :
    let t := emitCanonicalGate.run (by omega : 0 < cap) input pos s
    (t 0).val = before.length + (putGate g).length ∧
      Captured17 (out ++ putGate (canonicalizeGate w g)) pos t ∧
      t 6 = s 6 ∧ t 12 = s 12 ∧ t 13 = s 13 := by
  cases g with
  | H q =>
    exact emitCanonicalGate_nonFanout input pos hcap posFit s (.H q) before after out w
      (by simp [opcode]) rfl ⟨putNat q, rfl⟩ tape fits start captured room
  | S q =>
    exact emitCanonicalGate_nonFanout input pos hcap posFit s (.S q) before after out w
      (by simp [opcode]) rfl ⟨putNat q, rfl⟩ tape fits start captured room
  | T q =>
    exact emitCanonicalGate_nonFanout input pos hcap posFit s (.T q) before after out w
      (by simp [opcode]) rfl ⟨putNat q, rfl⟩ tape fits start captured room
  | cnot c t =>
    exact emitCanonicalGate_nonFanout input pos hcap posFit s (.cnot c t) before after out w
      (by simp [opcode]) rfl ⟨putNat c ++ putNat t, by simp [putGate, opcode, List.append_assoc]⟩
      tape fits start captured room
  | fanout ctrl ts =>
    have hp : 0 < cap := by omega
    have h1 : 1 < cap := by omega
    let a := Function.update s 8 (s 0)
    have ha0 : (a 0).val = before.length := by simpa [a] using start
    have ha_cap : Captured17 out pos a :=
      captured17_congr captured (Function.update_of_ne (by decide) _ _)
        (Function.update_of_ne (by decide) _ _)
    have ha6 : a 6 = s 6 := Function.update_of_ne (by decide) _ _
    have ha12 : a 12 = s 12 := Function.update_of_ne (by decide) _ _
    have ha13 : a 13 = s 13 := Function.update_of_ne (by decide) _ _
    have hput : putGate (.fanout ctrl ts) =
        putNat 4 ++ putNat ctrl ++ putNat ts.length ++ ts.flatMap putNat := by
      simp [putGate, putList, List.append_assoc]
    have ht1 : input = Input.ofList (before ++ putNat 4 ++
        (putNat ctrl ++ putNat ts.length ++ ts.flatMap putNat ++ after)) := by
      simpa only [hput, List.append_assoc] using tape
    let b := (unary 0 1).run hp input pos a
    obtain ⟨b0, b1, bfr⟩ := unary_correct input pos h1 a 0 1 (by decide) before _ 4 ht1 fits ha0
    have hb0 : (b 0).val = before.length + (putNat 4).length := b0
    have hb1 : (b 1).val = 4 := b1
    have hbfr : ∀ k : Fin 17, k ≠ 0 → k ≠ 1 → b k = a k := bfr
    have hcond : ((Expr.arith .less (.reg 1) (.const 4) : Expr 17).eval hp input pos b).val = 0 := by
      simp [Expr.eval, Arith.eval, hb1, Nat.mod_eq_of_lt hcap]
    have ht2 : input = Input.ofList ((before ++ putNat 4) ++ putNat ctrl ++
        (putNat ts.length ++ ts.flatMap putNat ++ after)) := by
      simpa only [hput, List.append_assoc] using tape
    let u1 := (unary 0 2).run hp input pos b
    obtain ⟨u1_0, u1_2, u1_fr⟩ := unary_correct input pos h1 b 0 2 (by decide) (before ++ putNat 4) _
      ctrl ht2 fits (by simpa only [List.length_append] using hb0)
    have hu1_0 : (u1 0).val = (before ++ putNat 4).length + (putNat ctrl).length := u1_0
    have hu1_2 : (u1 2).val = ctrl := u1_2
    have hu1_fr : ∀ k : Fin 17, k ≠ 0 → k ≠ 2 → u1 k = b k := u1_fr
    have ht3 : input = Input.ofList ((before ++ putNat 4 ++ putNat ctrl) ++ putNat ts.length ++
        (ts.flatMap putNat ++ after)) := by
      simpa only [hput, List.append_assoc] using tape
    let u2 := (unary 0 4).run hp input pos u1
    obtain ⟨u2_0, u2_4, u2_fr⟩ := unary_correct input pos h1 u1 0 4 (by decide)
      (before ++ putNat 4 ++ putNat ctrl) _ ts.length ht3 fits
      (by simpa only [List.length_append, Nat.add_assoc] using hu1_0)
    have hu2_0 : (u2 0).val = (before ++ putNat 4 ++ putNat ctrl).length + (putNat ts.length).length := u2_0
    have hu2_4 : (u2 4).val = ts.length := u2_4
    have hu2_fr : ∀ k : Fin 17, k ≠ 0 → k ≠ 4 → u2 k = u1 k := u2_fr
    let tsPre := before ++ putNat 4 ++ putNat ctrl ++ putNat ts.length
    have ht4 : input = Input.ofList (tsPre ++ ts.flatMap putNat ++ after) := by
      simpa only [tsPre, hput, List.append_assoc] using tape
    let u3 := Function.update u2 9 (u2 0)
    have hu3_0 : (u3 0).val = tsPre.length := by
      simp only [u3, Function.update_of_ne (by decide : (0 : Fin 17) ≠ 9), tsPre, List.length_append,
        Nat.add_assoc] at hu2_0 ⊢
      exact hu2_0
    have hu3_4 : (u3 4).val = ts.length := by
      simp only [u3, Function.update_of_ne (by decide : (4 : Fin 17) ≠ 9), hu2_4]
    have hu3_9 : (u3 9).val = tsPre.length := by
      simp only [u3, Function.update_self, tsPre, List.length_append, Nat.add_assoc] at hu2_0 ⊢
      exact hu2_0
    let u4 := (skipTargetStep.run hp input pos)^[(u3 4).val] u3
    have hu4_eq : u4 = (skipTargetStep.run hp input pos)^[ts.length] u3 := by
      simp only [u4, hu3_4]
    obtain ⟨u4_0, u4_fr⟩ := skipTargets_correct input pos h1 u3 ts tsPre after ht4 fits hu3_0
    have hu4_0 : (u4 0).val = tsPre.length + (ts.flatMap putNat).length := by
      rw [hu4_eq]; exact u4_0
    have hu4_fr : ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → u4 k = u3 k := by
      intro k h0 h3; rw [hu4_eq]; exact u4_fr k h0 h3
    let u5 := Function.update u4 11 (u4 0)
    have hu5_11 : (u5 11).val = before.length + (putGate (.fanout ctrl ts)).length := by
      simp only [u5, Function.update_self, hu4_0, tsPre, hput, List.length_append, Nat.add_assoc]
    let u6 := Function.update (Function.update u5 16 ⟨0, hp⟩) 14 ⟨0, hp⟩
    have hu6_from_a (k : Fin 17) (hk : k ∈ ({5, 6, 7, 12, 13} : Finset (Fin 17))) : u6 k = a k := by
      fin_cases k <;> simp at hk <;>
        exact (Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans
              ((hu4_fr _ (by decide) (by decide)).trans
                ((Function.update_of_ne (by decide) _ _).trans
                  ((hu2_fr _ (by decide) (by decide)).trans
                    ((hu1_fr _ (by decide) (by decide)).trans
                      (hbfr _ (by decide) (by decide))))))))
    have hu6_2 : (u6 2).val = ctrl := by
      have : u6 2 = u1 2 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans
              ((hu4_fr 2 (by decide) (by decide)).trans
                ((Function.update_of_ne (by decide) _ _).trans
                  (hu2_fr 2 (by decide) (by decide))))))
      rw [this, hu1_2]
    have hu6_4 : (u6 4).val = ts.length := by
      have : u6 4 = u3 4 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans (hu4_fr 4 (by decide) (by decide))))
      rw [this, hu3_4]
    have hu6_9 : (u6 9).val = tsPre.length := by
      have : u6 9 = u3 9 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans (hu4_fr 9 (by decide) (by decide))))
      rw [this, hu3_9]
    have hu6_11 : (u6 11).val = before.length + (putGate (.fanout ctrl ts)).length := by
      simp [u6, Function.update_of_ne, hu5_11]
    have hu6_12 : (u6 12).val = w := by
      rw [hu6_from_a 12 (by decide), ha12, hw]
    let u7 := (countCanonStep.run hp input pos)^[(u6 12).val] u6
    have hu7_eq : u7 = (countCanonStep.run hp input pos)^[w] u6 := by
      simp only [u7, hu6_12]
    obtain ⟨_, u7_16, u7_fr⟩ := countCanonLoop_correct input pos hcap u6 ts tsPre after w ht4 fits
      hu6_4 hu6_9 (by simp [u6]) (by simp [u6]) hwlt
    let canonTs := (List.range w).filter (fun v => decide (v ∈ ts))
    have hu7_16 : (u7 16).val = canonTs.length := by rw [hu7_eq]; exact u7_16
    have hu7_fr : ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 14 → k ≠ 15 → k ≠ 16 → u7 k = u6 k := by
      intro k h0 h3 h14k h15 h16k; rw [hu7_eq]; exact u7_fr k h0 h3 h14k h15 h16k
    have hcanonPut : putGate (canonicalizeGate w (.fanout ctrl ts)) =
        putNat 4 ++ putNat ctrl ++ putNat canonTs.length ++ canonTs.flatMap putNat := by
      simp [canonicalizeGate, canonTs, putGate, putList, List.append_assoc]
    rw [hcanonPut] at room ⊢
    simp only [List.length_append] at room
    have hu7_cap : Captured17 out pos u7 :=
      captured17_congr ha_cap
        ((hu7_fr 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu6_from_a 5 (by decide)))
        ((hu7_fr 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu6_from_a 7 (by decide)))
    let u8 := (emitConst17 4).run hp input pos u7
    obtain ⟨u8_cap, u8_fr⟩ := emitVal17_correct input pos h1 posFit u7 (.const 4) out 4 hu7_cap
      (Nat.mod_eq_of_lt hcap) (by omega)
    let u9 := (emitVal17 (.reg 2)).run hp input pos u8
    have hu8_2 : (u8 2).val = ctrl :=
      (congrArg Fin.val ((u8_fr 2 (by decide) (by decide) (by decide)).trans
        (hu7_fr 2 (by decide) (by decide) (by decide) (by decide) (by decide)))).trans hu6_2
    obtain ⟨u9_cap, u9_fr⟩ := emitVal17_correct input pos h1 posFit u8 (.reg 2) (out ++ putNat 4) ctrl
      u8_cap hu8_2 (by simp only [List.length_append]; omega)
    let u10 := (emitVal17 (.reg 16)).run hp input pos u9
    have hu9_16 : (u9 16).val = canonTs.length :=
      (congrArg Fin.val ((u9_fr 16 (by decide) (by decide) (by decide)).trans
        (u8_fr 16 (by decide) (by decide) (by decide)))).trans hu7_16
    obtain ⟨u10_cap, u10_fr⟩ := emitVal17_correct input pos h1 posFit u9 (.reg 16)
      (out ++ putNat 4 ++ putNat ctrl) canonTs.length u9_cap hu9_16
      (by simp only [List.length_append]; omega)
    let u11 := Function.update u10 14 ⟨0, hp⟩
    have hu11_4 : (u11 4).val = ts.length := by
      have : u11 4 = u6 4 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((u10_fr 4 (by decide) (by decide) (by decide)).trans
            ((u9_fr 4 (by decide) (by decide) (by decide)).trans
              ((u8_fr 4 (by decide) (by decide) (by decide)).trans
                (hu7_fr 4 (by decide) (by decide) (by decide) (by decide) (by decide)))))
      rw [this, hu6_4]
    have hu11_9 : (u11 9).val = tsPre.length := by
      have : u11 9 = u6 9 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((u10_fr 9 (by decide) (by decide) (by decide)).trans
            ((u9_fr 9 (by decide) (by decide) (by decide)).trans
              ((u8_fr 9 (by decide) (by decide) (by decide)).trans
                (hu7_fr 9 (by decide) (by decide) (by decide) (by decide) (by decide)))))
      rw [this, hu6_9]
    have hu11_12 : (u11 12).val = w := by
      have : u11 12 = u6 12 :=
        (Function.update_of_ne (by decide) _ _).trans
          ((u10_fr 12 (by decide) (by decide) (by decide)).trans
            ((u9_fr 12 (by decide) (by decide) (by decide)).trans
              ((u8_fr 12 (by decide) (by decide) (by decide)).trans
                (hu7_fr 12 (by decide) (by decide) (by decide) (by decide) (by decide)))))
      rw [this, hu6_12]
    have hu11_cap : Captured17 (out ++ putNat 4 ++ putNat ctrl ++ putNat canonTs.length) pos u11 :=
      captured17_congr u10_cap (Function.update_of_ne (by decide) _ _)
        (Function.update_of_ne (by decide) _ _)
    let u12 := (emitCanonStep.run hp input pos)^[(u11 12).val] u11
    have hu12_eq : u12 = (emitCanonStep.run hp input pos)^[w] u11 := by
      simp only [u12, hu11_12]
    obtain ⟨_, u12_cap, u12_fr⟩ := emitCanonLoop_correct input pos hcap posFit u11 ts tsPre after
      (out ++ putNat 4 ++ putNat ctrl ++ putNat canonTs.length) w ht4 fits hu11_4 hu11_9
      (by simp [u11]) hwlt hu11_cap (by simp only [canonTs, List.length_append] at room ⊢; omega)
    have hu12_cap : Captured17
        (out ++ putNat 4 ++ putNat ctrl ++ putNat canonTs.length ++ canonTs.flatMap putNat) pos u12 := by
      rw [hu12_eq]; exact u12_cap
    have hu12_fr : ∀ k : Fin 17, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 7 → k ≠ 10 → k ≠ 14 → k ≠ 15 →
        u12 k = u11 k := by
      intro k h0 h3 h5 h7 h10 h14k h15; rw [hu12_eq]; exact u12_fr k h0 h3 h5 h7 h10 h14k h15
    have hu12_keep (k : Fin 17) (hk : k ∈ ({6, 11, 12, 13} : Finset (Fin 17))) : u12 k = u6 k := by
      fin_cases k <;> simp at hk <;>
        exact (hu12_fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((Function.update_of_ne (by decide) _ _).trans
            ((u10_fr _ (by decide) (by decide) (by decide)).trans
              ((u9_fr _ (by decide) (by decide) (by decide)).trans
                ((u8_fr _ (by decide) (by decide) (by decide)).trans
                  (hu7_fr _ (by decide) (by decide) (by decide) (by decide) (by decide))))))
    simp only [emitCanonicalGate, Code.run]
    change let z := if ((Expr.arith .less (.reg 1) (.const 4) : Expr 17).eval hp input pos b).val = 0
        then Function.update u12 0 (u12 11)
        else emitRaw17.run hp input pos (scanGate17.run hp input pos (Function.update b 0 (b 8)))
      (z 0).val = _ ∧ Captured17 _ pos z ∧ z 6 = s 6 ∧ z 12 = s 12 ∧ z 13 = s 13
    rw [hcond]
    simp only [ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_self, hu12_keep 11 (by decide), hu6_11]
    · have hcat : out ++ putNat 4 ++ putNat ctrl ++ putNat canonTs.length ++ canonTs.flatMap putNat =
          out ++ (putNat 4 ++ putNat ctrl ++ putNat canonTs.length ++ canonTs.flatMap putNat) := by
        simp [List.append_assoc]
      rw [← hcat]
      exact captured17_congr hu12_cap (Function.update_of_ne (by decide) _ _)
        (Function.update_of_ne (by decide) _ _)
    · exact (Function.update_of_ne (by decide) _ _).trans
        ((hu12_keep 6 (by decide)).trans ((hu6_from_a 6 (by decide)).trans ha6))
    · exact (Function.update_of_ne (by decide) _ _).trans
        ((hu12_keep 12 (by decide)).trans ((hu6_from_a 12 (by decide)).trans ha12))
    · exact (Function.update_of_ne (by decide) _ _).trans
        ((hu12_keep 13 (by decide)).trans ((hu6_from_a 13 (by decide)).trans ha13))

private theorem emitCanonicalGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 17 → Fin cap) (gs : List GateCode)
    (before after out : List Bool) (w : ℕ)
    (tape : input = Input.ofList (before ++ gs.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hw : (s 12).val = w) (hwlt : w < cap)
    (captured : Captured17 out pos s)
    (room : (out ++ (gs.map (canonicalizeGate w)).flatMap putGate).length < cap) :
    let t := (emitCanonicalGate.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = before.length + (gs.flatMap putGate).length ∧
      Captured17 (out ++ (gs.map (canonicalizeGate w)).flatMap putGate) pos t ∧
      t 12 = s 12 ∧ t 13 = s 13 := by
  induction gs generalizing s before out with
  | nil => exact ⟨by simpa using start, by simpa using captured, rfl, rfl⟩
  | cons g gs ih =>
    have gtape : input = Input.ofList (before ++ putGate g ++ (gs.flatMap putGate ++ after)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    have hsplit : ((g :: gs).map (canonicalizeGate w)).flatMap putGate =
        putGate (canonicalizeGate w g) ++ (gs.map (canonicalizeGate w)).flatMap putGate := by
      simp
    rw [hsplit] at room ⊢
    obtain ⟨u0, ucap, _, u12, u13⟩ := emitCanonicalGate_correct input pos hcap posFit s g before _ out w
      gtape fits start hw hwlt captured (by simp only [List.length_append] at room ⊢; omega)
    let u := emitCanonicalGate.run (by omega) input pos s
    have rtape : input = Input.ofList ((before ++ putGate g) ++ gs.flatMap putGate ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p0, pcap, p12, p13⟩ := ih u (before ++ putGate g) (out ++ putGate (canonicalizeGate w g))
      rtape (by simpa only [List.length_append] using u0)
      ((congrArg Fin.val u12).trans hw) ucap (by simpa only [List.append_assoc] using room)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    exact ⟨by simpa only [List.length_append, Nat.add_assoc] using p0,
      by simpa only [List.append_assoc] using pcap, p12.trans u12, p13.trans u13⟩

private theorem emitCanonicalClocks_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (posFit : pos < cap) (s : Fin 17 → Fin cap) (rows : List (List GateCode))
    (before after out : List Bool) (w : ℕ)
    (tape : input = Input.ofList (before ++ rows.flatMap (putList putGate) ++ after))
    (fits : input.length < cap) (start : (s 0).val = before.length)
    (hw : (s 12).val = w) (hwlt : w < cap)
    (captured : Captured17 out pos s)
    (room : (out ++ (rows.map (List.map (canonicalizeGate w))).flatMap (putList putGate)).length < cap) :
    let t := (emitCanonicalClock.run (by omega : 0 < cap) input pos)^[rows.length] s
    (t 0).val = before.length + (rows.flatMap (putList putGate)).length ∧
      Captured17 (out ++ (rows.map (List.map (canonicalizeGate w))).flatMap (putList putGate)) pos t ∧
      t 12 = s 12 ∧ t 13 = s 13 := by
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  induction rows generalizing s before out with
  | nil => exact ⟨by simpa using start, by simpa using captured, rfl, rfl⟩
  | cons gs rows ih =>
    have hsplit_out :
        ((gs :: rows).map (List.map (canonicalizeGate w))).flatMap (putList putGate) =
          putNat gs.length ++ (gs.map (canonicalizeGate w)).flatMap putGate ++
            (rows.map (List.map (canonicalizeGate w))).flatMap (putList putGate) := by
      simp [putList, List.append_assoc]
    rw [hsplit_out] at room ⊢
    have ht1 : input = Input.ofList (before ++ putNat gs.length ++
        (gs.flatMap putGate ++ rows.flatMap (putList putGate) ++ after)) := by
      simpa only [List.flatMap_cons, putList, List.append_assoc] using tape
    let u1 := (unary 0 6).run hp input pos s
    obtain ⟨u1_0, u1_6, u1_fr⟩ := unary_correct input pos h1 s 0 6 (by decide) before _ gs.length
      ht1 fits start
    have hu1_cap : Captured17 out pos u1 := by
      obtain ⟨h5, h7⟩ := captured
      have r5 : u1 5 = s 5 := u1_fr 5 (by decide) (by decide)
      have r7 : u1 7 = s 7 := u1_fr 7 (by decide) (by decide)
      exact ⟨by simpa [low12C, r5] using h5, by simpa [low12C, r7] using h7⟩
    let u2 := (emitVal17 (.reg 6)).run hp input pos u1
    obtain ⟨u2_cap, u2_fr⟩ := emitVal17_correct input pos h1 posFit u1 (.reg 6) out gs.length
      hu1_cap u1_6 (by simp only [List.length_append] at room ⊢; omega)
    have hu2_0 : (u2 0).val = (before ++ putNat gs.length).length := by
      rw [congrArg Fin.val (u2_fr 0 (by decide) (by decide) (by decide)), List.length_append]
      exact u1_0
    have hu2_6 : (u2 6).val = gs.length :=
      (congrArg Fin.val (u2_fr 6 (by decide) (by decide) (by decide))).trans u1_6
    have hu2_12 : u2 12 = s 12 :=
      (u2_fr 12 (by decide) (by decide) (by decide)).trans (u1_fr 12 (by decide) (by decide))
    have hu2_13 : u2 13 = s 13 :=
      (u2_fr 13 (by decide) (by decide) (by decide)).trans (u1_fr 13 (by decide) (by decide))
    have ht2 : input = Input.ofList ((before ++ putNat gs.length) ++ gs.flatMap putGate ++
        (rows.flatMap (putList putGate) ++ after)) := by
      simpa only [List.flatMap_cons, putList, List.append_assoc] using tape
    obtain ⟨u3_0, u3_cap, u3_12, u3_13⟩ := emitCanonicalGates_correct input pos hcap posFit u2 gs
      (before ++ putNat gs.length) (rows.flatMap (putList putGate) ++ after) (out ++ putNat gs.length)
      w ht2 fits hu2_0 ((congrArg Fin.val hu2_12).trans hw) hwlt u2_cap
      (by simp only [List.length_append] at room ⊢; omega)
    let u3 := emitCanonicalClock.run hp input pos s
    have hu3_eq : u3 = (emitCanonicalGate.run hp input pos)^[gs.length] u2 := by
      simp only [u3, emitCanonicalClock, Code.run, Expr.eval]
      change (emitCanonicalGate.run hp input pos)^[(u2 6).val] u2 = _
      rw [hu2_6]
    have ht3 : input = Input.ofList ((before ++ putList putGate gs) ++
        rows.flatMap (putList putGate) ++ after) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨p0, pcap, p12, p13⟩ := ih u3 (before ++ putList putGate gs)
      (out ++ putNat gs.length ++ (gs.map (canonicalizeGate w)).flatMap putGate) ht3
      (by
        rw [hu3_eq, u3_0]
        simp only [putList, List.length_append, Nat.add_assoc])
      (by rw [hu3_eq, u3_12, hu2_12]; exact hw)
      (by rw [hu3_eq]; exact u3_cap)
      (by simp only [List.length_append] at room ⊢; omega)
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.length_append]
    refine ⟨by simpa only [List.length_append, Nat.add_assoc] using p0, ?_,
      p12.trans (by rw [hu3_eq, u3_12, hu2_12]),
      p13.trans (by rw [hu3_eq, u3_13, hu2_13])⟩
    simpa only [List.append_assoc] using pcap

private theorem emitCanonicalProgram_correct (c : CircuitCode) {p : Program (Fin c.width)}
    (ok : c.decode = some p) (pos : ℕ) (hposFit : pos < (c.bits.length + 2) ^ 4) :
    let input := Input.ofList c.bits
    let cap := (input.length + 2) ^ 4
    let t := emitCanonicalProgram.run (by positivity : 0 < cap) input pos (fun _ => ⟨0, by positivity⟩)
    Captured17 (canonicalizeCode c).bits pos t := by
  let input := Input.ofList c.bits
  let cap := (input.length + 2) ^ 4
  have hcap4 : 4 < cap := by
    have : 2 ^ 4 ≤ (input.length + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hp : 0 < cap := by omega
  have h1 : 1 < cap := by omega
  have hfits : input.length < cap := by
    have : (input.length + 2) ^ 4 =
        input.length ^ 4 + 8 * input.length ^ 3 + 24 * input.length ^ 2 + 32 * input.length + 16 := by ring
    dsimp [cap]; nlinarith [Nat.zero_le (input.length ^ 4)]
  have htotal : (canonicalizeCode c).bits.length < cap := canonicalizeCode_bits_length_lt ok
  have hwlt : c.width < cap := by
    have : c.width < c.bits.length := by
      simp only [CircuitCode.bits, putNat, List.length_append, List.length_replicate,
        List.length_singleton]
      omega
    exact this.trans hfits
  have hbits_eq : (canonicalizeCode c).bits =
      putNat c.width ++ putNat c.clocks.length ++
        (c.clocks.map (List.map (canonicalizeGate c.width))).flatMap (putList putGate) := by
    simp [canonicalizeCode, CircuitCode.bits, putList, List.append_assoc]
  rw [hbits_eq] at htotal ⊢
  simp only [List.length_append] at htotal
  let s : Fin 17 → Fin cap := fun _ => ⟨0, hp⟩
  let a := (unary 0 12).run hp input pos s
  obtain ⟨a0, a12, afr⟩ := unary_correct input pos h1 s 0 12 (by decide) []
    (putList (putList putGate) c.clocks) c.width (by simp [input, CircuitCode.bits]) hfits rfl
  let b := (unary 0 13).run hp input pos a
  have htape2 : input = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by
    simp [input, CircuitCode.bits, putList, List.append_assoc]
  obtain ⟨b0, b13, bfr⟩ := unary_correct input pos h1 a 0 13 (by decide) (putNat c.width)
    (c.clocks.flatMap (putList putGate)) c.clocks.length htape2 hfits (by simpa using a0)
  have hb12 : (b 12).val = c.width := (congrArg Fin.val (bfr 12 (by decide) (by decide))).trans a12
  have hb_cap : Captured17 [] pos b := by
    refine ⟨?_, fun no => (Nat.not_lt_zero _ no).elim⟩
    exact congrArg Fin.val ((bfr 5 (by decide) (by decide)).trans (afr 5 (by decide) (by decide)))
  let w1 := (emitVal17 (.reg 12)).run hp input pos b
  obtain ⟨w1_cap, w1_fr⟩ := emitVal17_correct input pos h1 hposFit b (.reg 12) [] c.width
    hb_cap hb12 (by simp; omega)
  let w2 := (emitVal17 (.reg 13)).run hp input pos w1
  have hw1_13 : (w1 13).val = c.clocks.length :=
    (congrArg Fin.val (w1_fr 13 (by decide) (by decide) (by decide))).trans b13
  obtain ⟨w2_cap, w2_fr⟩ := emitVal17_correct input pos h1 hposFit w1 (.reg 13)
    (putNat c.width) c.clocks.length (by simpa using w1_cap) hw1_13 (by omega)
  have hw2_0 : (w2 0).val = (putNat c.width ++ putNat c.clocks.length).length := by
    rw [congrArg Fin.val ((w2_fr 0 (by decide) (by decide) (by decide)).trans
      (w1_fr 0 (by decide) (by decide) (by decide))), List.length_append]
    exact b0
  have hw2_12 : (w2 12).val = c.width :=
    (congrArg Fin.val ((w2_fr 12 (by decide) (by decide) (by decide)).trans
      (w1_fr 12 (by decide) (by decide) (by decide)))).trans hb12
  have hw2_13 : (w2 13).val = c.clocks.length :=
    (congrArg Fin.val (w2_fr 13 (by decide) (by decide) (by decide))).trans hw1_13
  have htape3 : input = Input.ofList ((putNat c.width ++ putNat c.clocks.length) ++
      c.clocks.flatMap (putList putGate) ++ []) := by
    simp [input, CircuitCode.bits, putList, List.append_assoc]
  obtain ⟨_, w3_cap, _, _⟩ := emitCanonicalClocks_correct input pos hcap4 hposFit w2 c.clocks
    (putNat c.width ++ putNat c.clocks.length) [] (putNat c.width ++ putNat c.clocks.length)
    c.width htape3 hfits hw2_0 hw2_12 hwlt w2_cap (by simp only [List.length_append]; omega)
  simp only [emitCanonicalProgram, Code.run, Expr.eval]
  change Captured17 _ pos ((emitCanonicalClock.run hp input pos)^[(w2 13).val] w2)
  rw [hw2_13]
  exact w3_cap

/-- Length query for `canonicalizeTransducer`. -/
def canonicalizeLength : Query :=
  .counter ⟨16, 3, .seq emitCanonicalProgram (.set 0 (.reg 5))⟩

/-- Bit query for `canonicalizeTransducer`. -/
def canonicalizeBit : Query :=
  .counter ⟨16, 3, .seq emitCanonicalProgram (.set 0 (.reg 7))⟩

/-- Strict-logspace transducer converting any validated circuit stream into its canonical
`CircuitCode.encode` bit representation (sorted deduplicated fanout target lists). -/
def canonicalizeTransducer : Transducer :=
  ⟨canonicalizeLength, canonicalizeBit⟩

theorem canonicalizeTransducer_output_code (c : CircuitCode) {p : Program (Fin c.width)}
    (ok : c.decode = some p) :
    canonicalizeTransducer.output (Input.ofList c.bits) = Input.ofList (CircuitCode.encode p).bits := by
  have heq : canonicalizeCode c = CircuitCode.encode p := canonicalizeCode_eq_encode ok
  have hlen : (canonicalizeTransducer.output (Input.ofList c.bits)).length =
      (Input.ofList (canonicalizeCode c).bits).length :=
    (emitCanonicalProgram_correct c ok 0 (by positivity)).1
  rw [← heq]
  apply Input.eq_of_read hlen
  intro i
  by_cases hi : i < (canonicalizeCode c).bits.length
  · have hi' : i < (canonicalizeTransducer.output (Input.ofList c.bits)).length := by rw [hlen]; exact hi
    rw [Input.read, dite_eq_left hi']
    change (canonicalizeBit.eval (Input.ofList c.bits) i).testBit 0 =
      (Input.ofList (canonicalizeCode c).bits).read i
    have hbit : canonicalizeBit.eval (Input.ofList c.bits) i =
        ((Input.ofList (canonicalizeCode c).bits).read i).toNat :=
      (emitCanonicalProgram_correct c ok i (hi.trans (canonicalizeCode_bits_length_lt ok))).2 hi
    rw [hbit]
    cases (Input.ofList (canonicalizeCode c).bits).read i <;> rfl
  · have hi' : ¬ i < (canonicalizeTransducer.output (Input.ofList c.bits)).length := by rw [hlen]; exact hi
    rw [Input.read, dite_eq_right hi']
    simp [Input.read, Input.ofList, hi]

theorem canonicalizeTransducer_output_accepted {bs : List Bool} {w : ℕ} {p : Program (Fin w)}
    (ok : CircuitCode.read bs = some ⟨w, p⟩) :
    canonicalizeTransducer.output (Input.ofList bs) = Input.ofList (CircuitCode.encode p).bits := by
  cases hp : CircuitCode.parse bs with
  | none => simp [CircuitCode.read, hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read, hp, hd] at ok
    | some q =>
      have heq : (⟨c.width, q⟩ : NumberedProgram) = ⟨w, p⟩ := by
        simpa [CircuitCode.read, hp, hd] using ok
      obtain ⟨hw, hq⟩ := Sigma.mk.inj_iff.mp heq
      subst w
      have hqp : q = p := eq_of_heq hq
      subst hqp
      rw [SerializedCircuitSerial.parse_bytes bs c hp]
      exact canonicalizeTransducer_output_code c hd

/-! ## Section 4: 4-clock driver-flip `X` circuit `[H q, S q, S q, H q]` -/

/-- 4-clock native Pauli-`X` gate `[H q, S q, S q, H q]` on wire `q`. -/
def driverXProg (w : ℕ) (q : Fin w) : Program (Fin w) :=
  [⟨[.H q], by simp⟩, ⟨[.S q], by simp⟩, ⟨[.S q], by simp⟩, ⟨[.H q], by simp⟩]

theorem driverXProg_depth (w : ℕ) (q : Fin w) : depth (driverXProg w q) = 4 := rfl

theorem run_driverXProg (w : ℕ) (q : Fin w) (ψ : Ket (Fin w)) :
    run (driverXProg w q) ψ = fun x => ψ (Function.update x q (!x q)) := by
  funext x
  simp only [driverXProg, run_cons, run_nil, sweep_cons, sweep_nil, Gate.act,
    Function.update_idem, Function.update_self, Slots.H, Slots.phase]
  cases hx : x q
  · simp only [Bool.false_eq_true, ite_false, one_mul, neg_mul, ite_true, Bool.not_false]
    linear_combination
      (2 * ψ (Function.update x q true)) * Slots.scale_sq +
      (Slots.scale * Slots.scale * (ψ (Function.update x q false) - ψ (Function.update x q true))) *
        Complex.I_sq
  · simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, Bool.not_true]
    linear_combination
      (2 * ψ (Function.update x q false)) * Slots.scale_sq -
      (Slots.scale * Slots.scale * (ψ (Function.update x q false) - ψ (Function.update x q true))) *
        Complex.I_sq

private theorem flagInput_eval {n : ℕ} (ψ : Ket (Fin n)) (b : Bool)
    (x : Fin (7 * n + 1) → Bool) :
    flagInput ψ b x =
      if x (drvWire n) = b ∧ (∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → x j = false)
      then ψ (fun q => x (dataWire q))
      else 0 := by
  unfold flagInput cleanPrefix relabel cleanInput tensor NativeBank.basis
  simp only [Function.comp_apply, writePrefixClean_iff]
  have hdrv : (writePrefixLayout (n + 1) (7 * n + 1) (by omega)
      (.inl (finSumFinEquiv (.inr (0 : Fin 1))))) = drvWire n := by
    apply Fin.ext
    simp [writePrefixLayout_left_val, drvWire]
  have hdrvEq :
      (((((x ∘ ⇑(writePrefixLayout (n + 1) (7 * n + 1) (by omega))) ∘ Sum.inl) ∘
        ⇑finSumFinEquiv) ∘ Sum.inr) = fun _ : Fin 1 => b) ↔ x (drvWire n) = b := by
    constructor
    · intro h
      simpa only [Function.comp_apply, hdrv] using congrFun h 0
    · intro h
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simpa only [Function.comp_apply, hdrv] using h
  by_cases hsuf : ∀ a : Fin (7 * n + 1), n + 1 ≤ a.val → x a = false
  · rw [ite_eq_left hsuf]
    by_cases hd : x (drvWire n) = b
    · rw [ite_eq_left (hdrvEq.mpr hd), ite_eq_left ⟨hd, hsuf⟩, mul_one]
      congr 1
    · rw [ite_eq_right (fun h => hd (hdrvEq.mp h)), ite_eq_right (fun h => hd h.1), mul_zero]
  · rw [ite_eq_right hsuf, ite_eq_right (fun h => hsuf h.2)]

theorem run_driverXProg_flagInput {n : ℕ} (ψ : Ket (Fin n)) (b : Bool) :
    run (driverXProg (7 * n + 1) (drvWire n)) (flagInput ψ b) = flagInput ψ (!b) := by
  rw [run_driverXProg]
  funext x
  rw [flagInput_eval, flagInput_eval]
  have hdrv : Function.update x (drvWire n) (!x (drvWire n)) (drvWire n) = !x (drvWire n) :=
    Function.update_self ..
  have hhi (j : Fin (7 * n + 1)) (hj : n + 1 ≤ j.val) :
      Function.update x (drvWire n) (!x (drvWire n)) j = x j := by
    apply Function.update_of_ne
    intro e
    have := congrArg Fin.val e
    simp [drvWire] at this
    omega
  have hdata (q : Fin n) :
      Function.update x (drvWire n) (!x (drvWire n)) (dataWire q) = x (dataWire q) := by
    apply Function.update_of_ne
    intro e
    have := congrArg Fin.val e
    simp [dataWire, drvWire] at this
    omega
  have hbool : ((!x (drvWire n)) = b) ↔ (x (drvWire n) = !b) := by
    cases x (drvWire n) <;> cases b <;> decide
  have hcond :
      (Function.update x (drvWire n) (!x (drvWire n)) (drvWire n) = b ∧
        ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val →
          Function.update x (drvWire n) (!x (drvWire n)) j = false) ↔
      (x (drvWire n) = !b ∧ ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → x j = false) := by
    rw [hdrv, hbool]
    exact and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => by rw [hhi j hj]
  by_cases hc : x (drvWire n) = !b ∧ ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → x j = false
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    congr 1
    funext q
    exact hdata q
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

theorem run_driverXProg_withTranscript {n r : ℕ} (ψ : Ket (Fin n)) (b : Bool) (η : Ket (Fin r)) :
    run (driverXProg ((7 * n + 1) + r) ⟨n, by omega⟩) (withTranscript (flagInput ψ b) η) =
      withTranscript (flagInput ψ (!b)) η := by
  have hcast :
      driverXProg ((7 * n + 1) + r) ⟨n, by omega⟩ =
        (driverXProg (7 * n + 1) (drvWire n)).map
          (Layer.rename (Fin.castLEEmb (Nat.le_add_right (7 * n + 1) r))) := rfl
  rw [hcast, run_withTranscript, run_driverXProg_flagInput]

theorem flagInput_false_eq_cleanPrefix {n : ℕ} (ψ : Ket (Fin n)) :
    flagInput ψ false = cleanPrefix (by omega : n ≤ 7 * n + 1) ψ := by
  funext x
  rw [flagInput_eval]
  unfold cleanPrefix relabel cleanInput
  simp only [Function.comp_apply, writePrefixClean_iff]
  have hiff :
      (x (drvWire n) = false ∧ ∀ j : Fin (7 * n + 1), n + 1 ≤ j.val → x j = false) ↔
      (∀ j : Fin (7 * n + 1), n ≤ j.val → x j = false) := by
    constructor
    · rintro ⟨hd, hhi⟩ j hj
      by_cases heq : j.val = n
      · have hjd : j = drvWire n := Fin.ext heq
        rw [hjd]; exact hd
      · exact hhi j (by omega)
    · intro hall
      exact ⟨hall (drvWire n) (by simp [drvWire]), fun j hj => hall j (by omega)⟩
  by_cases hc : ∀ j : Fin (7 * n + 1), n ≤ j.val → x j = false
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

theorem cleanPrefix_eq_withTranscript_zero {m r : ℕ} (φ : Ket (Fin m)) :
    withTranscript φ (NativeBank.basis fun _ : Fin r => false) =
      cleanPrefix (Nat.le_add_right m r) φ := by
  have h := writePrefixLayout_numbered_clean (Equiv.refl (Fin r)) φ
  have heq : (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin r))).trans finSumFinEquiv =
      finSumFinEquiv := by
    ext x; cases x <;> rfl
  rw [heq] at h
  rw [withTranscript, ← clean_tensor, ← h]

theorem cleanPrefix_eq_withTranscript_flagInput_false {n r : ℕ} (ψ : Ket (Fin n)) :
    withTranscript (flagInput ψ false) (NativeBank.basis fun _ : Fin r => false) =
      cleanPrefix (by omega : n ≤ (7 * n + 1) + r) ψ := by
  rw [cleanPrefix_eq_withTranscript_zero, flagInput_false_eq_cleanPrefix, cleanPrefix_trans]

/-- Strict-logspace transducer emitting one 1-gate clock `[op q]` (raw `putList putGate`). -/
def emitSingleGateRow (op : ℕ) (wireQ : Query) : Transducer :=
  (emitUnary (smallQuery 1)).append ((emitUnary (smallQuery op)).append (emitUnary wireQ))

/-- Strict-logspace transducer emitting the 4-clock driver-flip program `[H q, S q, S q, H q]`
on width `widthQ` and wire `wireQ`. -/
def emitDriverX (widthQ wireQ : Query) : Transducer :=
  let rowH := emitSingleGateRow 0 wireQ
  let rowS := emitSingleGateRow 1 wireQ
  ((emitUnary widthQ).append (emitUnary (smallQuery 4))).append
    ((rowH.append rowS).append (rowS.append rowH))

theorem emitDriverX_read (widthQ wireQ : Query) (t : Input) {w q : ℕ}
    (hw : widthQ.eval t 0 = w) (hq : wireQ.eval t 0 = q) (hlt : q < w) :
    CircuitCode.read ((emitDriverX widthQ wireQ).output t).toList =
      some ⟨w, driverXProg w ⟨q, hlt⟩⟩ := by
  have hbits : (emitDriverX widthQ wireQ).output t =
      Input.ofList (CircuitCode.encode (driverXProg w ⟨q, hlt⟩)).bits := by
    simp only [emitDriverX, emitSingleGateRow, Transducer.append_output, emitUnary_output,
      smallQuery_eval, hw, hq, Input.append_ofList]
    congr 1
    simp [driverXProg, CircuitCode.encode, CircuitCode.bits, putList, putGate, GateCode.encode,
      List.append_assoc]
  rw [hbits, Input.toList_ofList, CircuitCode.read_encode_bits]

/-! ## Section 5: One-shot clean fixed-depth native compiler -/

/-- Exact right-inverse property of `Inverse.program`, derived purely algebraically from
left-cancellation `Inverse.cancel`. -/
private theorem run_inverse_cancel_right {W : Type*} [DecidableEq W] (p : Program W) (ψ : Ket W) :
    run p (run (Inverse.program p) ψ) = ψ := by
  have h1 := Inverse.cancel p (run (Inverse.program p) ψ)
  have h2 := congrArg (run (Inverse.program (Inverse.program p))) h1
  rwa [Inverse.cancel (Inverse.program p), Inverse.cancel (Inverse.program p)] at h2

/-- Raw one-shot clean native compiler on canonical `CircuitCode.encode` inputs at depth bound `D`. -/
noncomputable def compileFixedNativeOnceRaw (D : ℕ) : Transducer :=
  let j := DepthReduction.passes (26 * D + 3)
  let V := (nativeRelayCompile j).comp flagNativeTransducer
  let wV := declaredCircuitWidth V
  let X_drv := emitDriverX wV sourceWidthQuery
  let V_inv := InversePaddedNative.emit V wV
  let restored := serialGen X_drv (serialGen V (serialGen X_drv V_inv))
  let C_cl := (compileFixedClifford D).comp cliffordPartTransducer
  maximumSerialCircuitEmitter restored C_cl

/-- One-shot clean fixed-depth native compiler accepting ANY validated native circuit stream
of depth `≤ D` (canonicalizes its input stream before running `compileFixedNativeOnceRaw D`). -/
noncomputable def compileFixedNativeOnce (D : ℕ) : Transducer :=
  (compileFixedNativeOnceRaw D).comp canonicalizeTransducer

theorem compileFixedNativeOnceRaw_exact (D : ℕ) {n : ℕ} (p : Program (Fin n)) (hp : depth p ≤ D) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read
        ((compileFixedNativeOnceRaw D).output (Input.ofList (CircuitCode.encode p).bits)).toList =
          some ⟨w, q⟩ ∧
      depth q ≤ onceDepthBound D ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  let t := Input.ofList (CircuitCode.encode p).bits
  let j := DepthReduction.passes (26 * D + 3)
  let V := (nativeRelayCompile j).comp flagNativeTransducer
  let wV := declaredCircuitWidth V
  let X_drv := emitDriverX wV sourceWidthQuery
  let V_inv := InversePaddedNative.emit V wV
  let restored := serialGen X_drv (serialGen V (serialGen X_drv V_inv))
  let C_cl := (compileFixedClifford D).comp cliffordPartTransducer
  -- Step 1: `V` compiles `flagNative p` via `nativeRelayCompile j`
  have hflag_len : (flagNative p).length + 1 ≤ 26 * D + 3 := by
    have hdep : depth (flagNative p) = 2 + 26 * p.length := flagNative_depth p
    change p.length ≤ D at hp
    change (flagNative p).length = 2 + 26 * p.length at hdep
    omega
  have hterm : DepthReduction.pairCount^[j] ((flagNative p).length + 1) ≤ 4 :=
    (pairCount_iter_mono j hflag_len).trans (DepthReduction.final_banks (26 * D + 3))
  obtain ⟨r, P_V, η, hread_V0, hdep_V, hact_V⟩ :=
    nativeRelayCompile_exact j (flagNative p) (by omega : 0 < 7 * n + 1) hterm
  have hread_V : CircuitCode.read (V.output t).toList = some ⟨(7 * n + 1) + r, P_V⟩ := by
    change CircuitCode.read ((nativeRelayCompile j).output (flagNativeTransducer.output t)).toList = _
    rw [flagNativeTransducer_output_encode p]
    exact hread_V0
  -- Step 2: `X_drv` flips driver wire `n` on width `W_V = (7 * n + 1) + r`
  let W_V := (7 * n + 1) + r
  let drv : Fin W_V := ⟨n, by omega⟩
  have hwV_eval : wV.eval t 0 = W_V := declaredCircuitWidth_eval V t P_V hread_V 0
  have hsrcW_eval : sourceWidthQuery.eval t 0 = n := (sourceHeader_eval (CircuitCode.encode p) 0).1
  have hread_X : CircuitCode.read (X_drv.output t).toList = some ⟨W_V, driverXProg W_V drv⟩ :=
    emitDriverX_read wV sourceWidthQuery t hwV_eval hsrcW_eval (by omega)
  -- Step 3: `V_inv` emits `InversePaddedNative.program P_V`
  have hread_Vinv : CircuitCode.read (V_inv.output t).toList =
      some ⟨W_V, InversePaddedNative.program P_V⟩ :=
    InversePaddedNative.emit_read_of_read V t P_V hread_V
  -- Step 4: `restored = X_drv ; V ; X_drv ; V_inv`
  let P_rest : Program (Fin W_V) :=
    driverXProg W_V drv ++ (P_V ++ (driverXProg W_V drv ++ InversePaddedNative.program P_V))
  have hread_rest : CircuitCode.read (restored.output t).toList = some ⟨W_V, P_rest⟩ :=
    serialGen_read _ _ t W_V _ _ hread_X
      (serialGen_read _ _ t W_V _ _ hread_V
        (serialGen_read _ _ t W_V _ _ hread_X hread_Vinv))
  have hdep_rest : depth P_rest ≤ 8 + 5 * nativeRelayDepth j := by
    have hinv_dep := InversePaddedNative.program_depth P_V
    simp only [P_rest, depth, List.length_append] at *
    have hxd : (driverXProg W_V drv).length = 4 := rfl
    omega
  -- Step 5: `C_cl` compiles `cliffordPart p` to depth `≤ 20`
  let c0 := Paper.Restoration.cliffordPart p
  have hc0_len : c0.length ≤ D := (cliffordPart_length p).le.trans hp
  obtain ⟨w_cl, fits_cl, P_cl, hread_cl0, hdep_cl, hact_cl⟩ :=
    compileFixedClifford_exact D c0 hc0_len (cliffordPart_isClifford p)
  have hread_cl : CircuitCode.read (C_cl.output t).toList = some ⟨w_cl, P_cl⟩ := by
    change CircuitCode.read ((compileFixedClifford D).output (cliffordPartTransducer.output t)).toList = _
    rw [cliffordPartTransducer_output p]
    exact hread_cl0
  -- Step 6: Combine `restored` and `C_cl` on `W = max W_V w_cl`
  let W := max W_V w_cl
  have fits_V : n ≤ W_V := by omega
  have fits : n ≤ W := fits_V.trans (le_max_left W_V w_cl)
  let Q : Program (Fin W) :=
    P_rest.map (Layer.rename (Fin.castLEEmb (le_max_left W_V w_cl))) ++
      P_cl.map (Layer.rename (Fin.castLEEmb (le_max_right W_V w_cl)))
  have hread_Q : CircuitCode.read ((compileFixedNativeOnceRaw D).output t).toList = some ⟨W, Q⟩ :=
    maximumSerialCircuitEmitter_read restored C_cl t P_rest P_cl hread_rest hread_cl
  refine ⟨W, fits, Q, hread_Q, ?_, ?_⟩
  · -- Depth bound: `(8 + 5 * nativeRelayDepth j) + 20 = onceDepthBound D`
    have hQdep : depth Q = depth P_rest + depth P_cl := by
      simp [Q, depth]
    rw [hQdep]
    unfold onceDepthBound
    unfold nativeRelayDepth at hdep_rest
    unfold cliffordFixedDepth at hdep_cl
    have hassoc : 5 * (260 + (90 + Manuscript.Pair.catDepth 12) * j) =
        1300 + 5 * (90 + Manuscript.Pair.catDepth 12) * j := by ring
    change depth P_rest + depth P_cl ≤ 1328 + 5 * (90 + Manuscript.Pair.catDepth 12) * j
    omega
  · -- Exact clean phase-1 quantum action
    intro ψ
    let φ : Ket (Fin n) := run (Inverse.program c0) (run p ψ)
    have hφ : run c0 φ = run p ψ := run_inverse_cancel_right c0 (run p ψ)
    have hrest_act : run P_rest (cleanPrefix fits_V ψ) = cleanPrefix fits_V φ := by
      dsimp only [P_rest]
      rw [run_append, run_append, run_append]
      rw [← cleanPrefix_eq_withTranscript_flagInput_false ψ]
      rw [run_driverXProg_withTranscript ψ false]
      simp only [Bool.not_false]
      rw [hact_V (flagInput ψ true), flagNative_sector]
      simp only [ite_true]
      rw [run_driverXProg_withTranscript (run p ψ) true]
      simp only [Bool.not_true]
      have hback : run P_V (withTranscript (flagInput φ false) (NativeBank.basis fun _ : Fin r => false)) =
          withTranscript (flagInput (run p ψ) false) η := by
        rw [hact_V (flagInput φ false), flagNative_sector]
        simp only [Bool.false_eq_true, ite_false]
        change withTranscript (flagInput (run c0 φ) false) η = _
        rw [hφ]
      rw [← hback, InversePaddedNative.program_cancel, cleanPrefix_eq_withTranscript_flagInput_false φ]
    dsimp only [Q]
    rw [run_append]
    rw [show fits = fits_V.trans (le_max_left W_V w_cl) from rfl]
    rw [cleanPrefix_lift fits_V (le_max_left W_V w_cl) P_rest ψ φ hrest_act]
    rw [show fits_V.trans (le_max_left W_V w_cl) = fits_cl.trans (le_max_right W_V w_cl) from rfl]
    rw [cleanPrefix_lift fits_cl (le_max_right W_V w_cl) P_cl φ (run c0 φ) (hact_cl φ)]
    rw [hφ]

theorem compileFixedNativeOnce_exact_accepted (D : ℕ) {bs : List Bool} {n : ℕ}
    (p : Program (Fin n)) (hread : CircuitCode.read bs = some ⟨n, p⟩) (hp : depth p ≤ D) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read ((compileFixedNativeOnce D).output (Input.ofList bs)).toList = some ⟨w, q⟩ ∧
      depth q ≤ onceDepthBound D ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  rw [compileFixedNativeOnce, Transducer.comp_output,
    canonicalizeTransducer_output_accepted hread]
  exact compileFixedNativeOnceRaw_exact D p hp

theorem compileFixedNativeOnce_exact (D : ℕ) {n : ℕ} (p : Program (Fin n)) (hp : depth p ≤ D) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read
        ((compileFixedNativeOnce D).output (Input.ofList (CircuitCode.encode p).bits)).toList =
          some ⟨w, q⟩ ∧
      depth q ≤ onceDepthBound D ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) :=
  compileFixedNativeOnce_exact_accepted D p (CircuitCode.read_encode_bits p) hp

/-! ## Section 6: Iterated constant-depth compiler `compileToConstDepth` -/

/-- Strict-logspace compiler reducing any fixed depth bound `D` to the absolute constant
depth bound `uniformDepthBound` (independent of `D` and `n`). -/
noncomputable def compileToConstDepth (D : ℕ) : Transducer :=
  if D ≤ stepDepthCap then
    compileFixedNativeOnce D
  else
    (compileToConstDepth (onceDepthBound D)).comp (compileFixedNativeOnce D)
termination_by D
decreasing_by
  exact onceDepthBound_lt D (by unfold stepDepthCap at *; omega)

theorem compileToConstDepth_exact_accepted (D : ℕ) :
    ∀ {bs : List Bool} {n : ℕ} (p : Program (Fin n)),
      CircuitCode.read bs = some ⟨n, p⟩ →
      depth p ≤ D →
      ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
        CircuitCode.read ((compileToConstDepth D).output (Input.ofList bs)).toList = some ⟨w, q⟩ ∧
        depth q ≤ uniformDepthBound ∧
        ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro bs n p hread hp
    unfold compileToConstDepth
    split_ifs with hcap
    · obtain ⟨w, fits, q, hq_read, hq_dep, hq_act⟩ :=
        compileFixedNativeOnce_exact_accepted D p hread hp
      exact ⟨w, fits, q, hq_read,
        hq_dep.trans ((onceDepthBound_mono hcap).trans onceDepthBound_stepCap), hq_act⟩
    · have hlt : onceDepthBound D < D :=
        onceDepthBound_lt D (by unfold stepDepthCap at hcap; omega)
      obtain ⟨w₁, fits₁, q₁, hq₁_read, hq₁_dep, hq₁_act⟩ :=
        compileFixedNativeOnce_exact_accepted D p hread hp
      obtain ⟨w₂, fits₂, q₂, hq₂_read, hq₂_dep, hq₂_act⟩ :=
        ih (onceDepthBound D) hlt q₁ hq₁_read hq₁_dep
      refine ⟨w₂, fits₁.trans fits₂, q₂, ?_, hq₂_dep, fun ψ => ?_⟩
      · rw [Transducer.comp_output]
        simpa only [Input.ofList_toList] using hq₂_read
      · rw [← cleanPrefix_trans fits₁ fits₂ ψ, hq₂_act, hq₁_act, cleanPrefix_trans]

theorem compileToConstDepth_exact (D : ℕ) {n : ℕ} (p : Program (Fin n)) (hp : depth p ≤ D) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read
        ((compileToConstDepth D).output (Input.ofList (CircuitCode.encode p).bits)).toList =
          some ⟨w, q⟩ ∧
      depth q ≤ uniformDepthBound ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) :=
  compileToConstDepth_exact_accepted D p (CircuitCode.read_encode_bits p) hp

theorem compileToConstDepth_workspace (D : ℕ) :
    ∃ C, ∀ N, (compileToConstDepth D).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (compileToConstDepth D).workspaceBits_le⟩

/-! ## Section 7: Polynomial width bounds and Phase 6B.2 headline exports -/

private theorem read_width_lt_transducer_bound (m : Transducer) {t : Input} {w : ℕ}
    (q : Program (Fin w)) (h : CircuitCode.read (m.output t).toList = some ⟨w, q⟩) :
    w < (t.length + 2) ^ m.lengthQuery.outputDegree := by
  obtain ⟨clocks, hbytes, _⟩ := decodedWidthSource m t q h
  have hlen : (m.output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length :=
    congrArg Input.length hbytes
  have hw_lt : w < (⟨w, clocks⟩ : CircuitCode).bits.length := by
    simp only [CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  exact hw_lt.trans (hlen ▸ m.lengthQuery.eval_lt t 0)

private theorem layer_gates_length_le_width {n : ℕ} (l : Layer (Fin n)) :
    l.gates.length ≤ n := by
  have hnodup : (l.gates.map InversePaddedNative.anchor).Nodup := by
    apply List.Pairwise.map _ _ l.disjoint
    intro g h hdisj heq
    exact Finset.disjoint_left.mp hdisj (InversePaddedNative.anchor_mem g)
      (heq ▸ InversePaddedNative.anchor_mem h)
  have hcard := hnodup.length_le_card
  simpa only [List.length_map, Fintype.card_fin] using hcard

private theorem encode_bits_length_add_two_le {n D : ℕ} (p : Program (Fin n)) (hp : depth p ≤ D) :
    (CircuitCode.encode p).bits.length + 2 ≤ (D + 1) * (n + 2) ^ 3 := by
  have hsum_all : ∀ q : Program (Fin n), (q.map fun l => l.gates.length).sum ≤ q.length * n := by
    intro q
    induction q with
    | nil => simp
    | cons l ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hl := layer_gates_length_le_width l
      omega
  have hsumD : (p.map fun l => l.gates.length).sum ≤ D * n :=
    (hsum_all p).trans (Nat.mul_le_mul_right n hp)
  have henc := CircuitCode.bits_encode_length_le p
  have h1 : (p.map fun l => l.gates.length).sum * (n * n + 2 * n + 7) ≤
      D * n * (n * n + 2 * n + 7) :=
    Nat.mul_le_mul_right _ hsumD
  have h2 : n + 4 ≤ (n + 2) ^ 3 := by nlinarith
  have h3 : 2 + n * (n * n + 2 * n + 7) ≤ (n + 2) ^ 3 := by nlinarith
  have h4 : D * (2 + n * (n * n + 2 * n + 7)) ≤ D * (n + 2) ^ 3 :=
    Nat.mul_le_mul_left D h3
  have hexp : 2 * D + D * n * (n * n + 2 * n + 7) = D * (2 + n * (n * n + 2 * n + 7)) := by ring
  have htot : (D + 1) * (n + 2) ^ 3 = D * (n + 2) ^ 3 + (n + 2) ^ 3 := by ring
  change p.length ≤ D at hp
  omega

private theorem cleanPrefix_eq_cleanInput {n a : ℕ} (fits : n ≤ n + a) (φ : Ket (Fin n)) :
    cleanPrefix fits φ = relabel finSumFinEquiv (cleanInput φ) := by
  have h := writePrefixLayout_numbered_clean (Equiv.refl (Fin a)) φ
  have heq : (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin a))).trans finSumFinEquiv =
      finSumFinEquiv := by
    ext x; cases x <;> rfl
  simpa [cleanPrefix, heq] using h

/-- Single-step constant-depth uniform native compiler for input depth `≤ stepDepthCap`. -/
noncomputable def compileStep : Transducer :=
  compileFixedNativeOnce stepDepthCap

theorem compileStep_workspace :
    ∃ C, ∀ N, compileStep.workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, compileStep.workspaceBits_le⟩

/-- Headline single-step fixed-depth native compilation theorem (`stepDepthCap → uniformDepthBound`). -/
theorem compiler_fixed_step {n : ℕ} (p : Program (Fin n)) (hp : depth p ≤ stepDepthCap) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read
        (compileStep.output (Input.ofList (CircuitCode.encode p).bits)).toList = some ⟨w, q⟩ ∧
      depth q ≤ uniformDepthBound ∧
      w < ((CircuitCode.encode p).bits.length + 2) ^ compileStep.lengthQuery.outputDegree ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  obtain ⟨w, fits, q, hread, hdep, hact⟩ := compileFixedNativeOnce_exact stepDepthCap p hp
  exact ⟨w, fits, q, hread, hdep.trans onceDepthBound_stepCap,
    read_width_lt_transducer_bound compileStep q hread, hact⟩

/-- Single-step compiler in `relabel finSumFinEquiv (cleanInput ψ)` form. -/
theorem compiler_fixed_step_cleanInput {n : ℕ} (p : Program (Fin n)) (hp : depth p ≤ stepDepthCap) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CircuitCode.read
        (compileStep.output (Input.ofList (CircuitCode.encode p).bits)).toList = some ⟨n + a, q⟩ ∧
      depth q ≤ uniformDepthBound ∧
      n + a < ((CircuitCode.encode p).bits.length + 2) ^ compileStep.lengthQuery.outputDegree ∧
      ∀ ψ : Ket (Fin n),
        run q (relabel finSumFinEquiv (cleanInput ψ)) =
          relabel finSumFinEquiv (cleanInput (run p ψ)) := by
  obtain ⟨w, fits, q, hread, hdep, hwid, hact⟩ := compiler_fixed_step p hp
  obtain ⟨a, rfl⟩ : ∃ a, w = n + a := ⟨w - n, (Nat.add_sub_of_le fits).symm⟩
  refine ⟨a, q, hread, hdep, hwid, fun ψ => ?_⟩
  rw [← cleanPrefix_eq_cleanInput fits ψ, ← cleanPrefix_eq_cleanInput fits (run p ψ)]
  exact hact ψ

/-- Single-step compiler accepting any validated native circuit encoding `bs`. -/
theorem compiler_fixed_step_accepted {bs : List Bool} {n : ℕ} (p : Program (Fin n))
    (hread : CircuitCode.read bs = some ⟨n, p⟩) (hp : depth p ≤ stepDepthCap) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read (compileStep.compute bs) = some ⟨w, q⟩ ∧
      depth q ≤ uniformDepthBound ∧
      w < (bs.length + 2) ^ compileStep.lengthQuery.outputDegree ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  obtain ⟨w, fits, q, hq_read, hq_dep, hq_act⟩ :=
    compileFixedNativeOnce_exact_accepted stepDepthCap p hread hp
  exact ⟨w, fits, q, hq_read, hq_dep.trans onceDepthBound_stepCap,
    read_width_lt_transducer_bound compileStep q hq_read, hq_act⟩

/-- **Headline Theorem (Phase 6B.2)**: for every fixed depth bound `D : ℕ`, there is a single
strict-logspace transducer `m` compiling EVERY native quantum circuit `p : Program (Fin n)`
(including arbitrary unbounded fanout `Gate.fanout`) of depth `≤ D` to an exact phase-1 clean
native circuit of depth at most the absolute constant `uniformDepthBound` and polynomial width
`≤ C * (n + 2) ^ E`. -/
theorem fixed_depth_native_uniform (D : ℕ) :
    ∃ (m : Transducer) (C E : ℕ),
      (∀ N, m.workspaceBits N ≤ C * Nat.clog 2 (N + 2)) ∧
      ∀ {n : ℕ} (p : Program (Fin n)), depth p ≤ D →
        ∃ (a : ℕ) (q : Program (Fin (n + a))),
          CircuitCode.read (m.compute (CircuitCode.encode p).bits) = some ⟨n + a, q⟩ ∧
          depth q ≤ uniformDepthBound ∧
          n + a ≤ C * (n + 2) ^ E ∧
          ∀ ψ : Ket (Fin n), run q (relabel finSumFinEquiv (cleanInput ψ)) =
            relabel finSumFinEquiv (cleanInput (run p ψ)) := by
  let m := compileToConstDepth D
  let deg := m.lengthQuery.outputDegree
  let C_ws := m.lengthQuery.workWords * m.lengthQuery.workDegree +
    m.bitQuery.workWords * m.bitQuery.workDegree + m.lengthQuery.outputDegree
  let C_w := (D + 1) ^ deg
  let C := max C_ws C_w
  let E := 3 * deg
  refine ⟨m, C, E, ?_, ?_⟩
  · intro N
    exact (m.workspaceBits_le N).trans (Nat.mul_le_mul_right _ (le_max_left C_ws C_w))
  · intro n p hp
    obtain ⟨w, fits, q, hread, hdep, hact⟩ := compileToConstDepth_exact D p hp
    obtain ⟨a, rfl⟩ : ∃ a, w = n + a := ⟨w - n, (Nat.add_sub_of_le fits).symm⟩
    have hw_lt : n + a < ((CircuitCode.encode p).bits.length + 2) ^ deg :=
      read_width_lt_transducer_bound m q hread
    have hw_poly : n + a ≤ C * (n + 2) ^ E := by
      have h1 : ((CircuitCode.encode p).bits.length + 2) ^ deg ≤
          ((D + 1) * (n + 2) ^ 3) ^ deg :=
        Nat.pow_le_pow_left (encode_bits_length_add_two_le p hp) deg
      have h2 : ((D + 1) * (n + 2) ^ 3) ^ deg = C_w * (n + 2) ^ E := by
        rw [mul_pow, ← pow_mul]
      exact (hw_lt.le.trans (h1.trans_eq h2)).trans
        (Nat.mul_le_mul_right _ (le_max_right C_ws C_w))
    refine ⟨a, q, hread, hdep, hw_poly, fun ψ => ?_⟩
    rw [← cleanPrefix_eq_cleanInput fits ψ, ← cleanPrefix_eq_cleanInput fits (run p ψ)]
    exact hact ψ

/-- Uniform fixed-depth specialization of `cor:shallow(i)` for ordinary `{H, S, T, CNOT}` circuits. -/
theorem shallow_ordinary_uniform (D : ℕ) :
    ∃ (m : Transducer) (C E : ℕ),
      (∀ N, m.workspaceBits N ≤ C * Nat.clog 2 (N + 2)) ∧
      ∀ {n : ℕ} (p : Program (Fin n)),
        (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
        depth p ≤ D →
        ∃ (a : ℕ) (q : Program (Fin (n + a))),
          CircuitCode.read (m.compute (CircuitCode.encode p).bits) = some ⟨n + a, q⟩ ∧
          depth q ≤ uniformDepthBound ∧
          n + a ≤ C * (n + 2) ^ E ∧
          ∀ ψ : Ket (Fin n), run q (relabel finSumFinEquiv (cleanInput ψ)) =
            relabel finSumFinEquiv (cleanInput (run p ψ)) := by
  obtain ⟨m, C, E, hws, hcomp⟩ := fixed_depth_native_uniform D
  exact ⟨m, C, E, hws, fun p _ hp => hcomp p hp⟩

/-- Uniform constant-T-depth compilation (`cor:const-t` uniform version) for native programs
decomposed into at most `d` T-layers interleaved with Clifford subprograms of depth `≤ c`. -/
theorem const_t_uniform (d c : ℕ) :
    ∃ (m : Transducer) (C E : ℕ),
      (∀ N, m.workspaceBits N ≤ C * Nat.clog 2 (N + 2)) ∧
      ∀ {n : ℕ} (stages : List (Program (Fin n) × Layer (Fin n))) (last : Program (Fin n)),
        stages.length ≤ d →
        (∀ st ∈ stages, Paper.Composition.CliffordProgram st.1 ∧ depth st.1 ≤ c) →
        Paper.Composition.CliffordProgram last →
        depth last ≤ c →
        let p : Program (Fin n) := stages.flatMap (fun st => st.1 ++ [st.2]) ++ last
        ∃ (a : ℕ) (q : Program (Fin (n + a))),
          CircuitCode.read (m.compute (CircuitCode.encode p).bits) = some ⟨n + a, q⟩ ∧
          depth q ≤ uniformDepthBound ∧
          Exact.MagicNormalization.nativeTDepth (Exact.ofNative q) ≤ uniformDepthBound ∧
          n + a ≤ C * (n + 2) ^ E ∧
          ∀ ψ : Ket (Fin n), run q (relabel finSumFinEquiv (cleanInput ψ)) =
            relabel finSumFinEquiv (cleanInput (run p ψ)) := by
  obtain ⟨m, C, E, hws, hcomp⟩ := fixed_depth_native_uniform ((d + 1) * c + d)
  refine ⟨m, C, E, hws, fun {n} stages last hd hstages _ hlast => ?_⟩
  let p : Program (Fin n) := stages.flatMap (fun st => st.1 ++ [st.2]) ++ last
  have hflat : (stages.flatMap (fun st => st.1 ++ [st.2])).length ≤ stages.length * (c + 1) := by
    have hrec : ∀ sts : List (Program (Fin n) × Layer (Fin n)),
        (∀ st ∈ sts, Paper.Composition.CliffordProgram st.1 ∧ depth st.1 ≤ c) →
        (sts.flatMap (fun st => st.1 ++ [st.2])).length ≤ sts.length * (c + 1) := by
      intro sts hsts
      induction sts with
      | nil => simp
      | cons st sts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
          Nat.succ_mul]
        have hst : st.1.length ≤ c := (hsts st List.mem_cons_self).2
        have htail := ih (fun s hs => hsts s (List.mem_cons_of_mem _ hs))
        omega
    exact hrec stages hstages
  have hp : depth p ≤ (d + 1) * c + d := by
    have hmul : stages.length * (c + 1) ≤ d * (c + 1) := Nat.mul_le_mul_right (c + 1) hd
    have hexp : d * (c + 1) + c = (d + 1) * c + d := by ring
    simp only [p, depth, List.length_append]
    change (stages.flatMap (fun st => st.1 ++ [st.2])).length + last.length ≤ _
    change last.length ≤ c at hlast
    omega
  obtain ⟨a, q, hread, hdep, hwid, hact⟩ := hcomp p hp
  have htd : Exact.MagicNormalization.nativeTDepth (Exact.ofNative q) ≤ uniformDepthBound :=
    (Exact.MagicNormalization.nativeTDepth_le (Exact.ofNative q)).trans
      ((Exact.cdepth_ofNative q).le.trans hdep)
  exact ⟨a, q, hread, hdep, htd, hwid, hact⟩

/-- Uniform constant-T-depth compilation stated directly on `Manuscript.Source`
(interleaved Clifford subprograms of depth `≤ c` and at most `d` `{T, T†}` rotation layers). -/
theorem const_t_source_uniform (d c : ℕ) :
    ∃ (m : Transducer) (C E : ℕ),
      (∀ N, m.workspaceBits N ≤ C * Nat.clog 2 (N + 2)) ∧
      ∀ {n : ℕ} (S : Manuscript.Source n),
        S.tDepth ≤ d →
        (∀ st ∈ S.stages, depth st.clifford ≤ c) →
        depth S.last ≤ c →
        ∃ (a : ℕ) (q : Program (Fin (n + a))),
          CircuitCode.read (m.compute (CircuitCode.encode S.program).bits) = some ⟨n + a, q⟩ ∧
          depth q ≤ uniformDepthBound ∧
          Exact.MagicNormalization.nativeTDepth (Exact.ofNative q) ≤ uniformDepthBound ∧
          n + a ≤ C * (n + 2) ^ E ∧
          ∀ ψ : Ket (Fin n), run q (relabel finSumFinEquiv (cleanInput ψ)) =
            relabel finSumFinEquiv (cleanInput (S.run ψ)) := by
  obtain ⟨m, C, E, hws, hcomp⟩ := fixed_depth_native_uniform ((d + 1) * c + 7 * d)
  refine ⟨m, C, E, hws, fun {n} S hd hstages hlast => ?_⟩
  have hflat : (S.stages.flatMap Manuscript.Source.stageProgram).length ≤ S.stages.length * (c + 7) := by
    have hrec : ∀ sts : List (Manuscript.Stage n),
        (∀ st ∈ sts, depth st.clifford ≤ c) →
        (sts.flatMap Manuscript.Source.stageProgram).length ≤ sts.length * (c + 7) := by
      intro sts hsts
      induction sts with
      | nil => simp
      | cons st sts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
          Manuscript.Source.stageProgram, List.length_map, List.length_range]
        have hst : st.clifford.length ≤ c := hsts st List.mem_cons_self
        have htail := ih (fun s hs => hsts s (List.mem_cons_of_mem _ hs))
        omega
    exact hrec S.stages hstages
  have hp : depth S.program ≤ (d + 1) * c + 7 * d := by
    have hmul : S.stages.length * (c + 7) ≤ d * (c + 7) := Nat.mul_le_mul_right (c + 7) hd
    have hexp : d * (c + 7) + c = (d + 1) * c + 7 * d := by ring
    simp only [Manuscript.Source.program, depth, List.length_append]
    change (S.stages.flatMap Manuscript.Source.stageProgram).length + S.last.length ≤ _
    change S.last.length ≤ c at hlast
    omega
  obtain ⟨a, q, hread, hdep, hwid, hact⟩ := hcomp S.program hp
  have htd : Exact.MagicNormalization.nativeTDepth (Exact.ofNative q) ≤ uniformDepthBound :=
    (Exact.MagicNormalization.nativeTDepth_le (Exact.ofNative q)).trans
      ((Exact.cdepth_ofNative q).le.trans hdep)
  refine ⟨a, q, hread, hdep, htd, hwid, fun ψ => ?_⟩
  rw [← S.program_run ψ]
  exact hact ψ

end DepthReduction.Uniform.MainUniform
