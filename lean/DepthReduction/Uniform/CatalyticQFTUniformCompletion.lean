module

public import DepthReduction.Uniform.CatalyticQFTUniformBase
public import DepthReduction.Exact.CatalyticQFTCompletion
public import DepthReduction.Uniform.SerializedNativeGateRows
public import DepthReduction.Uniform.TerminalSerializedChainQueries

/-! # Uniform Constant-Depth Dyadic Completion Branch for Catalytic QFT

Provides strict-logspace, constant-depth (`≤ H₀`), polynomial-width emitters for:
1. `emitRangeH`: 1-clock Hadamard layer on a contiguous wire range `[start, start + len)`,
   matching `[Seed.Native.allH len].map (Layer.rename e)` literally.
2. `emitDyadicScalar`: constant-depth scalar block with amplitude `(m : ℂ) / (2 : ℂ)^b`
   on `|0...0⟩` for both `p` and `Inverse.compact p`, using one `(b + 1)`-bit `emitSubtractor`.
3. `emitAttenuatedFourier`: constant-depth attenuated Fourier block `((2 : ℂ)^n)⁻¹ • F_{2^n}`
   (and `((2 : ℂ)^n)⁻¹ • F_{2^n}†` for `Inverse.compact`) with the supplied `gradient n` catalyst.
4. `emitCompletionBranch`: tensor composition of `emitAttenuatedFourier` and `emitDyadicScalar`
   implementing `((m : ℂ)/(2 : ℂ)^b * ((2 : ℂ)^n)⁻¹) • F_{2^n}` in both directions.
5. `exactQFTCompletionBits`, `exactQFTInput`, and strict-logspace input-tape queries
   `exactQFTWordSizeQ`, `exactQFTCompletionBitsQ`, `exactQFTBitQ`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ArithmeticUniform
open Exact.CatalyticQFT Exact.DyadicCatalysis Exact.SubtractionPreparation
open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Section 1: Contiguous-range Hadamard clock (`emitRangeH`) -/

private theorem layer_eq_of_gates' {W : Type} [DecidableEq W] {l1 l2 : Layer W}
    (h : l1.gates = l2.gates) : l1 = l2 := by
  cases l1; cases l2; cases h; rfl

/-- Emit a 1-clock Hadamard layer on `[start, start + len)` inside width `W`. -/
def emitRangeH (W_Q startQ lenQ : Query) : Transducer :=
  emitSingleGateClock W_Q lenQ (fun _ => smallQuery 0) (fun j => addQ (constQ startQ) j)

theorem emitRangeH_read (W_Q startQ lenQ : Query) (t : Input) {W s len : ℕ}
    (hW : W_Q.eval t 0 = W) (hS : startQ.eval t 0 = s) (hL : lenQ.eval t 0 = len)
    (hfit : s + len ≤ W) :
    let e : Fin len ↪ Fin W :=
      ⟨fun j => ⟨s + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    read ((emitRangeH W_Q startQ lenQ).output t).toList =
      some ⟨W, [Seed.Native.allH len].map (Layer.rename e)⟩ := by
  intro e
  have hclk := (emitSingleGateClock_read W_Q lenQ (fun _ => smallQuery 0)
    (fun j => addQ (constQ startQ) j) t (fun _ => 0) (fun j => s + j) hW hL
    (fun _ _ _ => smallQuery_eval 0 t _)
    (fun gQ i _ => by simp only [addQ_eval, constQ_eval, hS])
    (fun j hj => by omega)
    (fun j1 j2 _ _ h => by omega)).1
  rw [emitRangeH, hclk]
  congr 1; congr 1
  simp only [List.map_cons, List.map_nil]
  congr 1
  apply layer_eq_of_gates'
  simp only [Layer.rename, Seed.Native.allH, NativePauli.gates, List.filter_true, List.map_map]
  apply List.map_congr_left
  intro j _
  rfl

/-- Pointwise evaluation of `run [Seed.Native.allH len]` on any ket. -/
theorem allH_run_apply (len : ℕ) (φ : Ket (Fin len)) (y : Fin len → Bool) :
    run [Seed.Native.allH len] φ y =
      Slots.scale ^ len * ∑ a : Fin len → Bool, φ a * Seed.Native.character a y := by
  classical
  have hexp : φ = ∑ a : Fin len → Bool, φ a • basis a := by
    funext z; simp [basis, Finset.sum_apply, mul_ite]
  conv_lhs => rw [← linearRun_apply, hexp, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linearRun_apply,
    run_singleton, Seed.Native.hadamard_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Pointwise evaluation of `H^len` renamed along an arbitrary embedding `e : Fin len ↪ Fin W`. -/
theorem allH_rename_apply {len W : ℕ} (e : Fin len ↪ Fin W) (ψ : Ket (Fin W)) (x : Fin W → Bool) :
    run ([Seed.Native.allH len].map (Layer.rename e)) ψ x =
      Slots.scale ^ len * ∑ a : Fin len → Bool,
        ψ (fun q => if h : ∃ j : Fin len, e j = q then a h.choose else x q) *
          Seed.Native.character a (x ∘ e) := by
  classical
  let pe := Manuscript.Pair.placeEquiv e
  have hback : relabel pe (relabel pe.symm ψ) = ψ := by
    funext y; simp [relabel, Function.comp_def]
  conv_lhs => rw [← hback, ← Manuscript.Pair.placeProg_eq, Manuscript.Pair.placeProg, rename_run]
  change run (parallel [Seed.Native.allH len] ([] : Program (Manuscript.Pair.PlaceOut e)))
    (relabel pe.symm ψ) (x ∘ pe) = _
  have hsplit : Sum.elim (x ∘ pe ∘ Sum.inl) (x ∘ pe ∘ Sum.inr) = x ∘ pe := by
    funext u; cases u <;> rfl
  rw [← hsplit]
  change Spectator.slice (run (parallel [Seed.Native.allH len] ([] : Program (Manuscript.Pair.PlaceOut e)))
      (relabel pe.symm ψ)) (x ∘ pe ∘ Sum.inr) (x ∘ pe ∘ Sum.inl) = _
  rw [Spectator.parallel_slice, allH_run_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hxe : x ∘ pe ∘ Sum.inl = x ∘ e := by
    funext j; simp only [Function.comp_apply, pe, Manuscript.Pair.placeEquiv_inl]
  rw [hxe]
  congr 1
  change ψ (Sum.elim a (x ∘ pe ∘ Sum.inr) ∘ pe.symm) = _
  apply congrArg ψ
  funext q
  by_cases hmem : ∃ j : Fin len, e j = q
  · rw [dite_eq_left hmem]
    have hpe : pe (.inl hmem.choose) = q := by
      rw [Manuscript.Pair.placeEquiv_inl]; exact hmem.choose_spec
    have hsym : pe.symm q = .inl hmem.choose := by
      apply pe.injective; rw [Equiv.apply_symm_apply, hpe]
    dsimp only [Function.comp_apply]; rw [hsym]; rfl
  · rw [dite_eq_right hmem]
    have hq : q ∉ Set.range e := by rintro ⟨j, hj⟩; exact hmem ⟨j, hj⟩
    have hpe : pe (.inr ⟨q, hq⟩) = q := Manuscript.Pair.placeEquiv_inr e ⟨q, hq⟩
    have hsym : pe.symm q = .inr ⟨q, hq⟩ := by
      apply pe.injective; rw [Equiv.apply_symm_apply, hpe]
    dsimp only [Function.comp_apply]; rw [hsym]
    simp only [Sum.elim_inr, Function.comp_apply, hpe]

/-- `Slots.scale ^ n * Slots.scale ^ n = ((2 : ℂ) ^ n)⁻¹`. -/
theorem slots_scale_pow_mul_self (n : ℕ) :
    (Slots.scale : ℂ) ^ n * (Slots.scale : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← mul_pow, Slots.scale_sq, one_div, inv_pow]

/-- Zero-to-zero amplitude of `Inverse.compact p` is the complex conjugate of `p`'s. -/
theorem compact_basis_zero_amp {W : ℕ} (p : Program (Fin W)) :
    run (Inverse.compact p) (basis (fun _ : Fin W => false)) (fun _ => false) =
      starRingEnd ℂ (run p (basis (fun _ : Fin W => false)) (fun _ => false)) := by
  let z0 : Fin W → Bool := fun _ => false
  let b0 : Exact.ObliviousAA.RegisterKet (Fin W) := WithLp.toLp 2 (basis z0)
  have h1 := Exact.CatalyticQFT.mask_native_inverse_overlap p b0 b0
  have hlhs : ⟪b0, Manuscript.nativeIsometry (Inverse.compact p) b0⟫_ℂ =
      run (Inverse.compact p) (basis z0) z0 := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single z0]
    · simp only [RCLike.inner_apply, b0, WithLp.ofLp_toLp, basis, ↓reduceIte, map_one, mul_one]
      exact Manuscript.nativeIsometry_apply (Inverse.compact p) b0 z0
    · intro y _ hy
      simp only [RCLike.inner_apply, b0, WithLp.ofLp_toLp, basis, ite_eq_right hy, map_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  have hrhs : ⟪Manuscript.nativeIsometry p b0, b0⟫_ℂ =
      starRingEnd ℂ (run p (basis z0) z0) := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single z0]
    · simp only [RCLike.inner_apply, b0, WithLp.ofLp_toLp, basis, ↓reduceIte, one_mul]
      rw [Manuscript.nativeIsometry_apply p b0 z0]
    · intro y _ hy
      simp only [RCLike.inner_apply, b0, WithLp.ofLp_toLp, basis, ite_eq_right hy, zero_mul]
    · intro h; exact (h (Finset.mem_univ z0)).elim
  rw [← hlhs, h1, hrhs]

/-- Clean-prefix lifting of `basis 0` to a wider register. -/
theorem basis_zero_eq_cleanPrefix {w W : ℕ} (fits : w ≤ W) :
    (basis (fun _ : Fin W => false) : Ket (Fin W)) =
      cleanPrefix fits (basis (fun _ : Fin w => false)) := by
  funext x
  simp only [basis, cleanPrefix, relabel, cleanInput, Function.comp_apply, writePrefixClean_iff]
  by_cases hx : x = fun _ => false
  · subst hx; simp
  · rw [ite_eq_right hx]
    by_cases hc : ∀ r : Fin W, w ≤ r.val → x r = false
    · rw [ite_eq_left hc]
      have hne : ((x ∘ writePrefixLayout w W fits) ∘ Sum.inl) ≠ fun _ => false := by
        intro heq; apply hx; funext r
        by_cases hr : r.val < w
        · exact (congrArg x (Fin.ext (writePrefixLayout_left_val w W fits ⟨r.val, hr⟩).symm)).trans
            (congrFun heq ⟨r.val, hr⟩)
        · exact hc r (by omega)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hc]

/-! ## Section 2: Constant-depth dyadic scalar block (`emitDyadicScalar`) -/

/-- Exact borrow-bit characterization of `(b + 1)`-bit subtraction: for `a < 2^b` and `m < 2^b`,
bit `b` of `(a - m mod 2^(b+1))` is `true` iff `a < m`. -/
theorem subtractor_borrow_bit (b a m : ℕ) (ha : a < 2 ^ b) (hm : m < 2 ^ b) :
    (((a : ZMod (2 ^ (b + 1))) - (m : ZMod (2 ^ (b + 1)))).val).testBit b = decide (a < m) := by
  have hne : NeZero (2 ^ (b + 1)) := ⟨by positivity⟩
  have h2b1 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
  by_cases hlt : a < m
  · rw [decide_eq_true hlt]
    have hval_lt : 2 ^ (b + 1) + a - m < 2 ^ (b + 1) := by omega
    have hcast : ((2 ^ (b + 1) + a - m : ℕ) : ZMod (2 ^ (b + 1))) =
        (a : ZMod (2 ^ (b + 1))) - (m : ZMod (2 ^ (b + 1))) := by
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, show 2 ^ (b + 1) + a - m + m = 2 ^ (b + 1) + a by omega,
        Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (2 ^ (b + 1) + a - m) / 2 ^ b = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]; rfl
  · rw [decide_eq_false hlt]
    have hle : m ≤ a := Nat.le_of_not_lt hlt
    have hval_lt : a - m < 2 ^ (b + 1) := by omega
    have hcast : ((a - m : ℕ) : ZMod (2 ^ (b + 1))) =
        (a : ZMod (2 ^ (b + 1))) - (m : ZMod (2 ^ (b + 1))) := by
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, Nat.sub_add_cancel hle]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (a - m) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]; rfl

/-- Cardinality of `b`-bit words with integer value `< m` (for `m ≤ 2^b`). -/
theorem card_wordVal_lt (b m : ℕ) (hm : m ≤ 2 ^ b) :
    (Finset.univ.filter (fun a : Fin b → Bool => wordVal a < m)).card = m := by
  let e : (Fin b → Bool) ≃ Fin (2 ^ b) :=
    (wordEquiv b).symm.trans
      ⟨fun v => ⟨v.toNat, v.isLt⟩, fun k => BitVec.ofNat b k.val,
        fun v => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt v.isLt]),
        fun k => Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])⟩
  have hval (a : Fin b → Bool) : wordVal a = (e a).val := wordVal_eq_wordValue_toNat b a
  have hcard : (Finset.univ.filter (fun a : Fin b → Bool => wordVal a < m)).card =
      (Finset.univ.filter (fun k : Fin (2 ^ b) => k.val < m)).card := by
    refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [← hval a]
    · intro a1 _ a2 _ h; exact e.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, e.apply_symm_apply]
      exact hk
  rw [hcard]
  have hcard2 : (Finset.univ.filter (fun k : Fin (2 ^ b) => k.val < m)).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
      exact hk
    · intro k1 _ k2 _ h; exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨r, lt_of_lt_of_le hr hm⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr
  rw [hcard2, Finset.card_range]

/-- Constant-depth (`≤ H₀`), strict-logspace dyadic scalar block emitter: given `b` and oracle
`mBitQ j = (m.testBit j).toNat` for `m < 2^b`, emits a circuit `p` on `Fin W` such that
`run p (basis 0) 0 = (m : ℂ) / (2 : ℂ)^b` AND `run (Inverse.compact p) (basis 0) 0 = (m : ℂ) / (2 : ℂ)^b`. -/
noncomputable def emitDyadicScalar (bQ : Query) (mBitQ : Query → Query) : Transducer :=
  let b := constQ bQ
  let b1 := addQ b (smallQuery 1)
  let subM := emitSubtractor b1
  let W_sub := constQ (declaredCircuitWidth subM)
  let W := addQ W_sub (smallQuery 1)
  let hA := emitRangeH W (smallQuery 0) b
  let loadM := emitMaskX W (fun q =>
    chooseLtQ q b1 (smallQuery 0)
      (chooseLtQ q (addQ b1 b) (mBitQ (subQ q b1)) (smallQuery 0)))
  let tSub := padCircuitWidth subM W
  let copyBorrow := emitCNOTClock W (smallQuery 1)
    (fun _ => addQ (mulQ (smallQuery 2) b1) b) (fun _ => W_sub) (fun _ => smallQuery 1)
  let flipF := emitMaskX W (fun q => chooseEqQ q W_sub (smallQuery 1) (smallQuery 0))
  let raw := serialGen hA (serialGen loadM (serialGen tSub
    (serialGen copyBorrow (serialGen tSub (serialGen loadM (serialGen flipF hA))))))
  MainUniform.compileStep.comp raw

theorem emitDyadicScalar_exact (bQ : Query) (mBitQ : Query → Query) (t : Input) {b m : ℕ}
    (hb : bQ.eval t 0 = b) (hm_lt : m < 2 ^ b)
    (hmBit : ∀ (jQ : Query) (i : ℕ), jQ.eval t i < b →
      (mBitQ jQ).eval t i = (m.testBit (jQ.eval t i)).toNat) :
    ∃ (W : ℕ) (p : Program (Fin W)),
      read ((emitDyadicScalar bQ mBitQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitDyadicScalar bQ mBitQ).lengthQuery.outputDegree ∧
      run p (basis (fun _ : Fin W => false)) (fun _ => false) = (m : ℂ) / (2 : ℂ) ^ b ∧
      run (Inverse.compact p) (basis (fun _ : Fin W => false)) (fun _ => false) =
        (m : ℂ) / (2 : ℂ) ^ b := by
  let b_Q := constQ bQ
  let b1_Q := addQ b_Q (smallQuery 1)
  have hb1 : b1_Q.eval t 0 = b + 1 := by simp only [b1_Q, b_Q, addQ_eval, constQ_eval, smallQuery_eval, hb]
  obtain ⟨W_sub, fitsSub, pSub, hSub_read, hSub_dep, _, hSub_act⟩ := emitSubtractor_exact b1_Q t hb1
  obtain ⟨clSub, hbytesSub, _⟩ := decodedWidthSource (emitSubtractor b1_Q) t pSub hSub_read
  have hWsub : (declaredCircuitWidth (emitSubtractor b1_Q)).eval t 0 = W_sub :=
    declaredCircuitWidth_coded _ t ⟨W_sub, clSub⟩ hbytesSub 0
  let W_sub_Q := constQ (declaredCircuitWidth (emitSubtractor b1_Q))
  let W_raw := W_sub + 1
  let W_raw_Q := addQ W_sub_Q (smallQuery 1)
  have hQ (i : ℕ) : b_Q.eval t i = b ∧ b1_Q.eval t i = b + 1 ∧
      W_sub_Q.eval t i = W_sub ∧ W_raw_Q.eval t i = W_raw := by
    have h1 : b_Q.eval t i = b := by rw [constQ_eval, hb]
    have h2 : b1_Q.eval t i = b + 1 := by simp only [b1_Q, addQ_eval, smallQuery_eval, h1]
    have h3 : W_sub_Q.eval t i = W_sub := by rw [constQ_eval, hWsub]
    have h4 : W_raw_Q.eval t i = W_raw := by simp only [W_raw_Q, W_raw, addQ_eval, smallQuery_eval, h3]
    exact ⟨h1, h2, h3, h4⟩
  -- Stage 1 & 8: `hA`
  let eA : Fin b ↪ Fin W_raw :=
    ⟨fun j => ⟨0 + j.val, by omega⟩, fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hHA_read : read ((emitRangeH W_raw_Q (smallQuery 0) b_Q).output t).toList =
      some ⟨W_raw, [Seed.Native.allH b].map (Layer.rename eA)⟩ :=
    emitRangeH_read W_raw_Q (smallQuery 0) b_Q t (hQ 0).2.2.2 (smallQuery_eval 0 t 0) (hQ 0).1 (by omega)
  let pHA := [Seed.Native.allH b].map (Layer.rename eA)
  -- Stage 2 & 6: `loadM`
  let maskM : Fin W_raw → Bool := fun q =>
    if b + 1 ≤ q.val ∧ q.val < 2 * b + 1 then m.testBit (q.val - (b + 1)) else false
  obtain ⟨pLoad, hLoad_read, hLoad_dep, _, hLoad_act⟩ := emitMaskX_read W_raw_Q
    (fun q => chooseLtQ q b1_Q (smallQuery 0)
      (chooseLtQ q (addQ b1_Q b_Q) (mBitQ (subQ q b1_Q)) (smallQuery 0)))
    t maskM (hQ 0).2.2.2 (fun gQ i hlt => by
      simp only [chooseLtQ_eval, addQ_eval, smallQuery_eval, (hQ i).1, (hQ i).2.1, maskM]
      by_cases h1 : gQ.eval t i < b + 1
      · rw [ite_eq_left h1, ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right h1]
        by_cases h2 : gQ.eval t i < b + 1 + b
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
          have hsub : (subQ gQ b1_Q).eval t i = gQ.eval t i - (b + 1) := by
            simp only [subQ_eval, (hQ i).2.1]
          have hbit := hmBit (subQ gQ b1_Q) i (by rw [hsub]; omega)
          rwa [hsub] at hbit
        · rw [ite_eq_right h2, ite_eq_right (by omega)]; rfl)
  -- Stage 3 & 5: `tSub`
  let eSub : Fin W_sub ↪ Fin W_raw := Fin.castLEEmb (Nat.le_succ W_sub)
  have hTSub_read : read ((padCircuitWidth (emitSubtractor b1_Q) W_raw_Q).output t).toList =
      some ⟨W_raw, pSub.map (Layer.rename eSub)⟩ :=
    (padCircuitWidth_read_and_length (emitSubtractor b1_Q) W_raw_Q t pSub (Nat.le_succ W_sub)
      hSub_read (hQ 0).2.2.2).1
  let pTSub := pSub.map (Layer.rename eSub)
  -- Stage 4: `copyBorrow`
  obtain ⟨pCopy, hCopy_read, hCopy_dep, _, hCopy_act⟩ := emitCNOTClock_action W_raw_Q (smallQuery 1)
    (fun _ => addQ (mulQ (smallQuery 2) b1_Q) b_Q) (fun _ => W_sub_Q) (fun _ => smallQuery 1)
    t (fun _ => 2 * (b + 1) + b) (fun _ => W_sub) (fun _ => true)
    (hQ 0).2.2.2 (smallQuery_eval 1 t 0)
    (fun _ i _ => by simp only [addQ_eval, mulQ_eval, smallQuery_eval, (hQ i).1, (hQ i).2.1])
    (fun _ i _ => (hQ i).2.2.1)
    (fun _ i _ => smallQuery_eval 1 t i)
    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
    (fun j1 j2 h1 h2 hne => by omega)
  -- Stage 7: `flipF`
  let maskF : Fin W_raw → Bool := fun q => decide (q.val = W_sub)
  obtain ⟨pFlip, hFlip_read, hFlip_dep, _, hFlip_act⟩ := emitMaskX_read W_raw_Q
    (fun q => chooseEqQ q W_sub_Q (smallQuery 1) (smallQuery 0)) t maskF (hQ 0).2.2.2
    (fun gQ i hlt => by
      simp only [chooseEqQ_eval, (hQ i).2.2.1, smallQuery_eval, maskF]
      by_cases he : gQ.eval t i = W_sub <;> simp [he])
  -- Assemble `pRaw`
  let pRaw := pHA ++ (pLoad ++ (pTSub ++ (pCopy ++ (pTSub ++ (pLoad ++ (pFlip ++ pHA))))))
  have hRaw_read : read ((serialGen (emitRangeH W_raw_Q (smallQuery 0) b_Q)
      (serialGen (emitMaskX W_raw_Q (fun q => chooseLtQ q b1_Q (smallQuery 0)
        (chooseLtQ q (addQ b1_Q b_Q) (mBitQ (subQ q b1_Q)) (smallQuery 0))))
      (serialGen (padCircuitWidth (emitSubtractor b1_Q) W_raw_Q)
      (serialGen (emitCNOTClock W_raw_Q (smallQuery 1)
          (fun _ => addQ (mulQ (smallQuery 2) b1_Q) b_Q) (fun _ => W_sub_Q) (fun _ => smallQuery 1))
      (serialGen (padCircuitWidth (emitSubtractor b1_Q) W_raw_Q)
      (serialGen (emitMaskX W_raw_Q (fun q => chooseLtQ q b1_Q (smallQuery 0)
        (chooseLtQ q (addQ b1_Q b_Q) (mBitQ (subQ q b1_Q)) (smallQuery 0))))
      (serialGen (emitMaskX W_raw_Q (fun q => chooseEqQ q W_sub_Q (smallQuery 1) (smallQuery 0)))
        (emitRangeH W_raw_Q (smallQuery 0) b_Q)))))))).output t).toList = some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hHA_read
      (serialGen_read _ _ t W_raw _ _ hLoad_read
        (serialGen_read _ _ t W_raw _ _ hTSub_read
          (serialGen_read _ _ t W_raw _ _ hCopy_read
            (serialGen_read _ _ t W_raw _ _ hTSub_read
              (serialGen_read _ _ t W_raw _ _ hLoad_read
                (serialGen_read _ _ t W_raw _ _ hFlip_read hHA_read))))))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pSub + 15 := by
      simp only [pRaw, pHA, pTSub, depth, List.length_append, List.length_map, List.length_singleton]
      have d1 : pLoad.length = 4 := hLoad_dep
      have d2 : pCopy.length = 1 := hCopy_dep
      have d3 : pFlip.length = 4 := hFlip_dep
      have d4 : pSub.length = depth pSub := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitDyadicScalar bQ mBitQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitDyadicScalar, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  -- Evaluate `run pRaw (basis 0) 0 = (m : ℂ) / (2 : ℂ)^b`
  have hRaw_amp : run pRaw (basis (fun _ : Fin W_raw => false)) (fun _ => false) =
      (m : ℂ) / (2 : ℂ) ^ b := by
    let fLoad := maskFlipWord maskM
    let fSub := placedInvolutive fitsSub eSub (subtractorWord (b + 1))
    let fFlip := maskFlipWord maskF
    let fCopy : (Fin W_raw → Bool) → Fin W_raw → Bool := fun x q =>
      if h : ∃ g : Fin 1, true = true ∧ W_sub = q.val then
        xor (x q) (x ⟨2 * (b + 1) + b, by omega⟩)
      else x q
    have hCopy_at_f (x : Fin W_raw → Bool) :
        fCopy x ⟨W_sub, by omega⟩ = xor (x ⟨W_sub, by omega⟩) (x ⟨2 * (b + 1) + b, by omega⟩) := by
      have hex : ∃ g : Fin 1, true = true ∧ W_sub = (⟨W_sub, by omega⟩ : Fin W_raw).val :=
        ⟨⟨0, by decide⟩, rfl, rfl⟩
      dsimp only [fCopy]; rw [dite_eq_left hex]
    have hCopy_ne_f (x : Fin W_raw → Bool) (q : Fin W_raw) (hq : q.val ≠ W_sub) :
        fCopy x q = x q := by
      have hno : ¬ ∃ g : Fin 1, true = true ∧ W_sub = q.val := fun ⟨_, _, h⟩ => hq h.symm
      dsimp only [fCopy]; rw [dite_eq_right hno]
    have hfSub_outside (x : Fin W_raw → Bool) (q : Fin W_raw)
        (hq : ¬ (2 * (b + 1) ≤ q.val ∧ q.val < 3 * (b + 1))) : fSub x q = x q := by
      by_cases hmem : ∃ j : Fin (3 * (b + 1)), eSub ⟨j.val, j.isLt.trans_le fitsSub⟩ = q
      · obtain ⟨j, rfl⟩ := hmem
        dsimp only [fSub]; rw [placedInvolutive_at_data fitsSub eSub _ x j]
        dsimp [subtractorWord]; rw [ite_eq_right (by dsimp [eSub] at hq; omega)]
      · dsimp only [fSub, placedInvolutive]; rw [dite_eq_right hmem]
    have hSub_lt1 (r : Fin (b + 1)) : r.val < W_raw :=
      Nat.lt_succ_of_le ((Nat.lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left (b + 1) (by decide : 0 < 3))).le.trans fitsSub)
    have hSub_lt2 (r : Fin (b + 1)) : b + 1 + r.val < W_raw :=
      Nat.lt_succ_of_le ((Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (b + 1))
        (by simp [Nat.succ_mul, Nat.add_assoc])).le.trans fitsSub)
    have hSub_lt3 (j : Fin (b + 1)) : 2 * (b + 1) + j.val < W_raw :=
      Nat.lt_succ_of_le ((Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (2 * (b + 1)))
        (by simp [Nat.succ_mul])).le.trans fitsSub)
    have hfSub_at_out (x : Fin W_raw → Bool) (j : Fin (b + 1)) :
        fSub x ⟨2 * (b + 1) + j.val, hSub_lt3 j⟩ =
          xor (x ⟨2 * (b + 1) + j.val, hSub_lt3 j⟩)
            (((wordVal (fun r : Fin (b + 1) => x ⟨r.val, hSub_lt1 r⟩) : ZMod (2 ^ (b + 1))) -
              (wordVal (fun r : Fin (b + 1) => x ⟨b + 1 + r.val, hSub_lt2 r⟩) : ZMod (2 ^ (b + 1)))).val.testBit j.val) := by
      have hlt_data : 2 * (b + 1) + j.val < 3 * (b + 1) :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (2 * (b + 1))) (by simp [Nat.succ_mul])
      have he : eSub ⟨2 * (b + 1) + j.val, hlt_data.trans_le fitsSub⟩ =
          ⟨2 * (b + 1) + j.val, hSub_lt3 j⟩ := rfl
      dsimp only [fSub]
      rw [← he, placedInvolutive_at_data fitsSub eSub _ x ⟨2 * (b + 1) + j.val, hlt_data⟩]
      dsimp [subtractorWord]
      rw [ite_eq_left (Nat.le_add_right (2 * (b + 1)) j.val)]
      simp only [Nat.add_sub_cancel_left]
      rfl
    -- Step 1: `ξ1 = run pHA (basis 0)`
    let ξ1 := run pHA (basis (fun _ : Fin W_raw => false))
    have hξ1_eq (y : Fin W_raw → Bool) :
        ξ1 y = if (∀ q : Fin W_raw, b ≤ q.val → y q = false) then Slots.scale ^ b else 0 := by
      dsimp only [ξ1, pHA]
      rw [allH_rename_apply]
      by_cases hy : ∀ q : Fin W_raw, b ≤ q.val → y q = false
      · rw [ite_eq_left hy]
        rw [Finset.sum_eq_single (fun _ : Fin b => false)]
        · have hzero : (fun q : Fin W_raw =>
              if h : ∃ j : Fin b, eA j = q then (fun _ : Fin b => false) h.choose else y q) =
              fun _ => false := by
            funext q
            by_cases hq : ∃ j : Fin b, eA j = q
            · rw [dite_eq_left hq]
            · rw [dite_eq_right hq]
              apply hy q
              by_contra hlt
              exact hq ⟨⟨q.val, by omega⟩, Fin.ext (by dsimp [eA]; omega)⟩
          rw [hzero]
          simp [basis, Seed.Native.character, Slots.phase]
        · intro a _ ha
          have hne : (fun q : Fin W_raw =>
              if h : ∃ j : Fin b, eA j = q then a h.choose else y q) ≠ fun _ => false := by
            intro heq; apply ha; funext j
            have hq := congrFun heq (eA j)
            have hex : ∃ j' : Fin b, eA j' = eA j := ⟨j, rfl⟩
            rw [dite_eq_left hex] at hq
            have hch : hex.choose = j := eA.injective hex.choose_spec
            rwa [hch] at hq
          simp [basis, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hy]
        have hzero : ∀ a : Fin b → Bool,
            basis (fun _ : Fin W_raw => false)
              (fun q : Fin W_raw => if h : ∃ j : Fin b, eA j = q then a h.choose else y q) = 0 := by
          intro a
          have hne : (fun q : Fin W_raw =>
              if h : ∃ j : Fin b, eA j = q then a h.choose else y q) ≠ fun _ => false := by
            intro heq; apply hy; intro q hq
            have hno : ¬ ∃ j : Fin b, eA j = q := by
              rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eA] at hq; omega
            have h1 := congrFun heq q
            rwa [dite_eq_right hno] at h1
          simp [basis, hne]
        simp [hzero]
    -- Clean-scratch predicates for the two `pTSub` invocations
    have hc1 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_sub, 3 * (b + 1) ≤ j.val ∧ x (eSub j) = true) →
        (ξ1 ∘ fLoad) x = 0 := by
      intro x ⟨j, hj, hxt⟩
      dsimp only [Function.comp_apply]; rw [hξ1_eq]
      rw [ite_eq_right (fun hall => by
        have h0 := hall (eSub j) (by dsimp [eSub]; omega)
        dsimp [fLoad, maskFlipWord, maskM] at h0
        rw [ite_eq_right (by dsimp [eSub]; omega), Bool.xor_false, hxt] at h0; cases h0)]
    have hc2 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_sub, 3 * (b + 1) ≤ j.val ∧ x (eSub j) = true) →
        (((ξ1 ∘ fLoad) ∘ fSub) ∘ fCopy) x = 0 := by
      intro x ⟨j, hj, hxt⟩
      dsimp only [Function.comp_apply]; rw [hξ1_eq]
      rw [ite_eq_right (fun hall => by
        have h0 := hall (eSub j) (by dsimp [eSub]; omega)
        have hqlt : (eSub j).val < W_sub := j.isLt
        dsimp [fLoad, maskFlipWord, maskM] at h0
        rw [ite_eq_right (by dsimp [eSub]; omega), Bool.xor_false,
          hfSub_outside _ _ (by dsimp [eSub]; omega),
          hCopy_ne_f _ _ (by omega), hxt] at h0; cases h0)]
    -- Execute stages 1..7 on `basis 0`
    have hrun7 :
        run (pHA ++ (pLoad ++ (pTSub ++ (pCopy ++ (pTSub ++ (pLoad ++ pFlip))))))
          (basis (fun _ : Fin W_raw => false)) =
          (((((ξ1 ∘ fLoad) ∘ fSub) ∘ fCopy) ∘ fSub) ∘ fLoad) ∘ fFlip := by
      simp only [run_append]
      change run pFlip (run pLoad (run pTSub (run pCopy (run pTSub (run pLoad ξ1))))) = _
      rw [hLoad_act ξ1,
        placed_cleanPrefix_perm fitsSub eSub pSub (subtractorWord (b + 1)) hSub_act _ hc1,
        hCopy_act]
      change run pFlip (run pLoad (run pTSub (((ξ1 ∘ fLoad) ∘ fSub) ∘ fCopy))) = _
      rw [placed_cleanPrefix_perm fitsSub eSub pSub (subtractorWord (b + 1)) hSub_act _ hc2,
        hLoad_act, hFlip_act]
    have hRaw_split : pRaw =
        (pHA ++ (pLoad ++ (pTSub ++ (pCopy ++ (pTSub ++ (pLoad ++ pFlip)))))) ++ pHA := by
      simp [pRaw, List.append_assoc]
    rw [hRaw_split, run_append, hrun7]
    dsimp only [pHA]
    rw [allH_rename_apply]
    -- Simplify `character a (0 ∘ eA) = 1` and trace each `a : Fin b → Bool`
    have hterm (a : Fin b → Bool) :
        ((((((ξ1 ∘ fLoad) ∘ fSub) ∘ fCopy) ∘ fSub) ∘ fLoad) ∘ fFlip)
          (fun q => if h : ∃ j : Fin b, eA j = q then a h.choose else false) =
          if wordVal a < m then Slots.scale ^ b else 0 := by
      let y0 : Fin W_raw → Bool := fun q => if h : ∃ j : Fin b, eA j = q then a h.choose else false
      let y1 := fFlip y0
      let y2 := fLoad y1
      let y3 := fSub y2
      let y4 := fCopy y3
      let y5 := fSub y4
      let y6 := fLoad y5
      have hy0_lt (j : Fin b) : y0 ⟨j.val, by omega⟩ = a j := by
        have heA : eA j = ⟨j.val, by omega⟩ := Fin.ext (by dsimp [eA]; omega)
        have hex : ∃ j' : Fin b, eA j' = ⟨j.val, by omega⟩ := ⟨j, heA⟩
        dsimp only [y0]; rw [dite_eq_left hex]
        exact congrArg a (eA.injective (hex.choose_spec.trans heA.symm))
      have hy0_ge (q : Fin W_raw) (hq : b ≤ q.val) : y0 q = false := by
        have hno : ¬ ∃ j : Fin b, eA j = q := by rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eA] at hq; omega
        dsimp only [y0]; rw [dite_eq_right hno]
      have hy2_A : wordVal (fun r : Fin (b + 1) => y2 ⟨r.val, by omega⟩) = wordVal a := by
        unfold wordVal
        rw [Fin.sum_univ_castSucc]
        have hlast : y2 ⟨(Fin.last b : Fin (b + 1)).val, by omega⟩ = false := by
          dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
          rw [ite_eq_right (by omega), decide_eq_false (by omega), Bool.xor_false, Bool.xor_false]
          exact hy0_ge ⟨b, by omega⟩ le_rfl
        dsimp only
        rw [hlast, Bool.toNat_false, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro j _
        have hj : y2 ⟨(j.castSucc : Fin (b + 1)).val, by omega⟩ = a j := by
          dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
          rw [ite_eq_right (by omega), decide_eq_false (by omega), Bool.xor_false, Bool.xor_false]
          exact hy0_lt j
        rw [hj]; rfl
      have hy2_M : wordVal (fun r : Fin (b + 1) => y2 ⟨b + 1 + r.val, by omega⟩) = m := by
        unfold wordVal
        rw [Fin.sum_univ_castSucc]
        have hlast : y2 ⟨b + 1 + (Fin.last b : Fin (b + 1)).val, by omega⟩ = false := by
          dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
          rw [ite_eq_right (by omega), decide_eq_false (by omega), Bool.xor_false, Bool.xor_false]
          exact hy0_ge ⟨b + 1 + b, by omega⟩ (by dsimp; omega)
        dsimp only
        rw [hlast, Bool.toNat_false, zero_mul, add_zero]
        have hbits : ∑ j : Fin b, (y2 ⟨b + 1 + (j.castSucc : Fin (b + 1)).val, by omega⟩).toNat * 2 ^ (j.castSucc : Fin (b + 1)).val =
            ∑ j : Fin b, 2 ^ j.val * (m.testBit j.val).toNat := by
          apply Finset.sum_congr rfl; intro j _
          have hj : y2 ⟨b + 1 + (j.castSucc : Fin (b + 1)).val, by omega⟩ = m.testBit j.val := by
            dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
            rw [ite_eq_left (by omega), decide_eq_false (by omega), Bool.xor_false,
              hy0_ge ⟨b + 1 + j.val, by omega⟩ (by dsimp; omega), Bool.false_xor,
              show b + 1 + j.val - (b + 1) = j.val by omega]
          rw [hj, Nat.mul_comm]; rfl
        rw [hbits, Exact.CatalyticQFT.maskBinary_weight b m hm_lt]
      have hborrow : y3 ⟨2 * (b + 1) + b, by omega⟩ = decide (wordVal a < m) := by
        dsimp only [y3]
        have h0 := hfSub_at_out y2 ⟨b, by omega⟩
        rw [hy2_A, hy2_M, subtractor_borrow_bit b (wordVal a) m (wordVal_lt a) hm_lt] at h0
        have hy2_out : y2 ⟨2 * (b + 1) + b, by omega⟩ = false := by
          dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
          rw [ite_eq_right (by omega), decide_eq_false (by omega), Bool.xor_false, Bool.xor_false]
          exact hy0_ge ⟨2 * (b + 1) + b, by omega⟩ (by dsimp; omega)
        rw [hy2_out, Bool.false_xor] at h0
        exact h0
      have hy4_lt (q : Fin W_raw) (hq : q.val < W_sub) : y4 q = y3 q :=
        hCopy_ne_f y3 q (by omega)
      have hy4_f : y4 ⟨W_sub, by omega⟩ = !(decide (wordVal a < m)) := by
        dsimp only [y4]
        rw [hCopy_at_f y3, hborrow]
        have hy3_f : y3 ⟨W_sub, by omega⟩ = true := by
          dsimp only [y3]
          rw [hfSub_outside y2 ⟨W_sub, by omega⟩ (by dsimp; omega)]
          dsimp [y2, fLoad, maskFlipWord, maskM, y1, fFlip, maskF]
          rw [ite_eq_right (by omega), decide_eq_true rfl, Bool.xor_false,
            hy0_ge ⟨W_sub, by omega⟩ (by dsimp; omega), Bool.false_xor]
        rw [hy3_f, Bool.true_xor]
      have hy5_lt (q : Fin W_raw) (hq : q.val < W_sub) : y5 q = y2 q := by
        by_cases hout : 2 * (b + 1) ≤ q.val ∧ q.val < 3 * (b + 1)
        · let j : Fin (b + 1) := ⟨q.val - 2 * (b + 1), by omega⟩
          have hq_eq : q = ⟨2 * (b + 1) + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hq_eq]
          dsimp only [y5]
          rw [hfSub_at_out y4 j]
          have hA4 : (fun r : Fin (b + 1) => y4 ⟨r.val, by omega⟩) =
              fun r : Fin (b + 1) => y2 ⟨r.val, by omega⟩ := by
            funext r
            rw [hy4_lt ⟨r.val, by omega⟩ (by dsimp; omega)]
            exact hfSub_outside y2 ⟨r.val, by omega⟩ (by dsimp; omega)
          have hB4 : (fun r : Fin (b + 1) => y4 ⟨b + 1 + r.val, by omega⟩) =
              fun r : Fin (b + 1) => y2 ⟨b + 1 + r.val, by omega⟩ := by
            funext r
            rw [hy4_lt ⟨b + 1 + r.val, by omega⟩ (by dsimp; omega)]
            exact hfSub_outside y2 ⟨b + 1 + r.val, by omega⟩ (by dsimp; omega)
          rw [hA4, hB4, hy4_lt ⟨2 * (b + 1) + j.val, by omega⟩ (by dsimp; omega)]
          dsimp only [y3]
          rw [hfSub_at_out y2 j, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · dsimp only [y5]
          rw [hfSub_outside y4 q hout, hy4_lt q hq]
          dsimp only [y3]
          exact hfSub_outside y2 q hout
      have hy5_f : y5 ⟨W_sub, by omega⟩ = !(decide (wordVal a < m)) := by
        dsimp only [y5]
        rw [hfSub_outside y4 ⟨W_sub, by omega⟩ (by dsimp; omega)]
        exact hy4_f
      have hy6_ge (q : Fin W_raw) (hq : b ≤ q.val) :
          y6 q = if q.val = W_sub then !(decide (wordVal a < m)) else false := by
        by_cases hqf : q.val = W_sub
        · rw [ite_eq_left hqf]
          have hq_eq : q = ⟨W_sub, by omega⟩ := Fin.ext hqf
          rw [hq_eq]
          dsimp [y6, fLoad, maskFlipWord, maskM]
          rw [ite_eq_right (by omega), Bool.xor_false]
          exact hy5_f
        · rw [ite_eq_right hqf]
          have hq_lt : q.val < W_sub := by have := q.isLt; omega
          dsimp only [y6]
          change xor (y5 q) (maskM q) = false
          rw [hy5_lt q hq_lt]
          dsimp [y2, fLoad, maskFlipWord, y1, fFlip, maskF]
          rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, decide_eq_false hqf, Bool.xor_false]
          exact hy0_ge q hq
      change ξ1 y6 = _
      rw [hξ1_eq y6]
      have hall_iff : (∀ q : Fin W_raw, b ≤ q.val → y6 q = false) ↔ wordVal a < m := by
        constructor
        · intro hall
          have hf := hall ⟨W_sub, by omega⟩ (by dsimp; omega)
          rw [hy6_ge ⟨W_sub, by omega⟩ (by dsimp; omega), ite_eq_left rfl] at hf
          cases hdec : decide (wordVal a < m) with
          | true => exact of_decide_eq_true hdec
          | false => rw [hdec] at hf; cases hf
        · intro hlt q hq
          rw [hy6_ge q hq]
          split_ifs
          · rw [decide_eq_true hlt]; rfl
          · rfl
      by_cases hlt : wordVal a < m
      · rw [ite_eq_left (hall_iff.mpr hlt), ite_eq_left hlt]
      · rw [ite_eq_right (fun h => hlt (hall_iff.mp h)), ite_eq_right hlt]
    have hsum : (∑ a : Fin b → Bool,
          ((((((ξ1 ∘ fLoad) ∘ fSub) ∘ fCopy) ∘ fSub) ∘ fLoad) ∘ fFlip)
            (fun q => if h : ∃ j : Fin b, eA j = q then a h.choose else false) *
            Seed.Native.character a ((fun _ => false) ∘ eA)) =
        (m : ℂ) * Slots.scale ^ b := by
      calc
        _ = ∑ a : Fin b → Bool, if wordVal a < m then Slots.scale ^ b else 0 := by
          apply Finset.sum_congr rfl; intro a _
          rw [hterm a]
          have hch : Seed.Native.character a ((fun _ : Fin W_raw => false) ∘ eA) = 1 := by
            simp [Seed.Native.character, Slots.phase]
          rw [hch, mul_one]
        _ = ((Finset.univ.filter (fun a : Fin b → Bool => wordVal a < m)).card : ℂ) * Slots.scale ^ b := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = (m : ℂ) * Slots.scale ^ b := by rw [card_wordVal_lt b m hm_lt.le]
    rw [hsum]
    calc
      Slots.scale ^ b * ((m : ℂ) * Slots.scale ^ b)
          = (m : ℂ) * (Slots.scale ^ b * Slots.scale ^ b) := by ring
      _ = (m : ℂ) * ((2 : ℂ) ^ b)⁻¹ := by rw [slots_scale_pow_mul_self]
      _ = (m : ℂ) / (2 : ℂ) ^ b := by rw [div_eq_mul_inv]
  -- Lift amplitude through `MainUniform.compileStep` and derive `Inverse.compact` by conjugate symmetry
  have hq_amp : run q (basis (fun _ : Fin W => false)) (fun _ => false) = (m : ℂ) / (2 : ℂ) ^ b := by
    rw [basis_zero_eq_cleanPrefix fitsFin, hq_act]
    simp only [cleanPrefix, relabel, cleanInput, Function.comp_apply, implies_true, ↓reduceIte]
    exact hRaw_amp
  have hq_inv_amp : run (Inverse.compact q) (basis (fun _ : Fin W => false)) (fun _ => false) =
      (m : ℂ) / (2 : ℂ) ^ b := by
    rw [compact_basis_zero_amp, hq_amp]
    simp [map_div₀, map_pow, Complex.conj_ofNat]
  exact ⟨W, q, hq_read', hq_dep, read_width_lt_transducer_deg (emitDyadicScalar bQ mBitQ) q hq_read',
    hq_amp, hq_inv_amp⟩

theorem emitDyadicScalar_workspace (bQ : Query) (mBitQ : Query → Query) :
    ∃ C, ∀ N, (emitDyadicScalar bQ mBitQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitDyadicScalar bQ mBitQ).workspaceBits_le⟩

/-! ## Section 3: Constant-depth attenuated Fourier block (`emitAttenuatedFourier`) -/

/-- Phase kickback of `inPlaceAddInv n` on `gradient n`: multiplying the second register by
`inPlaceAddInv` multiplies the state by `ZMod.stdAddChar (wordResidue (wordValue e))` while leaving
`gradient n` unchanged. -/
theorem inPlaceAddInv_gradient_phase (n : ℕ) (e g : Fin n → Bool) :
    gradient n (fun j : Fin n =>
      inPlaceAddInv n (fun q : Fin (2 * n) =>
        if h : q.val < n then e ⟨q.val, h⟩ else g ⟨q.val - n, by omega⟩) ⟨n + j.val, by omega⟩) =
      ZMod.stdAddChar (wordResidue (wordValue e)) * gradient n g := by
  let x : Fin (2 * n) → Bool := fun q => if h : q.val < n then e ⟨q.val, h⟩ else g ⟨q.val - n, by omega⟩
  have hx_inl : (x ∘ wordsEquiv n) ∘ Sum.inl = e := by
    funext j; simp only [Function.comp_apply, x, wordsEquiv_inl_val, j.isLt, ↓reduceDIte]
  have hx_inr : (x ∘ wordsEquiv n) ∘ Sum.inr = g := by
    funext j
    simp only [Function.comp_apply, x, wordsEquiv_inr_val, show ¬ (n + j.val < n) by omega, ↓reduceDIte]
    exact congrArg g (Fin.ext (by dsimp; omega))
  have hsub := inPlaceAddInv_eq_subtraction n x
  have hfn : (fun j : Fin n => inPlaceAddInv n x ⟨n + j.val, by omega⟩) =
      Exact.SubtractionWrite.subtraction (x ∘ wordsEquiv n) ∘ Sum.inr := by
    funext j
    have h1 := congrFun hsub (.inr j)
    dsimp only [Function.comp_apply] at h1 ⊢
    rw [← h1]
    exact congrArg (inPlaceAddInv n x) (Fin.ext (wordsEquiv_inr_val n j).symm)
  rw [hfn]
  have henc : Exact.SubtractionPreparation.encode (wordValue e) (wordValue g) = x ∘ wordsEquiv n := by
    funext u; rcases u with j | j
    · change wordEquiv n (wordValue e) j = _
      dsimp only [wordValue]; rw [(wordEquiv n).apply_symm_apply e]; exact (congrFun hx_inl j).symm
    · change wordEquiv n (wordValue g) j = _
      dsimp only [wordValue]; rw [(wordEquiv n).apply_symm_apply g]; exact (congrFun hx_inr j).symm
  rw [← henc, Exact.SubtractionWrite.subtraction_correct]
  change gradient n (wordEquiv n (wordValue g - wordValue e)) = _
  rw [gradient_character, gradient_character]
  simp only [wordCharacter, maskedCharacter, wordValue, Equiv.symm_apply_apply, wordResidue_sub]
  have hchar : ZMod.stdAddChar ((-1 : ZMod (2 ^ n)) * (wordResidue ((wordEquiv n).symm g) -
        wordResidue ((wordEquiv n).symm e))) =
      ZMod.stdAddChar (wordResidue ((wordEquiv n).symm e)) *
        ZMod.stdAddChar ((-1 : ZMod (2 ^ n)) * wordResidue ((wordEquiv n).symm g)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [hchar]
  ring

/-- Constant-depth (`≤ H₀`), strict-logspace attenuated Fourier block emitter on `Words n ⊕ Fin work`
(via `wordsWorkOfFlat`), implementing `((2 : ℂ)^n)⁻¹ • maskWordFourier n` forward and
`((2 : ℂ)^n)⁻¹ • maskWordFourierInverse n` via `Inverse.compact`. -/
noncomputable def emitAttenuatedFourier (nQ : Query) : Transducer :=
  let n := constQ nQ
  let prodM := emitMaskProduct n
  let addM := emitInPlaceAdder n
  let W_prod := constQ (declaredCircuitWidth prodM)
  let W_add := constQ (declaredCircuitWidth addM)
  let prodScr := subQ W_prod (mulQ (smallQuery 3) n)
  let addScr := subQ W_add (mulQ (smallQuery 2) n)
  let prodScrBase := mulQ (smallQuery 5) n
  let addScrBase := addQ prodScrBase prodScr
  let W := addQ addScrBase addScr
  let hFE := emitRangeH W (mulQ (smallQuery 2) n) (mulQ (smallQuery 2) n)
  let prodPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n j'
        (chooseLtQ j' (mulQ (smallQuery 2) n) (addQ (mulQ (smallQuery 2) n) (subQ j' n))
          (chooseLtQ j' (mulQ (smallQuery 3) n) (addQ (mulQ (smallQuery 4) n) (subQ j' (mulQ (smallQuery 2) n)))
            (addQ prodScrBase (subQ j' (mulQ (smallQuery 3) n)))))) j
  let tProd := routeCircuit prodM W prodPort
  let addPort (j : Query) : Query :=
    clampWireQ W (fun j' =>
      chooseLtQ j' n (addQ (mulQ (smallQuery 4) n) j')
        (chooseLtQ j' (mulQ (smallQuery 2) n) j'
          (addQ addScrBase (subQ j' (mulQ (smallQuery 2) n))))) j
  let tAdd := routeCircuit addM W addPort
  let hData := emitRangeH W (smallQuery 0) n
  let swapDF := emitSwapBank W n id (fun j => addQ (mulQ (smallQuery 2) n) j) (fun _ => smallQuery 1)
  let raw := serialGen hFE (serialGen tProd (serialGen tAdd (serialGen tProd (serialGen hData swapDF))))
  MainUniform.compileStep.comp raw

theorem emitAttenuatedFourier_exact (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    ∃ (W : ℕ) (fits : 2 * n ≤ W) (p : Program (Fin W)),
      read ((emitAttenuatedFourier nQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitAttenuatedFourier nQ).lengthQuery.outputDegree ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) (((2 : ℂ) ^ n)⁻¹ • maskWordFourier n ψ)) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run (Inverse.compact p) (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n) (((2 : ℂ) ^ n)⁻¹ • maskWordFourierInverse n ψ)) := by
  let n_Q := constQ nQ
  have hn' : n_Q.eval t 0 = n := by rw [constQ_eval, hn]
  obtain ⟨W_prod, fitsProd, pProd, hProd_read, hProd_dep, _, hProd_act⟩ := emitMaskProduct_exact n_Q t hn'
  obtain ⟨clProd, hbytesProd, _⟩ := decodedWidthSource (emitMaskProduct n_Q) t pProd hProd_read
  have hWprod : (declaredCircuitWidth (emitMaskProduct n_Q)).eval t 0 = W_prod :=
    declaredCircuitWidth_coded _ t ⟨W_prod, clProd⟩ hbytesProd 0
  obtain ⟨W_add, fitsAdd, pAdd, hAdd_read, hAdd_dep, _, hAdd_act⟩ := emitInPlaceAdder_exact n_Q t hn'
  obtain ⟨clAdd, hbytesAdd, _⟩ := decodedWidthSource (emitInPlaceAdder n_Q) t pAdd hAdd_read
  have hWadd : (declaredCircuitWidth (emitInPlaceAdder n_Q)).eval t 0 = W_add :=
    declaredCircuitWidth_coded _ t ⟨W_add, clAdd⟩ hbytesAdd 0
  let prodScr := W_prod - 3 * n
  let addScr := W_add - 2 * n
  let prodScrBase := 5 * n
  let addScrBase := prodScrBase + prodScr
  let W_raw := addScrBase + addScr
  let W_prod_Q := constQ (declaredCircuitWidth (emitMaskProduct n_Q))
  let W_add_Q := constQ (declaredCircuitWidth (emitInPlaceAdder n_Q))
  let prodScr_Q := subQ W_prod_Q (mulQ (smallQuery 3) n_Q)
  let addScr_Q := subQ W_add_Q (mulQ (smallQuery 2) n_Q)
  let prodScrBase_Q := mulQ (smallQuery 5) n_Q
  let addScrBase_Q := addQ prodScrBase_Q prodScr_Q
  let W_raw_Q := addQ addScrBase_Q addScr_Q
  have hQ (i : ℕ) : n_Q.eval t i = n ∧ W_prod_Q.eval t i = W_prod ∧ W_add_Q.eval t i = W_add ∧
      prodScr_Q.eval t i = prodScr ∧ addScr_Q.eval t i = addScr ∧
      prodScrBase_Q.eval t i = prodScrBase ∧ addScrBase_Q.eval t i = addScrBase ∧
      W_raw_Q.eval t i = W_raw := by
    have h1 : n_Q.eval t i = n := by rw [constQ_eval, hn]
    have h2 : W_prod_Q.eval t i = W_prod := by rw [constQ_eval, hWprod]
    have h3 : W_add_Q.eval t i = W_add := by rw [constQ_eval, hWadd]
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [prodScr_Q, addScr_Q, prodScrBase_Q, addScrBase_Q, W_raw_Q,
      addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval, h1, h2, h3] <;> rfl
  -- Stage 1: `hFE` on `[2*n, 4*n)`
  let eFE : Fin (2 * n) ↪ Fin W_raw :=
    ⟨fun j => ⟨2 * n + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hHFE_read : read ((emitRangeH W_raw_Q (mulQ (smallQuery 2) n_Q) (mulQ (smallQuery 2) n_Q)).output t).toList =
      some ⟨W_raw, [Seed.Native.allH (2 * n)].map (Layer.rename eFE)⟩ :=
    emitRangeH_read W_raw_Q (mulQ (smallQuery 2) n_Q) (mulQ (smallQuery 2) n_Q) t
      (hQ 0).2.2.2.2.2.2.2 (by simp only [mulQ_eval, smallQuery_eval, (hQ 0).1])
      (by simp only [mulQ_eval, smallQuery_eval, (hQ 0).1]) (by omega)
  let pHFE := [Seed.Native.allH (2 * n)].map (Layer.rename eFE)
  -- Stage 2 & 4: `tProd`
  have heProd_lt (j : Fin W_prod) :
      (if j.val < n then j.val
       else if j.val < 2 * n then 2 * n + (j.val - n)
       else if j.val < 3 * n then 4 * n + (j.val - 2 * n)
       else prodScrBase + (j.val - 3 * n)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eProd : Fin W_prod ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < n then j.val
      else if j.val < 2 * n then 2 * n + (j.val - n)
      else if j.val < 3 * n then 4 * n + (j.val - 2 * n)
      else prodScrBase + (j.val - 3 * n), heProd_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let prodPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' n_Q j'
        (chooseLtQ j' (mulQ (smallQuery 2) n_Q) (addQ (mulQ (smallQuery 2) n_Q) (subQ j' n_Q))
          (chooseLtQ j' (mulQ (smallQuery 3) n_Q) (addQ (mulQ (smallQuery 4) n_Q) (subQ j' (mulQ (smallQuery 2) n_Q)))
            (addQ prodScrBase_Q (subQ j' (mulQ (smallQuery 3) n_Q)))))) j
  have ⟨hTProd_read, _⟩ := routeCircuit_read_of_read (emitMaskProduct n_Q) W_raw_Q prodPort t
    (fun j => let v := if j < n then j else if j < 2 * n then 2 * n + (j - n)
      else if j < 3 * n then 4 * n + (j - 2 * n) else prodScrBase + (j - 3 * n); if v < W_raw then v else 0)
    pProd eProd hProd_read (fun i => (hQ i).2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [prodPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, hq.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2])
    (fun j => by dsimp [eProd]; rw [ite_eq_left (heProd_lt j)])
    (fun j => clamp_le _ W_raw)
  let pTProd := pProd.map (Layer.rename eProd)
  -- Stage 3: `tAdd`
  have heAdd_lt (j : Fin W_add) :
      (if j.val < n then 4 * n + j.val
       else if j.val < 2 * n then j.val
       else addScrBase + (j.val - 2 * n)) < W_raw := by
    have := j.isLt; split_ifs <;> omega
  let eAdd : Fin W_add ↪ Fin W_raw :=
    ⟨fun j => ⟨if j.val < n then 4 * n + j.val
      else if j.val < 2 * n then j.val
      else addScrBase + (j.val - 2 * n), heAdd_lt j⟩, by
      intro a b hab; have h := congrArg Fin.val hab; dsimp at h
      split_ifs at h <;> exact Fin.ext (by omega)⟩
  let addPort (j : Query) : Query :=
    clampWireQ W_raw_Q (fun j' =>
      chooseLtQ j' n_Q (addQ (mulQ (smallQuery 4) n_Q) j')
        (chooseLtQ j' (mulQ (smallQuery 2) n_Q) j'
          (addQ addScrBase_Q (subQ j' (mulQ (smallQuery 2) n_Q))))) j
  have ⟨hTAdd_read, _⟩ := routeCircuit_read_of_read (emitInPlaceAdder n_Q) W_raw_Q addPort t
    (fun j => let v := if j < n then 4 * n + j else if j < 2 * n then j
      else addScrBase + (j - 2 * n); if v < W_raw then v else 0)
    pAdd eAdd hAdd_read (fun i => (hQ i).2.2.2.2.2.2.2)
    (fun q i => by
      have hq := hQ i
      simp only [addPort, clampWireQ, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        smallQuery_eval, hq.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2])
    (fun j => by dsimp [eAdd]; rw [ite_eq_left (heAdd_lt j)])
    (fun j => clamp_le _ W_raw)
  let pTAdd := pAdd.map (Layer.rename eAdd)
  -- Stage 5: `hData` on `[0, n)`
  let eData : Fin n ↪ Fin W_raw :=
    ⟨fun j => ⟨0 + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hHData_read : read ((emitRangeH W_raw_Q (smallQuery 0) n_Q).output t).toList =
      some ⟨W_raw, [Seed.Native.allH n].map (Layer.rename eData)⟩ :=
    emitRangeH_read W_raw_Q (smallQuery 0) n_Q t
      (hQ 0).2.2.2.2.2.2.2 (smallQuery_eval 0 t 0) (hQ 0).1 (by omega)
  let pHData := [Seed.Native.allH n].map (Layer.rename eData)
  -- Stage 6: `swapDF` swapping `[0, n)` and `[2*n, 3*n)`
  obtain ⟨pSwap, hSwap_read, hSwap_dep, _, hSwap_act⟩ := emitSwapBank_read W_raw_Q n_Q id
    (fun j => addQ (mulQ (smallQuery 2) n_Q) j) (fun _ => smallQuery 1) t
    id (fun j => 2 * n + j) (fun _ => true)
    (hQ 0).2.2.2.2.2.2.2 (hQ 0).1
    (fun _ _ _ => rfl)
    (fun gQ i _ => by simp only [addQ_eval, mulQ_eval, smallQuery_eval, (hQ i).1])
    (fun _ i _ => smallQuery_eval 1 t i)
    (fun j hj => by dsimp; omega) (fun j hj => by omega) (fun j hj => by dsimp; omega)
    (fun j1 j2 h1 h2 hne => ⟨hne, by dsimp; omega, by dsimp; omega, by omega⟩)
  -- Assemble `pRaw`
  let pRaw := pHFE ++ (pTProd ++ (pTAdd ++ (pTProd ++ (pHData ++ pSwap))))
  have hRaw_read : read ((serialGen (emitRangeH W_raw_Q (mulQ (smallQuery 2) n_Q) (mulQ (smallQuery 2) n_Q))
      (serialGen (routeCircuit (emitMaskProduct n_Q) W_raw_Q prodPort)
      (serialGen (routeCircuit (emitInPlaceAdder n_Q) W_raw_Q addPort)
      (serialGen (routeCircuit (emitMaskProduct n_Q) W_raw_Q prodPort)
      (serialGen (emitRangeH W_raw_Q (smallQuery 0) n_Q)
        (emitSwapBank W_raw_Q n_Q id (fun j => addQ (mulQ (smallQuery 2) n_Q) j) (fun _ => smallQuery 1))))))).output t).toList =
      some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hHFE_read
      (serialGen_read _ _ t W_raw _ _ hTProd_read
        (serialGen_read _ _ t W_raw _ _ hTAdd_read
          (serialGen_read _ _ t W_raw _ _ hTProd_read
            (serialGen_read _ _ t W_raw _ _ hHData_read hSwap_read))))
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = 2 * depth pProd + depth pAdd + 5 := by
      simp only [pRaw, pHFE, pTProd, pTAdd, pHData, depth, List.length_append, List.length_map,
        List.length_singleton]
      have d1 : pSwap.length = 3 := hSwap_dep
      have d2 : pProd.length = depth pProd := rfl
      have d3 : pAdd.length = depth pAdd := rfl
      omega
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitAttenuatedFourier nQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitAttenuatedFourier, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : 2 * n ≤ W_raw := by omega
  -- Define core embedding `embedCore (φ : Ket (Fin (3 * n))) : Ket (Fin W_raw)`
  -- where core coordinates are `data` `[0, n)`, `fourierOut` `[2*n, 3*n)`, `extra` `[3*n, 4*n)`,
  -- catalyst `grad` is `[n, 2*n)`, and ancillas are `[4*n, W_raw)`.
  let coreOf (x : Fin W_raw → Bool) : Fin (3 * n) → Bool := fun j =>
    if h1 : j.val < n then x ⟨j.val, by omega⟩
    else x ⟨n + j.val, by omega⟩
  let gradOf (x : Fin W_raw → Bool) : Fin n → Bool := fun j => x ⟨n + j.val, by omega⟩
  let embedCore (φ : Ket (Fin (3 * n))) : Ket (Fin W_raw) := fun x =>
    if ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false then
      φ (coreOf x) * gradient n (gradOf x)
    else 0
  -- Action of the phase sandwich `pTProd ++ (pTAdd ++ pTProd)` on any `embedCore φ`
  let diagPhase (φ : Ket (Fin (3 * n))) : Ket (Fin (3 * n)) := fun u =>
    ZMod.stdAddChar (wordResidue (wordValue (fun j : Fin n => u ⟨j.val, by omega⟩)) *
      wordResidue (wordValue (fun j : Fin n => u ⟨n + j.val, by omega⟩))) * φ u
  have hPhase_act (φ : Ket (Fin (3 * n))) :
      run (pTProd ++ (pTAdd ++ pTProd)) (embedCore φ) = embedCore (diagPhase φ) := by
    let fProd := placedInvolutive fitsProd eProd (maskProductWord n)
    let fAdd := placedInvolutive fitsAdd eAdd (inPlaceAddInv n)
    have hfProd_out (x : Fin W_raw → Bool) (q : Fin W_raw)
        (hq : ¬ (4 * n ≤ q.val ∧ q.val < 5 * n)) : fProd x q = x q := by
      by_cases hmem : ∃ j : Fin (3 * n), eProd ⟨j.val, j.isLt.trans_le fitsProd⟩ = q
      · obtain ⟨j, rfl⟩ := hmem
        dsimp only [fProd]; rw [placedInvolutive_at_data fitsProd eProd _ x j]
        dsimp [maskProductWord]; rw [ite_eq_right (by
          dsimp [eProd] at hq
          by_cases h1 : j.val < n
          · omega
          · by_cases h2 : j.val < 2 * n
            · omega
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left j.isLt] at hq; omega)]
      · dsimp only [fProd, placedInvolutive]; rw [dite_eq_right hmem]
    have hfProd_exp (x : Fin W_raw → Bool) (j : Fin n) :
        fProd x ⟨4 * n + j.val, by omega⟩ =
          xor (x ⟨4 * n + j.val, by omega⟩)
            ((wordVal (fun r : Fin n => x ⟨r.val, by omega⟩) *
              wordVal (fun r : Fin n => x ⟨2 * n + r.val, by omega⟩)).testBit j.val) := by
      have he : eProd ⟨2 * n + j.val, by omega⟩ = ⟨4 * n + j.val, by omega⟩ := by
        apply Fin.ext; dsimp [eProd]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      dsimp only [fProd]
      rw [← he, placedInvolutive_at_data fitsProd eProd _ x ⟨2 * n + j.val, by omega⟩]
      dsimp [maskProductWord]
      rw [ite_eq_left (by omega), show 2 * n + j.val - 2 * n = j.val by omega, he]
      apply congrArg (xor _)
      apply congrArg (fun v : ℕ => v.testBit j.val)
      apply congrArg₂ (· * ·)
      · apply congrArg wordVal; funext r; apply congrArg x; apply Fin.ext
        dsimp [eProd, wordA]; rw [ite_eq_left r.isLt]
      · apply congrArg wordVal; funext r; apply congrArg x; apply Fin.ext
        dsimp [eProd, wordB]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    have hfAdd_out (x : Fin W_raw → Bool) (q : Fin W_raw)
        (hq : ¬ (n ≤ q.val ∧ q.val < 2 * n)) : fAdd x q = x q := by
      by_cases hmem : ∃ j : Fin (2 * n), eAdd ⟨j.val, j.isLt.trans_le fitsAdd⟩ = q
      · obtain ⟨j, rfl⟩ := hmem
        dsimp only [fAdd]; rw [placedInvolutive_at_data fitsAdd eAdd _ x j]
        dsimp [inPlaceAddInv]; rw [ite_eq_right (by
          dsimp [eAdd] at hq
          by_cases h1 : j.val < n
          · omega
          · rw [ite_eq_right h1, ite_eq_left j.isLt] at hq; omega)]
      · dsimp only [fAdd, placedInvolutive]; rw [dite_eq_right hmem]
    have hfAdd_grad (x : Fin W_raw → Bool) (j : Fin n) :
        fAdd x ⟨n + j.val, by omega⟩ =
          inPlaceAddInv n (fun q : Fin (2 * n) =>
            if h : q.val < n then x ⟨4 * n + q.val, by omega⟩
            else x ⟨n + (q.val - n), by omega⟩) ⟨n + j.val, by omega⟩ := by
      have he : eAdd ⟨n + j.val, by omega⟩ = ⟨n + j.val, by omega⟩ := by
        apply Fin.ext; dsimp [eAdd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only [fAdd]
      rw [← he, placedInvolutive_at_data fitsAdd eAdd _ x ⟨n + j.val, by omega⟩]
      apply congrArg (fun v => inPlaceAddInv n v ⟨n + j.val, by omega⟩)
      funext q
      by_cases hq : q.val < n
      · rw [dite_eq_left hq]; apply congrArg x; apply Fin.ext; dsimp [eAdd]; rw [ite_eq_left hq]
      · rw [dite_eq_right hq]; apply congrArg x; apply Fin.ext
        dsimp [eAdd]; rw [ite_eq_right hq, ite_eq_left q.isLt]; omega
    have hcP1 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_prod, 3 * n ≤ j.val ∧ x (eProd j) = true) →
        embedCore φ x = 0 := by
      intro x ⟨j, hj, hxt⟩
      dsimp only [embedCore]
      have hge : 4 * n ≤ (eProd j).val := by
        dsimp [eProd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [ite_eq_right (fun h => by have := h (eProd j) hge; rw [hxt] at this; cases this)]
    have hcAdd : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_add, 2 * n ≤ j.val ∧ x (eAdd j) = true) →
        (embedCore φ ∘ fProd) x = 0 := by
      intro x ⟨j, hj, hxt⟩
      dsimp only [Function.comp_apply, embedCore]
      have hge : addScrBase ≤ (eAdd j).val := by
        dsimp [eAdd]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [ite_eq_right (fun h => by
        have := h (eAdd j) (by omega)
        rw [hfProd_out x _ (by omega), hxt] at this; cases this)]
    have hcP2 : ∀ x : Fin W_raw → Bool, (∃ j : Fin W_prod, 3 * n ≤ j.val ∧ x (eProd j) = true) →
        ((embedCore φ ∘ fProd) ∘ fAdd) x = 0 := by
      intro x ⟨j, hj, hxt⟩
      dsimp only [Function.comp_apply, embedCore]
      have hge : prodScrBase ≤ (eProd j).val := by
        dsimp [eProd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [ite_eq_right (fun h => by
        have := h (eProd j) (by omega)
        rw [hfProd_out _ _ (by omega), hfAdd_out _ _ (by omega), hxt] at this; cases this)]
    simp only [run_append]
    rw [placed_cleanPrefix_perm fitsProd eProd pProd (maskProductWord n) hProd_act _ hcP1,
      placed_cleanPrefix_perm fitsAdd eAdd pAdd (inPlaceAddInv n) hAdd_act _ hcAdd,
      placed_cleanPrefix_perm fitsProd eProd pProd (maskProductWord n) hProd_act _ hcP2]
    funext x
    dsimp only [Function.comp_apply, embedCore, diagPhase]
    let y1 := fProd x
    let y2 := fAdd y1
    let y3 := fProd y2
    have hy3_ge (q : Fin W_raw) (hq : 4 * n ≤ q.val) : y3 q = x q := by
      by_cases hexp : q.val < 5 * n
      · let j : Fin n := ⟨q.val - 4 * n, by omega⟩
        have hq_eq : q = ⟨4 * n + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hq_eq]
        dsimp only [y3]
        rw [hfProd_exp y2 j]
        have hdata : (fun r : Fin n => y2 ⟨r.val, by omega⟩) = fun r : Fin n => x ⟨r.val, by omega⟩ := by
          funext r
          dsimp only [y2]
          rw [hfAdd_out y1 ⟨r.val, by omega⟩ (by dsimp; omega)]
          dsimp only [y1]
          exact hfProd_out x ⟨r.val, by omega⟩ (by dsimp; omega)
        have hfout : (fun r : Fin n => y2 ⟨2 * n + r.val, by omega⟩) =
            fun r : Fin n => x ⟨2 * n + r.val, by omega⟩ := by
          funext r
          dsimp only [y2]
          rw [hfAdd_out y1 ⟨2 * n + r.val, by omega⟩ (by dsimp; omega)]
          dsimp only [y1]
          exact hfProd_out x ⟨2 * n + r.val, by omega⟩ (by dsimp; omega)
        rw [hdata, hfout]
        dsimp only [y2]
        rw [hfAdd_out y1 ⟨4 * n + j.val, by omega⟩ (by dsimp; omega)]
        dsimp only [y1]
        rw [hfProd_exp x j, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · dsimp only [y3]
        rw [hfProd_out y2 q (by omega)]
        dsimp only [y2]
        rw [hfAdd_out y1 q (by omega)]
        dsimp only [y1]
        exact hfProd_out x q (by omega)
    have hc_iff : (∀ q : Fin W_raw, 4 * n ≤ q.val → y3 q = false) ↔
        (∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false) :=
      forall_congr' fun q => imp_congr_right fun hq => by rw [hy3_ge q hq]
    by_cases hxc : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
    · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
      have hcore : coreOf y3 = coreOf x := by
        funext j
        dsimp [coreOf]
        split_ifs with h1
        · dsimp only [y3]
          rw [hfProd_out y2 _ (by dsimp; omega)]
          dsimp only [y2]
          rw [hfAdd_out y1 _ (by dsimp; omega)]
          dsimp only [y1]
          exact hfProd_out x _ (by dsimp; omega)
        · dsimp only [y3]
          rw [hfProd_out y2 _ (by dsimp; omega)]
          dsimp only [y2]
          rw [hfAdd_out y1 _ (by dsimp; omega)]
          dsimp only [y1]
          exact hfProd_out x _ (by dsimp; omega)
      rw [hcore]
      let eProdBits : Fin n → Bool := fun q =>
        (wordVal (fun r : Fin n => x ⟨r.val, by omega⟩) *
          wordVal (fun r : Fin n => x ⟨2 * n + r.val, by omega⟩)).testBit q.val
      have hgrad_y3 : gradOf y3 = fun j : Fin n =>
          inPlaceAddInv n (fun q : Fin (2 * n) =>
            if h : q.val < n then eProdBits ⟨q.val, h⟩
            else gradOf x ⟨q.val - n, by omega⟩) ⟨n + j.val, by omega⟩ := by
        funext j
        dsimp only [gradOf, y3]
        rw [hfProd_out y2 ⟨n + j.val, by omega⟩ (by dsimp; omega)]
        dsimp only [y2]
        rw [hfAdd_grad y1 j]
        apply congrArg (fun v => inPlaceAddInv n v ⟨n + j.val, by omega⟩)
        funext q
        by_cases hq : q.val < n
        · rw [dite_eq_left hq, dite_eq_left hq]
          dsimp only [y1, eProdBits]
          rw [hfProd_exp x ⟨q.val, hq⟩, hxc ⟨4 * n + q.val, by omega⟩ (by dsimp; omega), Bool.false_xor]
        · rw [dite_eq_right hq, dite_eq_right hq]
          dsimp only [y1]
          rw [hfProd_out x ⟨n + (q.val - n), by omega⟩ (by dsimp; omega)]
      rw [hgrad_y3, inPlaceAddInv_gradient_phase]
      have hprod_res :
          wordResidue (wordValue eProdBits) =
          wordResidue (wordValue (fun j : Fin n => coreOf x ⟨j.val, by omega⟩)) *
            wordResidue (wordValue (fun j : Fin n => coreOf x ⟨n + j.val, by omega⟩)) := by
        have heq_bv : wordValue eProdBits =
            wordValue (fun r : Fin n => x ⟨r.val, by omega⟩) *
              wordValue (fun r : Fin n => x ⟨2 * n + r.val, by omega⟩) := by
          apply (wordEquiv n).injective
          have hL : wordEquiv n (wordValue eProdBits) = eProdBits := (wordEquiv n).apply_symm_apply eProdBits
          rw [hL]
          funext j
          rw [wordEquiv_apply_testBit, BitVec.toNat_mul, Nat.testBit_mod_two_pow,
            decide_eq_true j.isLt, Bool.true_and,
            ← wordVal_eq_wordValue_toNat, ← wordVal_eq_wordValue_toNat]
        rw [heq_bv, mask_wordResidue_mul]
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg wordResidue; apply congrArg wordValue; funext j; dsimp [coreOf]; rw [dite_eq_left j.isLt]
        · apply congrArg wordResidue; apply congrArg wordValue; funext j; dsimp [coreOf]
          rw [dite_eq_right (by omega)]; apply congrArg x; apply Fin.ext; dsimp; omega
      rw [hprod_res]; ring
    · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]
  -- Core-level actions of `pHFE`, `pHData`, `pSwap` on `embedCore φ`
  let eFE_core : Fin (2 * n) ↪ Fin (3 * n) :=
    ⟨fun j => ⟨n + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let eData_core : Fin n ↪ Fin (3 * n) :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let swapCore (u : Fin (3 * n) → Bool) : Fin (3 * n) → Bool := fun j =>
    if h1 : j.val < n then u ⟨n + j.val, by omega⟩
    else if h2 : j.val < 2 * n then u ⟨j.val - n, by omega⟩
    else u j
  have hHFE_core (φ : Ket (Fin (3 * n))) :
      run pHFE (embedCore φ) =
        embedCore (run ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) φ) := by
    funext x
    dsimp only [pHFE]
    rw [allH_rename_apply]
    dsimp only [embedCore]
    by_cases hxc : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
    · rw [ite_eq_left hxc, allH_rename_apply]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      have hclean : ∀ q : Fin W_raw, 4 * n ≤ q.val →
          (if h : ∃ j : Fin (2 * n), eFE j = q then a h.choose else x q) = false := by
        intro q hq
        have hno : ¬ ∃ j : Fin (2 * n), eFE j = q := by
          rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eFE] at hq; omega
        rw [dite_eq_right hno]; exact hxc q hq
      rw [ite_eq_left hclean]
      have hgrad_eq : gradOf (fun q => if h : ∃ j : Fin (2 * n), eFE j = q then a h.choose else x q) =
          gradOf x := by
        funext r; dsimp [gradOf]
        have hno : ¬ ∃ j : Fin (2 * n), eFE j = ⟨n + r.val, by omega⟩ := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eFE] at this; omega
        rw [dite_eq_right hno]
      have hcore_eq : coreOf (fun q => if h : ∃ j : Fin (2 * n), eFE j = q then a h.choose else x q) =
          fun q => if h : ∃ j : Fin (2 * n), eFE_core j = q then a h.choose else coreOf x q := by
        funext r
        by_cases hr1 : r.val < n
        · have hno1 : ¬ ∃ j : Fin (2 * n), eFE j = ⟨r.val, by omega⟩ := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eFE] at this; omega
          have hno2 : ¬ ∃ j : Fin (2 * n), eFE_core j = r := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eFE_core] at this; omega
          dsimp [coreOf]; rw [dite_eq_left hr1, dite_eq_right hno1, dite_eq_right hno2, dite_eq_left hr1]
        · let j0 : Fin (2 * n) := ⟨r.val - n, by omega⟩
          have hex1 : ∃ j : Fin (2 * n), eFE j = ⟨n + r.val, by omega⟩ :=
            ⟨j0, Fin.ext (by dsimp [eFE, j0]; omega)⟩
          have hex2 : ∃ j : Fin (2 * n), eFE_core j = r :=
            ⟨j0, Fin.ext (by dsimp [eFE_core, j0]; omega)⟩
          have hc1 : hex1.choose = j0 := eFE.injective (hex1.choose_spec.trans (Fin.ext (by dsimp [eFE, j0]; omega)))
          have hc2 : hex2.choose = j0 := eFE_core.injective (hex2.choose_spec.trans (Fin.ext (by dsimp [eFE_core, j0]; omega)))
          dsimp [coreOf]; rw [dite_eq_right hr1, dite_eq_left hex1, dite_eq_left hex2, hc1, hc2]
      have hxe_eq : x ∘ eFE = coreOf x ∘ eFE_core := by
        funext j; dsimp [coreOf, eFE, eFE_core]
        rw [dite_eq_right (by omega)]; apply congrArg x; apply Fin.ext; dsimp; omega
      rw [hgrad_eq, hcore_eq, hxe_eq]; ring
    · rw [ite_eq_right hxc]
      have hzero : ∀ (a : Fin (2 * n) → Bool) (c : ℂ),
          (if ∀ q : Fin W_raw, 4 * n ≤ q.val →
              (if h : ∃ j : Fin (2 * n), eFE j = q then a h.choose else x q) = false then c else 0) = 0 := by
        intro a c
        rw [ite_eq_right (fun hall => hxc fun q hq => by
          have h1 := hall q hq
          have hno : ¬ ∃ j : Fin (2 * n), eFE j = q := by
            rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eFE] at hq; omega
          rwa [dite_eq_right hno] at h1)]
      simp [hzero]
  have hHData_core (φ : Ket (Fin (3 * n))) :
      run pHData (embedCore φ) =
        embedCore (run ([Seed.Native.allH n].map (Layer.rename eData_core)) φ) := by
    funext x
    dsimp only [pHData]
    rw [allH_rename_apply]
    dsimp only [embedCore]
    by_cases hxc : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
    · rw [ite_eq_left hxc, allH_rename_apply]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      have hclean : ∀ q : Fin W_raw, 4 * n ≤ q.val →
          (if h : ∃ j : Fin n, eData j = q then a h.choose else x q) = false := by
        intro q hq
        have hno : ¬ ∃ j : Fin n, eData j = q := by
          rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eData] at hq; omega
        rw [dite_eq_right hno]; exact hxc q hq
      rw [ite_eq_left hclean]
      have hgrad_eq : gradOf (fun q => if h : ∃ j : Fin n, eData j = q then a h.choose else x q) =
          gradOf x := by
        funext r; dsimp [gradOf]
        have hno : ¬ ∃ j : Fin n, eData j = ⟨n + r.val, by omega⟩ := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eData] at this; omega
        rw [dite_eq_right hno]
      have hcore_eq : coreOf (fun q => if h : ∃ j : Fin n, eData j = q then a h.choose else x q) =
          fun q => if h : ∃ j : Fin n, eData_core j = q then a h.choose else coreOf x q := by
        funext r
        by_cases hr1 : r.val < n
        · let j0 : Fin n := ⟨r.val, hr1⟩
          have hex1 : ∃ j : Fin n, eData j = ⟨r.val, by omega⟩ :=
            ⟨j0, Fin.ext (by dsimp [eData, j0]; omega)⟩
          have hex2 : ∃ j : Fin n, eData_core j = r := ⟨j0, Fin.ext (by dsimp [eData_core, j0])⟩
          have hc1 : hex1.choose = j0 := eData.injective (hex1.choose_spec.trans (Fin.ext (by dsimp [eData, j0]; omega)))
          have hc2 : hex2.choose = j0 := eData_core.injective (hex2.choose_spec.trans (Fin.ext (by dsimp [eData_core, j0])))
          dsimp [coreOf]; rw [dite_eq_left hr1, dite_eq_left hex1, dite_eq_left hex2, hc1, hc2]
        · have hno1 : ¬ ∃ j : Fin n, eData j = ⟨n + r.val, by omega⟩ := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eData] at this; omega
          have hno2 : ¬ ∃ j : Fin n, eData_core j = r := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; dsimp [eData_core] at this; omega
          dsimp [coreOf]; rw [dite_eq_right hr1, dite_eq_right hno1, dite_eq_right hno2, dite_eq_right hr1]
      have hxe_eq : x ∘ eData = coreOf x ∘ eData_core := by
        funext j; dsimp [coreOf, eData, eData_core]; rw [dite_eq_left j.isLt]
        exact congrArg x (Fin.ext (by dsimp; omega))
      rw [hgrad_eq, hcore_eq, hxe_eq]; ring
    · rw [ite_eq_right hxc]
      have hzero : ∀ (a : Fin n → Bool) (c : ℂ),
          (if ∀ q : Fin W_raw, 4 * n ≤ q.val →
              (if h : ∃ j : Fin n, eData j = q then a h.choose else x q) = false then c else 0) = 0 := by
        intro a c
        rw [ite_eq_right (fun hall => hxc fun q hq => by
          have h1 := hall q hq
          have hno : ¬ ∃ j : Fin n, eData j = q := by
            rintro ⟨j, rfl⟩; have := j.isLt; dsimp [eData] at hq; omega
          rwa [dite_eq_right hno] at h1)]
      simp [hzero]
  have hSwap_core (φ : Ket (Fin (3 * n))) :
      run pSwap (embedCore φ) = embedCore (φ ∘ swapCore) := by
    rw [hSwap_act]
    funext x
    let sw : Fin W_raw → Bool := fun q =>
      if h : ∃ j : Fin n, true = true ∧ j.val = q.val then x ⟨2 * n + h.choose.val, by omega⟩
      else if h' : ∃ j : Fin n, true = true ∧ 2 * n + j.val = q.val then x ⟨h'.choose.val, by omega⟩
      else x q
    have hsw_lt (j : Fin n) : sw ⟨j.val, by omega⟩ = x ⟨2 * n + j.val, by omega⟩ := by
      have hex : ∃ r : Fin n, true = true ∧ r.val = j.val := ⟨j, rfl, rfl⟩
      dsimp only [sw]; rw [dite_eq_left hex]
      exact congrArg x (Fin.ext (by have := hex.choose_spec.2; dsimp at *; omega))
    have hsw_2n (j : Fin n) : sw ⟨2 * n + j.val, by omega⟩ = x ⟨j.val, by omega⟩ := by
      have hno : ¬ ∃ r : Fin n, true = true ∧ r.val = 2 * n + j.val := by
        rintro ⟨r, _, h⟩; have := r.isLt; omega
      have hex : ∃ r : Fin n, true = true ∧ 2 * n + r.val = 2 * n + j.val := ⟨j, rfl, rfl⟩
      dsimp only [sw]; rw [dite_eq_right hno, dite_eq_left hex]
      exact congrArg x (Fin.ext (by have := hex.choose_spec.2; dsimp at *; omega))
    have hsw_other (q : Fin W_raw) (h1 : ¬ q.val < n) (h2 : ¬ (2 * n ≤ q.val ∧ q.val < 3 * n)) :
        sw q = x q := by
      have hno1 : ¬ ∃ r : Fin n, true = true ∧ r.val = q.val := by rintro ⟨r, _, h⟩; have := r.isLt; omega
      have hno2 : ¬ ∃ r : Fin n, true = true ∧ 2 * n + r.val = q.val := by rintro ⟨r, _, h⟩; have := r.isLt; omega
      dsimp only [sw]; rw [dite_eq_right hno1, dite_eq_right hno2]
    change embedCore φ sw = embedCore (φ ∘ swapCore) x
    dsimp only [embedCore]
    have hc_iff : (∀ q : Fin W_raw, 4 * n ≤ q.val → sw q = false) ↔
        (∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false) :=
      forall_congr' fun q => imp_congr_right fun hq => by rw [hsw_other q (by omega) (by omega)]
    by_cases hxc : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
    · rw [ite_eq_left (hc_iff.mpr hxc), ite_eq_left hxc]
      have hgrad_eq : gradOf sw = gradOf x := by
        funext r; exact hsw_other ⟨n + r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hcore_eq : coreOf sw = swapCore (coreOf x) := by
        funext r; dsimp [coreOf, swapCore]
        by_cases h1 : r.val < n
        · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right (by omega)]
          exact (hsw_lt ⟨r.val, h1⟩).trans (congrArg x (Fin.ext (by dsimp; omega)))
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : r.val < 2 * n
          · rw [dite_eq_left h2, dite_eq_left (by omega)]
            have hidx : (⟨n + r.val, by omega⟩ : Fin W_raw) = ⟨2 * n + (r.val - n), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hsw_2n ⟨r.val - n, by omega⟩
          · rw [dite_eq_right h2, dite_eq_right (by omega)]
            exact hsw_other ⟨n + r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hgrad_eq, hcore_eq]; rfl
    · rw [ite_eq_right (fun h => hxc (hc_iff.mp h)), ite_eq_right hxc]
  -- Full core operator `Tcore`
  let Tcore (φ : Ket (Fin (3 * n))) : Ket (Fin (3 * n)) :=
    (run ([Seed.Native.allH n].map (Layer.rename eData_core))
      (diagPhase (run ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) φ))) ∘ swapCore
  have hRaw_embedCore (φ : Ket (Fin (3 * n))) :
      run pRaw (embedCore φ) = embedCore (Tcore φ) := by
    have hsplit : pRaw = pHFE ++ (pTProd ++ (pTAdd ++ pTProd)) ++ pHData ++ pSwap := by
      simp [pRaw, List.append_assoc]
    rw [hsplit, run_append, run_append, run_append, hHFE_core, hPhase_act, hHData_core, hSwap_core]
  -- Surjectivity of `Tcore` gives the catalyst-sector invariant for `Inverse.compact pRaw`!
  have hTcore_surj : Function.Surjective Tcore := by
    intro χ
    let χ1 : Ket (Fin (3 * n)) := χ ∘ swapCore
    have hsw_inv : Function.Involutive swapCore := by
      intro u; funext r; dsimp [swapCore]
      by_cases h1 : r.val < n
      · rw [dite_eq_left h1, dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg u (Fin.ext (by dsimp; omega))
      · by_cases h2 : r.val < 2 * n
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by omega)]
          exact congrArg u (Fin.ext (by dsimp; omega))
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
    obtain ⟨χ2, hχ2⟩ := run_surjective ([Seed.Native.allH n].map (Layer.rename eData_core)) χ1
    rw [linearRun_apply] at hχ2
    let χ3 : Ket (Fin (3 * n)) := fun u =>
      ZMod.stdAddChar (-(wordResidue (wordValue (fun j : Fin n => u ⟨j.val, by omega⟩)) *
        wordResidue (wordValue (fun j : Fin n => u ⟨n + j.val, by omega⟩)))) * χ2 u
    have hdiag_inv : diagPhase χ3 = χ2 := by
      funext u; dsimp [diagPhase, χ3]
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
    obtain ⟨φ, hφ⟩ := run_surjective ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) χ3
    rw [linearRun_apply] at hφ
    refine ⟨φ, ?_⟩
    dsimp only [Tcore]
    rw [hφ, hdiag_inv, hχ2]
    funext u; dsimp [χ1, Function.comp_apply]; rw [hsw_inv u]
  -- Match `relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ)` with `embedCore`
  let initCore (ψ : Ket (Fin n)) : Ket (Fin (3 * n)) := fun u =>
    if ∀ j : Fin (2 * n), u ⟨n + j.val, by omega⟩ = false then
      ψ (fun j : Fin n => u ⟨j.val, by omega⟩)
    else 0
  have hinit_eq (ψ : Ket (Fin n)) :
      relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ) =
        embedCore (initCore ψ) := by
    funext x
    simp only [relabel, maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk, AddHom.coe_mk,
      embedCore, initCore, Function.comp_apply]
    have hiff :
        (∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false) ↔
        ((∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false) ∧
         (∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false)) := by
      constructor
      · intro hw
        refine ⟨fun q hq => ?_, fun j => ?_⟩
        · have h1 := hw ⟨q.val - 2 * n, by have := q.isLt; omega⟩
          rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) = q from
            Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
        · dsimp [coreOf]; rw [dite_eq_right (by omega)]
          have h1 := hw ⟨j.val, by omega⟩
          rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨j.val, by omega⟩) =
              ⟨n + (n + j.val), by omega⟩ from Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
      · rintro ⟨hhi, hlo⟩ w
        by_cases hlt : w.val < 2 * n
        · have h1 := hlo ⟨w.val, hlt⟩
          dsimp [coreOf] at h1; rw [dite_eq_right (by omega)] at h1
          rwa [show (⟨n + (n + w.val), by omega⟩ : Fin W_raw) =
              wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
            Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
        · exact hhi _ (by rw [wordsWorkOfFlat_inr_val]; omega)
    by_cases hw : ∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false
    · obtain ⟨hhi, hlo⟩ := hiff.mp hw
      rw [ite_eq_left hw, ite_eq_left hhi, ite_eq_left hlo]
      refine congrArg₂ (· * ·) ?_ ?_
      · apply congrArg ψ; funext j; dsimp [coreOf]; rw [dite_eq_left j.isLt]
        exact congrArg x (Fin.ext (by rw [wordsWorkOfFlat_inl_inl_val]))
      · apply congrArg (gradient n); funext j; dsimp [gradOf]
        exact congrArg x (Fin.ext (by rw [wordsWorkOfFlat_inl_inr_val]))
    · rw [ite_eq_right hw]
      by_cases hhi : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
      · rw [ite_eq_left hhi]
        have hnlo : ¬ ∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false :=
          fun hlo => hw (hiff.mpr ⟨hhi, hlo⟩)
        rw [ite_eq_right hnlo, zero_mul]
      · rw [ite_eq_right hhi]
  -- Forward block for `pRaw`
  have hRaw_fwd (ψ : Ket (Fin n)) :
      maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
        (run pRaw (relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n) (((2 : ℂ) ^ n)⁻¹ • maskWordFourier n ψ) := by
    rw [hinit_eq ψ, hRaw_embedCore]
    have hproj_eq :
        relabel (wordsWorkOfFlat n W_raw fitsRaw)
          (maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm (embedCore (Tcore (initCore ψ))))) =
        relabel (wordsWorkOfFlat n W_raw fitsRaw)
          (maskCatalystInput (gradient n) (((2 : ℂ) ^ n)⁻¹ • maskWordFourier n ψ)) := by
      rw [hinit_eq]
      funext x
      simp only [relabel, maskWorkProjection, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
      have hcomp : (x ∘ wordsWorkOfFlat n W_raw fitsRaw) ∘ (wordsWorkOfFlat n W_raw fitsRaw).symm = x := by
        funext r; exact congrArg x (Equiv.apply_symm_apply _ r)
      rw [hcomp]
      have hiff :
          (∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false) ↔
          ((∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false) ∧
           (∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false)) := by
        constructor
        · intro hw
          refine ⟨fun q hq => ?_, fun j => ?_⟩
          · have h1 := hw ⟨q.val - 2 * n, by have := q.isLt; omega⟩
            rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) = q from
              Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
          · dsimp [coreOf]; rw [dite_eq_right (by omega)]
            have h1 := hw ⟨j.val, by omega⟩
            rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨j.val, by omega⟩) =
                ⟨n + (n + j.val), by omega⟩ from Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
        · rintro ⟨hhi, hlo⟩ w
          by_cases hlt : w.val < 2 * n
          · have h1 := hlo ⟨w.val, hlt⟩
            dsimp [coreOf] at h1; rw [dite_eq_right (by omega)] at h1
            rwa [show (⟨n + (n + w.val), by omega⟩ : Fin W_raw) =
                wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
              Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
          · exact hhi _ (by rw [wordsWorkOfFlat_inr_val]; omega)
      by_cases hw : ∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false
      · obtain ⟨hhi, hlo⟩ := hiff.mp hw
        dsimp only [embedCore]
        rw [ite_eq_left hw, ite_eq_left hhi, ite_eq_left hhi]
        dsimp only [initCore]
        rw [ite_eq_left hlo]
        apply congrArg (· * gradient n (gradOf x))
        -- Compute `Tcore (initCore ψ) (coreOf x)` when `coreOf x` has `fourierOut = 0, extra = 0`!
        let y : Fin n → Bool := fun j => coreOf x ⟨j.val, by omega⟩
        have hsw_val : swapCore (coreOf x) = fun r : Fin (3 * n) =>
            if h1 : r.val < n then false
            else if h2 : r.val < 2 * n then y ⟨r.val - n, by omega⟩
            else false := by
          funext r; dsimp [swapCore, y]
          by_cases h1 : r.val < n
          · rw [dite_eq_left h1, dite_eq_left h1]
            exact hlo ⟨r.val, by omega⟩
          · rw [dite_eq_right h1, dite_eq_right h1]
            by_cases h2 : r.val < 2 * n
            · rw [dite_eq_left h2, dite_eq_left h2]
            · rw [dite_eq_right h2, dite_eq_right h2]
              have h1 := hlo ⟨r.val - n, by omega⟩
              rwa [show (⟨n + (r.val - n), by omega⟩ : Fin (3 * n)) = r from Fin.ext (by dsimp; omega)] at h1
        dsimp only [Tcore, Function.comp_apply]
        rw [allH_rename_apply]
        have hch1 (a : Fin n → Bool) :
            Seed.Native.character a (swapCore (coreOf x) ∘ eData_core) = 1 := by
          have h0 : swapCore (coreOf x) ∘ eData_core = fun _ => false := by
            funext j; dsimp [Function.comp_apply, eData_core]; rw [hsw_val]; dsimp only; rw [dite_eq_left j.isLt]
          rw [h0]; simp [Seed.Native.character, Slots.phase]
        have hinner (a : Fin n → Bool) :
            diagPhase (run ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) (initCore ψ))
              (fun q => if h : ∃ j : Fin n, eData_core j = q then a h.choose else swapCore (coreOf x) q) =
            ZMod.stdAddChar (wordResidue (wordValue a) * wordResidue (wordValue y)) *
              (Slots.scale ^ (2 * n) * ψ a) := by
          let u : Fin (3 * n) → Bool := fun q =>
            if h : ∃ j : Fin n, eData_core j = q then a h.choose else swapCore (coreOf x) q
          have hu_a : (fun j : Fin n => u ⟨j.val, by omega⟩) = a := by
            funext j; dsimp [u]
            have hex : ∃ r : Fin n, eData_core r = ⟨j.val, by omega⟩ := ⟨j, Fin.ext rfl⟩
            rw [dite_eq_left hex]; exact congrArg a (eData_core.injective hex.choose_spec)
          have hu_y : (fun j : Fin n => u ⟨n + j.val, by omega⟩) = y := by
            funext j; dsimp [u]
            have hno : ¬ ∃ r : Fin n, eData_core r = ⟨n + j.val, by omega⟩ := by
              rintro ⟨r, hr⟩; have := congrArg Fin.val hr; dsimp [eData_core] at this; omega
            rw [dite_eq_right hno, hsw_val]; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            exact congrArg y (Fin.ext (by dsimp; omega))
          change ZMod.stdAddChar (wordResidue (wordValue (fun j : Fin n => u ⟨j.val, by omega⟩)) *
              wordResidue (wordValue (fun j : Fin n => u ⟨n + j.val, by omega⟩))) *
            run ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) (initCore ψ) u = _
          rw [hu_a, hu_y]
          apply congrArg (ZMod.stdAddChar (wordResidue (wordValue a) * wordResidue (wordValue y)) * ·)
          rw [allH_rename_apply]
          rw [Finset.sum_eq_single (fun _ : Fin (2 * n) => false)]
          · have hch0 : Seed.Native.character (fun _ : Fin (2 * n) => false) (u ∘ eFE_core) = 1 := by
              simp [Seed.Native.character, Slots.phase]
            rw [hch0, mul_one]
            dsimp [initCore]
            rw [ite_eq_left (fun j => by
              have hex : ∃ r : Fin (2 * n), eFE_core r = ⟨n + j.val, by omega⟩ := ⟨j, Fin.ext rfl⟩
              rw [ite_eq_left hex])]
            apply congrArg (Slots.scale ^ (2 * n) * ·); apply congrArg ψ; funext j
            have hno : ¬ ∃ r : Fin (2 * n), eFE_core r = ⟨j.val, by omega⟩ := by
              rintro ⟨r, hr⟩; have := congrArg Fin.val hr; dsimp [eFE_core] at this; omega
            rw [ite_eq_right hno]
            exact congrFun hu_a j
          · intro b _ hb
            dsimp [initCore]
            have hne : ¬ ∀ j : Fin (2 * n),
                (if h : ∃ r : Fin (2 * n), eFE_core r = ⟨n + j.val, by omega⟩ then b h.choose
                  else u ⟨n + j.val, by omega⟩) = false := by
              intro hall; apply hb; funext j
              have h1 := hall j
              have hex : ∃ r : Fin (2 * n), eFE_core r = ⟨n + j.val, by omega⟩ := ⟨j, Fin.ext rfl⟩
              rw [dite_eq_left hex] at h1
              have hc : hex.choose = j := eFE_core.injective hex.choose_spec
              rwa [hc] at h1
            rw [ite_eq_right hne, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hstep :
            Slots.scale ^ n * ∑ a : Fin n → Bool,
              diagPhase (run ([Seed.Native.allH (2 * n)].map (Layer.rename eFE_core)) (initCore ψ))
                (fun q => if h : ∃ j : Fin n, eData_core j = q then a h.choose else swapCore (coreOf x) q) *
                Seed.Native.character a (swapCore (coreOf x) ∘ eData_core) =
            (((2 : ℂ) ^ n)⁻¹ • maskWordFourier n ψ) y := by
          simp only [hch1, mul_one, hinner, Pi.smul_apply, smul_eq_mul, maskWordFourier,
            LinearMap.coe_mk, AddHom.coe_mk, wordCharacter, maskedCharacter]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          have hpow : (Slots.scale : ℂ) ^ (2 * n) = (Slots.scale : ℂ) ^ n * (Slots.scale : ℂ) ^ n := by
            rw [two_mul, pow_add]
          rw [hpow, ← slots_scale_pow_mul_self n]; ring
        exact hstep
      · dsimp only [embedCore]
        rw [ite_eq_right hw]
        by_cases hhi : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
        · rw [ite_eq_left hhi]
          have hnlo : ¬ ∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false :=
            fun hlo => hw (hiff.mpr ⟨hhi, hlo⟩)
          dsimp only [initCore]; rw [ite_eq_right hnlo, zero_mul]
        · rw [ite_eq_right hhi]
    have hback := congrArg (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm) hproj_eq
    have hcancel (ξ : Ket (Words n ⊕ Fin (W_raw - 2 * n))) :
        relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
          (relabel (wordsWorkOfFlat n W_raw fitsRaw) ξ) = ξ := by
      funext z; simp [relabel, Function.comp_def]
    rwa [hcancel, hcancel] at hback
  -- Inverse sector invariant for `Inverse.compact pRaw` -> inverse block via `mask_routed_projected_inverse`!
  have hRaw_inv (ψ : Ket (Fin n)) :
      maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
        (run (Inverse.compact pRaw) (relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n) (((2 : ℂ) ^ n)⁻¹ • maskWordFourierInverse n ψ) := by
    have hsec : ∀ χ : Ket (Fin n), ∃ ξ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
          (run (Inverse.compact pRaw) (relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) χ)))) =
        maskCatalystInput (gradient n) ξ := by
      intro χ
      obtain ⟨φ, hφ⟩ := hTcore_surj (initCore χ)
      have hinv_eq : run (Inverse.compact pRaw) (embedCore (initCore χ)) = embedCore φ := by
        rw [← hφ, ← hRaw_embedCore φ, Inverse.compact_cancel]
      refine ⟨fun y => φ (fun r => if h : r.val < n then y ⟨r.val, h⟩ else false), ?_⟩
      rw [hinit_eq χ, hinv_eq]
      have hproj : relabel (wordsWorkOfFlat n W_raw fitsRaw)
          (maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm (embedCore φ))) =
          relabel (wordsWorkOfFlat n W_raw fitsRaw)
            (maskCatalystInput (gradient n) (fun y => φ (fun r => if h : r.val < n then y ⟨r.val, h⟩ else false))) := by
        rw [hinit_eq]
        funext x
        simp only [relabel, maskWorkProjection, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
        have hcomp : (x ∘ wordsWorkOfFlat n W_raw fitsRaw) ∘ (wordsWorkOfFlat n W_raw fitsRaw).symm = x := by
          funext r; exact congrArg x (Equiv.apply_symm_apply _ r)
        rw [hcomp]
        have hiff :
            (∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false) ↔
            ((∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false) ∧
             (∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false)) := by
          constructor
          · intro hw
            refine ⟨fun q hq => ?_, fun j => ?_⟩
            · have h1 := hw ⟨q.val - 2 * n, by have := q.isLt; omega⟩
              rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨q.val - 2 * n, by have := q.isLt; omega⟩) = q from
                Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
            · dsimp [coreOf]; rw [dite_eq_right (by omega)]
              have h1 := hw ⟨j.val, by omega⟩
              rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨j.val, by omega⟩) =
                  ⟨n + (n + j.val), by omega⟩ from Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
          · rintro ⟨hhi, hlo⟩ w
            by_cases hlt : w.val < 2 * n
            · have h1 := hlo ⟨w.val, hlt⟩
              dsimp [coreOf] at h1; rw [dite_eq_right (by omega)] at h1
              rwa [show (⟨n + (n + w.val), by omega⟩ : Fin W_raw) =
                  wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
                Fin.ext (by rw [wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
            · exact hhi _ (by rw [wordsWorkOfFlat_inr_val]; omega)
        by_cases hw : ∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false
        · obtain ⟨hhi, hlo⟩ := hiff.mp hw
          dsimp only [embedCore, initCore]
          rw [ite_eq_left hw, ite_eq_left hhi, ite_eq_left hhi, ite_eq_left hlo]
          apply congrArg (· * gradient n (gradOf x)); apply congrArg φ; funext r
          by_cases hr : r.val < n
          · rw [dite_eq_left hr]
          · rw [dite_eq_right hr]
            have h1 := hlo ⟨r.val - n, by omega⟩
            rwa [show (⟨n + (r.val - n), by omega⟩ : Fin (3 * n)) = r from Fin.ext (by dsimp; omega)] at h1
        · dsimp only [embedCore, initCore]
          rw [ite_eq_right hw]
          by_cases hhi : ∀ q : Fin W_raw, 4 * n ≤ q.val → x q = false
          · rw [ite_eq_left hhi]
            have hnlo : ¬ ∀ j : Fin (2 * n), coreOf x ⟨n + j.val, by omega⟩ = false :=
              fun hlo => hw (hiff.mpr ⟨hhi, hlo⟩)
            rw [ite_eq_right hnlo, zero_mul]
          · rw [ite_eq_right hhi]
      have hback := congrArg (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm) hproj
      have hcancel (ξ : Ket (Words n ⊕ Fin (W_raw - 2 * n))) :
          relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
            (relabel (wordsWorkOfFlat n W_raw fitsRaw) ξ) = ξ := by
        funext z; simp [relabel, Function.comp_def]
      rwa [hcancel, hcancel] at hback
    have hinv := Exact.CatalyticQFT.mask_routed_projected_inverse
      (wordsWorkOfFlat n W_raw fitsRaw) pRaw (((2 : ℝ) ^ n)⁻¹)
      (fun χ => by
        rw [hRaw_fwd χ]
        simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat])
      hsec ψ
    have hback := congrArg (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm) hinv
    have hcancel (ξ : Ket (Words n ⊕ Fin (W_raw - 2 * n))) :
        relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
          (relabel (wordsWorkOfFlat n W_raw fitsRaw) ξ) = ξ := by
      funext z; simp [relabel, Function.comp_def]
    rw [hcancel, hcancel] at hback
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hback
  -- Lift BOTH forward and `Inverse.compact` blocks through `MainUniform.compileStep`!
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitAttenuatedFourier nQ) q hq_read', ?_, ?_⟩
  · exact block_cleanPrefix_preserve fitsRaw fitsFin pRaw q hq_act (gradient n)
      (((2 : ℂ) ^ n)⁻¹ • maskWordFourier n) hRaw_fwd
  · exact block_cleanPrefix_preserve fitsRaw fitsFin (Inverse.compact pRaw) (Inverse.compact q)
      (inverseCompact_cleanPrefix_of_forward fitsFin pRaw q hq_act) (gradient n)
      (((2 : ℂ) ^ n)⁻¹ • maskWordFourierInverse n) hRaw_inv

theorem emitAttenuatedFourier_workspace (nQ : Query) :
    ∃ C, ∀ N, (emitAttenuatedFourier nQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitAttenuatedFourier nQ).workspaceBits_le⟩

/-! ## Section 4: Tensor-product dyadic completion branch (`emitCompletionBranch`) -/

/-- Constant-depth (`≤ H₀`), strict-logspace dyadic completion branch implementing
`(((m : ℂ) / (2 : ℂ)^b) * ((2 : ℂ)^n)⁻¹) • maskWordFourier n` forward and
`(((m : ℂ) / (2 : ℂ)^b) * ((2 : ℂ)^n)⁻¹) • maskWordFourierInverse n` via `Inverse.compact`. -/
noncomputable def emitCompletionBranch (nQ bQ : Query) (mBitQ : Query → Query) : Transducer :=
  let attM := emitAttenuatedFourier nQ
  let scM := emitDyadicScalar bQ mBitQ
  let W_att := constQ (declaredCircuitWidth attM)
  let W_sc := constQ (declaredCircuitWidth scM)
  let W := addQ W_att W_sc
  let tAtt := padCircuitWidth attM W
  let tSc := routeCircuit scM W (fun j => clampWireQ W (fun j' => addQ W_att j') j)
  MainUniform.compileStep.comp (serialGen tAtt tSc)

theorem emitCompletionBranch_exact (nQ bQ : Query) (mBitQ : Query → Query) (t : Input)
    {n b m : ℕ} (hn : nQ.eval t 0 = n) (hb : bQ.eval t 0 = b) (hm_lt : m < 2 ^ b)
    (hmBit : ∀ (jQ : Query) (i : ℕ), jQ.eval t i < b →
      (mBitQ jQ).eval t i = (m.testBit (jQ.eval t i)).toNat) :
    ∃ (W : ℕ) (fits : 2 * n ≤ W) (p : Program (Fin W)),
      read ((emitCompletionBranch nQ bQ mBitQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (t.length + 2) ^ (emitCompletionBranch nQ bQ mBitQ).lengthQuery.outputDegree ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run p (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n)
          ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourier n ψ)) ∧
      (∀ ψ : Ket (Fin n),
        maskWorkProjection (relabel (wordsWorkOfFlat n W fits).symm
          (run (Inverse.compact p) (relabel (wordsWorkOfFlat n W fits) (maskCatalystInput (gradient n) ψ)))) =
        maskCatalystInput (gradient n)
          ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourierInverse n ψ)) := by
  let attM := emitAttenuatedFourier nQ
  let scM := emitDyadicScalar bQ mBitQ
  obtain ⟨W_att, fitsAtt, pAtt, hAtt_read, hAtt_dep, _, hAtt_fwd, hAtt_inv⟩ :=
    emitAttenuatedFourier_exact nQ t hn
  obtain ⟨clAtt, hbytesAtt, _⟩ := decodedWidthSource attM t pAtt hAtt_read
  have hWatt : (declaredCircuitWidth attM).eval t 0 = W_att :=
    declaredCircuitWidth_coded _ t ⟨W_att, clAtt⟩ hbytesAtt 0
  obtain ⟨W_sc, pSc, hSc_read, hSc_dep, _, hSc_fwd, hSc_inv⟩ :=
    emitDyadicScalar_exact bQ mBitQ t hb hm_lt hmBit
  obtain ⟨clSc, hbytesSc, _⟩ := decodedWidthSource scM t pSc hSc_read
  have hWsc : (declaredCircuitWidth scM).eval t 0 = W_sc :=
    declaredCircuitWidth_coded _ t ⟨W_sc, clSc⟩ hbytesSc 0
  let W_att_Q := constQ (declaredCircuitWidth attM)
  let W_sc_Q := constQ (declaredCircuitWidth scM)
  let W_raw := W_att + W_sc
  let W_raw_Q := addQ W_att_Q W_sc_Q
  have hW_e (i : ℕ) : W_raw_Q.eval t i = W_raw := by
    simp only [W_raw_Q, W_att_Q, W_sc_Q, W_raw, addQ_eval, constQ_eval, hWatt, hWsc]
  let eL : Fin W_att ↪ Fin W_raw := Fin.castLEEmb (Nat.le_add_right W_att W_sc)
  let eR : Fin W_sc ↪ Fin W_raw :=
    ⟨fun j => ⟨W_att + j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hTAtt_read : read ((padCircuitWidth attM W_raw_Q).output t).toList =
      some ⟨W_raw, pAtt.map (Layer.rename eL)⟩ :=
    (padCircuitWidth_read_and_length attM W_raw_Q t pAtt (Nat.le_add_right W_att W_sc)
      hAtt_read (hW_e 0)).1
  have ⟨hTSc_read, _⟩ := routeCircuit_read_of_read scM W_raw_Q
    (fun j => clampWireQ W_raw_Q (fun j' => addQ W_att_Q j') j) t
    (fun j => if W_att + j < W_raw then W_att + j else 0) pSc eR hSc_read hW_e
    (fun q i => by
      simp only [clampWireQ, chooseLtQ_eval, addQ_eval, W_att_Q, constQ_eval, smallQuery_eval,
        hWatt, hW_e i])
    (fun j => by dsimp [eR]; rw [ite_eq_left (by omega)])
    (fun j => clamp_le _ W_raw)
  let pTAtt := pAtt.map (Layer.rename eL)
  let pTSc := pSc.map (Layer.rename eR)
  let pRaw := pTAtt ++ pTSc
  have hRaw_read : read ((serialGen (padCircuitWidth attM W_raw_Q)
      (routeCircuit scM W_raw_Q (fun j => clampWireQ W_raw_Q (fun j' => addQ W_att_Q j') j))).output t).toList =
      some ⟨W_raw, pRaw⟩ :=
    serialGen_read _ _ t W_raw _ _ hTAtt_read hTSc_read
  have hRaw_dep : depth pRaw ≤ MainUniform.stepDepthCap := by
    have h1 : depth pRaw = depth pAtt + depth pSc := by
      simp only [pRaw, pTAtt, pTSc, depth, List.length_append, List.length_map]
    exact le_stepDepthCap_of_linear (by omega) rfl
  obtain ⟨W, fitsFin, q, hq_read, hq_dep, _, hq_act⟩ :=
    MainUniform.compiler_fixed_step_accepted pRaw hRaw_read hRaw_dep
  have hq_read' : read ((emitCompletionBranch nQ bQ mBitQ).output t).toList = some ⟨W, q⟩ := by
    rw [emitCompletionBranch, Transducer.comp_output]
    simpa only [Transducer.compute, Input.ofList_toList] using hq_read
  have fitsRaw : 2 * n ≤ W_raw := fitsAtt.trans (Nat.le_add_right W_att W_sc)
  -- Tensor-product equivalence `eSplit : Fin W_att ⊕ Fin W_sc ≃ Fin W_raw`
  let eSplit : Fin W_att ⊕ Fin W_sc ≃ Fin W_raw := finSumFinEquiv
  have heSplit_inl (j : Fin W_att) : (eSplit (.inl j)).val = j.val := Fin.val_castAdd W_sc j
  have heSplit_inr (j : Fin W_sc) : (eSplit (.inr j)).val = W_att + j.val := Fin.val_natAdd W_att j
  have heL_eq : eL = Function.Embedding.inl.trans eSplit.toEmbedding := by
    ext j; simp [eL, heSplit_inl]
  have heR_eq : eR = Function.Embedding.inr.trans eSplit.toEmbedding := by
    ext j; simp [eR, heSplit_inr]
  have htensor_run (p1 : Program (Fin W_att)) (p2 : Program (Fin W_sc))
      (u : Ket (Fin W_att)) (v : Ket (Fin W_sc)) :
      run (p1.map (Layer.rename eL) ++ p2.map (Layer.rename eR)) (relabel eSplit (tensor u v)) =
        relabel eSplit (tensor (run p1 u) (run p2 v)) := by
    rw [run_append, heL_eq, heR_eq, rename_left_tensor_run, rename_right_tensor_run]
  have htensor_inv (u : Ket (Fin W_att)) (v : Ket (Fin W_sc)) :
      run (Inverse.compact pRaw) (relabel eSplit (tensor u v)) =
        relabel eSplit (tensor (run (Inverse.compact pAtt) u) (run (Inverse.compact pSc) v)) := by
    obtain ⟨u0, hu0⟩ := run_surjective pAtt u
    obtain ⟨v0, hv0⟩ := run_surjective pSc v
    rw [linearRun_apply] at hu0 hv0
    rw [← hu0, ← hv0, ← htensor_run pAtt pSc u0 v0]
    change run (Inverse.compact pRaw) (run pRaw _) = _
    rw [Inverse.compact_cancel, Inverse.compact_cancel, Inverse.compact_cancel]
  -- Helper projecting `relabel eSplit (tensor u v)` with `wordsWorkOfFlat n W_raw fitsRaw`
  have hinput_split (ψ : Ket (Fin n)) :
      relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ) =
        relabel eSplit (tensor (relabel (wordsWorkOfFlat n W_att fitsAtt) (maskCatalystInput (gradient n) ψ))
          (basis (fun _ : Fin W_sc => false))) := by
    funext x
    simp only [relabel, maskCatalystInput, cleanInput, tensor, basis, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hiff :
        (∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false) ↔
        ((∀ w : Fin (W_att - 2 * n), x (eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w)))) = false) ∧
         ((x ∘ eSplit) ∘ Sum.inr = fun _ : Fin W_sc => false)) := by
      constructor
      · intro hw
        refine ⟨fun w => ?_, funext fun j => ?_⟩
        · have h1 := hw ⟨w.val, by omega⟩
          rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨w.val, by omega⟩) =
              eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w))) from
            Fin.ext (by rw [wordsWorkOfFlat_inr_val, heSplit_inl, wordsWorkOfFlat_inr_val])] at h1
        · have h1 := hw ⟨W_att - 2 * n + j.val, by omega⟩
          rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨W_att - 2 * n + j.val, by omega⟩) =
              eSplit (.inr j) from Fin.ext (by rw [wordsWorkOfFlat_inr_val, heSplit_inr]; dsimp; omega)] at h1
      · rintro ⟨hl, hr⟩ w
        by_cases hlt : 2 * n + w.val < W_att
        · have h1 := hl ⟨w.val, by omega⟩
          rwa [show eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr ⟨w.val, by omega⟩))) =
              wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
            Fin.ext (by rw [heSplit_inl, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])] at h1
        · have h1 := congrFun hr ⟨2 * n + w.val - W_att, by omega⟩
          dsimp only [Function.comp_apply] at h1
          rwa [show eSplit (.inr ⟨2 * n + w.val - W_att, by omega⟩) =
              wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
            Fin.ext (by rw [heSplit_inr, wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
    by_cases hw : ∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false
    · obtain ⟨hl, hr⟩ := hiff.mp hw
      rw [ite_eq_left hw, ite_eq_left hl, ite_eq_left hr, mul_one]
      refine congrArg₂ (· * ·) ?_ ?_
      · apply congrArg ψ; funext j; apply congrArg x; apply Fin.ext
        rw [wordsWorkOfFlat_inl_inl_val, heSplit_inl, wordsWorkOfFlat_inl_inl_val]
      · apply congrArg (gradient n); funext j; apply congrArg x; apply Fin.ext
        rw [wordsWorkOfFlat_inl_inr_val, heSplit_inl, wordsWorkOfFlat_inl_inr_val]
    · rw [ite_eq_right hw]
      by_cases hl : ∀ w : Fin (W_att - 2 * n), x (eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w)))) = false
      · rw [ite_eq_left hl]
        have hnr : (x ∘ eSplit) ∘ Sum.inr ≠ fun _ : Fin W_sc => false := fun hr => hw (hiff.mpr ⟨hl, hr⟩)
        rw [ite_eq_right hnr, mul_zero]
      · rw [ite_eq_right hl, zero_mul]
  have hproj_tensor (u : Ket (Fin W_att)) (v : Ket (Fin W_sc))
      (T : Ket (Fin n)) (hu : maskWorkProjection (relabel (wordsWorkOfFlat n W_att fitsAtt).symm u) =
        maskCatalystInput (gradient n) T) :
      maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm (relabel eSplit (tensor u v))) =
        maskCatalystInput (gradient n) ((v (fun _ => false)) • T) := by
    have hre : relabel (wordsWorkOfFlat n W_raw fitsRaw)
        (maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm (relabel eSplit (tensor u v)))) =
        relabel (wordsWorkOfFlat n W_raw fitsRaw)
          (maskCatalystInput (gradient n) ((v (fun _ => false)) • T)) := by
      rw [hinput_split]
      funext x
      simp only [relabel, maskWorkProjection, LinearMap.coe_mk, AddHom.coe_mk, tensor, basis]
      have hcomp : (x ∘ wordsWorkOfFlat n W_raw fitsRaw) ∘ (wordsWorkOfFlat n W_raw fitsRaw).symm = x := by
        funext r; exact congrArg x (Equiv.apply_symm_apply _ r)
      rw [hcomp]
      have hiff :
          (∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false) ↔
          ((∀ w : Fin (W_att - 2 * n), x (eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w)))) = false) ∧
           ((x ∘ eSplit) ∘ Sum.inr = fun _ : Fin W_sc => false)) := by
        constructor
        · intro hw
          refine ⟨fun w => ?_, funext fun j => ?_⟩
          · have h1 := hw ⟨w.val, by omega⟩
            rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨w.val, by omega⟩) =
                eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w))) from
              Fin.ext (by rw [wordsWorkOfFlat_inr_val, heSplit_inl, wordsWorkOfFlat_inr_val])] at h1
          · have h1 := hw ⟨W_att - 2 * n + j.val, by omega⟩
            rwa [show wordsWorkOfFlat n W_raw fitsRaw (.inr ⟨W_att - 2 * n + j.val, by omega⟩) =
                eSplit (.inr j) from Fin.ext (by rw [wordsWorkOfFlat_inr_val, heSplit_inr]; dsimp; omega)] at h1
        · rintro ⟨hl, hr⟩ w
          by_cases hlt : 2 * n + w.val < W_att
          · have h1 := hl ⟨w.val, by omega⟩
            rwa [show eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr ⟨w.val, by omega⟩))) =
                wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
              Fin.ext (by rw [heSplit_inl, wordsWorkOfFlat_inr_val, wordsWorkOfFlat_inr_val])] at h1
          · have h1 := congrFun hr ⟨2 * n + w.val - W_att, by omega⟩
            dsimp only [Function.comp_apply] at h1
            rwa [show eSplit (.inr ⟨2 * n + w.val - W_att, by omega⟩) =
                wordsWorkOfFlat n W_raw fitsRaw (.inr w) from
              Fin.ext (by rw [heSplit_inr, wordsWorkOfFlat_inr_val]; dsimp; omega)] at h1
      by_cases hw : ∀ w : Fin (W_raw - 2 * n), x (wordsWorkOfFlat n W_raw fitsRaw (.inr w)) = false
      · obtain ⟨hl, hr⟩ := hiff.mp hw
        rw [ite_eq_left (show ∀ w, (x ∘ wordsWorkOfFlat n W_raw fitsRaw) (.inr w) = false from hw),
          ite_eq_left hr, mul_one, hr]
        have hu_at := congrFun hu ((x ∘ eSplit) ∘ Sum.inl ∘ wordsWorkOfFlat n W_att fitsAtt)
        simp only [maskWorkProjection, relabel, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply] at hu_at
        have hcomp_att : ((x ∘ eSplit) ∘ Sum.inl ∘ wordsWorkOfFlat n W_att fitsAtt) ∘
            (wordsWorkOfFlat n W_att fitsAtt).symm = (x ∘ eSplit) ∘ Sum.inl := by
          funext r; exact congrArg ((x ∘ eSplit) ∘ Sum.inl) (Equiv.apply_symm_apply _ r)
        rw [hcomp_att, ite_eq_left hl] at hu_at
        rw [hu_at]
        simp only [maskCatalystInput, cleanInput, tensor, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_assoc, ite_eq_left hl]
        ring
      · rw [ite_eq_right (show ¬ ∀ w, (x ∘ wordsWorkOfFlat n W_raw fitsRaw) (.inr w) = false from hw)]
        by_cases hr : (x ∘ eSplit) ∘ Sum.inr = fun _ : Fin W_sc => false
        · rw [ite_eq_left hr, mul_one]
          have hnl : ¬ ∀ w : Fin (W_att - 2 * n),
              x (eSplit (.inl (wordsWorkOfFlat n W_att fitsAtt (.inr w)))) = false :=
            fun hl => hw (hiff.mpr ⟨hl, hr⟩)
          simp only [maskCatalystInput, cleanInput, LinearMap.coe_mk, AddHom.coe_mk,
            Function.comp_apply, ite_eq_right hnl]
        · rw [ite_eq_right hr, mul_zero]
    have hback := congrArg (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm) hre
    have hcancel (ξ : Ket (Words n ⊕ Fin (W_raw - 2 * n))) :
        relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
          (relabel (wordsWorkOfFlat n W_raw fitsRaw) ξ) = ξ := by
      funext z; simp [relabel, Function.comp_def]
    rwa [hcancel, hcancel] at hback
  -- Forward and inverse blocks on `pRaw`
  have hRaw_fwd (ψ : Ket (Fin n)) :
      maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
        (run pRaw (relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n)
        ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourier n ψ) := by
    rw [hinput_split ψ]
    dsimp only [pRaw, pTAtt, pTSc]
    rw [htensor_run pAtt pSc]
    rw [hproj_tensor _ _ _ (hAtt_fwd ψ), hSc_fwd, smul_smul]
  have hRaw_inv (ψ : Ket (Fin n)) :
      maskWorkProjection (relabel (wordsWorkOfFlat n W_raw fitsRaw).symm
        (run (Inverse.compact pRaw) (relabel (wordsWorkOfFlat n W_raw fitsRaw) (maskCatalystInput (gradient n) ψ)))) =
      maskCatalystInput (gradient n)
        ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourierInverse n ψ) := by
    rw [hinput_split ψ, htensor_inv, hproj_tensor _ _ _ (hAtt_inv ψ), hSc_inv, smul_smul]
  -- Lift through `MainUniform.compileStep`
  refine ⟨W, fitsRaw.trans fitsFin, q, hq_read', hq_dep,
    read_width_lt_transducer_deg (emitCompletionBranch nQ bQ mBitQ) q hq_read', ?_, ?_⟩
  · exact block_cleanPrefix_preserve fitsRaw fitsFin pRaw q hq_act (gradient n)
      ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourier n) hRaw_fwd
  · exact block_cleanPrefix_preserve fitsRaw fitsFin (Inverse.compact pRaw) (Inverse.compact q)
      (inverseCompact_cleanPrefix_of_forward fitsFin pRaw q hq_act) (gradient n)
      ((((m : ℂ) / (2 : ℂ) ^ b) * ((2 : ℂ) ^ n)⁻¹) • maskWordFourierInverse n) hRaw_inv

theorem emitCompletionBranch_workspace (nQ bQ : Query) (mBitQ : Query → Query) :
    ∃ C, ∀ N, (emitCompletionBranch nQ bQ mBitQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  ⟨_, (emitCompletionBranch nQ bQ mBitQ).workspaceBits_le⟩

/-! ## Section 5: Input tape encoding and strict-logspace queries for `(n, m)` -/

/-- Exact dyadic completion bit-width `b(n)` (`O(n^2)`): matches
`Exact.CatalyticQFT.mask_completion_address_matches` with `s = 32 * (2 * n + 5)` for `n ≥ 2`
(and `1` for `n < 2`). -/
def exactQFTCompletionBits (n : ℕ) : ℕ :=
  if n < 2 then 1 else 4 * (n * (2 * (32 * (2 * n + 5)))) + 2 * n - 1

theorem exactQFTCompletionBits_pos (n : ℕ) : 0 < exactQFTCompletionBits n := by
  unfold exactQFTCompletionBits
  split_ifs with h
  · omega
  · have h1 : 1 ≤ n * (2 * (32 * (2 * n + 5))) := by nlinarith
    omega

theorem exactQFTCompletionBits_poly (n : ℕ) :
    exactQFTCompletionBits n ≤ 1024 * (n + 4) ^ 2 := by
  unfold exactQFTCompletionBits
  split_ifs
  · nlinarith
  · calc
      4 * (n * (2 * (32 * (2 * n + 5)))) + 2 * n - 1
          ≤ 4 * (n * (2 * (32 * (2 * n + 5)))) + 2 * n := Nat.sub_le _ 1
      _ ≤ 1024 * (n + 4) ^ 2 := by nlinarith

/-- Clean framed input tape encoding `(n, m)` as unary `putNat n` followed by the
`exactQFTCompletionBits n` little-endian binary bits of `m`. -/
def exactQFTInput (n m : ℕ) : Input :=
  Input.ofList (putNat n ++ (List.finRange (exactQFTCompletionBits n)).map fun i => m.testBit i.val)

theorem exactQFTInput_length (n m : ℕ) :
    (exactQFTInput n m).length = n + 1 + exactQFTCompletionBits n := by
  simp [exactQFTInput, Input.ofList, putNat]; omega

theorem exactQFTInput_length_le (n m : ℕ) :
    (exactQFTInput n m).length ≤ 1026 * (n + 4) ^ 2 := by
  rw [exactQFTInput_length]
  have hb := exactQFTCompletionBits_poly n
  nlinarith

/-- Strict-logspace query extracting `n` from `exactQFTInput n m`. -/
def exactQFTWordSizeQ : Query :=
  Query.reindex SerializedNativeGateRows.unaryFieldQuery (smallQuery 0)

theorem exactQFTWordSizeQ_eval (n m i : ℕ) :
    exactQFTWordSizeQ.eval (exactQFTInput n m) i = n := by
  change SerializedNativeGateRows.unaryFieldQuery.eval (exactQFTInput n m) 0 = n
  have h := SerializedNativeGateRows.unaryFieldQuery_eval []
    ((List.finRange (exactQFTCompletionBits n)).map fun j => m.testBit j.val) [] n
  simpa [exactQFTInput] using h

/-- Strict-logspace query computing `exactQFTCompletionBits n` from `nQ`. -/
def exactQFTCompletionBitsQ (nQ : Query) : Query :=
  let n := constQ nQ
  chooseLtQ n (smallQuery 2) (smallQuery 1)
    (subQ (addQ (mulQ (smallQuery 4)
      (mulQ n (mulQ (smallQuery 64) (addQ (mulQ (smallQuery 2) n) (smallQuery 5)))))
      (mulQ (smallQuery 2) n)) (smallQuery 1))

theorem exactQFTCompletionBitsQ_eval (nQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (i : ℕ) :
    (exactQFTCompletionBitsQ nQ).eval t i = exactQFTCompletionBits n := by
  unfold exactQFTCompletionBitsQ exactQFTCompletionBits
  simp only [chooseLtQ_eval, subQ_eval, addQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hn]
  by_cases h : n < 2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hmul : 4 * (n * (64 * (2 * n + 5))) = 4 * (n * (2 * (32 * (2 * n + 5)))) := by ring
    rw [hmul]

/-- Strict-logspace query reading bit `j < exactQFTCompletionBits n` of `m` from `exactQFTInput n m`. -/
def exactQFTBitQ (jQ : Query) : Query :=
  Query.reindex TerminalSerializedChain.tapeBit (addQ (addQ (constQ exactQFTWordSizeQ) (smallQuery 1)) jQ)

theorem exactQFTBitQ_eval (jQ : Query) (n m i : ℕ)
    (hj : jQ.eval (exactQFTInput n m) i < exactQFTCompletionBits n) :
    (exactQFTBitQ jQ).eval (exactQFTInput n m) i =
      (m.testBit (jQ.eval (exactQFTInput n m) i)).toNat := by
  let t := exactQFTInput n m
  let j := jQ.eval t i
  have hj' : j < exactQFTCompletionBits n := hj
  have hn : exactQFTWordSizeQ.eval t 0 = n := exactQFTWordSizeQ_eval n m 0
  have hpos : (addQ (addQ (constQ exactQFTWordSizeQ) (smallQuery 1)) jQ).eval t i = n + 1 + j := by
    simp only [addQ_eval, constQ_eval, smallQuery_eval, hn, j]
  change TerminalSerializedChain.tapeBit.eval t ((addQ (addQ (constQ exactQFTWordSizeQ) (smallQuery 1)) jQ).eval t i) = _
  rw [hpos]
  have hlen : t.length = n + 1 + exactQFTCompletionBits n := exactQFTInput_length n m
  have hlt_len : n + 1 + j < t.length := by omega
  have hcap_gt : 1 < (t.length + 2) ^ 2 := by nlinarith
  have hpos_lt_cap : n + 1 + j < (t.length + 2) ^ 2 := by nlinarith
  have hread : t.read (n + 1 + j) = m.testBit j := by
    simp only [t, exactQFTInput, Input.read, Input.ofList, List.length_append, putNat_length,
      List.length_map, List.length_finRange, dite_eq_left (show n + 1 + j < n + 1 + exactQFTCompletionBits n by omega),
      List.get_eq_getElem]
    rw [List.getElem_append_right (by rw [putNat_length]; omega)]
    simp only [putNat_length, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  change (t.read ((n + 1 + j) % (t.length + 2) ^ 2)).toNat % (t.length + 2) ^ 2 = _
  rw [Nat.mod_eq_of_lt hpos_lt_cap, hread]
  have hlt_b : (m.testBit j).toNat < (t.length + 2) ^ 2 := by
    cases m.testBit j <;> simp <;> omega
  exact Nat.mod_eq_of_lt hlt_b

end DepthReduction.Uniform.CatalyticQFTUniform
