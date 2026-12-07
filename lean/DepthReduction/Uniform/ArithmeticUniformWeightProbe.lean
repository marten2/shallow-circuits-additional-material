module

public import DepthReduction.Uniform.ArithmeticUniformInPlace
public import DepthReduction.Exact.WeightProbe

/-! # Constant-Depth Online Weight-Probe Batch Primitive

Implements a unified, strict-logspace, constant-depth online weight-equality batch circuit
`emitWeightTestBatchOnline (uQ M_Q : Query) (jQ : Query → Query) (addK ztK : Transducer)`
using supplied signed coset banks (`M` copies of `cosetBankKet u`):

* Input data `x : Fin u → Bool` sits on wires `[0, u)`.
* Output targets `y : Fin M → Bool` sit on wires `[u, u + M)`.
* Supplied coset banks (`M` copies of `cosetBankKet u`) sit on `[u + M, u + M + M * cosetBankWidth u)`.
* All wires at `≥ u + M + M * cosetBankWidth u` are clean `|0⟩` scratch restored to `|0⟩`.
* Depth: `8 * depth(addK) + depth(ztK) + 110`.
* Exact action: XORs `decide (WeightProbe.weight x = jFn m)` into `y m` for every `m : Fin M`
  simultaneously, restoring all `M` supplied coset banks and all scratch identically with phase `+1`.

Specializes directly to:
- Tag 1 (`ZT(m)`): `M = 1`, `j(0) = 0`.
- `emitWeightFlagsOnline` (`RadixColumn` & Stage B): `M = u + 1`, `j(m) = m`.
- `uniformExactThreshold`: `M = 1`, `j(0) = threshold`.
-/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)
open ShorWideCorrectionTape (blankLength)
open DepthReduction.Exact

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Bounded power-of-two and negative-offset bit queries -/

/-- A `Query` computing `2 ^ (expQ.eval t i)` whenever `2 ^ (expQ.eval t i) ≤ boundQ.eval t 0 + 2`,
independent of `t.length`. -/
def twoPowBoundedQ (boundQ expQ : Query) : Query :=
  .reindex (.pullback ShorCountPrepRadix.twoPowAt (constQ boundQ) (blankLength (constQ boundQ)).bitQuery) expQ

theorem twoPowBoundedQ_eval (boundQ expQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (expQ.eval t i) ≤ boundQ.eval t 0 + 2) :
    (twoPowBoundedQ boundQ expQ).eval t i = 2 ^ (expQ.eval t i) := by
  change ShorCountPrepRadix.twoPowAt.eval ((blankLength (constQ boundQ)).output t) (expQ.eval t i) = _
  apply ShorCountPrepRadix.twoPowAt_eval
  have hlen : ((blankLength (constQ boundQ)).output t).length = boundQ.eval t 0 :=
    constQ_eval boundQ t 0
  omega

/-- A `Query` computing bit `b` of `val` whenever `2 ^ b ≤ boundQ.eval t 0 + 2`. -/
def bitAtBoundedQ (boundQ valQ bQ : Query) : Query :=
  modQ (divQ valQ (twoPowBoundedQ boundQ bQ)) (smallQuery 2)

theorem bitAtBoundedQ_eval (boundQ valQ bQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (bQ.eval t i) ≤ boundQ.eval t 0 + 2) :
    (bitAtBoundedQ boundQ valQ bQ).eval t i = ((valQ.eval t i).testBit (bQ.eval t i)).toNat := by
  rw [bitAtBoundedQ, modQ_eval, divQ_eval, twoPowBoundedQ_eval boundQ bQ t i hfit, smallQuery_eval,
    Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (valQ.eval t i / 2 ^ bQ.eval t i) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((valQ.eval t i / 2 ^ bQ.eval t i) % 2) <;> rfl

/-- Natural representative of `-(j : ZMod (2 ^ (k + 1)))` in `[0, 2^(k+1))`. -/
def negModPow2 (j k : ℕ) : ℕ :=
  (2 ^ (k + 1) - j % 2 ^ (k + 1)) % 2 ^ (k + 1)

theorem negModPow2_lt (j k : ℕ) : negModPow2 j k < 2 ^ (k + 1) :=
  Nat.mod_lt _ (by positivity)

theorem negModPow2_zmod (j k : ℕ) :
    (negModPow2 j k : ZMod (2 ^ (k + 1))) = -(j : ZMod (2 ^ (k + 1))) := by
  unfold negModPow2
  have hmod_lt : j % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (by positivity)
  have hsub_add : 2 ^ (k + 1) - j % 2 ^ (k + 1) + j % 2 ^ (k + 1) = 2 ^ (k + 1) :=
    Nat.sub_add_cancel hmod_lt.le
  have h1 : (((2 ^ (k + 1) - j % 2 ^ (k + 1)) % 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) =
      ((2 ^ (k + 1) - j % 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by
    apply ZMod.val_injective; simp [ZMod.val_natCast]
  rw [h1]
  have h2 : (((2 ^ (k + 1) - j % 2 ^ (k + 1) + j % 2 ^ (k + 1) : ℕ)) : ZMod (2 ^ (k + 1))) = 0 := by
    rw [hsub_add, ZMod.natCast_self]
  have h3 : ((j % 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = (j : ZMod (2 ^ (k + 1))) := by
    apply ZMod.val_injective; simp [ZMod.val_natCast]
  push_cast at h2
  rw [h3] at h2
  linear_combination h2

/-- A `Query` computing `(b ≤ k && (negModPow2 j k).testBit b).toNat` whenever `2^(k+1) ≤ boundQ + 2`. -/
def negModPow2BitQ (boundQ jQ kQ bQ : Query) : Query :=
  let pow2k1 := twoPowBoundedQ boundQ (addQ kQ (smallQuery 1))
  let rem := modQ jQ pow2k1
  let negVal := modQ (subQ pow2k1 rem) pow2k1
  chooseLtQ kQ bQ (smallQuery 0) (bitAtBoundedQ boundQ negVal bQ)

theorem negModPow2BitQ_eval (boundQ jQ kQ bQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (kQ.eval t i + 1) ≤ boundQ.eval t 0 + 2) :
    (negModPow2BitQ boundQ jQ kQ bQ).eval t i =
      (decide (bQ.eval t i ≤ kQ.eval t i) &&
        (negModPow2 (jQ.eval t i) (kQ.eval t i)).testBit (bQ.eval t i)).toNat := by
  dsimp only [negModPow2BitQ]
  rw [chooseLtQ_eval]
  by_cases hkb : kQ.eval t i < bQ.eval t i
  · rw [ite_eq_left hkb, smallQuery_eval]
    have hnot : ¬ (bQ.eval t i ≤ kQ.eval t i) := by omega
    simp [hnot]
  · rw [ite_eq_right hkb]
    have hble : bQ.eval t i ≤ kQ.eval t i := by omega
    have hbfit : 2 ^ (bQ.eval t i) ≤ boundQ.eval t 0 + 2 :=
      (Nat.pow_le_pow_right (by decide) (by omega : bQ.eval t i ≤ kQ.eval t i + 1)).trans hfit
    rw [bitAtBoundedQ_eval boundQ _ bQ t i hbfit]
    have hpow : (twoPowBoundedQ boundQ (addQ kQ (smallQuery 1))).eval t i = 2 ^ (kQ.eval t i + 1) := by
      rw [twoPowBoundedQ_eval boundQ _ t i (by simpa [addQ_eval, smallQuery_eval] using hfit),
        addQ_eval, smallQuery_eval]
    simp only [modQ_eval, subQ_eval, hpow, hble, decide_true, Bool.true_and, negModPow2]

/-! ## Section 2: Contiguous Hadamard block exact semantics -/

private theorem gateH_twice {W : ℕ} (q : Fin W) (φ : Ket (Fin W)) :
    (Gate.H q).act ((Gate.H q).act φ) = φ := by
  have hsq : (Slots.scale : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    unfold Slots.scale; norm_cast; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  funext x
  simp only [Gate.act, Slots.H, Slots.phase, Function.update_self, Function.update_idem]
  cases h : x q
  · have hu : Function.update x q false = x := h ▸ Function.update_eq_self q x
    simp only [hu, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    ring_nf; rw [hsq]; ring
  · have hu : Function.update x q true = x := h ▸ Function.update_eq_self q x
    simp only [hu, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    ring_nf; rw [hsq]; ring

private theorem gateH_comm_list {W : ℕ} (q : Fin W) (qs : List (Fin W)) (hnot : q ∉ qs)
    (φ : Ket (Fin W)) :
    sweep (qs.map Gate.H) ((Gate.H q).act φ) = (Gate.H q).act (sweep (qs.map Gate.H) φ) := by
  have := ExtractionOrdering.sweep_commute (qs.map Gate.H) [Gate.H q]
    (fun a ha b hb => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb; subst hb
      have hne : r ≠ q := fun h => hnot (h ▸ hr)
      simp [Gate.support, hne]) φ
  simpa [sweep_cons, sweep_nil] using this

/-- Any single-clock Hadamard layer is an involution (`H^2 = I`). -/
theorem sweep_gateH_twice {W : ℕ} (qs : List (Fin W)) (hnd : qs.Nodup) (φ : Ket (Fin W)) :
    sweep (qs.map Gate.H) (sweep (qs.map Gate.H) φ) = φ := by
  induction qs generalizing φ with
  | nil => simp [sweep_nil]
  | cons q rest ih =>
    obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, sweep_cons]
    rw [← gateH_comm_list q rest hq_not, gateH_twice q, ih hrest]

/-- Exact Hadamard transform on a contiguous block `[base, base + N)` of wires. -/
theorem sweep_gateH_block {W base N : ℕ} (hB : base + N ≤ W) (φ : Ket (Fin W)) (x : Fin W → Bool) :
    sweep ((List.finRange N).map fun j => Gate.H ⟨base + j.val, by omega⟩) φ x =
      ∑ c : Fin N → Bool,
        (∏ j : Fin N, Slots.scale * (if x ⟨base + j.val, by omega⟩ && c j then (-1 : ℂ) else 1)) *
        φ (fun q => if h : base ≤ q.val ∧ q.val < base + N then c ⟨q.val - base, by omega⟩ else x q) := by
  classical
  have hrec : ∀ (n : ℕ) (hn : n ≤ N) (ξ : Ket (Fin W)) (y : Fin W → Bool),
      sweep ((List.finRange n).map fun j => Gate.H ⟨base + j.val, by omega⟩) ξ y =
        ∑ c : Fin n → Bool,
          (∏ j : Fin n, Slots.scale * (if y ⟨base + j.val, by omega⟩ && c j then (-1 : ℂ) else 1)) *
          ξ (fun q => if h : base ≤ q.val ∧ q.val < base + n then c ⟨q.val - base, by omega⟩ else y q) := by
    intro n
    induction n with
    | zero =>
      intro _ ξ y
      simp only [List.finRange_zero, List.map_nil, sweep_nil]
      rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
      · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        exact congrArg ξ (funext fun q => by
          have hno : ¬ (base ≤ q.val ∧ q.val < base + 0) := by omega
          rw [dite_eq_right hno])
      · intro c _ hne
        exact (hne (funext fun i => Fin.elim0 i)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ n ih =>
      intro hn ξ y
      have hfr : List.finRange (n + 1) =
          (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.getElem_finRange]
        by_cases hkn : k < n
        · rw [List.getElem_append_left (by simpa using hkn)]; simp
        · have hk_eq : k = n := by simp at hk1; omega
          subst hk_eq
          rw [List.getElem_append_right (by simp)]; exact Fin.ext (by simp)
      rw [hfr, List.map_append, sweep_append, List.map_singleton, sweep_cons, sweep_nil]
      have hmap_eq : ((List.finRange n).map Fin.castSucc).map (fun j : Fin (n + 1) => Gate.H (⟨base + j.val, by omega⟩ : Fin W)) =
          ((List.finRange n).map (fun j : Fin n => (⟨base + j.val, by omega⟩ : Fin W))).map Gate.H := by
        rw [List.map_map, List.map_map]; apply List.map_congr_left; intro j _; rfl
      have hnot_mem : (⟨base + n, by omega⟩ : Fin W) ∉ (List.finRange n).map (fun j : Fin n => (⟨base + j.val, by omega⟩ : Fin W)) := by
        simp only [List.mem_map, not_exists, not_and]
        intro j _ h; have := congrArg Fin.val h; dsimp at this; omega
      have hlast_eq : (⟨base + (Fin.last n).val, by omega⟩ : Fin W) = ⟨base + n, by omega⟩ := rfl
      rw [hmap_eq, hlast_eq, ← gateH_comm_list ⟨base + n, by omega⟩ _ hnot_mem]
      rw [List.map_map]
      change sweep ((List.finRange n).map fun j : Fin n => Gate.H ⟨base + j.val, by omega⟩)
          ((Gate.H ⟨base + n, by omega⟩).act ξ) y = _
      rw [ih (Nat.le_of_succ_le hn) ((Gate.H ⟨base + n, by omega⟩).act ξ) y]
      -- Expand `Gate.H ⟨base + n, _⟩` on each term of the sum over `Fin n → Bool`, and re-index via `Fin.snoc`!
      let eSnoc : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        ⟨fun p => Fin.snoc p.1 p.2,
         fun c => (Fin.init c, c (Fin.last n)),
         fun ⟨f, b⟩ => Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last]),
         fun c => Fin.snoc_init_self c⟩
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro f _
      let wf : Fin W → Bool := fun q =>
        if h : base ≤ q.val ∧ q.val < base + n then f ⟨q.val - base, by omega⟩ else y q
      have hwf_n : wf ⟨base + n, by omega⟩ = y ⟨base + n, by omega⟩ := by
        dsimp [wf]; exact dite_eq_right (by omega)
      have hupd (b : Bool) : Function.update wf ⟨base + n, by omega⟩ b =
          fun q => if h : base ≤ q.val ∧ q.val < base + (n + 1) then
            eSnoc (f, b) ⟨q.val - base, by omega⟩ else y q := by
        funext q
        by_cases hq : q = ⟨base + n, by omega⟩
        · subst hq
          rw [Function.update_self, dite_eq_left (by omega : base ≤ base + n ∧ base + n < base + (n + 1))]
          have hlast : (⟨base + n - base, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
          rw [hlast]; simp only [eSnoc, Equiv.coe_fn_mk, Fin.snoc_last]
        · rw [Function.update_of_ne hq]
          have hqne : q.val ≠ base + n := fun h => hq (Fin.ext h)
          by_cases hlt : base ≤ q.val ∧ q.val < base + n
          · dsimp only [wf]
            rw [dite_eq_left hlt, dite_eq_left (by omega : base ≤ q.val ∧ q.val < base + (n + 1))]
            have hcs : (⟨q.val - base, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨q.val - base, by omega⟩ :=
              Fin.ext rfl
            rw [hcs]; simp only [eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc]
          · dsimp only [wf]
            rw [dite_eq_right hlt, dite_eq_right (by omega : ¬ (base ≤ q.val ∧ q.val < base + (n + 1)))]
      change (∏ j : Fin n, Slots.scale * (if y ⟨base + j.val, by omega⟩ && f j then (-1 : ℂ) else 1)) *
          ((Gate.H ⟨base + n, by omega⟩).act ξ wf) = _
      simp only [Gate.act, Slots.H, Slots.phase, hwf_n, hupd, Fintype.sum_bool, Fin.prod_univ_castSucc,
        Fin.val_castSucc, Fin.val_last, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
      cases y ⟨base + n, by omega⟩ <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, one_mul, neg_one_mul] <;>
        ring
  exact hrec N (le_refl N) φ x

/-- When `φ` vanishes whenever any wire in `[base, base + N)` is `true`, applying `H` to `[base, base + N)`
simply scales by `Slots.scale ^ N` and zeroes `[base, base + N)` in the argument. -/
theorem sweep_gateH_block_of_zero {W base N : ℕ} (hB : base + N ≤ W) (φ : Ket (Fin W))
    (hzero : ∀ x : Fin W → Bool, (∃ j : Fin N, x ⟨base + j.val, by omega⟩ = true) → φ x = 0)
    (x : Fin W → Bool) :
    sweep ((List.finRange N).map fun j => Gate.H ⟨base + j.val, by omega⟩) φ x =
      Slots.scale ^ N * φ (fun q => if base ≤ q.val ∧ q.val < base + N then false else x q) := by
  rw [sweep_gateH_block hB φ x]
  rw [Finset.sum_eq_single (fun _ : Fin N => false)]
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact congrArg (Slots.scale ^ N * ·) (congrArg φ (funext fun q => by
      by_cases h : base ≤ q.val ∧ q.val < base + N <;> simp [h]))
  · intro c _ hne
    have hex : ∃ j : Fin N, c j = true := by
      by_contra hall
      exact hne (funext fun j => by cases hc : c j; rfl; exact (hall ⟨j, hc⟩).elim)
    obtain ⟨j, hj⟩ := hex
    have hφ0 : φ (fun q => if h : base ≤ q.val ∧ q.val < base + N then c ⟨q.val - base, by omega⟩ else x q) = 0 := by
      apply hzero _ ⟨j, ?_⟩
      rw [dite_eq_left (by omega : base ≤ base + j.val ∧ base + j.val < base + N)]
      simpa using hj
    rw [hφ0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## Section 3: Batch Weight-Probe Layout & Transducers -/

/-- Exact total wire width of `emitWeightTestBatchOnline`. -/
def weightBatchWidth (u M W_add W_zt : ℕ) : ℕ :=
  let K := Nat.clog 2 (u + 1)
  let bankW := cosetBankWidth u
  let R := M * K * (u + 1)
  let addStride := 2 * K + (W_add - 3 * K)
  let ztWork := W_zt - (K + 1)
  u + M + M * bankW + M * K + M * K * (u + K) + u * (M * K) + R * K + R * addStride + M * ztWork

/-- Logical prefix width of `emitWeightTestBatchOnline`: `x : Fin u`, `y : Fin M`, and `M` copies
of `cosetBankKet u`. Everything at `≥ weightBatchLogical u M` is clean scratch. -/
def weightBatchLogical (u M : ℕ) : ℕ :=
  u + M + M * cosetBankWidth u

theorem weightBatchLogical_le_width (u M W_add W_zt : ℕ) :
    weightBatchLogical u M ≤ weightBatchWidth u M W_add W_zt := by
  unfold weightBatchLogical weightBatchWidth cosetBankWidth
  dsimp only; rw [← Nat.mul_assoc]; omega

/-- Forward online weight-probe circuit (`4 * depth(addK) + 51` clocks):
prepares the `M * K` Hadamard probe amplitudes against the `M` supplied coset banks. -/
@[no_expose] def emitWeightProbeForward (uQ M_Q : Query) (jQ : Query → Query) (addK ztK : Transducer) : Transducer :=
  let u := constQ uQ
  let M := constQ M_Q
  let K := clog2SuccQ uQ
  let u1 := addQ u (smallQuery 1)
  let MK := mulQ M K
  let R := mulQ MK u1
  let bankW := mulQ K (mulQ u1 K)
  let W_add := constQ (declaredCircuitWidth addK)
  let W_zt := constQ (declaredCircuitWidth ztK)
  let addStride := addQ (mulQ (smallQuery 2) K) (subQ W_add (mulQ (smallQuery 3) K))
  let ztWork := subQ W_zt (addQ K (smallQuery 1))
  let probesBase := addQ (addQ u M) (mulQ M bankW)
  let ctrlBase := addQ probesBase MK
  let xCopyBase := addQ ctrlBase (mulQ MK (addQ u K))
  let shiftBase := addQ xCopyBase (mulQ u MK)
  let bankScratchBase := addQ shiftBase (mulQ R K)
  let ztScratchBase := addQ bankScratchBase (mulQ R addStride)
  let W := addQ ztScratchBase (mulQ M ztWork)
  let powBound := mulQ (smallQuery 2) u1
  let hProbes := emitSingleGateClock W MK (fun _ => smallQuery 0) (fun g => addQ probesBase g)
  let fanCtrl := emitRangeFanout W MK (fun p => addQ probesBase p)
    (fun p => addQ ctrlBase (mulQ p (addQ u K))) (fun _ => addQ u K)
  let fanX := emitRangeFanout W u id (fun i => addQ xCopyBase (mulQ i MK)) (fun _ => MK)
  let cnotRow0 := emitCNOTClock W (mulQ MK K)
    (fun g => addQ ctrlBase (addQ (mulQ (divQ g K) (addQ u K)) (addQ u (modQ g K))))
    (fun g => addQ shiftBase (addQ (mulQ (mulQ (divQ g K) u1) K) (modQ g K)))
    (fun g => negModPow2BitQ powBound (jQ (divQ (divQ g K) K)) (modQ (divQ g K) K) (modQ g K))
  let tofRowPos := emitToffoliBank W (mulQ MK u)
    (fun g => addQ ctrlBase (addQ (mulQ (divQ g u) (addQ u K)) (modQ g u)))
    (fun g => addQ xCopyBase (addQ (mulQ (modQ g u) MK) (divQ g u)))
    (fun g => addQ shiftBase (mulQ (addQ (mulQ (divQ g u) u1) (addQ (modQ g u) (smallQuery 1))) K))
  let addBank := emitInPlaceAddModPow2Bank W K R bankScratchBase addK
    (fun s => addQ shiftBase (mulQ s K))
    (fun s => addQ (addQ u M) (mulQ s K))
    (fun s => modQ (divQ s u1) K)
  let uncompPrep := serialGen tofRowPos (serialGen cnotRow0 (serialGen fanX (serialGen fanCtrl hProbes)))
  let compPrep := serialGen hProbes (serialGen fanCtrl (serialGen fanX (serialGen cnotRow0 tofRowPos)))
  serialGen compPrep (serialGen addBank uncompPrep)

/-- Exact inverse of `emitWeightProbeForward` (`4 * depth(addK) + 59` clocks), replacing
`emitInPlaceAddModPow2Bank` with `emitInPlaceSubModPow2Bank`. -/
@[no_expose] def emitWeightProbeReverse (uQ M_Q : Query) (jQ : Query → Query) (addK ztK : Transducer) : Transducer :=
  let u := constQ uQ
  let M := constQ M_Q
  let K := clog2SuccQ uQ
  let u1 := addQ u (smallQuery 1)
  let MK := mulQ M K
  let R := mulQ MK u1
  let bankW := mulQ K (mulQ u1 K)
  let W_add := constQ (declaredCircuitWidth addK)
  let W_zt := constQ (declaredCircuitWidth ztK)
  let addStride := addQ (mulQ (smallQuery 2) K) (subQ W_add (mulQ (smallQuery 3) K))
  let ztWork := subQ W_zt (addQ K (smallQuery 1))
  let probesBase := addQ (addQ u M) (mulQ M bankW)
  let ctrlBase := addQ probesBase MK
  let xCopyBase := addQ ctrlBase (mulQ MK (addQ u K))
  let shiftBase := addQ xCopyBase (mulQ u MK)
  let bankScratchBase := addQ shiftBase (mulQ R K)
  let ztScratchBase := addQ bankScratchBase (mulQ R addStride)
  let W := addQ ztScratchBase (mulQ M ztWork)
  let powBound := mulQ (smallQuery 2) u1
  let hProbes := emitSingleGateClock W MK (fun _ => smallQuery 0) (fun g => addQ probesBase g)
  let fanCtrl := emitRangeFanout W MK (fun p => addQ probesBase p)
    (fun p => addQ ctrlBase (mulQ p (addQ u K))) (fun _ => addQ u K)
  let fanX := emitRangeFanout W u id (fun i => addQ xCopyBase (mulQ i MK)) (fun _ => MK)
  let cnotRow0 := emitCNOTClock W (mulQ MK K)
    (fun g => addQ ctrlBase (addQ (mulQ (divQ g K) (addQ u K)) (addQ u (modQ g K))))
    (fun g => addQ shiftBase (addQ (mulQ (mulQ (divQ g K) u1) K) (modQ g K)))
    (fun g => negModPow2BitQ powBound (jQ (divQ (divQ g K) K)) (modQ (divQ g K) K) (modQ g K))
  let tofRowPos := emitToffoliBank W (mulQ MK u)
    (fun g => addQ ctrlBase (addQ (mulQ (divQ g u) (addQ u K)) (modQ g u)))
    (fun g => addQ xCopyBase (addQ (mulQ (modQ g u) MK) (divQ g u)))
    (fun g => addQ shiftBase (mulQ (addQ (mulQ (divQ g u) u1) (addQ (modQ g u) (smallQuery 1))) K))
  let subBank := emitInPlaceSubModPow2Bank W K R bankScratchBase addK
    (fun s => addQ shiftBase (mulQ s K))
    (fun s => addQ (addQ u M) (mulQ s K))
    (fun s => modQ (divQ s u1) K)
  let uncompPrep := serialGen tofRowPos (serialGen cnotRow0 (serialGen fanX (serialGen fanCtrl hProbes)))
  let compPrep := serialGen hProbes (serialGen fanCtrl (serialGen fanX (serialGen cnotRow0 tofRowPos)))
  serialGen compPrep (serialGen subBank uncompPrep)

/-- Complete online weight-equality batch circuit (`8 * depth(addK) + depth(ztK) + 110` clocks):
`emitWeightProbeForward ; replicateCircuit M ztK ; emitWeightProbeReverse`. -/
@[no_expose] def emitWeightTestBatchOnline (uQ M_Q : Query) (jQ : Query → Query)
    (addK ztK : Transducer) : Transducer :=
  let u := constQ uQ
  let M := constQ M_Q
  let K := clog2SuccQ uQ
  let u1 := addQ u (smallQuery 1)
  let MK := mulQ M K
  let R := mulQ MK u1
  let bankW := mulQ K (mulQ u1 K)
  let W_add := constQ (declaredCircuitWidth addK)
  let W_zt := constQ (declaredCircuitWidth ztK)
  let addStride := addQ (mulQ (smallQuery 2) K) (subQ W_add (mulQ (smallQuery 3) K))
  let ztWork := subQ W_zt (addQ K (smallQuery 1))
  let probesBase := addQ (addQ u M) (mulQ M bankW)
  let ctrlBase := addQ probesBase MK
  let xCopyBase := addQ ctrlBase (mulQ MK (addQ u K))
  let shiftBase := addQ xCopyBase (mulQ u MK)
  let bankScratchBase := addQ shiftBase (mulQ R K)
  let ztScratchBase := addQ bankScratchBase (mulQ R addStride)
  let W := addQ ztScratchBase (mulQ M ztWork)
  let repZT := replicateCircuit M ztK W (fun m j =>
    chooseLtQ j K (addQ probesBase (addQ (mulQ m K) j))
      (chooseEqQ j K (addQ u m)
        (addQ ztScratchBase (addQ (mulQ m ztWork) (subQ j (addQ K (smallQuery 1)))))))
  serialGen (emitWeightProbeForward uQ M_Q jQ addK ztK)
    (serialGen repZT (emitWeightProbeReverse uQ M_Q jQ addK ztK))

/-! ## Section 4: Logical input ket and target XOR bijection -/

/-- The `M`-copy supplied-coset input state on `Fin W` (`weightBatchLogical u M ≤ W`):
logical ket `ψ : Ket (Fin u ⊕ Fin M)` on `[0, u + M)`, `M` independent copies of `cosetBankKet u`
on `[u + M, u + M + M * cosetBankWidth u)`, and `|0⟩` on all scratch wires `≥ weightBatchLogical u M`. -/
noncomputable def weightBatchInputKet {u M W : ℕ} (hfit : weightBatchLogical u M ≤ W)
    (ψ : Ket (Fin u ⊕ Fin M)) : Ket (Fin W) :=
  fun x =>
    if ∀ q : Fin W, weightBatchLogical u M ≤ q.val → x q = false then
      ψ (Sum.elim (fun i : Fin u => x ⟨i.val, by unfold weightBatchLogical at hfit; omega⟩)
                  (fun m : Fin M => x ⟨u + m.val, by unfold weightBatchLogical at hfit; omega⟩)) *
      ∏ m : Fin M,
        cosetBankKet u (fun j : Fin (cosetBankWidth u) =>
          x ⟨u + M + m.val * cosetBankWidth u + j.val, by
            unfold weightBatchLogical at hfit
            have hm : (m.val + 1) * cosetBankWidth u ≤ M * cosetBankWidth u :=
              Nat.mul_le_mul_right _ m.isLt
            nlinarith [j.isLt]⟩)
    else 0

/-- Exact logical XOR action of `emitWeightTestBatchOnline` on `Fin u ⊕ Fin M`:
leaves `x : Fin u → Bool` unchanged and XORs `decide (WeightProbe.weight x = jFn m)` into `y m`. -/
def weightBatchXor {u M : ℕ} (jFn : ℕ → ℕ) (v : Fin u ⊕ Fin M → Bool) : Fin u ⊕ Fin M → Bool :=
  Sum.elim (v ∘ Sum.inl)
    (fun m => xor (v (.inr m)) (decide (WeightProbe.weight (v ∘ Sum.inl) = jFn m.val)))

theorem weightBatchXor_involutive {u M : ℕ} (jFn : ℕ → ℕ) :
    Function.Involutive (weightBatchXor (u := u) (M := M) jFn) := by
  intro v; funext q
  rcases q with i | m
  · rfl
  · simp [weightBatchXor, Function.comp_def, Bool.xor_assoc]

/-! ## Section 5: Core algebraic lemmas for `modPow2Bank` cancellation and `SumCoset.shift` -/

/-- `modPow2BankAddInv` and `modPow2BankSubInv` are mutual inverses on `Fin W → Bool`. -/
theorem modPow2BankAddInv_comp_subInv {W K R : ℕ} (dBase tgtBase kFn : ℕ → ℕ)
    (hdB : ∀ s < R, dBase s + K ≤ W) (htB : ∀ s < R, tgtBase s + K ≤ W)
    (hkB : ∀ s < R, kFn s < K)
    (hdt_disj : ∀ s < R, ∀ b₁ < K, ∀ b₂ < K, dBase s + b₁ ≠ tgtBase s + b₂)
    (hsite_disj : ∀ s₁ s₂, s₁ < R → s₂ < R → s₁ ≠ s₂ →
      ∀ b₁ < K, ∀ b₂ < K,
        dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
        tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂)
    (x : Fin W → Bool) :
    modPow2BankAddInv dBase tgtBase kFn hdB htB hkB
      (modPow2BankSubInv dBase tgtBase kFn hdB htB hkB x) = x := by
  have htgt_uniq {s₁ s₂ : Fin R} {b₁ b₂ : Fin K}
      (heq : tgtBase s₁.val + b₁.val = tgtBase s₂.val + b₂.val) : s₁ = s₂ ∧ b₁ = b₂ := by
    have hs : s₁ = s₂ := by
      by_contra hne
      exact (hsite_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e)) b₁.val b₁.isLt b₂.val b₂.isLt).2.2.2 heq
    subst hs; exact ⟨rfl, Fin.ext (by omega)⟩
  funext q
  by_cases hT : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val
  · obtain ⟨s, b, hbk, hqT⟩ := hT
    rw [modPow2BankAddInv_at dBase tgtBase kFn hdB htB hkB htgt_uniq _ s b hbk q hqT]
    let ks := kFn s.val
    have hks1 : ks + 1 ≤ K := hkB s.val s.isLt
    let dW : Fin (ks + 1) → Bool := fun j => x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; omega⟩
    let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; omega⟩
    have hd_unch : (fun j : Fin (ks + 1) =>
        modPow2BankSubInv dBase tgtBase kFn hdB htB hkB x ⟨dBase s.val + j.val, by have := hdB s.val s.isLt; omega⟩) = dW := by
      funext j; unfold modPow2BankSubInv
      have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = dBase s.val + j.val := by
        rintro ⟨s', b', _, heq⟩
        by_cases hs : s' = s
        · subst s'; exact hdt_disj s.val s.isLt j.val (j.isLt.trans_le hks1) b'.val b'.isLt heq.symm
        · exact (hsite_disj s'.val s.val s'.isLt s.isLt (fun e => hs (Fin.ext e)) b'.val b'.isLt j.val (j.isLt.trans_le hks1)).2.2.1 heq
      exact dite_eq_right hno
    have ht_add : (fun j : Fin (ks + 1) =>
        modPow2BankSubInv dBase tgtBase kFn hdB htB hkB x ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; omega⟩) =
        fun j => (wordVal tW + wordVal dW).testBit j.val := by
      funext j
      exact modPow2BankSubInv_at dBase tgtBase kFn hdB htB hkB htgt_uniq x s ⟨j.val, j.isLt.trans_le hks1⟩
        (Nat.lt_succ_iff.mp j.isLt) ⟨tgtBase s.val + j.val, by have := htB s.val s.isLt; omega⟩ rfl
    dsimp only
    rw [hd_unch, ht_add, wordVal_of_testBit]
    have hcast : (((wordVal tW + wordVal dW) % 2 ^ (ks + 1) : ℕ) : ZMod (2 ^ (ks + 1))) - (wordVal dW : ZMod (2 ^ (ks + 1))) =
        (wordVal tW : ZMod (2 ^ (ks + 1))) := by
      have hm : (((wordVal tW + wordVal dW) % 2 ^ (ks + 1) : ℕ) : ZMod (2 ^ (ks + 1))) =
          ((wordVal tW + wordVal dW : ℕ) : ZMod (2 ^ (ks + 1))) := by
        apply ZMod.val_injective; simp [ZMod.val_natCast]
      rw [hm]; push_cast; ring
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt tW),
      wordVal_testBit tW ⟨b.val, by omega⟩]
    exact congrArg x (Fin.ext hqT)
  · unfold modPow2BankAddInv modPow2BankSubInv
    rw [dite_eq_right hT, dite_eq_right hT]

/-- Coordinate equality connecting `SumCoset.shift` with `modPow2BankAddInv` on a single slice `k`. -/
private theorem sumCoset_shift_symm_coord {u k : ℕ} (d : Fin (u + 1) → ZMod (2 ^ (k + 1)))
    (v : (Fin (u + 1) × Fin (k + 1)) → Bool) (r : Fin (u + 1)) (b : Fin (k + 1)) :
    (SumCoset.shift d).symm v (r, b) =
      (((wordVal (fun j : Fin (k + 1) => v (r, j)) : ZMod (2 ^ (k + 1))) - d r).val).testBit b.val := by
  have h1 : (SumCoset.shift d).symm v (r, b) =
      Catalyst.Encoding.binary (k + 1) ((Catalyst.Encoding.binary (k + 1)).symm (fun j => v (r, j)) - d r) b := by
    simp [SumCoset.shift, SumCoset.words, Equiv.addRight, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]; rfl
  rw [h1, binary_symm_eq_natCast]
  have hval : ((wordVal (fun j : Fin (k + 1) => v (r, j)) : ZMod (2 ^ (k + 1))) - d r) =
      ((((wordVal (fun j : Fin (k + 1) => v (r, j)) : ZMod (2 ^ (k + 1))) - d r).val : ℕ) : ZMod (2 ^ (k + 1))) :=
    (ZMod.natCast_zmod_val _).symm
  conv_lhs => rw [hval]
  exact binary_apply_natCast _ b

/-- Multi-target version of `WeightProbe.xor_on_support`: simultaneously replaces every
`decide (∀ k, b m k = false)` by `decide (WeightProbe.weight x = jFn m)` on the support of
`∏ m, WeightProbe.block (jFn m) x (b m) (v m)`. -/
theorem batch_xor_on_support {u M : ℕ} (jFn : ℕ → ℕ) (hj : ∀ m < M, jFn m ≤ u)
    (ψ : (Fin u → Bool) → (Fin M → Bool) → ℂ)
    (x : Fin u → Bool) (y : Fin M → Bool)
    (b : Fin M → WeightProbe.Probes u → Bool)
    (v : Fin M → (k : WeightProbe.Probes u) → WeightProbe.Coset u k.val → Bool) :
    ψ x (fun m => xor (y m) (decide (∀ k, b m k = false))) *
        (∏ m : Fin M, WeightProbe.block (jFn m.val) x (b m) (v m)) =
      ψ x (fun m => xor (y m) (decide (WeightProbe.weight x = jFn m.val))) *
        (∏ m : Fin M, WeightProbe.block (jFn m.val) x (b m) (v m)) := by
  by_cases h0 : (∏ m : Fin M, WeightProbe.block (jFn m.val) x (b m) (v m)) = 0
  · rw [h0, mul_zero, mul_zero]
  · have hnz (m : Fin M) : WeightProbe.block (jFn m.val) x (b m) (v m) ≠ 0 :=
      fun hm => h0 (Finset.prod_eq_zero (Finset.mem_univ m) hm)
    have hfun : (fun m : Fin M => xor (y m) (decide (∀ k, b m k = false))) =
        (fun m : Fin M => xor (y m) (decide (WeightProbe.weight x = jFn m.val))) := by
      funext m
      have hiff := WeightProbe.block_decides (hj m.val m.isLt) x (b m) (v m) (hnz m)
      by_cases hw : WeightProbe.weight x = jFn m.val
      · simp [hw, hiff.mpr hw]
      · have hnc : ¬ ∀ k, b m k = false := fun h => hw (hiff.mp h)
        simp [hw, hnc]
    rw [hfun]

/-! ## Section 6: Exact semantics of `emitWeightTestBatchOnline` -/

/-- Exact action, depth (`8 * depth pAdd + depth pZT + 110`), and bit-length bound of
`emitWeightTestBatchOnline`. -/
theorem emitWeightTestBatchOnline_read (uQ M_Q : Query) (jQ : Query → Query) (addK ztK : Transducer)
    (t : Input) {u M W_add W_zt : ℕ}
    (fitsAdd : 3 * Nat.clog 2 (u + 1) ≤ W_add)
    (fitsZT : Nat.clog 2 (u + 1) + 1 ≤ W_zt)
    (pAdd : Program (Fin W_add)) (pZT : Program (Fin W_zt))
    (jFn : ℕ → ℕ)
    (hu : uQ.eval t 0 = u) (hM : M_Q.eval t 0 = M)
    (hjQ : ∀ (mQ : Query) (i : ℕ), mQ.eval t i < M → (jQ mQ).eval t i = jFn (mQ.eval t i))
    (hjB : ∀ m < M, jFn m ≤ u)
    (hAdd_read : read (addK.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * Nat.clog 2 (u + 1))),
      run pAdd (cleanPrefix fitsAdd φ) = cleanPrefix fitsAdd (φ ∘ adderWord (Nat.clog 2 (u + 1))))
    (hZT_read : read (ztK.output t).toList = some ⟨W_zt, pZT⟩)
    (hZT_act : ∀ φ : Ket (Fin (Nat.clog 2 (u + 1) + 1)),
      run pZT (cleanPrefix fitsZT φ) = cleanPrefix fitsZT (φ ∘ zeroTestWord (Nat.clog 2 (u + 1)))) :
    let W := weightBatchWidth u M W_add W_zt
    let K := Nat.clog 2 (u + 1)
    let R := M * K * (u + 1)
    ∃ p : Program (Fin W),
      read ((emitWeightTestBatchOnline uQ M_Q jQ addK ztK).output t).toList = some ⟨W, p⟩ ∧
      depth p = 8 * depth pAdd + depth pZT + 110 ∧
      ((emitWeightTestBatchOnline uQ M_Q jQ addK ztK).output t).length ≤
        8 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
        (W + 2 + (M + 1) * ((ztK.output t).length + 1) * (W + (ztK.output t).length + 1)) +
        4 * (W + 4 + (M * K) * (W + 8)) +
        4 * (W + 4 + (M * K) * ((W + 2) * (W + 2) + 10)) +
        4 * (W + 4 + u * ((W + 2) * (W + 2) + 10)) +
        4 * (W + 4 + (M * K * K) * (2 * W + 8)) +
        4 * (W + 2 + (M * K * u + 1) * (ShorOrdinaryZeroBodyEmit.template.bits.length + 1) *
              (W + ShorOrdinaryZeroBodyEmit.template.bits.length + 1)) +
        10 * (W + 4 + (R * K) * (2 * W + 8)) +
        40 * (W + 4 + (2 * R * K) * (W + 8)) ∧
      ∀ ψ : Ket (Fin u ⊕ Fin M),
        run p (weightBatchInputKet (weightBatchLogical_le_width u M W_add W_zt) ψ) =
          weightBatchInputKet (weightBatchLogical_le_width u M W_add W_zt)
            (ψ ∘ weightBatchXor jFn) := by
  intro W K R
  obtain ⟨clAdd, hbytesAdd, _⟩ := decodedWidthSource addK t pAdd hAdd_read
  have hWadd : (declaredCircuitWidth addK).eval t 0 = W_add :=
    declaredCircuitWidth_coded addK t ⟨W_add, clAdd⟩ hbytesAdd 0
  obtain ⟨clZT, hbytesZT, _⟩ := decodedWidthSource ztK t pZT hZT_read
  have hWzt : (declaredCircuitWidth ztK).eval t 0 = W_zt :=
    declaredCircuitWidth_coded ztK t ⟨W_zt, clZT⟩ hbytesZT 0
  -- Layout constants matching `emitWeightTestBatchOnline`
  let bankW := cosetBankWidth u
  let addStride := 2 * K + (W_add - 3 * K)
  let ztWork := W_zt - (K + 1)
  let probesBase := u + M + M * bankW
  let ctrlBase := probesBase + M * K
  let xCopyBase := ctrlBase + M * K * (u + K)
  let shiftBase := xCopyBase + u * (M * K)
  let bankScratchBase := shiftBase + R * K
  let ztScratchBase := bankScratchBase + R * addStride
  have hW_eq : W = ztScratchBase + M * ztWork := rfl
  have hbankW_eq : bankW = K * ((u + 1) * K) := by
    dsimp [bankW, cosetBankWidth]; ring
  have hMbank_eq : M * bankW = R * K := by
    dsimp [bankW, cosetBankWidth, R]; ring
  have hgrid_lt {A B a b : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
    have h := Nat.mul_le_mul_right B ha; rw [Nat.succ_mul] at h; omega
  have hgrid_inj {B a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
      (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
    have ha : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right B hlt; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right B hgt; rw [Nat.succ_mul] at this; omega
    subst ha; exact ⟨rfl, by omega⟩
  have hlt_tgt_pr {s b : ℕ} (hs : s < R) (hb : b < K) : u + M + s * K + b < probesBase := by
    have h := hgrid_lt hs hb; dsimp [probesBase]; rw [hMbank_eq]; omega
  have hlt_pr_ctrl {p : ℕ} (hp : p < M * K) : probesBase + p < ctrlBase := by
    dsimp [ctrlBase]; omega
  have hlt_ctrl_xc {p j : ℕ} (hp : p < M * K) (hj : j < u + K) :
      ctrlBase + p * (u + K) + j < xCopyBase := by
    have h := hgrid_lt hp hj; dsimp [xCopyBase]; omega
  have hlt_xc_sh {i p : ℕ} (hi : i < u) (hp : p < M * K) :
      xCopyBase + i * (M * K) + p < shiftBase := by
    have h := hgrid_lt hi hp; dsimp [shiftBase]; omega
  have hlt_sh_bs {s b : ℕ} (hs : s < R) (hb : b < K) :
      shiftBase + s * K + b < bankScratchBase := by
    have h := hgrid_lt hs hb; dsimp [bankScratchBase]; omega
  have hord_pr_xc : probesBase ≤ xCopyBase := by dsimp [xCopyBase, ctrlBase]; omega
  have hord_pr_sh : probesBase ≤ shiftBase := by dsimp [shiftBase, xCopyBase, ctrlBase]; omega
  have hord_pr_bs : probesBase ≤ bankScratchBase := by dsimp [bankScratchBase, shiftBase, xCopyBase, ctrlBase]; omega
  have hord_ctrl_sh : ctrlBase ≤ shiftBase := by dsimp [shiftBase, xCopyBase]; omega
  have hord_ctrl_bs : ctrlBase ≤ bankScratchBase := by dsimp [bankScratchBase, shiftBase, xCopyBase]; omega
  have hord_xc_bs : xCopyBase ≤ bankScratchBase := by dsimp [bankScratchBase, shiftBase]; omega
  have hbs_le_W : bankScratchBase + R * addStride ≤ W := by
    rw [hW_eq]; dsimp [ztScratchBase]; omega
  -- Query evaluation helpers for all layout constants
  have hK_eval (i : ℕ) : (clog2SuccQ uQ).eval t i = K := by rw [clog2SuccQ_eval, hu]
  have hU_eval (i : ℕ) : (constQ uQ).eval t i = u := by rw [constQ_eval, hu]
  have hM_eval (i : ℕ) : (constQ M_Q).eval t i = M := by rw [constQ_eval, hM]
  have hWadd_eval (i : ℕ) : (constQ (declaredCircuitWidth addK)).eval t i = W_add := by rw [constQ_eval, hWadd]
  have hWzt_eval (i : ℕ) : (constQ (declaredCircuitWidth ztK)).eval t i = W_zt := by rw [constQ_eval, hWzt]
  -- Index arithmetic helpers
  have hdivK {g : ℕ} (hg : g < M * K * K) : g / K < M * K ∧ g % K < K := by
    have hKpos : 0 < K := repRow_nonempty hg
    exact ⟨(Nat.div_lt_iff_lt_mul hKpos).mpr hg, Nat.mod_lt _ hKpos⟩
  have hdivMK {p : ℕ} (hp : p < M * K) : p / K < M ∧ p % K < K := by
    have hKpos : 0 < K := repRow_nonempty hp
    exact ⟨(Nat.div_lt_iff_lt_mul hKpos).mpr hp, Nat.mod_lt _ hKpos⟩
  have hdivU {g : ℕ} (hg : g < M * K * u) : g / u < M * K ∧ g % u < u := by
    have hupos : 0 < u := repRow_nonempty hg
    exact ⟨(Nat.div_lt_iff_lt_mul hupos).mpr hg, Nat.mod_lt _ hupos⟩
  have hdivU1 {s : ℕ} (hs : s < R) : s / (u + 1) < M * K ∧ s % (u + 1) < u + 1 :=
    ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos u)).mpr hs, Nat.mod_lt _ (Nat.succ_pos u)⟩
  have hpow_fit {k : ℕ} (hk : k < K) : 2 ^ (k + 1) ≤ 2 * (u + 1) + 2 := by
    have hlt : 2 ^ k < u + 1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk
    rw [pow_succ]; omega
  -- Exact Query subexpressions matching the transducer definitions
  let u_Q := constQ uQ
  let M_Q' := constQ M_Q
  let K_Q := clog2SuccQ uQ
  let u1_Q := addQ u_Q (smallQuery 1)
  let MK_Q := mulQ M_Q' K_Q
  let R_Q := mulQ MK_Q u1_Q
  let bankW_Q := mulQ K_Q (mulQ u1_Q K_Q)
  let W_add_Q := constQ (declaredCircuitWidth addK)
  let W_zt_Q := constQ (declaredCircuitWidth ztK)
  let addStride_Q := addQ (mulQ (smallQuery 2) K_Q) (subQ W_add_Q (mulQ (smallQuery 3) K_Q))
  let ztWork_Q := subQ W_zt_Q (addQ K_Q (smallQuery 1))
  let probesBase_Q := addQ (addQ u_Q M_Q') (mulQ M_Q' bankW_Q)
  let ctrlBase_Q := addQ probesBase_Q MK_Q
  let xCopyBase_Q := addQ ctrlBase_Q (mulQ MK_Q (addQ u_Q K_Q))
  let shiftBase_Q := addQ xCopyBase_Q (mulQ u_Q MK_Q)
  let bankScratchBase_Q := addQ shiftBase_Q (mulQ R_Q K_Q)
  let ztScratchBase_Q := addQ bankScratchBase_Q (mulQ R_Q addStride_Q)
  let W_Q := addQ ztScratchBase_Q (mulQ M_Q' ztWork_Q)
  let powBound_Q := mulQ (smallQuery 2) u1_Q
  have hQ_evals (i : ℕ) :
      u_Q.eval t i = u ∧ M_Q'.eval t i = M ∧ K_Q.eval t i = K ∧ u1_Q.eval t i = u + 1 ∧
      MK_Q.eval t i = M * K ∧ R_Q.eval t i = R ∧ bankW_Q.eval t i = bankW ∧
      addStride_Q.eval t i = addStride ∧ ztWork_Q.eval t i = ztWork ∧
      probesBase_Q.eval t i = probesBase ∧ ctrlBase_Q.eval t i = ctrlBase ∧
      xCopyBase_Q.eval t i = xCopyBase ∧ shiftBase_Q.eval t i = shiftBase ∧
      bankScratchBase_Q.eval t i = bankScratchBase ∧ ztScratchBase_Q.eval t i = ztScratchBase ∧
      W_Q.eval t i = W ∧ powBound_Q.eval t i = 2 * (u + 1) := by
    refine ⟨hU_eval i, hM_eval i, hK_eval i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [u1_Q, MK_Q, R_Q, bankW_Q, addStride_Q, ztWork_Q, probesBase_Q, ctrlBase_Q,
      xCopyBase_Q, shiftBase_Q, bankScratchBase_Q, ztScratchBase_Q, W_Q, powBound_Q,
      W_add_Q, W_zt_Q, u_Q, M_Q', K_Q, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
      hU_eval, hM_eval, hK_eval, hWadd_eval, hWzt_eval, hbankW_eq,
      R, bankW, addStride, ztWork, probesBase, ctrlBase, xCopyBase, shiftBase,
      bankScratchBase, ztScratchBase, W, weightBatchWidth]
    all_goals rfl
  -- Named Query functions matching all 8 component transducers
  let c0Ctrl_Q (g : Query) : Query :=
    addQ ctrlBase_Q (addQ (mulQ (divQ g K_Q) (addQ u_Q K_Q)) (addQ u_Q (modQ g K_Q)))
  let c0Tgt_Q (g : Query) : Query :=
    addQ shiftBase_Q (addQ (mulQ (mulQ (divQ g K_Q) u1_Q) K_Q) (modQ g K_Q))
  let c0Act_Q (g : Query) : Query :=
    negModPow2BitQ powBound_Q (jQ (divQ (divQ g K_Q) K_Q)) (modQ (divQ g K_Q) K_Q) (modQ g K_Q)
  let tA_Q (g : Query) : Query :=
    addQ ctrlBase_Q (addQ (mulQ (divQ g u_Q) (addQ u_Q K_Q)) (modQ g u_Q))
  let tB_Q (g : Query) : Query :=
    addQ xCopyBase_Q (addQ (mulQ (modQ g u_Q) MK_Q) (divQ g u_Q))
  let tT_Q (g : Query) : Query :=
    addQ shiftBase_Q (mulQ (addQ (mulQ (divQ g u_Q) u1_Q) (addQ (modQ g u_Q) (smallQuery 1))) K_Q)
  let bankD_Q (s : Query) : Query := addQ shiftBase_Q (mulQ s K_Q)
  let bankT_Q (s : Query) : Query := addQ (addQ u_Q M_Q') (mulQ s K_Q)
  let bankK_Q (s : Query) : Query := modQ (divQ s u1_Q) K_Q
  let ztPort_Q (m j : Query) : Query :=
    chooseLtQ j K_Q (addQ probesBase_Q (addQ (mulQ m K_Q) j))
      (chooseEqQ j K_Q (addQ u_Q m)
        (addQ ztScratchBase_Q (addQ (mulQ m ztWork_Q) (subQ j (addQ K_Q (smallQuery 1))))))
  -- Now read all 8 component transducers cleanly!
  let hProbes := emitSingleGateClock W_Q MK_Q (fun _ => smallQuery 0) (fun g => addQ probesBase_Q g)
  let fanCtrl := emitRangeFanout W_Q MK_Q (fun p => addQ probesBase_Q p)
    (fun p => addQ ctrlBase_Q (mulQ p (addQ u_Q K_Q))) (fun _ => addQ u_Q K_Q)
  let fanX := emitRangeFanout W_Q u_Q id (fun i => addQ xCopyBase_Q (mulQ i MK_Q)) (fun _ => MK_Q)
  let cnotRow0 := emitCNOTClock W_Q (mulQ MK_Q K_Q) c0Ctrl_Q c0Tgt_Q c0Act_Q
  let tofRowPos := emitToffoliBank W_Q (mulQ MK_Q u_Q) tA_Q tB_Q tT_Q
  let addBank := emitInPlaceAddModPow2Bank W_Q K_Q R_Q bankScratchBase_Q addK bankD_Q bankT_Q bankK_Q
  let subBank := emitInPlaceSubModPow2Bank W_Q K_Q R_Q bankScratchBase_Q addK bankD_Q bankT_Q bankK_Q
  let repZT := replicateCircuit M_Q' ztK W_Q ztPort_Q
  -- Component 1: `hProbes`
  obtain ⟨hH_read, hH_len⟩ := emitSingleGateClock_read W_Q MK_Q (fun _ => smallQuery 0)
    (fun g => addQ probesBase_Q g) t (fun _ => 0) (fun p => probesBase + p)
    (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hQ_evals 0).2.2.2.2.1
    (fun _ i _ => smallQuery_eval 0 t i)
    (fun gQ i _ => by rw [addQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.1])
    (fun p hp => by omega) (fun _ _ _ _ h => by omega)
  let pH : Program (Fin W) := [⟨(List.finRange (M * K)).map fun j => Gate.H ⟨probesBase + j.val, by omega⟩,
    List.Pairwise.map _ (fun a b hne => by
      simp only [Gate.support, Finset.disjoint_singleton]
      intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      (List.nodup_finRange (M * K))⟩]
  have hpH_read : read (hProbes.output t).toList = some ⟨W, pH⟩ := hH_read
  have hpH_act (φ : Ket (Fin W)) (x : Fin W → Bool) :
      run pH φ x = sweep ((List.finRange (M * K)).map fun j => Gate.H ⟨probesBase + j.val, by omega⟩) φ x := rfl
  have hpH_twice (φ : Ket (Fin W)) : run pH (run pH φ) = φ := by
    have hnd : ((List.finRange (M * K)).map fun j : Fin (M * K) => (⟨probesBase + j.val, by omega⟩ : Fin W)).Nodup :=
      List.Nodup.map (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (List.nodup_finRange (M * K))
    have hmap : ((List.finRange (M * K)).map fun j : Fin (M * K) => Gate.H (⟨probesBase + j.val, by omega⟩ : Fin W)) =
        (((List.finRange (M * K)).map fun j : Fin (M * K) => (⟨probesBase + j.val, by omega⟩ : Fin W)).map Gate.H) := by
      simp [List.map_map, Function.comp_def]
    show sweep _ (sweep _ φ) = φ
    simp only [hmap]
    exact sweep_gateH_twice _ hnd φ
  -- Component 2: `fanCtrl`
  obtain ⟨lFC, hFC_read, hFC_len, hFC_act⟩ := emitRangeFanout_read W_Q MK_Q
    (fun p => addQ probesBase_Q p) (fun p => addQ ctrlBase_Q (mulQ p (addQ u_Q K_Q)))
    (fun _ => addQ u_Q K_Q) t (fun p => probesBase + p) (fun p => ctrlBase + p * (u + K))
    (fun _ => u + K)
    (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hQ_evals 0).2.2.2.2.1
    (fun gQ i _ => by rw [addQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.1])
    (fun gQ i _ => by rw [addQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.1, mulQ_eval, addQ_eval, (hQ_evals i).1, (hQ_evals i).2.2.1])
    (fun _ i _ => by rw [addQ_eval, (hQ_evals i).1, (hQ_evals i).2.2.1])
    (fun p hp => by omega)
    (fun p hp => by
      have h1 := Nat.mul_le_mul_right (u + K) hp; rw [Nat.succ_mul] at h1; omega)
    (fun p hp => by omega)
    (fun p₁ p₂ h1 h2 hne => by
      refine ⟨by omega, by omega, by omega, fun q ⟨ha1, ha2, hb1, hb2⟩ => ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (u + K) hlt; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (u + K) hgt; rw [Nat.succ_mul] at this; omega)
  -- Component 3: `fanX`
  obtain ⟨lFX, hFX_read, hFX_len, hFX_act⟩ := emitRangeFanout_read W_Q u_Q id
    (fun i => addQ xCopyBase_Q (mulQ i MK_Q)) (fun _ => MK_Q) t id
    (fun i => xCopyBase + i * (M * K)) (fun _ => M * K)
    (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hQ_evals 0).1
    (fun _ _ _ => rfl)
    (fun gQ i _ => by rw [addQ_eval, mulQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.2.2.1])
    (fun _ i _ => (hQ_evals i).2.2.2.2.1)
    (fun i hi => by dsimp [id]; omega)
    (fun i hi => by
      have h1 := Nat.mul_le_mul_right (M * K) hi; rw [Nat.succ_mul] at h1; omega)
    (fun i hi => by dsimp [id]; omega)
    (fun i₁ i₂ h1 h2 hne => by
      refine ⟨hne, by dsimp [id]; omega, by dsimp [id]; omega, fun q ⟨ha1, ha2, hb1, hb2⟩ => ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (M * K) hlt; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (M * K) hgt; rw [Nat.succ_mul] at this; omega)
  -- Component 4: `cnotRow0`
  let c0Ctrl (g : ℕ) : ℕ := ctrlBase + (g / K) * (u + K) + (u + g % K)
  let c0Tgt (g : ℕ) : ℕ := shiftBase + (g / K) * (u + 1) * K + g % K
  let c0Act (g : ℕ) : Bool := decide (g % K ≤ (g / K) % K) && (negModPow2 (jFn ((g / K) / K)) ((g / K) % K)).testBit (g % K)
  obtain ⟨pC0, hpC0_read, hpC0_dep, hpC0_len, hpC0_act⟩ :=
    emitCNOTClock_action W_Q (mulQ MK_Q K_Q) c0Ctrl_Q c0Tgt_Q c0Act_Q t c0Ctrl c0Tgt c0Act
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [mulQ_eval, (hQ_evals 0).2.2.2.2.1, (hQ_evals 0).2.2.1])
      (fun gQ i _ => by simp only [c0Ctrl_Q, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).1, (hQ_evals i).2.2.1, c0Ctrl]; ring)
      (fun gQ i _ => by simp only [c0Tgt_Q, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.2.1, (hQ_evals i).2.2.1, c0Tgt]; ring)
      (fun gQ i hlt => by
        have dg := hdivK hlt
        have dp := hdivMK dg.1
        have hfit : 2 ^ ((modQ (divQ gQ K_Q) K_Q).eval t i + 1) ≤ powBound_Q.eval t 0 + 2 := by
          rw [modQ_eval, divQ_eval, (hQ_evals i).2.2.1, (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          exact hpow_fit dp.2
        dsimp only [c0Act_Q]
        rw [negModPow2BitQ_eval powBound_Q _ _ _ t i hfit]
        have hm_eval : (divQ (divQ gQ K_Q) K_Q).eval t i = gQ.eval t i / K / K := by
          rw [divQ_eval, divQ_eval, (hQ_evals i).2.2.1]
        have hk_eval : (modQ (divQ gQ K_Q) K_Q).eval t i = gQ.eval t i / K % K := by
          rw [modQ_eval, divQ_eval, (hQ_evals i).2.2.1]
        have hb_eval : (modQ gQ K_Q).eval t i = gQ.eval t i % K := by
          rw [modQ_eval, (hQ_evals i).2.2.1]
        rw [hjQ _ i (by rw [hm_eval]; exact dp.1), hm_eval, hk_eval, hb_eval])
      (fun g hg => by
        have dg := hdivK hg
        have h1 := Nat.mul_le_mul_right (u + K) dg.1; rw [Nat.succ_mul] at h1
        dsimp [c0Ctrl]; omega)
      (fun g hg => by
        have dg := hdivK hg
        have h1 : (g / K) * (u + 1) + 1 ≤ R := by
          have := Nat.mul_le_mul_right (u + 1) dg.1; rw [Nat.succ_mul] at this
          dsimp [R]; omega
        have h2 := Nat.mul_le_mul_right K h1; rw [Nat.add_mul, Nat.one_mul] at h2
        dsimp [c0Tgt]; omega)
      (fun g hg => by
        have dg := hdivK hg
        have h1 := Nat.mul_le_mul_right (u + K) dg.1; rw [Nat.succ_mul] at h1
        dsimp [c0Ctrl, c0Tgt]; omega)
      (fun g₁ g₂ h1 h2 hne => by
        have d1 := hdivK h1; have d2 := hdivK h2
        have hlt1 := Nat.mul_le_mul_right (u + K) d1.1; rw [Nat.succ_mul] at hlt1
        have hlt2 := Nat.mul_le_mul_right (u + K) d2.1; rw [Nat.succ_mul] at hlt2
        refine ⟨?_, by dsimp [c0Ctrl, c0Tgt]; omega, by dsimp [c0Ctrl, c0Tgt]; omega, ?_⟩
        · intro heq; dsimp [c0Ctrl] at heq
          have hdiv_eq : g₁ / K = g₂ / K := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have := Nat.mul_le_mul_right (u + K) hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right (u + K) hgt; rw [Nat.succ_mul] at this; omega
          rw [hdiv_eq] at heq
          exact hne (by rw [← Nat.div_add_mod g₁ K, ← Nat.div_add_mod g₂ K, hdiv_eq]; omega)
        · intro heq; dsimp [c0Tgt] at heq
          have hdiv_eq : g₁ / K = g₂ / K := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · have ha := Nat.mul_le_mul_right (u + 1) hlt; rw [Nat.succ_mul] at ha
              have hb := Nat.mul_le_mul_right K (show (g₁ / K) * (u + 1) + 1 ≤ (g₂ / K) * (u + 1) by omega)
              rw [Nat.add_mul, Nat.one_mul] at hb; omega
            · have ha := Nat.mul_le_mul_right (u + 1) hgt; rw [Nat.succ_mul] at ha
              have hb := Nat.mul_le_mul_right K (show (g₂ / K) * (u + 1) + 1 ≤ (g₁ / K) * (u + 1) by omega)
              rw [Nat.add_mul, Nat.one_mul] at hb; omega
          rw [hdiv_eq] at heq
          exact hne (by rw [← Nat.div_add_mod g₁ K, ← Nat.div_add_mod g₂ K, hdiv_eq]; omega))
  -- Component 5: `tofRowPos`
  let tA (g : ℕ) : ℕ := ctrlBase + (g / u) * (u + K) + g % u
  let tB (g : ℕ) : ℕ := xCopyBase + (g % u) * (M * K) + g / u
  let tT (g : ℕ) : ℕ := shiftBase + ((g / u) * (u + 1) + (g % u + 1)) * K
  obtain ⟨pTof, hpTof_read, hpTof_dep, hpTof_len, hpTof_act⟩ :=
    emitToffoliBank_read W_Q (mulQ MK_Q u_Q) tA_Q tB_Q tT_Q t tA tB tT
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [mulQ_eval, (hQ_evals 0).2.2.2.2.1, (hQ_evals 0).1])
      (fun gQ i _ => by simp only [tA_Q, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).1, (hQ_evals i).2.2.1, tA]; ring)
      (fun gQ i _ => by simp only [tB_Q, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.2.2.1, (hQ_evals i).1, tB]; ring)
      (fun gQ i _ => by simp only [tT_Q, addQ_eval, mulQ_eval, divQ_eval, modQ_eval, smallQuery_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.2.1, (hQ_evals i).1, (hQ_evals i).2.2.1, tT])
      (fun g hg => by
        have dg := hdivU hg
        have h1 := Nat.mul_le_mul_right (u + K) dg.1; rw [Nat.succ_mul] at h1
        dsimp [tA]; omega)
      (fun g hg => by
        have dg := hdivU hg
        have h1 := Nat.mul_le_mul_right (M * K) dg.2; rw [Nat.succ_mul] at h1
        dsimp [tB]; omega)
      (fun g hg => by
        have dg := hdivU hg
        have hKpos : 0 < K := by
          by_contra h0; have hK0 : K = 0 := by omega
          rw [hK0, Nat.mul_zero, Nat.zero_mul] at hg; omega
        have h1 : (g / u) * (u + 1) + (g % u + 1) < R := by
          have := Nat.mul_le_mul_right (u + 1) dg.1; rw [Nat.succ_mul] at this
          dsimp [R]; omega
        have h2 := Nat.mul_le_mul_right K h1; rw [Nat.succ_mul] at h2
        dsimp [tT]; omega)
      (fun g hg => by
        obtain ⟨dg1, dg2⟩ := hdivU hg
        have ha : tA g < xCopyBase := hlt_ctrl_xc dg1 (Nat.lt_of_lt_of_le dg2 (Nat.le_add_right _ _))
        have hb1 : xCopyBase ≤ tB g := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hb2 : tB g < shiftBase := hlt_xc_sh dg2 dg1
        have ht : shiftBase ≤ tT g := Nat.le_add_right _ _
        exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hb1),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (le_trans (Nat.le_add_right _ _) ht)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le hb2 ht)⟩)
      (fun g₁ g₂ h1 h2 hne => by
        obtain ⟨d1_1, d1_2⟩ := hdivU h1
        obtain ⟨d2_1, d2_2⟩ := hdivU h2
        have hKpos : 0 < K := by
          by_contra h0; have hK0 : K = 0 := by omega
          rw [hK0, Nat.mul_zero, Nat.zero_mul] at h1; omega
        have ha1 : tA g₁ < xCopyBase := hlt_ctrl_xc d1_1 (Nat.lt_of_lt_of_le d1_2 (Nat.le_add_right _ _))
        have ha2 : tA g₂ < xCopyBase := hlt_ctrl_xc d2_1 (Nat.lt_of_lt_of_le d2_2 (Nat.le_add_right _ _))
        have hb1_lo : xCopyBase ≤ tB g₁ := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hb1_hi : tB g₁ < shiftBase := hlt_xc_sh d1_2 d1_1
        have hb2_lo : xCopyBase ≤ tB g₂ := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hb2_hi : tB g₂ < shiftBase := hlt_xc_sh d2_2 d2_1
        have ht1 : shiftBase ≤ tT g₁ := Nat.le_add_right _ _
        have ht2 : shiftBase ≤ tT g₂ := Nat.le_add_right _ _
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with heq | heq | heq
        · have heq' : g₁ / u * (u + K) + g₁ % u = g₂ / u * (u + K) + g₂ % u := by
            have h0 : ctrlBase + (g₁ / u * (u + K) + g₁ % u) = ctrlBase + (g₂ / u * (u + K) + g₂ % u) := by
              dsimp only [tA] at heq; omega
            exact Nat.add_left_cancel h0
          obtain ⟨hd, hm⟩ := hgrid_inj (Nat.lt_of_lt_of_le d1_2 (Nat.le_add_right _ _))
            (Nat.lt_of_lt_of_le d2_2 (Nat.le_add_right _ _)) heq'
          exact hne (by rw [← Nat.div_add_mod g₁ u, ← Nat.div_add_mod g₂ u, hd, hm])
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ha1 hb2_lo) heq
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ha1 (le_trans (Nat.le_add_right _ _) ht2)) heq
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le ha2 hb1_lo) heq
        · have heq' : g₁ % u * (M * K) + g₁ / u = g₂ % u * (M * K) + g₂ / u := by
            have h0 : xCopyBase + (g₁ % u * (M * K) + g₁ / u) = xCopyBase + (g₂ % u * (M * K) + g₂ / u) := by
              dsimp only [tB] at heq; omega
            exact Nat.add_left_cancel h0
          obtain ⟨hm, hd⟩ := hgrid_inj d1_1 d2_1 heq'
          exact hne (by rw [← Nat.div_add_mod g₁ u, ← Nat.div_add_mod g₂ u, hd, hm])
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hb1_hi ht2) heq
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le ha2 (le_trans (Nat.le_add_right _ _) ht1)) heq
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hb2_hi ht1) heq
        · have hs_eq : (g₁ / u) * (u + 1) + (g₁ % u + 1) = (g₂ / u) * (u + 1) + (g₂ % u + 1) :=
            Nat.eq_of_mul_eq_mul_right hKpos (Nat.add_left_cancel (show shiftBase + ((g₁ / u) * (u + 1) + (g₁ % u + 1)) * K = shiftBase + ((g₂ / u) * (u + 1) + (g₂ % u + 1)) * K from heq))
          obtain ⟨hd, hm1⟩ := hgrid_inj (Nat.succ_lt_succ d1_2) (Nat.succ_lt_succ d2_2) hs_eq
          exact hne (by rw [← Nat.div_add_mod g₁ u, ← Nat.div_add_mod g₂ u, hd, Nat.succ.inj hm1]))
  -- Component 6 & 7: `addBank` and `subBank`
  let dBase (s : ℕ) : ℕ := shiftBase + s * K
  let tgtBase (s : ℕ) : ℕ := u + M + s * K
  let kFn (s : ℕ) : ℕ := (s / (u + 1)) % K
  have hbank_dB (s : ℕ) (hs : s < R) : dBase s + K ≤ bankScratchBase := by
    have := Nat.mul_le_mul_right K hs; rw [Nat.succ_mul] at this
    dsimp [dBase, bankScratchBase]; omega
  have hbank_tB (s : ℕ) (hs : s < R) : tgtBase s + K ≤ bankScratchBase := by
    have := Nat.mul_le_mul_right K hs; rw [Nat.succ_mul] at this
    have h1 : tgtBase s + K ≤ probesBase := by dsimp [tgtBase, probesBase]; rw [hMbank_eq]; omega
    exact le_trans h1 hord_pr_bs
  have hbank_kB (s : ℕ) (hs : s < R) : kFn s < K := (hdivMK (hdivU1 hs).1).2
  have hbank_dt_disj (s : ℕ) (hs : s < R) (b₁ : ℕ) (hb₁ : b₁ < K) (b₂ : ℕ) (hb₂ : b₂ < K) :
      dBase s + b₁ ≠ tgtBase s + b₂ :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (hlt_tgt_pr hs hb₂) (le_trans hord_pr_sh (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hbank_site_disj (s₁ s₂ : ℕ) (h1 : s₁ < R) (h2 : s₂ < R) (hne : s₁ ≠ s₂)
      (b₁ : ℕ) (hb₁ : b₁ < K) (b₂ : ℕ) (hb₂ : b₂ < K) :
      dBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ dBase s₁ + b₁ ≠ tgtBase s₂ + b₂ ∧
      tgtBase s₁ + b₁ ≠ dBase s₂ + b₂ ∧ tgtBase s₁ + b₁ ≠ tgtBase s₂ + b₂ := by
    have hneq_mul : s₁ * K + b₁ ≠ s₂ * K + b₂ := fun h => hne (hgrid_inj hb₁ hb₂ h).1
    refine ⟨fun h => hneq_mul (by dsimp [dBase] at h; omega),
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (hlt_tgt_pr h2 hb₂) (le_trans hord_pr_sh (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))),
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (hlt_tgt_pr h1 hb₁) (le_trans hord_pr_sh (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))),
      fun h => hneq_mul (by dsimp [tgtBase] at h; omega)⟩
  obtain ⟨pAddB, hpAddB_read, hpAddB_dep, hpAddB_len, hpAddB_act⟩ :=
    emitInPlaceAddModPow2Bank_read W_Q K_Q R_Q bankScratchBase_Q addK bankD_Q bankT_Q bankK_Q t fitsAdd pAdd
      dBase tgtBase kFn
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hQ_evals 0).2.2.1 (hQ_evals 0).2.2.2.2.2.1
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAdd_read hAdd_act
      (fun sQ i _ => by simp only [bankD_Q, addQ_eval, mulQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.1, dBase])
      (fun sQ i _ => by simp only [bankT_Q, addQ_eval, mulQ_eval, (hQ_evals i).1, (hQ_evals i).2.1, (hQ_evals i).2.2.1, tgtBase])
      (fun sQ i _ => by simp only [bankK_Q, modQ_eval, divQ_eval, (hQ_evals i).2.2.2.1, (hQ_evals i).2.2.1, kFn])
      hbank_dB hbank_tB hbs_le_W hbank_kB hbank_dt_disj hbank_site_disj
  obtain ⟨pSubB, hpSubB_read, hpSubB_dep, hpSubB_len, hpSubB_act⟩ :=
    emitInPlaceSubModPow2Bank_read W_Q K_Q R_Q bankScratchBase_Q addK bankD_Q bankT_Q bankK_Q t fitsAdd pAdd
      dBase tgtBase kFn
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hQ_evals 0).2.2.1 (hQ_evals 0).2.2.2.2.2.1
      (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAdd_read hAdd_act
      (fun sQ i _ => by simp only [bankD_Q, addQ_eval, mulQ_eval, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.1, dBase])
      (fun sQ i _ => by simp only [bankT_Q, addQ_eval, mulQ_eval, (hQ_evals i).1, (hQ_evals i).2.1, (hQ_evals i).2.2.1, tgtBase])
      (fun sQ i _ => by simp only [bankK_Q, modQ_eval, divQ_eval, (hQ_evals i).2.2.2.1, (hQ_evals i).2.2.1, kFn])
      hbank_dB hbank_tB hbs_le_W hbank_kB hbank_dt_disj hbank_site_disj
  -- Component 8: `repZT`
  let addrZT (m j : ℕ) : ℕ :=
    if j < K then probesBase + m * K + j
    else if j = K then u + m
    else ztScratchBase + m * ztWork + (j - (K + 1))
  have haddrZT_lt (m : Fin M) (j : Fin W_zt) : addrZT m.val j.val < W := by
    have h1 := Nat.mul_le_mul_right K m.isLt; rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right ztWork m.isLt; rw [Nat.succ_mul] at h2
    have hm := m.isLt; have hj := j.isLt
    have hP_le : probesBase + M * K ≤ ztScratchBase := by
      dsimp [ztScratchBase, bankScratchBase, shiftBase, xCopyBase, ctrlBase]; omega
    have hUM_le : u + M ≤ ztScratchBase := by
      dsimp [ztScratchBase, bankScratchBase, shiftBase, xCopyBase, ctrlBase, probesBase]; omega
    rw [hW_eq]
    unfold addrZT
    by_cases hlt : j.val < K
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]
      by_cases heq : j.val = K
      · rw [ite_eq_left heq]; omega
      · rw [ite_eq_right heq]; dsimp [ztWork] at h2 ⊢; omega
  let eZT (m : Fin M) : Fin W_zt ↪ Fin W :=
    ⟨fun j => ⟨addrZT m.val j.val, haddrZT_lt m j⟩, by
      intro a b hab
      have h : addrZT m.val a.val = addrZT m.val b.val := congrArg Fin.val hab
      have h1 := Nat.mul_le_mul_right K m.isLt; rw [Nat.succ_mul] at h1
      have hm := m.isLt
      have hP_le : probesBase + M * K ≤ ztScratchBase := by
        dsimp [ztScratchBase, bankScratchBase, shiftBase, xCopyBase, ctrlBase]; omega
      have hUM_le : u + M ≤ probesBase := by dsimp [probesBase]; omega
      unfold addrZT at h
      by_cases ha1 : a.val < K
      · rw [ite_eq_left ha1] at h
        by_cases hb1 : b.val < K
        · rw [ite_eq_left hb1] at h; exact Fin.ext (by omega)
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = K
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h; omega
      · rw [ite_eq_right ha1] at h
        by_cases ha2 : a.val = K
        · rw [ite_eq_left ha2] at h
          by_cases hb1 : b.val < K
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b.val = K
            · exact Fin.ext (by omega)
            · rw [ite_eq_right hb2] at h; omega
        · rw [ite_eq_right ha2] at h
          by_cases hb1 : b.val < K
          · rw [ite_eq_left hb1] at h; omega
          · rw [ite_eq_right hb1] at h
            by_cases hb2 : b.val = K
            · rw [ite_eq_left hb2] at h; omega
            · rw [ite_eq_right hb2] at h; exact Fin.ext (by omega)⟩
  have heZT_val (m : Fin M) (j : Fin W_zt) : (eZT m j).val = addrZT m.val j.val := rfl
  have heZT_disj : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ a b, eZT m₁ a ≠ eZT m₂ b := by
    intro m₁ m₂ hne a b hab
    have h : addrZT m₁.val a.val = addrZT m₂.val b.val := congrArg Fin.val hab
    have hK1 := Nat.mul_le_mul_right K m₁.isLt; rw [Nat.succ_mul] at hK1
    have hK2 := Nat.mul_le_mul_right K m₂.isLt; rw [Nat.succ_mul] at hK2
    have hm1 := m₁.isLt; have hm2 := m₂.isLt
    have hP_le : probesBase + M * K ≤ ztScratchBase := by
      dsimp [ztScratchBase, bankScratchBase, shiftBase, xCopyBase, ctrlBase]; omega
    have hUM_le : u + M ≤ probesBase := by dsimp [probesBase]; omega
    unfold addrZT at h
    by_cases ha1 : a.val < K
    · rw [ite_eq_left ha1] at h
      by_cases hb1 : b.val < K
      · rw [ite_eq_left hb1] at h
        rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
        · have := Nat.mul_le_mul_right K hlt; rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right K hgt; rw [Nat.succ_mul] at this; omega
      · rw [ite_eq_right hb1] at h
        by_cases hb2 : b.val = K
        · rw [ite_eq_left hb2] at h; omega
        · rw [ite_eq_right hb2] at h; omega
    · rw [ite_eq_right ha1] at h
      by_cases ha2 : a.val = K
      · rw [ite_eq_left ha2] at h
        by_cases hb1 : b.val < K
        · rw [ite_eq_left hb1] at h; omega
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = K
          · rw [ite_eq_left hb2] at h; exact hne (Fin.ext (by omega))
          · rw [ite_eq_right hb2] at h; omega
      · rw [ite_eq_right ha2] at h
        by_cases hb1 : b.val < K
        · rw [ite_eq_left hb1] at h; omega
        · rw [ite_eq_right hb1] at h
          by_cases hb2 : b.val = K
          · rw [ite_eq_left hb2] at h; omega
          · rw [ite_eq_right hb2] at h
            have ha_lt : a.val - (K + 1) < ztWork := by have := a.isLt; dsimp [ztWork]; omega
            have hb_lt : b.val - (K + 1) < ztWork := by have := b.isLt; dsimp [ztWork]; omega
            rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
            · have := Nat.mul_le_mul_right ztWork hlt; rw [Nat.succ_mul] at this; omega
            · have := Nat.mul_le_mul_right ztWork hgt; rw [Nat.succ_mul] at this; omega
  obtain ⟨hRepZT_read, hRepZT_len⟩ := replicateCircuit_read_of_read M_Q' ztK W_Q ztPort_Q t
    addrZT pZT eZT heZT_disj hZT_read (hQ_evals 0).2.1
    (hQ_evals 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun sQ jQ i _ => by
      simp only [ztPort_Q, chooseLtQ_eval, chooseEqQ_eval, addQ_eval, subQ_eval, mulQ_eval, smallQuery_eval,
        (hQ_evals i).1, (hQ_evals i).2.2.1, (hQ_evals i).2.2.2.2.2.2.2.2.1,
        (hQ_evals i).2.2.2.2.2.2.2.2.2.1, (hQ_evals i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, addrZT]
      by_cases h1 : jQ.eval t i < K <;> by_cases h2 : jQ.eval t i = K <;>
        simp [h1, h2, Nat.add_assoc])
    (fun _ _ => rfl)
  -- Assemble `pCompPrep`, `pUncompPrep`, `pFwd`, `pRev`, `pRepZT`, `p`!
  let pComp : Program (Fin W) := pH ++ ([lFC] ++ ([lFX] ++ (pC0 ++ pTof)))
  let pUncomp : Program (Fin W) := pTof ++ (pC0 ++ ([lFX] ++ ([lFC] ++ pH)))
  let pFwd : Program (Fin W) := pComp ++ (pAddB ++ pUncomp)
  let pRev : Program (Fin W) := pComp ++ (pSubB ++ pUncomp)
  let pRepZT : Program (Fin W) := repProgram eZT heZT_disj pZT
  let p : Program (Fin W) := pFwd ++ (pRepZT ++ pRev)
  have hRead_pComp : read ((serialGen hProbes (serialGen fanCtrl (serialGen fanX (serialGen cnotRow0 tofRowPos)))).output t).toList =
      some ⟨W, pComp⟩ :=
    serialGen_read _ _ t W _ _ hpH_read
      (serialGen_read _ _ t W _ _ hFC_read
        (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hpC0_read hpTof_read)))
  have hRead_pUncomp : read ((serialGen tofRowPos (serialGen cnotRow0 (serialGen fanX (serialGen fanCtrl hProbes)))).output t).toList =
      some ⟨W, pUncomp⟩ :=
    serialGen_read _ _ t W _ _ hpTof_read
      (serialGen_read _ _ t W _ _ hpC0_read
        (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hFC_read hpH_read)))
  have hRead_pFwd : read ((emitWeightProbeForward uQ M_Q jQ addK ztK).output t).toList = some ⟨W, pFwd⟩ :=
    serialGen_read _ _ t W _ _ hRead_pComp (serialGen_read _ _ t W _ _ hpAddB_read hRead_pUncomp)
  have hRead_pRev : read ((emitWeightProbeReverse uQ M_Q jQ addK ztK).output t).toList = some ⟨W, pRev⟩ :=
    serialGen_read _ _ t W _ _ hRead_pComp (serialGen_read _ _ t W _ _ hpSubB_read hRead_pUncomp)
  have hRead_p : read ((emitWeightTestBatchOnline uQ M_Q jQ addK ztK).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hRead_pFwd (serialGen_read _ _ t W _ _ hRepZT_read hRead_pRev)
  have hp_dep : depth p = 8 * depth pAdd + depth pZT + 110 := by
    have dH : pH.length = 1 := rfl
    have dC0 : pC0.length = 1 := hpC0_dep
    have dTof : pTof.length = 11 := hpTof_dep
    have dAdd : pAddB.length = 4 * pAdd.length + 21 := hpAddB_dep
    have dSub : pSubB.length = 4 * pAdd.length + 29 := hpSubB_dep
    have dZT : pRepZT.length = pZT.length := repProgram_depth eZT heZT_disj pZT
    simp only [p, pFwd, pRev, pComp, pUncomp, depth, List.length_append, List.length_singleton]
    omega
  have hp_len : ((emitWeightTestBatchOnline uQ M_Q jQ addK ztK).output t).length ≤
      8 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
      (W + 2 + (M + 1) * ((ztK.output t).length + 1) * (W + (ztK.output t).length + 1)) +
      4 * (W + 4 + (M * K) * (W + 8)) +
      4 * (W + 4 + (M * K) * ((W + 2) * (W + 2) + 10)) +
      4 * (W + 4 + u * ((W + 2) * (W + 2) + 10)) +
      4 * (W + 4 + (M * K * K) * (2 * W + 8)) +
      4 * (W + 2 + (M * K * u + 1) * (ShorOrdinaryZeroBodyEmit.template.bits.length + 1) *
          (W + ShorOrdinaryZeroBodyEmit.template.bits.length + 1)) +
      10 * (W + 4 + (R * K) * (2 * W + 8)) +
      40 * (W + 4 + (2 * R * K) * (W + 8)) := by
    have hH_b : (hProbes.output t).length ≤ W + 4 + (M * K) * (W + 8) := hH_len
    have hFC_b : (fanCtrl.output t).length ≤ W + 4 + (M * K) * ((W + 2) * (W + 2) + 10) := hFC_len
    have hFX_b : (fanX.output t).length ≤ W + 4 + u * ((W + 2) * (W + 2) + 10) := hFX_len
    have hC0_b : (cnotRow0.output t).length ≤ W + 4 + (M * K * K) * (2 * W + 8) := hpC0_len
    have hTof_b : (tofRowPos.output t).length ≤
        W + 2 + (M * K * u + 1) * (ShorOrdinaryZeroBodyEmit.template.bits.length + 1) *
          (W + ShorOrdinaryZeroBodyEmit.template.bits.length + 1) := hpTof_len
    have hAddB_b : (addBank.output t).length ≤
        4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
        5 * (W + 4 + (R * K) * (2 * W + 8)) +
        16 * (W + 4 + (2 * R * K) * (W + 8)) := hpAddB_len
    have hSubB_b : (subBank.output t).length ≤
        4 * (W + 2 + (R + 1) * ((addK.output t).length + 1) * (W + (addK.output t).length + 1)) +
        5 * (W + 4 + (R * K) * (2 * W + 8)) +
        24 * (W + 4 + (2 * R * K) * (W + 8)) := hpSubB_len
    have hZT_b : (repZT.output t).length ≤
        W + 2 + (M + 1) * ((ztK.output t).length + 1) * (W + (ztK.output t).length + 1) := hRepZT_len
    have lComp1 := serialGen_bits_length_le cnotRow0 tofRowPos t _ _ hpC0_read hpTof_read
    have lComp2 := serialGen_bits_length_le fanX _ t _ _ hFX_read (serialGen_read _ _ t W _ _ hpC0_read hpTof_read)
    have lComp3 := serialGen_bits_length_le fanCtrl _ t _ _ hFC_read (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hpC0_read hpTof_read))
    have lComp := serialGen_bits_length_le hProbes _ t _ _ hpH_read (serialGen_read _ _ t W _ _ hFC_read (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hpC0_read hpTof_read)))
    have lUnc1 := serialGen_bits_length_le fanCtrl hProbes t _ _ hFC_read hpH_read
    have lUnc2 := serialGen_bits_length_le fanX _ t _ _ hFX_read (serialGen_read _ _ t W _ _ hFC_read hpH_read)
    have lUnc3 := serialGen_bits_length_le cnotRow0 _ t _ _ hpC0_read (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hFC_read hpH_read))
    have lUnc := serialGen_bits_length_le tofRowPos _ t _ _ hpTof_read (serialGen_read _ _ t W _ _ hpC0_read (serialGen_read _ _ t W _ _ hFX_read (serialGen_read _ _ t W _ _ hFC_read hpH_read)))
    have lFwd1 := serialGen_bits_length_le addBank _ t _ _ hpAddB_read hRead_pUncomp
    have lFwd : ((emitWeightProbeForward uQ M_Q jQ addK ztK).output t).length ≤
        ((serialGen hProbes (serialGen fanCtrl (serialGen fanX (serialGen cnotRow0 tofRowPos)))).output t).length +
        ((serialGen addBank (serialGen tofRowPos (serialGen cnotRow0 (serialGen fanX (serialGen fanCtrl hProbes))))).output t).length :=
      serialGen_bits_length_le _ _ t _ _ hRead_pComp (serialGen_read _ _ t W _ _ hpAddB_read hRead_pUncomp)
    have lRev1 := serialGen_bits_length_le subBank _ t _ _ hpSubB_read hRead_pUncomp
    have lRev : ((emitWeightProbeReverse uQ M_Q jQ addK ztK).output t).length ≤
        ((serialGen hProbes (serialGen fanCtrl (serialGen fanX (serialGen cnotRow0 tofRowPos)))).output t).length +
        ((serialGen subBank (serialGen tofRowPos (serialGen cnotRow0 (serialGen fanX (serialGen fanCtrl hProbes))))).output t).length :=
      serialGen_bits_length_le _ _ t _ _ hRead_pComp (serialGen_read _ _ t W _ _ hpSubB_read hRead_pUncomp)
    have lMid := serialGen_bits_length_le repZT (emitWeightProbeReverse uQ M_Q jQ addK ztK) t _ _ hRepZT_read hRead_pRev
    have lAll : ((emitWeightTestBatchOnline uQ M_Q jQ addK ztK).output t).length ≤
        ((emitWeightProbeForward uQ M_Q jQ addK ztK).output t).length +
        ((serialGen repZT (emitWeightProbeReverse uQ M_Q jQ addK ztK)).output t).length :=
      serialGen_bits_length_le _ _ t _ _ hRead_pFwd (serialGen_read _ _ t W _ _ hRepZT_read hRead_pRev)
    linarith only [lAll, lMid, lFwd, lRev, lFwd1, lRev1, lComp, lComp3, lComp2, lComp1,
      lUnc, lUnc3, lUnc2, lUnc1, hH_b, hFC_b, hFX_b, hC0_b, hTof_b, hAddB_b, hSubB_b, hZT_b]
  refine ⟨p, hRead_p, hp_dep, hp_len, fun ψ => ?_⟩
  -- Cleanliness predicate for the reversible middle (everything in `bankScratch` and upper coset bits is 0).
  let bankClean (ξ : Ket (Fin W)) : Prop :=
    ∀ x : Fin W → Bool,
      ((∃ q : Fin W, bankScratchBase ≤ q.val ∧ q.val < bankScratchBase + R * addStride ∧ x q = true) ∨
       (∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ = true)) →
      ξ x = 0
  -- Involutive basis permutations for `fanCtrl`, `fanX`, `cnotRow0`, `tofRowPos`
  have hFC_inv (ξ : Ket (Fin W)) : run [lFC] (run [lFC] ξ) = ξ := by
    rw [hFC_act, hFC_act]; funext x; dsimp only; exact congrArg ξ (funext fun q => by
      by_cases h : ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ q.val ∧ q.val < ctrlBase + p.val * (u + K) + (u + K)
      · rw [dite_eq_left h, dite_eq_left h]
        have hno : ¬ ∃ p' : Fin (M * K), ctrlBase + p'.val * (u + K) ≤ probesBase + h.choose.val ∧
            probesBase + h.choose.val < ctrlBase + p'.val * (u + K) + (u + K) := by
          rintro ⟨p', h1, _⟩
          exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) h1) (hlt_pr_ctrl h.choose.isLt)
        rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h, dite_eq_right h])
  have hFX_inv (ξ : Ket (Fin W)) : run [lFX] (run [lFX] ξ) = ξ := by
    rw [hFX_act, hFX_act]; funext x; dsimp only; exact congrArg ξ (funext fun q => by
      by_cases h : ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ q.val ∧ q.val < xCopyBase + i.val * (M * K) + M * K
      · rw [dite_eq_left h, dite_eq_left h]
        dsimp only [id]
        have hno : ¬ ∃ i' : Fin u, xCopyBase + i'.val * (M * K) ≤ h.choose.val ∧
            h.choose.val < xCopyBase + i'.val * (M * K) + M * K := by
          rintro ⟨i', h1, _⟩
          have hlt : h.choose.val < xCopyBase :=
            Nat.lt_of_lt_of_le h.choose.isLt (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hord_pr_xc))
          exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) h1) hlt
        rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h, dite_eq_right h])
  have hC0_inv (ξ : Ket (Fin W)) : run pC0 (run pC0 ξ) = ξ := by
    rw [hpC0_act, hpC0_act]; funext x; dsimp only; exact congrArg ξ (funext fun q => by
      by_cases h : ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = q.val
      · rw [dite_eq_left h, dite_eq_left h]
        have hno : ¬ ∃ g' : Fin (M * K * K), c0Act g'.val = true ∧ c0Tgt g'.val = c0Ctrl h.choose.val := by
          rintro ⟨g', _, heq⟩
          obtain ⟨dg1, dg2⟩ := hdivK h.choose.isLt
          have hlt : c0Ctrl h.choose.val < shiftBase :=
            Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.add_lt_add_left dg2 u)) (Nat.le_add_right _ _)
          have hge : shiftBase ≤ c0Tgt g'.val := by dsimp [c0Tgt]; omega
          exact Nat.not_lt.mpr (heq ▸ hge) hlt
        rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h, dite_eq_right h])
  have hTof_inv (ξ : Ket (Fin W)) : run pTof (run pTof ξ) = ξ := by
    rw [hpTof_act, hpTof_act]; funext x; dsimp only; exact congrArg ξ (funext fun q => by
      by_cases h : ∃ g : Fin (M * K * u), tT g.val = q.val
      · rw [dite_eq_left h, dite_eq_left h]
        have hnoA : ¬ ∃ g' : Fin (M * K * u), tT g'.val = tA h.choose.val := by
          rintro ⟨g', heq⟩
          obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
          have hlt : tA h.choose.val < shiftBase :=
            Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.lt_of_lt_of_le dg2 (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
          have hge : shiftBase ≤ tT g'.val := Nat.le_add_right _ _
          exact Nat.not_lt.mpr (heq ▸ hge) hlt
        have hnoB : ¬ ∃ g' : Fin (M * K * u), tT g'.val = tB h.choose.val := by
          rintro ⟨g', heq⟩
          obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
          have hlt : tB h.choose.val < shiftBase := hlt_xc_sh dg2 dg1
          have hge : shiftBase ≤ tT g'.val := Nat.le_add_right _ _
          exact Nat.not_lt.mpr (heq ▸ hge) hlt
        rw [dite_eq_right hnoA, dite_eq_right hnoB, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h, dite_eq_right h])
  -- Preservation of `bankClean` by `pH`, `[lFC]`, `[lFX]`, `pC0`, `pTof`
  have hbankClean_pres : ∀ ξ : Ket (Fin W), bankClean ξ →
      bankClean (run pComp ξ) := by
    intro ξ hξ
    have hH_pres (φ : Ket (Fin W)) (hφ : bankClean φ) : bankClean (run pH φ) := by
      intro x hdirty
      rw [hpH_act, sweep_gateH_block (by omega) φ x]
      apply Finset.sum_eq_zero; intro c _
      have h0 : φ (fun q => if h : probesBase ≤ q.val ∧ q.val < probesBase + M * K then c ⟨q.val - probesBase, by omega⟩ else x q) = 0 := by
        apply hφ _
        rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
        · exact Or.inl ⟨q, hq1, hq2, by
            rw [dite_eq_right (fun h => Nat.not_lt.mpr (le_trans hord_ctrl_bs hq1) h.2)]; exact hxq⟩
        · exact Or.inr ⟨s, b, hbk, by
            rw [dite_eq_right (fun h => Nat.not_lt.mpr h.1 (hlt_tgt_pr s.isLt b.isLt))]; exact hxq⟩
      rw [h0, mul_zero]
    have hFC_pres (φ : Ket (Fin W)) (hφ : bankClean φ) : bankClean (run [lFC] φ) := by
      intro x hdirty; rw [hFC_act]
      apply hφ _
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hno : ¬ ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ q.val ∧ q.val < ctrlBase + p.val * (u + K) + (u + K) := by
          rintro ⟨p, _, hp2⟩
          have h1 : ctrlBase + p.val * (u + K) + (u + K) ≤ xCopyBase := by
            have := Nat.mul_le_mul_right (u + K) p.isLt; rw [Nat.succ_mul] at this
            dsimp [xCopyBase]; omega
          exact Nat.not_lt.mpr (le_trans h1 (le_trans hord_xc_bs hq1)) hp2
        exact Or.inl ⟨q, hq1, hq2, by rw [dite_eq_right hno]; exact hxq⟩
      · have hno : ¬ ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ tgtBase s.val + b.val ∧ tgtBase s.val + b.val < ctrlBase + p.val * (u + K) + (u + K) := by
          rintro ⟨p, hp1, _⟩
          exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hp1)) (hlt_tgt_pr s.isLt b.isLt)
        exact Or.inr ⟨s, b, hbk, by rw [dite_eq_right hno]; exact hxq⟩
    have hFX_pres (φ : Ket (Fin W)) (hφ : bankClean φ) : bankClean (run [lFX] φ) := by
      intro x hdirty; rw [hFX_act]
      apply hφ _
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hno : ¬ ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ q.val ∧ q.val < xCopyBase + i.val * (M * K) + M * K := by
          rintro ⟨i, _, hi2⟩
          have h1 : xCopyBase + i.val * (M * K) + M * K ≤ shiftBase := by
            have := Nat.mul_le_mul_right (M * K) i.isLt; rw [Nat.succ_mul] at this
            dsimp [shiftBase]; omega
          exact Nat.not_lt.mpr (le_trans h1 (le_trans (Nat.le_add_right _ _) hq1)) hi2
        exact Or.inl ⟨q, hq1, hq2, by rw [dite_eq_right hno]; exact hxq⟩
      · have hno : ¬ ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ tgtBase s.val + b.val ∧ tgtBase s.val + b.val < xCopyBase + i.val * (M * K) + M * K := by
          rintro ⟨i, hi1, _⟩
          exact Nat.not_lt.mpr (le_trans hord_pr_xc (le_trans (Nat.le_add_right _ _) hi1)) (hlt_tgt_pr s.isLt b.isLt)
        exact Or.inr ⟨s, b, hbk, by rw [dite_eq_right hno]; exact hxq⟩
    have hC0_pres (φ : Ket (Fin W)) (hφ : bankClean φ) : bankClean (run pC0 φ) := by
      intro x hdirty; rw [hpC0_act]
      apply hφ _
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hno : ¬ ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = q.val := by
          rintro ⟨g, _, heq⟩
          obtain ⟨dg1, dg2⟩ := hdivK g.isLt
          have hs_lt : (g.val / K) * (u + 1) < R :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos u))
              (by have := Nat.mul_le_mul_right (u + 1) dg1; rw [Nat.succ_mul] at this; exact this)
          have hlt : c0Tgt g.val < bankScratchBase := hlt_sh_bs hs_lt dg2
          exact Nat.not_lt.mpr (heq ▸ hq1) hlt
        exact Or.inl ⟨q, hq1, hq2, by rw [dite_eq_right hno]; exact hxq⟩
      · have hno : ¬ ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = tgtBase s.val + b.val := by
          rintro ⟨g, _, heq⟩
          have hge : shiftBase ≤ c0Tgt g.val := by dsimp [c0Tgt]; omega
          exact Nat.not_lt.mpr (le_trans hord_pr_sh (heq ▸ hge)) (hlt_tgt_pr s.isLt b.isLt)
        exact Or.inr ⟨s, b, hbk, by rw [dite_eq_right hno]; exact hxq⟩
    have hTof_pres (φ : Ket (Fin W)) (hφ : bankClean φ) : bankClean (run pTof φ) := by
      intro x hdirty; rw [hpTof_act]
      apply hφ _
      rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
      · have hno : ¬ ∃ g : Fin (M * K * u), tT g.val = q.val := by
          rintro ⟨g, heq⟩
          obtain ⟨dg1, dg2⟩ := hdivU g.isLt
          have hKpos : 0 < K := by
            by_contra h0; have hK0 : K = 0 := by omega
            have hglt : 0 < M * K * u := Nat.lt_of_le_of_lt (Nat.zero_le g.val) g.isLt
            rw [hK0, Nat.mul_zero, Nat.zero_mul] at hglt; omega
          have hs_lt : (g.val / u) * (u + 1) + (g.val % u + 1) < R :=
            hgrid_lt dg1 (Nat.succ_lt_succ dg2)
          have hlt : tT g.val < bankScratchBase := by
            simpa [tT] using hlt_sh_bs hs_lt hKpos
          exact Nat.not_lt.mpr (heq ▸ hq1) hlt
        exact Or.inl ⟨q, hq1, hq2, by rw [dite_eq_right hno]; exact hxq⟩
      · have hno : ¬ ∃ g : Fin (M * K * u), tT g.val = tgtBase s.val + b.val := by
          rintro ⟨g, heq⟩
          exact Nat.not_lt.mpr (le_trans hord_pr_sh (heq ▸ Nat.le_add_right _ _)) (hlt_tgt_pr s.isLt b.isLt)
        exact Or.inr ⟨s, b, hbk, by rw [dite_eq_right hno]; exact hxq⟩
    simp only [pComp, run_append]
    exact hTof_pres _ (hC0_pres _ (hFX_pres _ (hFC_pres _ (hH_pres _ hξ))))
  -- Reverse cancellation theorem: `run pRev (run pFwd ξ) = ξ` for every `bankClean ξ`!
  have hRev_cancel (ξ : Ket (Fin W)) (hξ : bankClean ξ) :
      run pRev (run pFwd ξ) = ξ := by
    have hComp_cancel (φ : Ket (Fin W)) : run pComp (run pUncomp φ) = φ := by
      simp only [pComp, pUncomp, run_append]
      rw [hpH_twice, hFC_inv, hFX_inv, hC0_inv, hTof_inv]
    have hUncomp_cancel (φ : Ket (Fin W)) : run pUncomp (run pComp φ) = φ := by
      simp only [pComp, pUncomp, run_append]
      rw [hTof_inv, hC0_inv, hFX_inv, hFC_inv, hpH_twice]
    have hSubAdd_cancel (φ : Ket (Fin W)) (hφ : bankClean φ) :
        run pSubB (run pAddB φ) = φ := by
      rw [hpAddB_act φ hφ]
      have hφ_after : bankClean (φ ∘ modPow2BankAddInv dBase tgtBase kFn
          (fun s hs => (hbank_dB s hs).trans (by omega))
          (fun s hs => (hbank_tB s hs).trans (by omega)) hbank_kB) := by
        intro x hdirty
        rcases hdirty with ⟨q, hq1, hq2, hxq⟩ | ⟨s, b, hbk, hxq⟩
        · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val := by
            rintro ⟨s', b', _, heq⟩; have := hbank_tB s'.val s'.isLt; omega
          exact hφ _ (Or.inl ⟨q, hq1, hq2, by unfold modPow2BankAddInv; rw [dite_eq_right hno]; exact hxq⟩)
        · have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val := by
            rintro ⟨s', b', hle, heq⟩
            have hs : s' = s := by
              by_contra hne
              exact (hbank_site_disj s'.val s.val s'.isLt s.isLt (fun e => hne (Fin.ext e)) b'.val b'.isLt b.val b.isLt).2.2.2 heq
            subst hs; omega
          exact hφ _ (Or.inr ⟨s, b, hbk, by unfold modPow2BankAddInv; rw [dite_eq_right hno]; exact hxq⟩)
      rw [hpSubB_act _ hφ_after]
      funext x; dsimp only [Function.comp_apply]
      rw [modPow2BankAddInv_comp_subInv dBase tgtBase kFn
        (fun s hs => (hbank_dB s hs).trans (by omega))
        (fun s hs => (hbank_tB s hs).trans (by omega))
        hbank_kB hbank_dt_disj hbank_site_disj]
    simp only [pRev, pFwd, run_append]
    rw [hComp_cancel, hSubAdd_cancel _ (hbankClean_pres ξ hξ), hUncomp_cancel]
  -- Forward exact formula on `weightBatchInputKet _ φ` for ANY `φ : Ket (Fin u ⊕ Fin M)`!
  let xView (x : Fin W → Bool) : Fin u → Bool :=
    fun i => x ⟨i.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩
  let yView (x : Fin W → Bool) : Fin M → Bool :=
    fun m => x ⟨u + m.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩
  let probeView (x : Fin W → Bool) (m : Fin M) (k : Fin K) : Bool :=
    x ⟨probesBase + m.val * K + k.val, by
      have h := hlt_pr_ctrl (hgrid_lt m.isLt k.isLt)
      have hle : ctrlBase ≤ W := le_trans hord_ctrl_bs (le_trans (Nat.le_add_right _ _) hbs_le_W)
      omega⟩
  let cosetView (x : Fin W → Bool) (m : Fin M) (k : Fin K) (rb : Fin (u + 1) × Fin (k.val + 1)) : Bool :=
    x ⟨u + M + ((m.val * K + k.val) * (u + 1) + rb.1.val) * K + rb.2.val, by
      have h1 : m.val * K + k.val < M * K := hgrid_lt m.isLt k.isLt
      have h2 : (m.val * K + k.val) * (u + 1) + rb.1.val < R := hgrid_lt h1 rb.1.isLt
      have hlt : u + M + ((m.val * K + k.val) * (u + 1) + rb.1.val) * K + rb.2.val < probesBase :=
        hlt_tgt_pr h2 (Nat.lt_of_lt_of_le rb.2.isLt k.isLt)
      exact Nat.lt_of_lt_of_le hlt (le_trans hord_pr_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩
  let probeClean (x : Fin W → Bool) : Prop :=
    (∀ q : Fin W, ctrlBase ≤ q.val → x q = false) ∧
    (∀ (s : Fin R) (b : Fin K), kFn s.val < b.val →
      x ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ = false)
  let afterFwd (φ : Ket (Fin u ⊕ Fin M)) : Ket (Fin W) := fun x =>
    if probeClean x then
      φ (Sum.elim (xView x) (yView x)) *
      ∏ m : Fin M, WeightProbe.block (jFn m.val) (xView x) (probeView x m) (cosetView x m)
    else 0
  have hInput_bankClean (φ : Ket (Fin u ⊕ Fin M)) :
      bankClean (weightBatchInputKet (weightBatchLogical_le_width u M W_add W_zt) φ) := by
    intro x hdirty
    unfold weightBatchInputKet
    rcases hdirty with ⟨q, hq1, _, hxq⟩ | ⟨s, b, hbk, hxq⟩
    · have hnot : ¬ ∀ q' : Fin W, weightBatchLogical u M ≤ q'.val → x q' = false := by
        intro hall
        have hle : weightBatchLogical u M ≤ q.val := le_trans hord_pr_bs hq1
        have := hall q hle; rw [hxq] at this; cases this
      rw [ite_eq_right hnot]
    · by_cases hscr : ∀ q' : Fin W, weightBatchLogical u M ≤ q'.val → x q' = false
      · rw [ite_eq_left hscr]
        have hs1 := hdivU1 s.isLt
        have hp1 := hdivMK hs1.1
        let m : Fin M := ⟨(s.val / (u + 1)) / K, hp1.1⟩
        let k : Fin K := ⟨(s.val / (u + 1)) % K, hp1.2⟩
        let r : Fin (u + 1) := ⟨s.val % (u + 1), hs1.2⟩
        have hcoset0 : cosetBankKet u (fun j : Fin (cosetBankWidth u) =>
            x ⟨u + M + m.val * cosetBankWidth u + j.val, by
              have hlt := hgrid_lt m.isLt j.isLt
              have hle := weightBatchLogical_le_width u M W_add W_zt
              unfold weightBatchLogical at hle; omega⟩) = 0 := by
          unfold cosetBankKet
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          unfold paddedSigned
          rw [ite_eq_right]
          intro hall
          have hidx_eq : u + M + m.val * cosetBankWidth u + ((k.val * (u + 1) + r.val) * K + b.val) =
              tgtBase s.val + b.val := by
            have h1 : m.val * K + k.val = s.val / (u + 1) := by
              dsimp [m, k]; rw [Nat.mul_comm, Nat.div_add_mod]
            have h2 : (m.val * K + k.val) * (u + 1) + r.val = s.val := by
              rw [h1]; dsimp [r]; rw [Nat.mul_comm, Nat.div_add_mod]
            have h3 : m.val * cosetBankWidth u + (k.val * (u + 1) + r.val) * K = s.val * K := by
              rw [← h2]; dsimp [cosetBankWidth]; ring
            dsimp [tgtBase]; omega
          have hfalse := hall r b (by dsimp [k, kFn] at hbk ⊢; exact hbk)
          dsimp only at hfalse
          have hxeq : x ⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val, by
                have hlt := hgrid_lt m.isLt (cosetBankEquiv u ⟨k, r, b⟩).isLt
                have hle := weightBatchLogical_le_width u M W_add W_zt
                unfold weightBatchLogical at hle; omega⟩ =
              x ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ :=
            congrArg x (Fin.ext (by dsimp; rw [cosetBankEquiv_val]; exact hidx_eq))
          rw [hxeq, hxq] at hfalse; cases hfalse
        rw [Finset.prod_eq_zero (Finset.mem_univ m) hcoset0, mul_zero]
      · rw [ite_eq_right hscr]
  -- Forward exact formula on `weightBatchInputKet _ φ` for ANY `φ : Ket (Fin u ⊕ Fin M)`!
  have hpr_le_W : probesBase + M * K ≤ W :=
    le_trans hord_ctrl_bs (le_trans (Nat.le_add_right _ _) hbs_le_W)
  have hpr_eq_log : probesBase = weightBatchLogical u M := by
    dsimp [probesBase, weightBatchLogical, bankW, cosetBankWidth]
  have hFwd_exact (φ : Ket (Fin u ⊕ Fin M)) :
      run pFwd (weightBatchInputKet (weightBatchLogical_le_width u M W_add W_zt) φ) = afterFwd φ := by
    let ψ0 := weightBatchInputKet (weightBatchLogical_le_width u M W_add W_zt) φ
    -- Step A: `ψ1 := run pH ψ0`
    let ψ1 := run pH ψ0
    have hψ1_val (x : Fin W → Bool) :
        ψ1 x = if ∀ q : Fin W, ctrlBase ≤ q.val → x q = false then
          Slots.scale ^ (M * K) *
            φ (Sum.elim (xView x) (yView x)) *
            ∏ m : Fin M,
              cosetBankKet u (fun j : Fin (cosetBankWidth u) =>
                x ⟨u + M + m.val * cosetBankWidth u + j.val, by
                  have hlt := hgrid_lt m.isLt j.isLt
                  have hle := weightBatchLogical_le_width u M W_add W_zt
                  unfold weightBatchLogical at hle; omega⟩)
        else 0 := by
      rw [show ψ1 x = run pH ψ0 x from rfl, hpH_act]
      rw [sweep_gateH_block_of_zero hpr_le_W ψ0 (fun y ⟨j, hj⟩ => by
        unfold ψ0 weightBatchInputKet
        rw [ite_eq_right]
        intro hall
        have hlt_j : probesBase + j.val < W := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hpr_le_W
        have hge_j : weightBatchLogical u M ≤ (⟨probesBase + j.val, hlt_j⟩ : Fin W).val := by
          dsimp; rw [← hpr_eq_log]; omega
        have := hall ⟨probesBase + j.val, hlt_j⟩ hge_j
        rw [hj] at this; cases this) x]
      unfold ψ0 weightBatchInputKet
      by_cases hctrl : ∀ q : Fin W, ctrlBase ≤ q.val → x q = false
      · rw [ite_eq_left hctrl, ite_eq_left]
        · rw [mul_assoc]
          apply congrArg (Slots.scale ^ (M * K) * ·)
          apply congrArg₂ (· * ·)
          · exact congrArg φ (funext fun q => by
              rcases q with i | m
              · dsimp only [Sum.elim_inl, xView]; rw [ite_eq_right (by dsimp [probesBase]; omega)]
              · dsimp only [Sum.elim_inr, yView]; rw [ite_eq_right (by dsimp [probesBase]; omega)])
          · apply Finset.prod_congr rfl; intro m _
            apply congrArg (cosetBankKet u); funext j
            have hlt := hgrid_lt m.isLt j.isLt
            simp [show ¬ (probesBase ≤ u + M + m.val * cosetBankWidth u + j.val ∧
              u + M + m.val * cosetBankWidth u + j.val < probesBase + M * K) by dsimp [probesBase, bankW]; omega]
        · intro q hq
          by_cases hp : probesBase ≤ q.val ∧ q.val < probesBase + M * K
          · simp [hp]
          · simp [hp]; exact hctrl q (by rw [← hpr_eq_log] at hq; dsimp [ctrlBase]; omega)
      · rw [ite_eq_right hctrl, ite_eq_right, mul_zero]
        intro hall; apply hctrl; intro q hq
        have := hall q (by rw [← hpr_eq_log]; dsimp [ctrlBase] at hq; omega)
        simpa [show ¬ (probesBase ≤ q.val ∧ q.val < probesBase + M * K) by dsimp [ctrlBase] at hq; omega] using this
    -- Step B: reversible body `pBody := [lFC] ++ ([lFX] ++ (pC0 ++ (pTof ++ (pAddB ++ (pTof ++ (pC0 ++ ([lFX] ++ [lFC])))))))`
    -- acts on `ψ1` by shifting coset `(m, k)` by `shifts k (jFn m) (xView x)` whenever `probeView x m k = true`!
    let pMid := [lFC] ++ ([lFX] ++ (pC0 ++ (pTof ++ (pAddB ++ (pTof ++ (pC0 ++ ([lFX] ++ [lFC])))))))
    have hpFwd_eq : run pFwd ψ0 = run pH (run pMid ψ1) := by
      simp only [pFwd, pComp, pUncomp, pMid, ψ1, run_append]
    rw [hpFwd_eq]
    -- Compute the exact action of `run pMid ψ1`!
    let ctrlShift (x : Fin W → Bool) : Fin W → Bool := fun q =>
      if h : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val then
        let s := h.choose
        let b := h.choose_spec.choose
        let pIdx := s.val / (u + 1)
        let r := s.val % (u + 1)
        let ks := kFn s.val
        let tW : Fin (ks + 1) → Bool := fun j => x ⟨tgtBase s.val + j.val, by have := hbank_tB s.val s.isLt; have := hbank_kB s.val s.isLt; omega⟩
        let dVal : ZMod (2 ^ (ks + 1)) :=
          if x ⟨probesBase + pIdx, by have := (hdivU1 s.isLt).1; omega⟩ then
            if r = 0 then -(jFn (pIdx / K) : ZMod (2 ^ (ks + 1)))
            else ((x ⟨r - 1, by have := (hdivU1 s.isLt).2; have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat : ZMod (2 ^ (ks + 1)))
          else 0
        (((wordVal tW : ZMod (2 ^ (ks + 1))) - dVal).val).testBit b.val
      else x q
    have hctrlShift_at (x : Fin W → Bool) (s : Fin R) (b : Fin K) (hbk : b.val ≤ kFn s.val)
        (q : Fin W) (hq : tgtBase s.val + b.val = q.val) :
        ctrlShift x q =
          (((wordVal (fun j : Fin (kFn s.val + 1) =>
              x ⟨tgtBase s.val + j.val, by have := hbank_tB s.val s.isLt; have := hbank_kB s.val s.isLt; omega⟩) : ZMod (2 ^ (kFn s.val + 1))) -
            (if x ⟨probesBase + s.val / (u + 1), by have := (hdivU1 s.isLt).1; omega⟩ then
              if s.val % (u + 1) = 0 then -(jFn (s.val / (u + 1) / K) : ZMod (2 ^ (kFn s.val + 1)))
              else ((x ⟨s.val % (u + 1) - 1, by have := (hdivU1 s.isLt).2; have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat : ZMod (2 ^ (kFn s.val + 1)))
            else 0)).val).testBit b.val := by
      have hex : ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = q.val :=
        ⟨s, b, hbk, hq⟩
      have hs_eq : hex.choose = s := by
        by_contra hne
        exact (hbank_site_disj hex.choose.val s.val hex.choose.isLt s.isLt
          (fun e => hne (Fin.ext e)) hex.choose_spec.choose.val hex.choose_spec.choose.isLt b.val b.isLt).2.2.2
          (hex.choose_spec.choose_spec.2.trans hq.symm)
      have hb_eq : hex.choose_spec.choose = b := by
        have hval : tgtBase s.val + hex.choose_spec.choose.val = tgtBase s.val + b.val := by
          have h1 := hex.choose_spec.choose_spec.2.trans hq.symm
          have h2 : tgtBase hex.choose.val = tgtBase s.val := congrArg (fun z : Fin R => tgtBase z.val) hs_eq
          omega
        exact Fin.ext (by omega)
      dsimp only [ctrlShift]; rw [dite_eq_left hex]
      have hsub : ∀ (s' : Fin R) (b' : Fin K), s' = s → b' = b →
          (((wordVal (fun j : Fin (kFn s'.val + 1) =>
              x ⟨tgtBase s'.val + j.val, by have := hbank_tB s'.val s'.isLt; have := hbank_kB s'.val s'.isLt; omega⟩) : ZMod (2 ^ (kFn s'.val + 1))) -
            (if x ⟨probesBase + s'.val / (u + 1), by have := (hdivU1 s'.isLt).1; omega⟩ then
              if s'.val % (u + 1) = 0 then -(jFn (s'.val / (u + 1) / K) : ZMod (2 ^ (kFn s'.val + 1)))
              else ((x ⟨s'.val % (u + 1) - 1, by have := (hdivU1 s'.isLt).2; have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat : ZMod (2 ^ (kFn s'.val + 1)))
            else 0)).val).testBit b'.val =
          (((wordVal (fun j : Fin (kFn s.val + 1) =>
              x ⟨tgtBase s.val + j.val, by have := hbank_tB s.val s.isLt; have := hbank_kB s.val s.isLt; omega⟩) : ZMod (2 ^ (kFn s.val + 1))) -
            (if x ⟨probesBase + s.val / (u + 1), by have := (hdivU1 s.isLt).1; omega⟩ then
              if s.val % (u + 1) = 0 then -(jFn (s.val / (u + 1) / K) : ZMod (2 ^ (kFn s.val + 1)))
              else ((x ⟨s.val % (u + 1) - 1, by have := (hdivU1 s.isLt).2; have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat : ZMod (2 ^ (kFn s.val + 1)))
            else 0)).val).testBit b.val := by
        rintro _ _ rfl rfl; rfl
      exact hsub hex.choose hex.choose_spec.choose hs_eq hb_eq
    have hpMid_act : run pMid ψ1 = ψ1 ∘ ctrlShift := by
      -- Evaluate `pPre := [lFC] ++ ([lFX] ++ (pC0 ++ pTof))` as an exact basis bijection `fPre`:
      let fFC (x : Fin W → Bool) : Fin W → Bool := fun q =>
        if h : ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ q.val ∧ q.val < ctrlBase + p.val * (u + K) + (u + K) then
          xor (x q) (x ⟨probesBase + h.choose.val, by omega⟩) else x q
      let fFX (x : Fin W → Bool) : Fin W → Bool := fun q =>
        if h : ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ q.val ∧ q.val < xCopyBase + i.val * (M * K) + M * K then
          xor (x q) (x ⟨h.choose.val, by omega⟩) else x q
      let fC0 (x : Fin W → Bool) : Fin W → Bool := fun q =>
        if h : ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = q.val then
          xor (x q) (x ⟨c0Ctrl h.choose.val, by
            obtain ⟨dg1, dg2⟩ := hdivK h.choose.isLt
            exact Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.add_lt_add_left dg2 u))
              (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩)
        else x q
      let fTof (x : Fin W → Bool) : Fin W → Bool := fun q =>
        if h : ∃ g : Fin (M * K * u), tT g.val = q.val then
          xor (x q) (x ⟨tA h.choose.val, by
            obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
            exact Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.lt_of_lt_of_le dg2 (Nat.le_add_right _ _)))
              (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ &&
                     x ⟨tB h.choose.val, by
            obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
            exact Nat.lt_of_lt_of_le (hlt_xc_sh dg2 dg1)
              (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩)
        else x q
      let fPre (x : Fin W → Bool) : Fin W → Bool := fFC (fFX (fC0 (fTof x)))
      let fB := modPow2BankAddInv dBase tgtBase kFn
        (fun s hs => (hbank_dB s hs).trans (le_trans (Nat.le_add_right _ _) hbs_le_W))
        (fun s hs => (hbank_tB s hs).trans (le_trans (Nat.le_add_right _ _) hbs_le_W)) hbank_kB
      have hFC_f (ξ : Ket (Fin W)) : run [lFC] ξ = ξ ∘ fFC := by rw [hFC_act]; rfl
      have hFX_f (ξ : Ket (Fin W)) : run [lFX] ξ = ξ ∘ fFX := by rw [hFX_act]; rfl
      have hC0_f (ξ : Ket (Fin W)) : run pC0 ξ = ξ ∘ fC0 := by rw [hpC0_act]; rfl
      have hTof_f (ξ : Ket (Fin W)) : run pTof ξ = ξ ∘ fTof := by rw [hpTof_act]; rfl
      have hAddB_f (ξ : Ket (Fin W)) (hξ : bankClean ξ) : run pAddB ξ = ξ ∘ fB := hpAddB_act ξ hξ
      have hpMid_clean : bankClean (run pTof (run pC0 (run [lFX] (run [lFC] ψ1)))) := by
        have hψ0_bc := hInput_bankClean φ
        have hcomp := hbankClean_pres ψ0 hψ0_bc
        simpa only [pComp, run_append, ψ1] using hcomp
      simp only [pMid, run_append]
      rw [hAddB_f _ hpMid_clean, hFC_f, hFX_f, hC0_f, hTof_f, hTof_f, hC0_f, hFX_f, hFC_f]
      funext x; dsimp only [Function.comp_apply]
      change ψ1 (fPre (fB (fTof (fC0 (fFX (fFC x)))))) = ψ1 (ctrlShift x)
      -- Helper: `fFC`, `fFX`, `fC0`, `fTof` leave `x` on `[0, ctrlBase)` and `[bankScratchBase, W)` unchanged!
      have hFC_unch (y : Fin W → Bool) (q : Fin W) (hq : q.val < ctrlBase ∨ xCopyBase ≤ q.val) : fFC y q = y q := by
        have hno : ¬ ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ q.val ∧ q.val < ctrlBase + p.val * (u + K) + (u + K) := by
          rintro ⟨p, h1, h2⟩
          rcases hq with hlt | hge
          · exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) h1) hlt
          · have hle : ctrlBase + p.val * (u + K) + (u + K) ≤ xCopyBase := by
              have := Nat.mul_le_mul_right (u + K) p.isLt; rw [Nat.succ_mul] at this
              dsimp [xCopyBase]; omega
            exact Nat.not_lt.mpr (le_trans hle hge) h2
        dsimp only [fFC]; exact dite_eq_right hno
      have hFX_unch (y : Fin W → Bool) (q : Fin W) (hq : q.val < xCopyBase ∨ shiftBase ≤ q.val) : fFX y q = y q := by
        have hno : ¬ ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ q.val ∧ q.val < xCopyBase + i.val * (M * K) + M * K := by
          rintro ⟨i, h1, h2⟩
          rcases hq with hlt | hge
          · exact Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) h1) hlt
          · have hle : xCopyBase + i.val * (M * K) + M * K ≤ shiftBase := by
              have := Nat.mul_le_mul_right (M * K) i.isLt; rw [Nat.succ_mul] at this
              dsimp [shiftBase]; omega
            exact Nat.not_lt.mpr (le_trans hle hge) h2
        dsimp only [fFX]; exact dite_eq_right hno
      have hC0_unch (y : Fin W → Bool) (q : Fin W) (hq : q.val < shiftBase ∨ bankScratchBase ≤ q.val) : fC0 y q = y q := by
        have hno : ¬ ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = q.val := by
          rintro ⟨g, _, heq⟩
          rcases hq with hlt | hge
          · have hge' : shiftBase ≤ c0Tgt g.val := by dsimp [c0Tgt]; omega
            exact Nat.not_lt.mpr (heq ▸ hge') hlt
          · obtain ⟨dg1, dg2⟩ := hdivK g.isLt
            have hs_lt : (g.val / K) * (u + 1) < R :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos u))
                (by have := Nat.mul_le_mul_right (u + 1) dg1; rw [Nat.succ_mul] at this; exact this)
            have hlt' : c0Tgt g.val < bankScratchBase := hlt_sh_bs hs_lt dg2
            exact Nat.not_lt.mpr (heq ▸ hge) hlt'
        dsimp only [fC0]; exact dite_eq_right hno
      have hTof_unch (y : Fin W → Bool) (q : Fin W) (hq : q.val < shiftBase ∨ bankScratchBase ≤ q.val) : fTof y q = y q := by
        have hno : ¬ ∃ g : Fin (M * K * u), tT g.val = q.val := by
          rintro ⟨g, heq⟩
          rcases hq with hlt | hge
          · exact Nat.not_lt.mpr (heq ▸ Nat.le_add_right _ _) hlt
          · obtain ⟨dg1, dg2⟩ := hdivU g.isLt
            have hKpos : 0 < K := by
              by_contra h0; have hK0 : K = 0 := by omega
              have hglt : 0 < M * K * u := Nat.lt_of_le_of_lt (Nat.zero_le g.val) g.isLt
              rw [hK0, Nat.mul_zero, Nat.zero_mul] at hglt; omega
            have hs_lt : (g.val / u) * (u + 1) + (g.val % u + 1) < R := hgrid_lt dg1 (Nat.succ_lt_succ dg2)
            have hlt' : tT g.val < bankScratchBase := by simpa [tT] using hlt_sh_bs hs_lt hKpos
            exact Nat.not_lt.mpr (heq ▸ hge) hlt'
        dsimp only [fTof]; exact dite_eq_right hno
      have hfB_unch (y : Fin W → Bool) (q : Fin W) (hq : q.val < u + M ∨ probesBase ≤ q.val) : fB y q = y q := by
        have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val := by
          rintro ⟨s, b, _, heq⟩
          rcases hq with hlt | hge
          · exact Nat.not_lt.mpr (heq ▸ le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hlt
          · exact Nat.not_lt.mpr (heq ▸ hge) (hlt_tgt_pr s.isLt b.isLt)
        dsimp only [fB, modPow2BankAddInv]; exact dite_eq_right hno
      -- Crucial observation: `fB` does NOT touch ANY wire in `[probesBase, W)` or `[0, u)`!
      -- Therefore `fTof`, `fC0`, `fFX`, `fFC` commute with `fB` on `[ctrlBase, W)` and cancel COMPLETELY on `[ctrlBase, W)`!
      let w0 := fTof (fC0 (fFX (fFC x)))
      have hw0_at_nonCoset (q : Fin W) (hq : q.val < u + M ∨ probesBase ≤ q.val) : fB w0 q = w0 q :=
        hfB_unch w0 q hq
      have hfinal_at_ge_ctrl (q : Fin W) (hq : ctrlBase ≤ q.val) : fPre (fB w0) q = x q := by
        have hTof_w0 (r : Fin W) (hr : ctrlBase ≤ r.val) : fTof (fB w0) r = fC0 (fFX (fFC x)) r := by
          have h1 : fTof (fB w0) r = fTof w0 r := by
            by_cases h : ∃ g : Fin (M * K * u), tT g.val = r.val
            · dsimp only [fTof]; rw [dite_eq_left h, dite_eq_left h]
              rw [hw0_at_nonCoset r (Or.inr (le_trans (Nat.le_add_right _ _) hr)),
                hw0_at_nonCoset _ (Or.inr (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))),
                hw0_at_nonCoset _ (Or.inr (le_trans hord_pr_xc (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
            · dsimp only [fTof]; rw [dite_eq_right h, dite_eq_right h, hw0_at_nonCoset r (Or.inr (le_trans (Nat.le_add_right _ _) hr))]
          rw [h1]
          by_cases h : ∃ g : Fin (M * K * u), tT g.val = r.val
          · dsimp only [w0, fTof]; rw [dite_eq_left h, dite_eq_left h]
            have hnoA : ¬ ∃ g' : Fin (M * K * u), tT g'.val = tA h.choose.val := by
              rintro ⟨g', heq⟩; obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
              have hge : shiftBase ≤ tT g'.val := Nat.le_add_right _ _
              have hlt : tA h.choose.val < shiftBase :=
                Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.lt_of_lt_of_le dg2 (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
              exact Nat.not_lt.mpr (heq ▸ hge) hlt
            have hnoB : ¬ ∃ g' : Fin (M * K * u), tT g'.val = tB h.choose.val := by
              rintro ⟨g', heq⟩; obtain ⟨dg1, dg2⟩ := hdivU h.choose.isLt
              have hge : shiftBase ≤ tT g'.val := Nat.le_add_right _ _
              have hlt : tB h.choose.val < shiftBase := hlt_xc_sh dg2 dg1
              exact Nat.not_lt.mpr (heq ▸ hge) hlt
            rw [dite_eq_right hnoA, dite_eq_right hnoB, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only [w0, fTof]; rw [dite_eq_right h, dite_eq_right h]
        have hC0_w0 (r : Fin W) (hr : ctrlBase ≤ r.val) : fC0 (fTof (fB w0)) r = fFX (fFC x) r := by
          by_cases h : ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = r.val
          · dsimp only [fC0]; rw [dite_eq_left h, hTof_w0 r hr,
              hTof_w0 _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))]
            dsimp only [fC0]; rw [dite_eq_left h]
            have hno : ¬ ∃ g' : Fin (M * K * K), c0Act g'.val = true ∧ c0Tgt g'.val = c0Ctrl h.choose.val := by
              rintro ⟨g', _, heq⟩; obtain ⟨dg1, dg2⟩ := hdivK h.choose.isLt
              have hge : shiftBase ≤ c0Tgt g'.val := by dsimp [c0Tgt]; omega
              exact Nat.not_lt.mpr (heq ▸ hge)
                (Nat.lt_of_lt_of_le (hlt_ctrl_xc dg1 (Nat.add_lt_add_left dg2 u)) (Nat.le_add_right _ _))
            rw [dite_eq_right hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only [fC0]; rw [dite_eq_right h, hTof_w0 r hr]; dsimp only [fC0]; rw [dite_eq_right h]
        have hFX_w0 (r : Fin W) (hr : ctrlBase ≤ r.val) : fFX (fC0 (fTof (fB w0))) r = fFC x r := by
          by_cases h : ∃ i : Fin u, xCopyBase + i.val * (M * K) ≤ r.val ∧ r.val < xCopyBase + i.val * (M * K) + M * K
          · have hi_lt : h.choose.val < u := h.choose.isLt
            have hi_xc : h.choose.val < xCopyBase :=
              Nat.lt_of_lt_of_le hi_lt (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hord_pr_xc))
            have hi_sh : h.choose.val < shiftBase := Nat.lt_of_lt_of_le hi_xc (Nat.le_add_right _ _)
            have hsrc_eq : fC0 (fTof (fB w0)) ⟨h.choose.val, by omega⟩ = fFC x ⟨h.choose.val, by omega⟩ := by
              rw [hC0_unch _ _ (Or.inl hi_sh), hTof_unch _ _ (Or.inl hi_sh),
                hw0_at_nonCoset _ (Or.inl (Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)))]
              dsimp only [w0]
              rw [hTof_unch _ _ (Or.inl hi_sh), hC0_unch _ _ (Or.inl hi_sh), hFX_unch _ _ (Or.inl hi_xc)]
            dsimp only [fFX]; rw [dite_eq_left h, hC0_w0 r hr, hsrc_eq]
            dsimp only [fFX]; rw [dite_eq_left h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only [fFX]; rw [dite_eq_right h, hC0_w0 r hr]; dsimp only [fFX]; rw [dite_eq_right h]
        dsimp only [fPre]
        by_cases h : ∃ p : Fin (M * K), ctrlBase + p.val * (u + K) ≤ q.val ∧ q.val < ctrlBase + p.val * (u + K) + (u + K)
        · have hp_lt : probesBase + h.choose.val < ctrlBase := hlt_pr_ctrl h.choose.isLt
          have hp_xc : probesBase + h.choose.val < xCopyBase := Nat.lt_of_lt_of_le hp_lt (Nat.le_add_right _ _)
          have hp_sh : probesBase + h.choose.val < shiftBase := Nat.lt_of_lt_of_le hp_xc (Nat.le_add_right _ _)
          have hsrc_eq : fFX (fC0 (fTof (fB w0))) ⟨probesBase + h.choose.val, by omega⟩ = x ⟨probesBase + h.choose.val, by omega⟩ := by
            rw [hFX_unch _ _ (Or.inl hp_xc), hC0_unch _ _ (Or.inl hp_sh),
              hTof_unch _ _ (Or.inl hp_sh), hw0_at_nonCoset _ (Or.inr (Nat.le_add_right _ _))]
            dsimp only [w0]
            rw [hTof_unch _ _ (Or.inl hp_sh), hC0_unch _ _ (Or.inl hp_sh),
              hFX_unch _ _ (Or.inl hp_xc), hFC_unch _ _ (Or.inl hp_lt)]
          dsimp only [fFC]; rw [dite_eq_left h, hFX_w0 q hq, hsrc_eq]
          dsimp only [fFC]; rw [dite_eq_left h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · dsimp only [fFC]; rw [dite_eq_right h, hFX_w0 q hq]; dsimp only [fFC]; rw [dite_eq_right h]
      -- Now split on whether `x` is clean on `[ctrlBase, W)`!
      by_cases hx_clean : ∀ q : Fin W, ctrlBase ≤ q.val → x q = false
      · -- Clean case: prove `fPre (fB w0) = ctrlShift x` pointwise!
        exact congrArg ψ1 (funext fun q => by
          by_cases hq_ge : ctrlBase ≤ q.val
          · rw [hfinal_at_ge_ctrl q hq_ge]
            have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val :=
              fun ⟨s, b, _, heq⟩ => Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (heq ▸ hq_ge)) (hlt_tgt_pr s.isLt b.isLt)
            dsimp only [ctrlShift]; rw [dite_eq_right hno]
          · -- `q.val < ctrlBase`: `fPre` doesn't touch `q`!
            have hq_lt : q.val < ctrlBase := Nat.lt_of_not_ge hq_ge
            have hq_xc : q.val < xCopyBase := Nat.lt_of_lt_of_le hq_lt (Nat.le_add_right _ _)
            have hq_sh : q.val < shiftBase := Nat.lt_of_lt_of_le hq_xc (Nat.le_add_right _ _)
            have hPre_q : fPre (fB w0) q = fB w0 q := by
              dsimp only [fPre]
              rw [hFC_unch _ q (Or.inl hq_lt), hFX_unch _ q (Or.inl hq_xc),
                hC0_unch _ q (Or.inl hq_sh), hTof_unch _ q (Or.inl hq_sh)]
            rw [hPre_q]
            by_cases hT : ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val
            · obtain ⟨s, b, hbk, hqT⟩ := hT
              rw [hctrlShift_at x s b hbk q hqT]
              dsimp only [fB]
              rw [modPow2BankAddInv_at dBase tgtBase kFn
                (fun s' hs' => (hbank_dB s' hs').trans (le_trans (Nat.le_add_right _ _) hbs_le_W))
                (fun s' hs' => (hbank_tB s' hs').trans (le_trans (Nat.le_add_right _ _) hbs_le_W))
                hbank_kB
                (fun {s₁ s₂ b₁ b₂} heq => by
                  have hs : s₁ = s₂ := by
                    by_contra hne
                    exact (hbank_site_disj s₁.val s₂.val s₁.isLt s₂.isLt (fun e => hne (Fin.ext e)) b₁.val b₁.isLt b₂.val b₂.isLt).2.2.2 heq
                  subst hs; exact ⟨rfl, Fin.ext (by dsimp [tgtBase] at heq; omega)⟩)
                w0 s b hbk q hqT]
              let pIdx := s.val / (u + 1)
              let r := s.val % (u + 1)
              let ks := kFn s.val
              have hpIdx_lt : pIdx < M * K := (hdivU1 s.isLt).1
              have hr_lt : r < u + 1 := (hdivU1 s.isLt).2
              have hks_lt : ks < K := hbank_kB s.val s.isLt
              -- First show `w0` agrees with `x` on `tgtBase s + j`!
              have hw0_t : (fun j : Fin (kFn s.val + 1) => w0 ⟨tgtBase s.val + j.val, by have := hbank_tB s.val s.isLt; have := hbank_kB s.val s.isLt; omega⟩) =
                  (fun j : Fin (kFn s.val + 1) => x ⟨tgtBase s.val + j.val, by have := hbank_tB s.val s.isLt; have := hbank_kB s.val s.isLt; omega⟩) := by
                funext j
                have hlt : tgtBase s.val + j.val < ctrlBase :=
                  Nat.lt_of_lt_of_le (hlt_tgt_pr s.isLt (Nat.lt_of_lt_of_le j.isLt hks_lt)) (Nat.le_add_right _ _)
                have hxc : tgtBase s.val + j.val < xCopyBase := Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
                have hsh : tgtBase s.val + j.val < shiftBase := Nat.lt_of_lt_of_le hxc (Nat.le_add_right _ _)
                dsimp only [w0]
                rw [hTof_unch _ _ (Or.inl hsh), hC0_unch _ _ (Or.inl hsh),
                  hFX_unch _ _ (Or.inl hxc), hFC_unch _ _ (Or.inl hlt)]
              dsimp only; rw [hw0_t]
              -- Next evaluate `(wordVal (dWord_w0) : ZMod (2 ^ (ks + 1)))`!
              let dW : Fin (ks + 1) → Bool := fun j =>
                w0 ⟨dBase s.val + j.val, by have := hbank_dB s.val s.isLt; omega⟩
              have hctrl_val (o : ℕ) (ho : o < u + K) :
                  fFC x ⟨ctrlBase + pIdx * (u + K) + o,
                    Nat.lt_of_lt_of_le (hlt_ctrl_xc hpIdx_lt ho)
                      (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ = x ⟨probesBase + pIdx, by omega⟩ := by
                have hexp : ∃ p' : Fin (M * K), ctrlBase + p'.val * (u + K) ≤ ctrlBase + pIdx * (u + K) + o ∧
                    ctrlBase + pIdx * (u + K) + o < ctrlBase + p'.val * (u + K) + (u + K) :=
                  ⟨⟨pIdx, hpIdx_lt⟩, by dsimp; omega, by dsimp; omega⟩
                have hchp : hexp.choose.val = pIdx := by
                  have ⟨hlo, hhi⟩ := hexp.choose_spec
                  by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have h := Nat.mul_le_mul_right (u + K) hlt; rw [Nat.succ_mul] at h; omega
                  · have h := Nat.mul_le_mul_right (u + K) hgt; rw [Nat.succ_mul] at h; omega
                dsimp only [fFC]; rw [dite_eq_left hexp]
                have hx0 : x ⟨ctrlBase + pIdx * (u + K) + o,
                    Nat.lt_of_lt_of_le (hlt_ctrl_xc hpIdx_lt ho)
                      (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ = false :=
                  hx_clean _ (by dsimp; omega)
                rw [hx0, Bool.false_xor]
                exact congrArg x (Fin.ext (by simp [hchp]))
              have hxCopy_val (i : ℕ) (hi : i < u) :
                  fFX (fFC x) ⟨xCopyBase + i * (M * K) + pIdx,
                    Nat.lt_of_lt_of_le (hlt_xc_sh hi hpIdx_lt)
                      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ = x ⟨i, by omega⟩ := by
                have hexi : ∃ i' : Fin u, xCopyBase + i'.val * (M * K) ≤ xCopyBase + i * (M * K) + pIdx ∧
                    xCopyBase + i * (M * K) + pIdx < xCopyBase + i'.val * (M * K) + M * K :=
                  ⟨⟨i, hi⟩, Nat.le_add_right _ _, Nat.add_lt_add_left hpIdx_lt _⟩
                have hchi : hexi.choose.val = i := by
                  have ⟨hlo, hhi⟩ := hexi.choose_spec
                  by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have h := Nat.mul_le_mul_right (M * K) hlt; rw [Nat.succ_mul] at h; linarith only [h, hlo, hhi, hpIdx_lt]
                  · have h := Nat.mul_le_mul_right (M * K) hgt; rw [Nat.succ_mul] at h; linarith only [h, hlo, hhi, hpIdx_lt]
                dsimp only [fFX]; rw [dite_eq_left hexi]
                have hx0 : fFC x ⟨xCopyBase + i * (M * K) + pIdx,
                    Nat.lt_of_lt_of_le (hlt_xc_sh hi hpIdx_lt)
                      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ = false := by
                  rw [hFC_unch _ _ (Or.inr (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))]
                  exact hx_clean _ (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                have hi_ctrl : i < ctrlBase :=
                  Nat.lt_of_lt_of_le hi (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
                rw [hx0, Bool.false_xor, hFC_unch _ _ (Or.inl (by dsimp; rw [hchi]; exact hi_ctrl))]
                exact congrArg x (Fin.ext (by simp [hchi]))
              have hdW_zmod : (wordVal dW : ZMod (2 ^ (ks + 1))) =
                  if x ⟨probesBase + pIdx, by omega⟩ then
                    if r = 0 then -(jFn (pIdx / K) : ZMod (2 ^ (ks + 1)))
                    else ((x ⟨r - 1, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat : ZMod (2 ^ (ks + 1)))
                  else 0 := by
                have hs_decomp : s.val = pIdx * (u + 1) + r := (Nat.div_add_mod' s.val (u + 1)).symm
                by_cases hr0 : r = 0
                · -- Row `r = 0`: `fTof` does NOT touch `dBase s + j`; `fC0` sets bit `j` to `probe && (negModPow2 (jFn (pIdx/K)) ks).testBit j`!
                  have hdW_eq (j : Fin (ks + 1)) :
                      dW j = (x ⟨probesBase + pIdx, by omega⟩ && (negModPow2 (jFn (pIdx / K)) ks).testBit j.val) := by
                    dsimp [dW, w0]
                    have hnoTof : ¬ ∃ g : Fin (M * K * u), tT g.val = dBase s.val + j.val := by
                      rintro ⟨g, heq⟩; have dg := hdivU g.isLt
                      have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; omega)
                      have hdiv_e : (dBase s.val + j.val - shiftBase) / K = s.val := by
                        dsimp [dBase]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm,
                          Nat.mul_add_div hKpos, Nat.div_eq_of_lt (j.isLt.trans_le hks_lt), Nat.add_zero]
                      have hdiv_t : (tT g.val - shiftBase) / K = (g.val / u) * (u + 1) + (g.val % u + 1) := by
                        dsimp [tT]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hKpos]
                      have hs_eq : (g.val / u) * (u + 1) + (g.val % u + 1) = s.val := by
                        rw [← hdiv_t, heq, hdiv_e]
                      have hmod_e : s.val % (u + 1) = g.val % u + 1 := by
                        rw [← hs_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                      have : r = g.val % u + 1 := hmod_e
                      omega
                    dsimp [fTof]; rw [dite_eq_right hnoTof]
                    have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; omega)
                    have hg_lt : pIdx * K + j.val < M * K * K :=
                      hgrid_lt hpIdx_lt (Nat.lt_of_lt_of_le j.isLt hks_lt)
                    have hdiv_g : (pIdx * K + j.val) / K = pIdx := by
                      rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (j.isLt.trans_le hks_lt), Nat.add_zero]
                    have hmod_g : (pIdx * K + j.val) % K = j.val := by
                      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (j.isLt.trans_le hks_lt)]
                    have hbase0 : fFX (fFC x) ⟨dBase s.val + j.val, by have := hbank_dB s.val s.isLt; omega⟩ = false := by
                      have hd_ge_sh : shiftBase ≤ dBase s.val + j.val := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
                      have hd_ge_xc : xCopyBase ≤ dBase s.val + j.val := le_trans (Nat.le_add_right _ _) hd_ge_sh
                      have hd_ge_ctrl : ctrlBase ≤ dBase s.val + j.val := le_trans hord_ctrl_sh hd_ge_sh
                      rw [hFX_unch _ _ (Or.inr hd_ge_sh), hFC_unch _ _ (Or.inr hd_ge_xc)]
                      exact hx_clean _ hd_ge_ctrl
                    have hc0_eq : c0Tgt (pIdx * K + j.val) = dBase s.val + j.val := by
                      have hs0 : pIdx * (u + 1) = s.val := by omega
                      dsimp [c0Tgt, dBase]; rw [hdiv_g, hmod_g, hs0]
                    have hc0_act : c0Act (pIdx * K + j.val) = (negModPow2 (jFn (pIdx / K)) ks).testBit j.val := by
                      dsimp only [c0Act]; rw [hdiv_g, hmod_g]
                      have hj_le : j.val ≤ pIdx % K := Nat.le_of_lt_succ j.isLt
                      rw [decide_eq_true hj_le, Bool.true_and]
                    by_cases hbit : (negModPow2 (jFn (pIdx / K)) ks).testBit j.val = true
                    · have hexC : ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = dBase s.val + j.val :=
                        ⟨⟨pIdx * K + j.val, hg_lt⟩, hc0_act.trans hbit, hc0_eq⟩
                      have hchC : hexC.choose.val / K = pIdx ∧ hexC.choose.val % K = j.val := by
                        have dg := hdivK hexC.choose.isLt
                        have heq := hexC.choose_spec.2
                        dsimp [c0Tgt, dBase] at heq
                        obtain ⟨hdiv1, hm_eq⟩ := hgrid_inj dg.2 (Nat.lt_of_lt_of_le j.isLt hks_lt)
                          (show (hexC.choose.val / K * (u + 1)) * K + hexC.choose.val % K = s.val * K + j.val by omega)
                        have hp_eq : hexC.choose.val / K = pIdx := by
                          have hs0 : pIdx * (u + 1) = s.val := by omega
                          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos u) (hdiv1.trans hs0.symm)
                        exact ⟨hp_eq, hm_eq⟩
                      dsimp only [fC0]; rw [dite_eq_left hexC, hbase0, Bool.false_xor, hbit, Bool.and_true]
                      have hlt_ctrl : ctrlBase + pIdx * (u + K) + (u + j.val) < xCopyBase :=
                        hlt_ctrl_xc hpIdx_lt (Nat.add_lt_add_left (Nat.lt_of_lt_of_le j.isLt hks_lt) u)
                      have hctrl_idx : (⟨c0Ctrl hexC.choose.val, by
                          dsimp [c0Ctrl]; rw [hchC.1, hchC.2]
                          exact Nat.lt_of_lt_of_le hlt_ctrl (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ : Fin W) =
                          ⟨ctrlBase + pIdx * (u + K) + (u + j.val),
                            Nat.lt_of_lt_of_le hlt_ctrl (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ :=
                        Fin.ext (by dsimp [c0Ctrl]; rw [hchC.1, hchC.2])
                      rw [hctrl_idx, hFX_unch _ _ (Or.inl hlt_ctrl),
                        hctrl_val (u + j.val) (Nat.add_lt_add_left (Nat.lt_of_lt_of_le j.isLt hks_lt) u)]
                    · have hbitF : (negModPow2 (jFn (pIdx / K)) ks).testBit j.val = false := by
                        cases h : (negModPow2 (jFn (pIdx / K)) ks).testBit j.val
                        · rfl
                        · exact (hbit h).elim
                      have hnoC : ¬ ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = dBase s.val + j.val := by
                        rintro ⟨g, hga, heq⟩; have dg := hdivK g.isLt
                        dsimp [c0Tgt, dBase] at heq
                        obtain ⟨hdiv1, hm_eq⟩ := hgrid_inj dg.2 (Nat.lt_of_lt_of_le j.isLt hks_lt)
                          (show (g.val / K * (u + 1)) * K + g.val % K = s.val * K + j.val by omega)
                        have hp_eq : g.val / K = pIdx := by
                          have hs0 : pIdx * (u + 1) = s.val := by omega
                          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos u) (hdiv1.trans hs0.symm)
                        have hg_eq : g.val = pIdx * K + j.val := by
                          rw [← Nat.div_add_mod g.val K, hp_eq, hm_eq, Nat.mul_comm]
                        rw [hg_eq, hc0_act, hbitF] at hga; cases hga
                      dsimp only [fC0]; rw [dite_eq_right hnoC, hbase0, hbitF, Bool.and_false]
                  rw [ite_eq_left hr0]
                  cases hpr : x ⟨probesBase + pIdx, by omega⟩
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hd0 : dW = fun _ => false := funext fun j => by rw [hdW_eq j, hpr, Bool.false_and]
                    rw [hd0]; simp [wordVal]
                  · simp only [↓reduceIte]
                    have hd1 : dW = fun j => (negModPow2 (jFn (pIdx / K)) ks).testBit j.val :=
                      funext fun j => by rw [hdW_eq j, hpr, Bool.true_and]
                    rw [hd1, wordVal_of_testBit, Nat.mod_eq_of_lt (negModPow2_lt _ _), negModPow2_zmod]
                · -- Row `r > 0`: `i = r - 1 < u`; `fC0` does NOT touch `dBase s + j`; `fTof` sets bit `0` to `probe && x i` and bits `> 0` stay `0`!
                  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
                  have hi_lt : r - 1 < u := by omega
                  have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; omega)
                  have hnoC (j : Fin (ks + 1)) : ¬ ∃ g : Fin (M * K * K), c0Act g.val = true ∧ c0Tgt g.val = dBase s.val + j.val := by
                    rintro ⟨g, _, heq⟩; have dg := hdivK g.isLt
                    dsimp [c0Tgt, dBase] at heq
                    obtain ⟨h1, _⟩ := hgrid_inj dg.2 (Nat.lt_of_lt_of_le j.isLt hks_lt)
                      (show (g.val / K * (u + 1)) * K + g.val % K = s.val * K + j.val by omega)
                    have hmod := congrArg (· % (u + 1)) h1
                    rw [Nat.mul_mod_left] at hmod
                    exact hr0 hmod.symm
                  have hdW_bit (j : Fin (ks + 1)) :
                      dW j = if j.val = 0 then (x ⟨probesBase + pIdx, by omega⟩ && x ⟨r - 1, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩) else false := by
                    have hbase0 : fC0 (fFX (fFC x)) ⟨dBase s.val + j.val, by have := hbank_dB s.val s.isLt; omega⟩ = false := by
                      have hd_ge_sh : shiftBase ≤ dBase s.val + j.val := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
                      have hd_ge_xc : xCopyBase ≤ dBase s.val + j.val := le_trans (Nat.le_add_right _ _) hd_ge_sh
                      have hd_ge_ctrl : ctrlBase ≤ dBase s.val + j.val := le_trans hord_ctrl_sh hd_ge_sh
                      dsimp only [fC0]; rw [dite_eq_right (hnoC j),
                        hFX_unch _ _ (Or.inr hd_ge_sh), hFC_unch _ _ (Or.inr hd_ge_xc)]
                      exact hx_clean _ hd_ge_ctrl
                    by_cases hj0 : j.val = 0
                    · rw [ite_eq_left hj0]
                      have hg_lt : pIdx * u + (r - 1) < M * K * u := hgrid_lt hpIdx_lt hi_lt
                      have hupos : 0 < u := by omega
                      have hdiv_g : (pIdx * u + (r - 1)) / u = pIdx := by
                        rw [Nat.mul_comm, Nat.mul_add_div hupos, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
                      have hmod_g : (pIdx * u + (r - 1)) % u = r - 1 := by
                        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
                      have ht_eq : tT (pIdx * u + (r - 1)) = dBase s.val + j.val := by
                        have hs1 : pIdx * (u + 1) + (r - 1 + 1) = s.val := by omega
                        dsimp [tT, dBase]; rw [hdiv_g, hmod_g, hs1, hj0, Nat.add_zero]
                      have hexT : ∃ g : Fin (M * K * u), tT g.val = dBase s.val + j.val :=
                        ⟨⟨pIdx * u + (r - 1), hg_lt⟩, ht_eq⟩
                      have hchT : hexT.choose.val / u = pIdx ∧ hexT.choose.val % u = r - 1 := by
                        have dg := hdivU hexT.choose.isLt
                        have heq := hexT.choose_spec
                        dsimp [tT, dBase] at heq
                        have hs_eq : (hexT.choose.val / u) * (u + 1) + (hexT.choose.val % u + 1) = s.val :=
                          Nat.eq_of_mul_eq_mul_right hKpos (by omega)
                        obtain ⟨hd_eq, hm_eq⟩ := hgrid_inj (Nat.succ_lt_succ dg.2) hr_lt (hs_eq.trans hs_decomp)
                        exact ⟨hd_eq, by omega⟩
                      dsimp only [dW, w0, fTof]
                      rw [dite_eq_left hexT, hbase0, Bool.false_xor]
                      have hlt_A : ctrlBase + pIdx * (u + K) + (r - 1) < xCopyBase :=
                        hlt_ctrl_xc hpIdx_lt (Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _))
                      have hlt_B : xCopyBase + (r - 1) * (M * K) + pIdx < shiftBase :=
                        hlt_xc_sh hi_lt hpIdx_lt
                      have hA_idx : (⟨tA hexT.choose.val, by
                          dsimp [tA]; rw [hchT.1, hchT.2]
                          exact Nat.lt_of_lt_of_le hlt_A (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ : Fin W) =
                          ⟨ctrlBase + pIdx * (u + K) + (r - 1),
                            Nat.lt_of_lt_of_le hlt_A (le_trans hord_xc_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ :=
                        Fin.ext (by dsimp [tA]; rw [hchT.1, hchT.2])
                      have hB_idx : (⟨tB hexT.choose.val, by
                          dsimp [tB]; rw [hchT.1, hchT.2]
                          exact Nat.lt_of_lt_of_le hlt_B (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ : Fin W) =
                          ⟨xCopyBase + (r - 1) * (M * K) + pIdx,
                            Nat.lt_of_lt_of_le hlt_B (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ :=
                        Fin.ext (by dsimp [tB]; rw [hchT.1, hchT.2])
                      rw [hA_idx, hB_idx,
                        hC0_unch _ _ (Or.inl (Nat.lt_of_lt_of_le hlt_A (Nat.le_add_right _ _))),
                        hFX_unch _ _ (Or.inl hlt_A),
                        hctrl_val (r - 1) (Nat.lt_of_lt_of_le hi_lt (Nat.le_add_right _ _)),
                        hC0_unch _ _ (Or.inl hlt_B),
                        hxCopy_val (r - 1) hi_lt]
                    · rw [ite_eq_right hj0]
                      have hnoT : ¬ ∃ g : Fin (M * K * u), tT g.val = dBase s.val + j.val := by
                        rintro ⟨g, heq⟩; dsimp [tT, dBase] at heq
                        have hmod := congrArg (· % K) (show ((g.val / u) * (u + 1) + (g.val % u + 1)) * K = s.val * K + j.val by omega)
                        rw [Nat.mul_mod_left, Nat.mul_comm s.val K, Nat.mul_add_mod,
                          Nat.mod_eq_of_lt (j.isLt.trans_le hks_lt)] at hmod
                        exact hj0 hmod.symm
                      dsimp only [dW, w0, fTof]; rw [dite_eq_right hnoT, hbase0]
                  rw [ite_eq_right hr0]
                  have hval_dW : wordVal dW =
                      (x ⟨probesBase + pIdx, by omega⟩ && x ⟨r - 1, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩).toNat := by
                    unfold wordVal
                    rw [Finset.sum_eq_single (0 : Fin (ks + 1))]
                    · simp [hdW_bit 0]
                    · intro j _ hne; have hjne : j.val ≠ 0 := fun h => hne (Fin.ext h)
                      simp [hdW_bit j, hjne]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  rw [hval_dW]
                  cases x ⟨probesBase + pIdx, by omega⟩ <;> simp
              exact congrArg (fun z : ZMod (2 ^ (ks + 1)) => z.val.testBit b.val) (by rw [hdW_zmod])
            · dsimp only [fB, modPow2BankAddInv, ctrlShift]
              rw [dite_eq_right hT, dite_eq_right hT]
              -- `q < ctrlBase` and NOT in active coset bits: `w0 q = x q`!
              dsimp only [w0]
              rw [hTof_unch _ q (Or.inl hq_sh), hC0_unch _ q (Or.inl hq_sh),
                hFX_unch _ q (Or.inl hq_xc), hFC_unch _ q (Or.inl hq_lt)])
      · -- Dirty case on `[ctrlBase, W)`: both `fPre (fB w0)` and `ctrlShift x` preserve the dirty bit!
        have hex : ∃ q : Fin W, ctrlBase ≤ q.val ∧ x q ≠ false := by
          by_contra hall
          exact hx_clean (fun q hq => by by_contra hne; exact hall ⟨q, hq, hne⟩)
        obtain ⟨q, hq_ge, hxq_ne⟩ := hex
        have hxq : x q = true := by cases h : x q; exact (hxq_ne h).elim; rfl
        have h1 : ψ1 (fPre (fB w0)) = 0 := by
          rw [hψ1_val, ite_eq_right]
          intro hall; have := hall q hq_ge; rw [hfinal_at_ge_ctrl q hq_ge, hxq] at this; cases this
        have h2 : ψ1 (ctrlShift x) = 0 := by
          rw [hψ1_val, ite_eq_right]
          intro hall
          have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val :=
            fun ⟨s, b, _, heq⟩ => Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (heq ▸ hq_ge)) (hlt_tgt_pr s.isLt b.isLt)
          have := hall q hq_ge; dsimp only [ctrlShift] at this; rw [dite_eq_right hno, hxq] at this; cases this
        rw [h1, h2]
    rw [hpMid_act]
    -- Step C: Apply final `pH` (`H` on `probes`) and factor into `∏ m, WeightProbe.block`!
    funext x
    rw [hpH_act, sweep_gateH_block (by omega) (ψ1 ∘ ctrlShift) x]
    by_cases hpc : probeClean x
    · dsimp [afterFwd]; rw [ite_eq_left hpc]
      obtain ⟨hctrl_x, hhi_x⟩ := hpc
      -- Re-index `Fin (M * K) → Bool` as `(Fin M × Fin K) → Bool` via `finProdFinEquiv`!
      let eProd : (Fin M × Fin K → Bool) ≃ (Fin (M * K) → Bool) :=
        Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)
      rw [← Equiv.sum_comp eProd]
      -- Simplify each summand `c : Fin M × Fin K → Bool`!
      have hterm (c : Fin M × Fin K → Bool) :
          (∏ j : Fin (M * K), Slots.scale *
              (if x ⟨probesBase + j.val, by omega⟩ && eProd c j then (-1 : ℂ) else 1)) *
          ψ1 (ctrlShift (fun q => if h : probesBase ≤ q.val ∧ q.val < probesBase + M * K then
              eProd c ⟨q.val - probesBase, by omega⟩ else x q)) =
          φ (Sum.elim (xView x) (yView x)) *
          ∏ mk : Fin M × Fin K,
            (Slots.scale * (if probeView x mk.1 mk.2 && c mk then (-1 : ℂ) else 1)) *
            (Slots.scale * SumCoset.signed (u + 1) mk.2.val
              (if c mk then (SumCoset.shift (WeightProbe.shifts mk.2.val (jFn mk.1.val) (xView x))).symm (cosetView x mk.1 mk.2)
               else cosetView x mk.1 mk.2)) := by
        let xC : Fin W → Bool := fun q =>
          if h : probesBase ≤ q.val ∧ q.val < probesBase + M * K then eProd c ⟨q.val - probesBase, by omega⟩ else x q
        have hctrl_c : ∀ q : Fin W, ctrlBase ≤ q.val → ctrlShift xC q = false := by
          intro q hq
          have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val :=
            fun ⟨s, b, _, heq⟩ => Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (heq ▸ hq)) (hlt_tgt_pr s.isLt b.isLt)
          dsimp only [ctrlShift, xC]; rw [dite_eq_right hno, dite_eq_right (fun h => Nat.not_lt.mpr hq h.2)]
          exact hctrl_x q hq
        have hxy_unch : Sum.elim (xView (ctrlShift xC)) (yView (ctrlShift xC)) = Sum.elim (xView x) (yView x) := by
          funext q
          rcases q with i | m
          · have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = i.val := by
              rintro ⟨s, b, _, heq⟩; dsimp [tgtBase] at heq; omega
            dsimp only [Sum.elim_inl, xView, ctrlShift, xC]; rw [dite_eq_right hno, dite_eq_right (by dsimp [probesBase]; omega)]
          · have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = u + m.val := by
              rintro ⟨s, b, _, heq⟩; dsimp [tgtBase] at heq; omega
            dsimp only [Sum.elim_inr, yView, ctrlShift, xC]; rw [dite_eq_right hno, dite_eq_right (by dsimp [probesBase]; omega)]
        -- Re-index the phase product over `Fin M × Fin K`
        have hphase_prod :
            (∏ j : Fin (M * K), Slots.scale * (if x ⟨probesBase + j.val, by omega⟩ && eProd c j then (-1 : ℂ) else 1)) =
            ∏ mk : Fin M × Fin K, Slots.scale * (if probeView x mk.1 mk.2 && c mk then (-1 : ℂ) else 1) := by
          rw [← Equiv.prod_comp finProdFinEquiv]
          apply Finset.prod_congr rfl; rintro ⟨m, k⟩ _
          have he : eProd c (finProdFinEquiv (m, k)) = c (m, k) := by simp [eProd]
          rw [he]
          dsimp only [probeView]
          apply congrArg (fun b => Slots.scale * (if b && c (m, k) then (-1 : ℂ) else 1))
          exact congrArg x (Fin.ext (by dsimp; rw [finProdFinEquiv_val]; omega))
        have hscale_prod : (Slots.scale : ℂ) ^ (M * K) = ∏ _ : Fin M × Fin K, (Slots.scale : ℂ) := by
          simp [Fintype.card_prod]
        -- Show the coset bank product on `ctrlShift xC` matches `∏ mk, SumCoset.signed ...`!
        have hcoset_prod :
            (∏ m : Fin M, cosetBankKet u (fun j : Fin (cosetBankWidth u) =>
              ctrlShift xC ⟨u + M + m.val * cosetBankWidth u + j.val, by
                have hlt := hgrid_lt m.isLt j.isLt
                have hle := weightBatchLogical_le_width u M W_add W_zt
                unfold weightBatchLogical at hle; omega⟩)) =
            ∏ mk : Fin M × Fin K, SumCoset.signed (u + 1) mk.2.val
              (if c mk then (SumCoset.shift (WeightProbe.shifts mk.2.val (jFn mk.1.val) (xView x))).symm (cosetView x mk.1 mk.2)
               else cosetView x mk.1 mk.2) := by
          rw [Fintype.prod_prod_type]
          apply Finset.prod_congr rfl; intro m _
          unfold cosetBankKet
          apply Finset.prod_congr rfl; intro k _
          unfold paddedSigned
          have hhi_ok : ∀ (r : Fin (u + 1)) (b : Fin K), k.val < b.val →
              ctrlShift xC ⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val, by
                have hlt := hgrid_lt m.isLt (cosetBankEquiv u ⟨k, r, b⟩).isLt
                have hle := weightBatchLogical_le_width u M W_add W_zt
                unfold weightBatchLogical at hle; omega⟩ = false := by
            intro r b hkb
            let sVal := (m.val * K + k.val) * (u + 1) + r.val
            have hs_lt : sVal < R := hgrid_lt (hgrid_lt m.isLt k.isLt) r.isLt
            have hidx : u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val = tgtBase sVal + b.val := by
              rw [cosetBankEquiv_val]; dsimp [cosetBankWidth, tgtBase, sVal, K]; ring
            have hks_eq : kFn sVal = k.val := by
              dsimp [kFn, sVal]
              rw [Nat.mul_comm (m.val * K + k.val) (u + 1), Nat.mul_add_div (Nat.succ_pos u),
                Nat.div_eq_of_lt r.isLt, Nat.add_zero, Nat.mul_comm m.val K, Nat.mul_add_mod,
                Nat.mod_eq_of_lt k.isLt]
            have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase sVal + b.val := by
              rintro ⟨s', b', hle, heq⟩
              have hs' : s'.val = sVal := by
                by_contra hne
                exact (hbank_site_disj s'.val sVal s'.isLt hs_lt hne b'.val b'.isLt b.val b.isLt).2.2.2 heq
              rw [hs'] at hle heq; omega
            have hfin : (⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val, by
                rw [hidx]; have := hbank_tB sVal hs_lt; omega⟩ : Fin W) =
                ⟨tgtBase sVal + b.val, by have := hbank_tB sVal hs_lt; omega⟩ := Fin.ext hidx
            rw [hfin]; dsimp only [ctrlShift]; rw [dite_eq_right hno]
            dsimp only [xC]; rw [dite_eq_right (fun h => Nat.not_lt.mpr h.1 (hlt_tgt_pr hs_lt b.isLt))]
            exact hhi_x ⟨sVal, hs_lt⟩ b (by rw [hks_eq]; exact hkb)
          rw [ite_eq_left hhi_ok]
          apply congrArg (SumCoset.signed (u + 1) k.val)
          funext ⟨r, b⟩
          let sVal := (m.val * K + k.val) * (u + 1) + r.val
          have hs_lt : sVal < R := hgrid_lt (hgrid_lt m.isLt k.isLt) r.isLt
          have hdiv_s : sVal / (u + 1) = m.val * K + k.val := by
            dsimp [sVal]; rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos u), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
          have hmod_s : sVal % (u + 1) = r.val := by
            dsimp [sVal]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          have hKpos : 0 < K := Nat.pos_of_ne_zero (by intro h0; have := k.isLt; omega)
          have hdiv_p : (m.val * K + k.val) / K = m.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
          have hks_eq : kFn sVal = k.val := by
            dsimp [kFn]; rw [hdiv_s, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
          have hidx : u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, ⟨b.val, by omega⟩⟩).val =
              tgtBase sVal + b.val := by
            rw [cosetBankEquiv_val]; dsimp [cosetBankWidth, tgtBase, sVal, K]; ring
          have hfin : (⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, ⟨b.val, by omega⟩⟩).val, by
              rw [hidx]; have := hbank_tB sVal hs_lt; omega⟩ : Fin W) =
              ⟨tgtBase sVal + b.val, by have := hbank_tB sVal hs_lt; omega⟩ := Fin.ext hidx
          change ctrlShift xC ⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, ⟨b.val, by omega⟩⟩).val, by
              rw [hidx]; have := hbank_tB sVal hs_lt; omega⟩ = _
          rw [hfin]
          rw [hctrlShift_at xC ⟨sVal, hs_lt⟩ ⟨b.val, Nat.lt_of_lt_of_le b.isLt k.isLt⟩
            (by dsimp; rw [hks_eq]; omega) _ rfl]
          -- Evaluate `xC` at probe `probesBase + (m*K + k)` → `c (m, k)`!
          have hxC_probe : xC ⟨probesBase + sVal / (u + 1), by have := (hdivU1 hs_lt).1; omega⟩ = c (m, k) := by
            have h1 : probesBase ≤ probesBase + sVal / (u + 1) ∧ probesBase + sVal / (u + 1) < probesBase + M * K := by
              have := (hdivU1 hs_lt).1; omega
            dsimp only [xC]; rw [dite_eq_left h1]
            have hsub : (⟨probesBase + sVal / (u + 1) - probesBase, by omega⟩ : Fin (M * K)) = finProdFinEquiv (m, k) :=
              Fin.ext (by dsimp only [K]; rw [finProdFinEquiv_val, Nat.add_sub_cancel_left, hdiv_s])
            rw [hsub]; change ((Equiv.refl Bool) (c (finProdFinEquiv.symm (finProdFinEquiv (m, k))))) = c (m, k)
            rw [Equiv.symm_apply_apply]; rfl
          -- Evaluate `xC` on `tgtBase sVal + j` → `cosetView x m k (r, j)`!
          have hxC_t (j : Fin (k.val + 1)) :
              xC ⟨tgtBase sVal + j.val, by have := hbank_tB sVal hs_lt; omega⟩ = cosetView x m k (r, j) := by
            dsimp only [xC, cosetView]
            rw [dite_eq_right (fun h => Nat.not_lt.mpr h.1 (hlt_tgt_pr hs_lt (Nat.lt_of_lt_of_le j.isLt k.isLt)))]
          rw [hxC_probe]
          dsimp only
          have hcast_bit : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂)
              (f₁ : Fin (n₁ + 1) → Bool) (f₂ : Fin (n₂ + 1) → Bool)
              (_ : ∀ j : Fin (n₁ + 1), f₁ j = f₂ ⟨j.val, by omega⟩)
              (d : ℤ) (bv : ℕ),
              (((wordVal f₁ : ℕ) : ZMod (2 ^ (n₁ + 1))) - (d : ZMod (2 ^ (n₁ + 1)))).val.testBit bv =
              (((wordVal f₂ : ℕ) : ZMod (2 ^ (n₂ + 1))) - (d : ZMod (2 ^ (n₂ + 1)))).val.testBit bv := by
            rintro n₁ n₂ rfl f₁ f₂ hf d bv
            have : f₁ = f₂ := funext hf; subst this; rfl
          let dInt : ℤ :=
            if c (m, k) = true then
              if sVal % (u + 1) = 0 then -(jFn (sVal / (u + 1) / K) : ℤ)
              else ((xC ⟨sVal % (u + 1) - 1, by have := (hdivU1 hs_lt).2; omega⟩).toNat : ℤ)
            else 0
          have hd_cast :
              (if c (m, k) = true then
                if sVal % (u + 1) = 0 then -(jFn (sVal / (u + 1) / K) : ZMod (2 ^ (kFn sVal + 1)))
                else ((xC ⟨sVal % (u + 1) - 1, by have := (hdivU1 hs_lt).2; omega⟩).toNat : ZMod (2 ^ (kFn sVal + 1)))
               else 0) = (dInt : ZMod (2 ^ (kFn sVal + 1))) := by
            dsimp only [dInt]; split_ifs <;> simp
          rw [hd_cast, hcast_bit hks_eq _ (fun j => cosetView x m k (r, j))
            (fun j => hxC_t ⟨j.val, by omega⟩) dInt b.val]
          dsimp only [dInt]
          cases hc_val : c (m, k)
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, sub_zero, ZMod.val_natCast,
              Nat.mod_eq_of_lt (wordVal_lt _), wordVal_testBit]
          · simp only [↓reduceIte]
            rw [sumCoset_shift_symm_coord]
            apply congrArg (fun z : ZMod (2 ^ (k.val + 1)) => z.val.testBit b.val)
            apply congrArg ((wordVal (fun j : Fin (k.val + 1) => cosetView x m k (r, j)) : ZMod (2 ^ (k.val + 1))) - ·)
            by_cases hr0 : r = 0
            · have hs0 : sVal % (u + 1) = 0 := by rw [hmod_s, hr0]; rfl
              have hsh : WeightProbe.shifts k.val (jFn m.val) (xView x) r =
                  -(jFn m.val : ZMod (2 ^ (k.val + 1))) := by rw [hr0]; simp [WeightProbe.shifts]
              rw [hsh]; simp [hs0, hdiv_s, hdiv_p]
            · have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
              let i : Fin u := ⟨r.val - 1, by omega⟩
              have hr_eq : r = i.succ := Fin.ext (by dsimp [i]; omega)
              have hrp : sVal % (u + 1) ≠ 0 := by rw [hmod_s]; omega
              have hsh : WeightProbe.shifts k.val (jFn m.val) (xView x) r =
                  ((xView x i).toNat : ZMod (2 ^ (k.val + 1))) := by
                rw [hr_eq]; simp [WeightProbe.shifts]
              rw [hsh]
              simp only [hrp, ↓reduceIte, Int.cast_natCast]
              have hfin_i : (⟨sVal % (u + 1) - 1, by have := (hdivU1 hs_lt).2; omega⟩ : Fin W) =
                  ⟨i.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩ :=
                Fin.ext (by dsimp [i]; rw [hmod_s])
              have hxC_i : xC ⟨i.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩ = xView x i := by
                dsimp [xC, xView]; rw [dite_eq_right (by omega)]
              rw [hfin_i, hxC_i]
        -- Combine all factors!
        change (∏ j : Fin (M * K), _) * ψ1 (ctrlShift xC) = _
        rw [hψ1_val (ctrlShift xC), ite_eq_left hctrl_c, hxy_unch, hphase_prod, hscale_prod, hcoset_prod]
        rw [show (∏ mk : Fin M × Fin K, Slots.scale * (if probeView x mk.1 mk.2 && c mk then (-1 : ℂ) else 1)) *
            ((∏ _ : Fin M × Fin K, (Slots.scale : ℂ)) * φ (Sum.elim (xView x) (yView x)) *
             ∏ mk : Fin M × Fin K, SumCoset.signed (u + 1) mk.2.val
               (if c mk then (SumCoset.shift (WeightProbe.shifts mk.2.val (jFn mk.1.val) (xView x))).symm (cosetView x mk.1 mk.2)
                else cosetView x mk.1 mk.2)) =
            φ (Sum.elim (xView x) (yView x)) *
              ((∏ mk : Fin M × Fin K, Slots.scale * (if probeView x mk.1 mk.2 && c mk then (-1 : ℂ) else 1)) *
               ((∏ _ : Fin M × Fin K, (Slots.scale : ℂ)) *
                ∏ mk : Fin M × Fin K, SumCoset.signed (u + 1) mk.2.val
                  (if c mk then (SumCoset.shift (WeightProbe.shifts mk.2.val (jFn mk.1.val) (xView x))).symm (cosetView x mk.1 mk.2)
                   else cosetView x mk.1 mk.2))) by ring]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl (fun c _ => hterm c), ← Finset.mul_sum]
      apply congrArg (φ (Sum.elim (xView x) (yView x)) * ·)
      -- Apply `Fintype.prod_sum` (sum of product = product of sums over `Bool`)!
      rw [← Fintype.prod_sum (fun (mk : Fin M × Fin K) (b : Bool) =>
        (Slots.scale * (if probeView x mk.1 mk.2 && b then (-1 : ℂ) else 1)) *
        (Slots.scale * SumCoset.signed (u + 1) mk.2.val
          (if b then (SumCoset.shift (WeightProbe.shifts mk.2.val (jFn mk.1.val) (xView x))).symm (cosetView x mk.1 mk.2)
           else cosetView x mk.1 mk.2)))]
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro m _
      unfold WeightProbe.block
      apply Finset.prod_congr rfl; intro k _
      unfold WeightProbe.amplitude Slots.H Slots.phase
      simp only [Fintype.sum_bool]
      cases probeView x m k <;> simp <;> ring
    · -- Dirty case (`¬ probeClean x`): EVERY summand is `0`!
      dsimp [afterFwd]; rw [ite_eq_right hpc]
      apply Finset.sum_eq_zero; intro c _
      let xC : Fin W → Bool := fun q => if h : probesBase ≤ q.val ∧ q.val < probesBase + M * K then c ⟨q.val - probesBase, by omega⟩ else x q
      have h0 : ψ1 (ctrlShift xC) = 0 := by
        by_cases h1 : ∀ q : Fin W, ctrlBase ≤ q.val → x q = false
        · have hex : ∃ (s : Fin R) (b : Fin K), kFn s.val < b.val ∧ x ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ ≠ false := by
            by_contra hall
            exact hpc ⟨h1, fun s b hbk => by
              by_contra hne; exact hall ⟨s, b, hbk, hne⟩⟩
          obtain ⟨s, b, hbk, hne⟩ := hex
          have hxb : x ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ = true := by
            cases h : x ⟨tgtBase s.val + b.val, _⟩; exact (hne h).elim; rfl
          -- Upper coset bit `b > kFn s` is untouched by `xC` and `ctrlShift`, so `cosetBankKet u` vanishes!
          rw [hψ1_val (ctrlShift xC)]
          by_cases hcc : ∀ q : Fin W, ctrlBase ≤ q.val → ctrlShift xC q = false
          · rw [ite_eq_left hcc]
            have hs1 := hdivU1 s.isLt; have hp1 := hdivMK hs1.1
            let m : Fin M := ⟨(s.val / (u + 1)) / K, hp1.1⟩
            let k : Fin K := ⟨(s.val / (u + 1)) % K, hp1.2⟩
            let r : Fin (u + 1) := ⟨s.val % (u + 1), hs1.2⟩
            have hcos0 : cosetBankKet u (fun j : Fin (cosetBankWidth u) =>
                ctrlShift xC ⟨u + M + m.val * cosetBankWidth u + j.val, by
                  have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this
                  have hm := Nat.mul_le_mul_right (cosetBankWidth u) m.isLt
                  rw [Nat.succ_mul] at hm; have := j.isLt; omega⟩) = 0 := by
              unfold cosetBankKet
              apply Finset.prod_eq_zero (Finset.mem_univ k)
              unfold paddedSigned; rw [ite_eq_right]; intro hall
              have hidx : u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val = tgtBase s.val + b.val := by
                have h1' : m.val * K + k.val = s.val / (u + 1) := by dsimp [m, k]; rw [Nat.mul_comm, Nat.div_add_mod]
                have h2' : (m.val * K + k.val) * (u + 1) + r.val = s.val := by rw [h1']; dsimp [r]; rw [Nat.mul_comm, Nat.div_add_mod]
                have h3' : m.val * cosetBankWidth u + (k.val * (u + 1) + r.val) * K = s.val * K := by rw [← h2']; dsimp [cosetBankWidth]; ring
                rw [cosetBankEquiv_val]
                change u + M + m.val * cosetBankWidth u + ((k.val * (u + 1) + r.val) * K + b.val) = u + M + s.val * K + b.val
                omega
              have hno : ¬ ∃ (s' : Fin R) (b' : Fin K), b'.val ≤ kFn s'.val ∧ tgtBase s'.val + b'.val = tgtBase s.val + b.val := by
                rintro ⟨s', b', hle, heq⟩
                have hs' : s' = s := by
                  by_contra hne'
                  exact (hbank_site_disj s'.val s.val s'.isLt s.isLt (fun e => hne' (Fin.ext e)) b'.val b'.isLt b.val b.isLt).2.2.2 heq
                subst hs'; omega
              have hfalse := hall r b (by dsimp [k, kFn] at hbk ⊢; exact hbk)
              dsimp only at hfalse
              have hfin : (⟨u + M + m.val * cosetBankWidth u + (cosetBankEquiv u ⟨k, r, b⟩).val, by
                  rw [hidx]; have := hbank_tB s.val s.isLt; omega⟩ : Fin W) =
                  ⟨tgtBase s.val + b.val, by have := hbank_tB s.val s.isLt; omega⟩ := Fin.ext hidx
              rw [hfin] at hfalse
              dsimp [ctrlShift, xC] at hfalse
              rw [dite_eq_right hno, dite_eq_right (by have hsm := Nat.mul_le_mul_right K s.isLt; rw [Nat.succ_mul] at hsm; dsimp [tgtBase]; omega), hxb] at hfalse
              cases hfalse
            rw [Finset.prod_eq_zero (Finset.mem_univ m) hcos0, mul_zero]
          · rw [ite_eq_right hcc]
        · have hex1 : ∃ q : Fin W, ctrlBase ≤ q.val ∧ x q ≠ false := by
            by_contra hall
            exact h1 (fun q hq => by by_contra hne; exact hall ⟨q, hq, hne⟩)
          obtain ⟨q, hq_ge, hne⟩ := hex1
          have hxq : x q = true := by cases h : x q; exact (hne h).elim; rfl
          rw [hψ1_val (ctrlShift xC), ite_eq_right]
          intro hall
          have hno : ¬ ∃ (s : Fin R) (b : Fin K), b.val ≤ kFn s.val ∧ tgtBase s.val + b.val = q.val :=
            fun ⟨s, b, _, heq⟩ => Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) (heq ▸ hq_ge)) (hlt_tgt_pr s.isLt b.isLt)
          have hfalse := hall q hq_ge
          dsimp [ctrlShift, xC] at hfalse
          rw [dite_eq_right hno, dite_eq_right (by dsimp [ctrlBase] at hq_ge; omega), hxq] at hfalse
          cases hfalse
      change (∏ j : Fin (M * K), _) * ψ1 (ctrlShift xC) = 0
      rw [h0, mul_zero]
  -- FINALLY: compose `p = pFwd ++ (pRepZT ++ pRev)`!
  simp only [p, run_append]
  rw [hFwd_exact ψ]
  -- Apply `pRepZT` to `afterFwd ψ`!
  have hZT_clean : ∀ x : Fin W → Bool,
      (∃ (m : Fin M) (j : Fin W_zt), K + 1 ≤ j.val ∧ x (eZT m j) = true) → afterFwd ψ x = 0 := by
    intro x ⟨m, j, hj, hxt⟩
    dsimp [afterFwd]; rw [ite_eq_right]
    intro hpc
    have hge : ctrlBase ≤ (eZT m j).val := by
      rw [heZT_val]; unfold addrZT
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp [ztScratchBase, bankScratchBase, shiftBase, xCopyBase]; omega
    have := hpc.1 (eZT m j) hge; rw [hxt] at this; cases this
  rw [run_repProgram_cleanPrefix_perm fitsZT eZT heZT_disj pZT (zeroTestWord K) hZT_act (afterFwd ψ) hZT_clean]
  -- Show `(afterFwd ψ) ∘ repPlacedInvolutive fitsZT eZT (zeroTestWord K) = afterFwd (ψ ∘ weightBatchXor jFn)`!
  have hmid_eq : (afterFwd ψ) ∘ repPlacedInvolutive fitsZT eZT (zeroTestWord K) =
      afterFwd (ψ ∘ weightBatchXor jFn) := by
    let fZT := repPlacedInvolutive fitsZT eZT (zeroTestWord K)
    have hfZT_at_y (x : Fin W → Bool) (m : Fin M) :
        fZT x ⟨u + m.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩ =
          xor (yView x m) (decide (∀ k : Fin K, probeView x m k = false)) := by
      have he : eZT m ⟨K, by omega⟩ = ⟨u + m.val, by have := weightBatchLogical_le_width u M W_add W_zt; unfold weightBatchLogical at this; omega⟩ :=
        Fin.ext (by rw [heZT_val]; unfold addrZT; rw [ite_eq_right (Nat.lt_irrefl K), ite_eq_left rfl])
      conv_lhs => rw [← he]
      dsimp only [fZT]
      rw [repPlacedInvolutive_at_data fitsZT eZT heZT_disj (zeroTestWord K) x m ⟨K, by omega⟩]
      simp only [zeroTestWord, Function.update_self, he]
      apply congrArg (xor (yView x m)); apply decide_eq_decide.mpr
      refine forall_congr' fun k => ?_
      have hek : eZT m ⟨k.val, by omega⟩ = ⟨probesBase + m.val * K + k.val, by
          rw [Nat.add_assoc]
          exact Nat.lt_of_lt_of_le (hlt_pr_ctrl (hgrid_lt m.isLt k.isLt))
            (le_trans hord_ctrl_bs (le_trans (Nat.le_add_right _ _) hbs_le_W))⟩ :=
        Fin.ext (by rw [heZT_val]; unfold addrZT; rw [ite_eq_left k.isLt])
      rw [hek]
    have hfZT_outside_y (x : Fin W → Bool) (q : Fin W) (hq : q.val < u ∨ u + M ≤ q.val) :
        fZT x q = x q := by
      by_cases hex : ∃ (m : Fin M) (i : Fin (K + 1)), eZT m ⟨i.val, i.isLt.trans_le fitsZT⟩ = q
      · obtain ⟨m, i, rfl⟩ := hex
        dsimp only [fZT]
        rw [repPlacedInvolutive_at_data fitsZT eZT heZT_disj (zeroTestWord K) x m i]
        have hi : i.val < K := by
          by_contra hge
          have heq : i.val = K := by omega
          have hval : (eZT m ⟨i.val, i.isLt.trans_le fitsZT⟩).val = u + m.val := by
            rw [heZT_val]; unfold addrZT; rw [ite_eq_right (by omega), ite_eq_left heq]
          have := m.isLt; omega
        simp only [zeroTestWord]
        exact Function.update_of_ne (fun h => Nat.ne_of_lt hi (congrArg Fin.val h)) _ _
      · exact repPlacedInvolutive_outside fitsZT eZT (zeroTestWord K) x q (fun m i h => hex ⟨m, i, h⟩)
    funext x; dsimp only [Function.comp_apply, afterFwd]
    have hpc_iff : probeClean (fZT x) ↔ probeClean x := by
      unfold probeClean
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun q hq => by rw [← hfZT_outside_y x q (Or.inr (by dsimp [ctrlBase, probesBase] at hq; omega))]; exact h1 q hq,
          fun s b hbk => by rw [← hfZT_outside_y x _ (Or.inr (by dsimp [tgtBase]; omega))]; exact h2 s b hbk⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun q hq => by rw [hfZT_outside_y x q (Or.inr (by dsimp [ctrlBase, probesBase] at hq; omega))]; exact h1 q hq,
          fun s b hbk => by rw [hfZT_outside_y x _ (Or.inr (by dsimp [tgtBase]; omega))]; exact h2 s b hbk⟩
    by_cases hpc : probeClean x
    · rw [ite_eq_left (hpc_iff.mpr hpc), ite_eq_left hpc]
      have hx_eq : xView (fZT x) = xView x := funext fun i => hfZT_outside_y x _ (Or.inl i.isLt)
      have hpr_eq (m : Fin M) : probeView (fZT x) m = probeView x m :=
        funext fun k => hfZT_outside_y x _ (Or.inr (by dsimp [probesBase]; omega))
      have hcos_eq (m : Fin M) : cosetView (fZT x) m = cosetView x m :=
        funext fun k => funext fun rb => hfZT_outside_y x _ (Or.inr (by dsimp; omega))
      have hy_eq : yView (fZT x) = fun m => xor (yView x m) (decide (∀ k, probeView x m k = false)) :=
        funext fun m => hfZT_at_y x m
      change ψ (Sum.elim (xView (fZT x)) (yView (fZT x))) *
          ∏ m : Fin M, WeightProbe.block (jFn m.val) (xView (fZT x)) (probeView (fZT x) m) (cosetView (fZT x) m) = _
      rw [hx_eq, hy_eq]
      simp_rw [hpr_eq, hcos_eq]
      have hbatch := batch_xor_on_support jFn hjB (fun a b => ψ (Sum.elim a b))
        (xView x) (yView x) (probeView x) (cosetView x)
      rw [hbatch]
      apply congrArg (· * ∏ m : Fin M, WeightProbe.block (jFn m.val) (xView x) (probeView x m) (cosetView x m))
      apply congrArg ψ; funext q; rcases q with i | m <;> rfl
    · rw [ite_eq_right (fun h => hpc (hpc_iff.mp h)), ite_eq_right hpc]
  rw [hmid_eq, ← hFwd_exact (ψ ∘ weightBatchXor jFn)]
  exact hRev_cancel _ (hInput_bankClean _)

end DepthReduction.Uniform.ArithmeticUniform
