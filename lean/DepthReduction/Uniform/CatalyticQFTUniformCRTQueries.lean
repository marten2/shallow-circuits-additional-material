module

public import DepthReduction.Uniform.CatalyticQFTUniformBase
public import DepthReduction.Uniform.ShorCRTBankRank
public import DepthReduction.Uniform.ShorProductBitSource
public import DepthReduction.Exact.CatalyticQFTCRTQuotient

/-! # Strict-Logspace CRT Parameter, Inverse, and Bit-Source Queries

Provides all strict-logspace (`O(log N)` workspace) classical queries needed for
`emitGuardedMaskQuotient`:
1. All-prime enumeration `≤ maskCRTLimit n` (including `p = 2`!), reusing
   `ShorCRTBankQuery.primeQuery`, `maximalPowerQuery`, and `ShorCRTBankRank.selectOuter`/`countOuter`.
2. Virtual `operandTape` of sorted prime powers `q_i = p_i^(p_i.log K)` for
   `ShorProductBitSource.sourceProductBit` (producing exact bits of `arm * W_i` and `k * M`).
3. Direct bounded-counter `operandWeightInv` computing `W_i⁻¹ % q_i` (`inverseResidue`)
   from `operandTape`, plus bounded-counter `pow2ModMachine` (`2^j % q`) and
   `geomSumMachine` (`(∑_{k < n} u^k) % q`).
4. Combined table-bit queries `crtArmTableBitQ` (for `(T_i, S_i)`) and `crtCorrBitQ`
   (for `(k * M) mod 2^n`), proved equal to the exact sorted CRT quantities matching
   `Exact.CatalyticQFT.maskCRTConcrete_low`. -/

@[expose] public section

namespace DepthReduction.Uniform.CatalyticQFTUniform

open CircuitCode SerializedScan ArithmeticUniform
open TerminalSeedSerialize SerializedCircuitRoute ShorWideCorrectionTape
open ShorCRTBankQuery ShorCRTBankRank ShorTables ShorCRTInverse ShorWideArithmetic
open ShorProductTrialSource ShorProductBitSource ShorPowerTape
open Exact.CatalyticQFT

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Section 1: Bounded power-of-2, bit extraction, and small modular loops -/

/-- Compute `2 ^ (expQ.eval t i)` when `2 ^ (expQ.eval t i) ≤ boundQ.eval t 0 + 2`. -/
def twoPowBoundedQ (boundQ expQ : Query) : Query :=
  .reindex
    (.pullback ShorCountPrepRadix.twoPowAt (constQ boundQ) (blankLength (constQ boundQ)).bitQuery)
    expQ

theorem twoPowBoundedQ_eval (boundQ expQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (expQ.eval t i) ≤ boundQ.eval t 0 + 2) :
    (twoPowBoundedQ boundQ expQ).eval t i = 2 ^ (expQ.eval t i) := by
  change ShorCountPrepRadix.twoPowAt.eval ((blankLength (constQ boundQ)).output t)
      (expQ.eval t i) = 2 ^ (expQ.eval t i)
  have hlen : ((blankLength (constQ boundQ)).output t).length = boundQ.eval t 0 := by
    change (constQ boundQ).eval t 0 = boundQ.eval t 0
    exact constQ_eval boundQ t 0
  exact ShorCountPrepRadix.twoPowAt_eval _ _ (by omega)

/-- Extract bit `k` of `val` when `2 ^ k ≤ boundQ.eval t 0 + 2`. -/
def bitAtBoundedQ (boundQ valQ kQ : Query) : Query :=
  modQ (divQ valQ (twoPowBoundedQ boundQ kQ)) (smallQuery 2)

theorem bitAtBoundedQ_eval (boundQ valQ kQ : Query) (t : Input) (i : ℕ)
    (hfit : 2 ^ (kQ.eval t i) ≤ boundQ.eval t 0 + 2) :
    (bitAtBoundedQ boundQ valQ kQ).eval t i = ((valQ.eval t i).testBit (kQ.eval t i)).toNat := by
  rw [bitAtBoundedQ, modQ_eval, divQ_eval, twoPowBoundedQ_eval boundQ kQ t i hfit,
    smallQuery_eval, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (valQ.eval t i / 2 ^ kQ.eval t i) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((valQ.eval t i / 2 ^ kQ.eval t i) % 2) <;> rfl

/-- Bounded-counter machine on a tape of length `B` computing `2^j % q` from
`pos = j * (B + 1) + q`, when `0 < q ≤ B` and `j ≤ B`. -/
def pow2ModStep : Code 4 :=
  .set 0 (.arith .mod (.arith .mul (.const 2) (.reg 0)) (.reg 1))

def pow2ModCode : Code 4 :=
  let stride : Expr 4 := .arith .add .length (.const 1)
  .seq (.set 1 (.arith .mod .position stride))
    (.seq (.set 2 (.arith .div .position stride))
      (.seq (.set 0 (.arith .mod (.const 1) (.reg 1)))
        (.repeat (.reg 2) pow2ModStep)))

def pow2ModMachine : Query := .counter ⟨3, 2, pow2ModCode⟩

theorem pow2ModMachine_eval (B j q : ℕ) (hqpos : 0 < q) (hq : q ≤ B) (hj : j ≤ B) :
    pow2ModMachine.eval (padding B) (j * (B + 1) + q) = 2 ^ j % q := by
  let t := padding B
  let cap := (B + 2) ^ 3
  have hcap_ge : (B + 2) ^ 2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have hB2 : B + 2 ≤ (B + 2) ^ 2 := by rw [pow_two]; nlinarith
  have h1 : 1 < cap := by nlinarith
  have h2 : 2 < cap := by nlinarith
  have hpos : 0 < cap := by omega
  have hstride_lt : B + 1 < cap := by omega
  have hq_lt : q < cap := by omega
  have hj_lt : j < cap := by omega
  have h2q_lt : 2 * q < cap := by nlinarith
  have hpos_lt : j * (B + 1) + q < cap := by
    have hmul : j * (B + 1) ≤ B * (B + 1) := Nat.mul_le_mul_right _ hj
    have hsq : B * (B + 1) + q < (B + 2) ^ 2 := by rw [pow_two]; nlinarith
    exact lt_of_le_of_lt (Nat.add_le_add_right hmul q) (lt_of_lt_of_le hsq hcap_ge)
  have hpos_div : (j * (B + 1) + q) / (B + 1) = j := by
    rw [Nat.mul_comm j (B + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hpos_mod : (j * (B + 1) + q) % (B + 1) = q := by
    rw [Nat.mul_comm j (B + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  let z : Fin 4 → Fin cap := fun _ => ⟨0, hpos⟩
  let s1 := (.set 1 (.arith .mod .position (.arith .add .length (.const 1))) : Code 4).run hpos t (j * (B + 1) + q) z
  have hs1_1 : (s1 1).val = q := by
    simp only [s1, Code.run, Expr.eval, Arith.eval, Function.update_self, t, padding,
      Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt (show B < cap by omega),
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hstride_lt, hpos_mod, Nat.mod_eq_of_lt hq_lt]
  let s2 := (.set 2 (.arith .div .position (.arith .add .length (.const 1))) : Code 4).run hpos t (j * (B + 1) + q) s1
  have hs2_1 : (s2 1).val = q := by
    simpa [s2, Code.run, Function.update_of_ne] using hs1_1
  have hs2_2 : (s2 2).val = j := by
    simp only [s2, Code.run, Expr.eval, Arith.eval, Function.update_self, t, padding,
      Nat.mod_eq_of_lt hpos_lt, Nat.mod_eq_of_lt (show B < cap by omega),
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hstride_lt, hpos_div, Nat.mod_eq_of_lt hj_lt]
  let s3 := (.set 0 (.arith .mod (.const 1) (.reg 1)) : Code 4).run hpos t (j * (B + 1) + q) s2
  have hs3_1 : (s3 1).val = q := by
    simpa [s3, Code.run, Function.update_of_ne] using hs2_1
  have hs3_2 : (s3 2).val = j := by
    simpa [s3, Code.run, Function.update_of_ne] using hs2_2
  have hs3_0 : (s3 0).val = 1 % q := by
    simp only [s3, Code.run, Expr.eval, Arith.eval, Function.update_self, hs2_1,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ((Nat.mod_lt 1 hqpos).trans hq_lt)]
  let f := pow2ModStep.run hpos t (j * (B + 1) + q)
  have hinv : ∀ k, ((f^[k] s3) 1).val = q ∧ ((f^[k] s3) 0).val = 2 ^ k % q := by
    intro k
    induction k with
    | zero => exact ⟨hs3_1, by simpa using hs3_0⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1k, h0k⟩ := ih
      have hacc_lt : ((f^[k] s3) 0).val < q := h0k ▸ Nat.mod_lt _ hqpos
      have hmul_lt : 2 * ((f^[k] s3) 0).val < cap := by omega
      have hres_lt : (2 * ((f^[k] s3) 0).val) % q < cap := (Nat.mod_lt _ hqpos).trans hq_lt
      refine ⟨by simpa [f, pow2ModStep, Code.run, Function.update_of_ne] using h1k, ?_⟩
      change (((2 % cap) * ((f^[k] s3) 0).val) % cap % ((f^[k] s3) 1).val) % cap = 2 ^ (k + 1) % q
      rw [h1k, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hres_lt,
        h0k, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  change ((f^[(s3 2).val] s3) 0).val = 2 ^ j % q
  rw [hs3_2]
  exact (hinv j).2

/-- Bounded-counter machine on `padding B` computing `(∑ k ∈ range n, u^k) % q` from
`pos = (n * (B + 1) + q) * (B + 1) + u`, when `0 < q ≤ B`, `n ≤ B`, `u ≤ B`. -/
def geomSumStep : Code 6 :=
  .seq (.set 4 (.arith .mod (.arith .add (.reg 4) (.reg 5)) (.reg 2)))
    (.set 5 (.arith .mod (.arith .mul (.reg 5) (.reg 3)) (.reg 2)))

def geomSumCode : Code 6 :=
  let stride : Expr 6 := .arith .add .length (.const 1)
  .seq (.set 3 (.arith .mod .position stride))
    (.seq (.set 0 (.arith .div .position stride))
      (.seq (.set 2 (.arith .mod (.reg 0) stride))
        (.seq (.set 1 (.arith .div (.reg 0) stride))
          (.seq (.set 4 (.const 0))
            (.seq (.set 5 (.arith .mod (.const 1) (.reg 2)))
              (.seq (.repeat (.reg 1) geomSumStep)
                (.set 0 (.reg 4))))))))

def geomSumMachine : Query := .counter ⟨5, 3, geomSumCode⟩

theorem geomSumMachine_eval (B n q u : ℕ) (hqpos : 0 < q) (hq : q ≤ B) (hn : n ≤ B) (hu : u ≤ B) :
    geomSumMachine.eval (padding B) ((n * (B + 1) + q) * (B + 1) + u) =
      (∑ k ∈ Finset.range n, u ^ k) % q := by
  let t := padding B
  let cap := (B + 2) ^ 4
  have hpos : 0 < cap := by positivity
  have h1 : 1 < cap := by
    have : 2 ^ 4 ≤ cap := Nat.pow_le_pow_left (by omega) 4; omega
  have hB1 : B + 1 < cap := by
    have : B + 2 ≤ cap := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ B + 2) (by decide : 1 ≤ 4)
    omega
  have hB2_le : (B + 2) ^ 2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have hB3_le : (B + 2) ^ 3 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have hq_lt : q < cap := by omega
  have hn_lt : n < cap := by omega
  have hu_lt : u < cap := by omega
  have hmid_lt : n * (B + 1) + q < (B + 2) ^ 2 := by
    have hmul : n * (B + 1) ≤ B * (B + 1) := Nat.mul_le_mul_right _ hn
    rw [pow_two]; nlinarith
  have hmid_cap : n * (B + 1) + q < cap := lt_of_lt_of_le hmid_lt hB2_le
  have hpos_lt : (n * (B + 1) + q) * (B + 1) + u < cap := by
    have h1' : (n * (B + 1) + q) * (B + 1) + u < ((B + 2) ^ 2) * (B + 1) + (B + 1) := by
      have hm := Nat.mul_le_mul_right (B + 1) (Nat.le_of_lt hmid_lt)
      have : (n * (B + 1) + q) * (B + 1) < (B + 2) ^ 2 * (B + 1) :=
        Nat.mul_lt_mul_of_pos_right hmid_lt (by omega)
      omega
    have h2' : (B + 2) ^ 2 * (B + 1) + (B + 1) ≤ (B + 2) ^ 3 := by
      have : (B + 2) ^ 3 = (B + 2) ^ 2 * (B + 2) := by ring
      rw [this]; nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h1' h2') hB3_le
  have hstride_pos : 0 < B + 1 := by omega
  have hdiv1 : ((n * (B + 1) + q) * (B + 1) + u) / (B + 1) = n * (B + 1) + q := by
    rw [Nat.mul_comm _ (B + 1), Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod1 : ((n * (B + 1) + q) * (B + 1) + u) % (B + 1) = u := by
    rw [Nat.mul_comm _ (B + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (n * (B + 1) + q) / (B + 1) = n := by
    rw [Nat.mul_comm _ (B + 1), Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod2 : (n * (B + 1) + q) % (B + 1) = q := by
    rw [Nat.mul_comm _ (B + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2q : q + q < cap := by
    have : q + q ≤ 2 * B := by omega
    have : 2 * B < (B + 2) ^ 2 := by rw [pow_two]; nlinarith
    omega
  have hqu : q * u < cap := by
    have : q * u ≤ B * B := Nat.mul_le_mul hq hu
    have : B * B < (B + 2) ^ 2 := by rw [pow_two]; nlinarith
    omega
  let pos := (n * (B + 1) + q) * (B + 1) + u
  let z : Fin 6 → Fin cap := fun _ => ⟨0, hpos⟩
  let stride : Expr 6 := .arith .add .length (.const 1)
  have hstr (s : Fin 6 → Fin cap) : (stride.eval hpos t pos s).val = B + 1 := by
    simp only [stride, Expr.eval, Arith.eval, t, padding, Nat.mod_eq_of_lt (show B < cap by omega),
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hB1]
  let s1 := (.set 3 (.arith .mod .position stride) : Code 6).run hpos t pos z
  let s2 := (.set 0 (.arith .div .position stride) : Code 6).run hpos t pos s1
  let s3 := (.set 2 (.arith .mod (.reg 0) stride) : Code 6).run hpos t pos s2
  let s4 := (.set 1 (.arith .div (.reg 0) stride) : Code 6).run hpos t pos s3
  let s5 := (.set 4 (.const 0) : Code 6).run hpos t pos s4
  let s6 := (.set 5 (.arith .mod (.const 1) (.reg 2)) : Code 6).run hpos t pos s5
  have hs1_3 : (s1 3).val = u := by
    change (pos % cap % (stride.eval hpos t pos z).val) % cap = u
    rw [hstr, Nat.mod_eq_of_lt hpos_lt, hmod1, Nat.mod_eq_of_lt hu_lt]
  have hs2_0 : (s2 0).val = n * (B + 1) + q := by
    change (pos % cap / (stride.eval hpos t pos s1).val) % cap = _
    rw [hstr, Nat.mod_eq_of_lt hpos_lt, hdiv1, Nat.mod_eq_of_lt hmid_cap]
  have hs2_3 : (s2 3).val = u := by simpa [s2, Code.run, Function.update_of_ne] using hs1_3
  have hs3_2 : (s3 2).val = q := by
    change ((s2 0).val % (stride.eval hpos t pos s2).val) % cap = q
    rw [hstr, hs2_0, hmod2, Nat.mod_eq_of_lt hq_lt]
  have hs3_0 : (s3 0).val = n * (B + 1) + q := by
    simpa [s3, Code.run, Function.update_of_ne] using hs2_0
  have hs3_3 : (s3 3).val = u := by simpa [s3, Code.run, Function.update_of_ne] using hs2_3
  have hs4_1 : (s4 1).val = n := by
    change ((s3 0).val / (stride.eval hpos t pos s3).val) % cap = n
    rw [hstr, hs3_0, hdiv2, Nat.mod_eq_of_lt hn_lt]
  have hs4_2 : (s4 2).val = q := by simpa [s4, Code.run, Function.update_of_ne] using hs3_2
  have hs4_3 : (s4 3).val = u := by simpa [s4, Code.run, Function.update_of_ne] using hs3_3
  have hs5_1 : (s5 1).val = n := by simpa [s5, Code.run, Function.update_of_ne] using hs4_1
  have hs5_2 : (s5 2).val = q := by simpa [s5, Code.run, Function.update_of_ne] using hs4_2
  have hs5_3 : (s5 3).val = u := by simpa [s5, Code.run, Function.update_of_ne] using hs4_3
  have hs5_4 : (s5 4).val = 0 := by simp [s5, Code.run, Expr.eval]
  have hs6_1 : (s6 1).val = n := by simpa [s6, Code.run, Function.update_of_ne] using hs5_1
  have hs6_2 : (s6 2).val = q := by simpa [s6, Code.run, Function.update_of_ne] using hs5_2
  have hs6_3 : (s6 3).val = u := by simpa [s6, Code.run, Function.update_of_ne] using hs5_3
  have hs6_4 : (s6 4).val = 0 := by simpa [s6, Code.run, Function.update_of_ne] using hs5_4
  have hs6_5 : (s6 5).val = 1 % q := by
    change (1 % cap % (s5 2).val) % cap = 1 % q
    rw [hs5_2, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ((Nat.mod_lt 1 hqpos).trans hq_lt)]
  let f := geomSumStep.run hpos t pos
  have hinv : ∀ k, ((f^[k] s6) 2).val = q ∧ ((f^[k] s6) 3).val = u ∧
      ((f^[k] s6) 4).val = (∑ j ∈ Finset.range k, u ^ j) % q ∧
      ((f^[k] s6) 5).val = u ^ k % q := by
    intro k
    induction k with
    | zero => exact ⟨hs6_2, hs6_3, by simpa using hs6_4, by simpa using hs6_5⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h2k, h3k, h4k, h5k⟩ := ih
      have h4_lt : ((f^[k] s6) 4).val < q := h4k ▸ Nat.mod_lt _ hqpos
      have h5_lt : ((f^[k] s6) 5).val < q := h5k ▸ Nat.mod_lt _ hqpos
      have hadd_lt : ((f^[k] s6) 4).val + ((f^[k] s6) 5).val < cap := by omega
      have hsum_mod_lt : (((f^[k] s6) 4).val + ((f^[k] s6) 5).val) % q < cap :=
        (Nat.mod_lt _ hqpos).trans hq_lt
      have hmul_lt : ((f^[k] s6) 5).val * u < cap :=
        (Nat.mul_le_mul_right u h5_lt.le).trans_lt hqu
      have hpow_mod_lt : (((f^[k] s6) 5).val * u) % q < cap :=
        (Nat.mod_lt _ hqpos).trans hq_lt
      let g1 := (.set 4 (.arith .mod (.arith .add (.reg 4) (.reg 5)) (.reg 2)) : Code 6).run hpos t pos (f^[k] s6)
      have hg1_2 : (g1 2).val = q := by simpa [g1, Code.run, Function.update_of_ne] using h2k
      have hg1_3 : (g1 3).val = u := by simpa [g1, Code.run, Function.update_of_ne] using h3k
      have hg1_5 : (g1 5).val = u ^ k % q := by simpa [g1, Code.run, Function.update_of_ne] using h5k
      have hg1_4 : (g1 4).val = (∑ j ∈ Finset.range (k + 1), u ^ j) % q := by
        change ((((f^[k] s6) 4).val + ((f^[k] s6) 5).val) % cap % ((f^[k] s6) 2).val) % cap = _
        rw [h2k, Nat.mod_eq_of_lt hadd_lt, Nat.mod_eq_of_lt hsum_mod_lt, h4k, h5k,
          ← Nat.add_mod, Finset.sum_range_succ]
      refine ⟨by simpa [f, geomSumStep, Code.run, g1, Function.update_of_ne] using hg1_2,
        by simpa [f, geomSumStep, Code.run, g1, Function.update_of_ne] using hg1_3,
        by simpa [f, geomSumStep, Code.run, g1, Function.update_of_ne] using hg1_4, ?_⟩
      change (((g1 5).val * (g1 3).val) % cap % (g1 2).val) % cap = u ^ (k + 1) % q
      have hg1_5_mul : (g1 5).val * u < cap := by rw [hg1_5, ← h5k]; exact hmul_lt
      rw [hg1_2, hg1_3, Nat.mod_eq_of_lt hg1_5_mul,
        Nat.mod_eq_of_lt ((Nat.mod_lt _ hqpos).trans hq_lt), hg1_5, pow_succ,
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  change ((f^[(s6 1).val] s6) 4).val = _
  rw [hs6_1]
  exact (hinv n).2.2.1

/-! ## Section 2: All-prime enumeration `≤ K` (including `p = 2`) -/

def allPrimes (K : ℕ) : Finset ℕ := Nat.primesLE K

abbrev AllBankPrime (K : ℕ) := {p : ℕ // p ∈ allPrimes K}

def allBankSize (K : ℕ) : ℕ := Fintype.card (AllBankPrime K)

def allSortedBank (K : ℕ) : Fin (allBankSize K) ≃o AllBankPrime K :=
  (allPrimes K).orderIsoOfFin (Fintype.card_coe (allPrimes K)).symm

def allSortedPrime (K : ℕ) (i : Fin (allBankSize K)) : ℕ := (allSortedBank K i).val

def allSortedModulus (K : ℕ) (i : Fin (allBankSize K)) : ℕ :=
  (allSortedPrime K i) ^ ((allSortedPrime K i).log K)

/-- Bijection between ascending all-prime ranks and `Exact.CatalyticQFT.maskCRTPrime n`. -/
noncomputable def maskCRTSortedPerm (n : ℕ) : Equiv.Perm (Fin (maskCRTSize n)) :=
  (allSortedBank (maskCRTLimit n)).toEquiv.trans (Fintype.equivFin (MaskCRTPrimes n))

theorem allBankSize_eq_maskCRTSize (n : ℕ) :
    allBankSize (maskCRTLimit n) = maskCRTSize n := rfl

theorem allSortedPrime_reindex (n : ℕ) (i : Fin (maskCRTSize n)) :
    allSortedPrime (maskCRTLimit n) i = maskCRTPrime n (maskCRTSortedPerm n i) := by
  change (allSortedBank (maskCRTLimit n) i).val =
    ((Fintype.equivFin (MaskCRTPrimes n)).symm
      ((Fintype.equivFin (MaskCRTPrimes n)) (allSortedBank (maskCRTLimit n) i))).val
  rw [Equiv.symm_apply_apply]

theorem allSortedModulus_reindex (n : ℕ) (i : Fin (maskCRTSize n)) :
    allSortedModulus (maskCRTLimit n) i = maskCRTModulus n (maskCRTSortedPerm n i) := by
  unfold allSortedModulus maskCRTModulus
  rw [allSortedPrime_reindex]

theorem allSortedModulus_bounds (n : ℕ) (i : Fin (maskCRTSize n)) :
    0 < allSortedModulus (maskCRTLimit n) i ∧
      allSortedModulus (maskCRTLimit n) i ≤ maskCRTLimit n := by
  rw [allSortedModulus_reindex]
  exact maskCRTModuli_bounds n _

theorem allSortedModulus_pair (n : ℕ) :
    Pairwise fun i j : Fin (maskCRTSize n) =>
      (allSortedModulus (maskCRTLimit n) i).Coprime (allSortedModulus (maskCRTLimit n) j) := by
  intro i j hij
  rw [allSortedModulus_reindex, allSortedModulus_reindex]
  exact maskCRTModuli_pair n ((maskCRTSortedPerm n).injective.ne hij)

theorem allSortedModulus_prod (n : ℕ) :
    (∏ i : Fin (maskCRTSize n), allSortedModulus (maskCRTLimit n) i) =
      ∏ i : Fin (maskCRTSize n), maskCRTModulus n i := by
  exact Fintype.prod_equiv (maskCRTSortedPerm n) _ _ (allSortedModulus_reindex n)

theorem allSortedModulus_weight (n : ℕ) (i : Fin (maskCRTSize n)) :
    maskCRTWeight (allSortedModulus (maskCRTLimit n)) i =
      maskCRTWeight (maskCRTModulus n) (maskCRTSortedPerm n i) := by
  unfold maskCRTWeight
  apply Finset.prod_equiv (maskCRTSortedPerm n)
  · intro j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, (maskCRTSortedPerm n).injective.ne_iff]
  · intro j _; exact allSortedModulus_reindex n j

/-- Virtual mask tape for ALL primes `≤ K` (including `p = 2`). -/
def allMask (t : Input) : Input :=
  ⟨maskLength.eval t 0, fun j => (primeQuery.eval t j.val).testBit 0⟩

theorem allMask_read (K p : ℕ) : (allMask (padding K)).read p = decide (p ∈ allPrimes K) := by
  have len : (allMask (padding K)).length = K + 1 := maskLength_eval _
  by_cases hp : p ≤ K
  · have inside : p < (allMask (padding K)).length := by omega
    rw [Input.read, dite_eq_left inside]
    change (primeQuery.eval (padding K) p).testBit 0 = _
    rw [primeQuery_eval (padding K) p hp]
    have hiff : p.Prime ↔ p ∈ allPrimes K := by
      simp [allPrimes, Nat.mem_primesLE, hp]
    rw [decide_eq_decide.mpr hiff]
    cases decide (p ∈ allPrimes K) <;> rfl
  · have out : ¬ p < (allMask (padding K)).length := by omega
    have nonmember : p ∉ allPrimes K := fun h => hp (Nat.mem_primesLE.mp h).1
    simp [Input.read, out, nonmember]

def allPrimeAtRank : Query := .pullback selectOuter maskLength primeQuery

def allPrimeCount : Query := .pullback countOuter maskLength primeQuery

def allPrimeModulusAtRank : Query := .reindex maximalPowerQuery allPrimeAtRank

theorem allPrimeCount_eval (K : ℕ) : allPrimeCount.eval (padding K) 0 = allBankSize K := by
  change countOuter.eval (allMask (padding K)) 0 = _
  rw [countOuter_eval]
  have len : (allMask (padding K)).length = K + 1 := maskLength_eval _
  rw [hits, len]
  have hset : (Finset.range (K + 1)).filter (fun j => (allMask (padding K)).read j) = allPrimes K := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, allMask_read, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1, hp⟩⟩
  rw [hset]
  exact (Fintype.card_coe (allPrimes K)).symm

theorem allSortedPrime_hits (K : ℕ) (i : Fin (allBankSize K)) :
    hits (allMask (padding K)) (allSortedPrime K i) = i.val := by
  rw [hits]
  let s := allPrimes K
  let p := allSortedPrime K i
  have hset : (Finset.range p).filter (fun j => (allMask (padding K)).read j) = s.filter (· < p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, allMask_read, decide_eq_true_eq]
    exact and_comm
  change ((Finset.range p).filter _).card = _
  rw [hset]
  let f : Fin (allBankSize K) ↪ ℕ := (s.orderEmbOfFin (Fintype.card_coe s).symm).toEmbedding
  have image : Finset.map f (Finset.univ.filter (· < i)) = s.filter (· < p) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have le : allSortedBank K j < allSortedBank K i := (allSortedBank K).lt_iff_lt.mpr hj
      exact ⟨(allSortedBank K j).property, le⟩
    · rintro ⟨hx, hxp⟩
      let a : AllBankPrime K := ⟨x, hx⟩
      let j := (allSortedBank K).symm a
      have heq : allSortedBank K j = a := (allSortedBank K).apply_symm_apply a
      have jlt : j < i := (allSortedBank K).lt_iff_lt.mp (by rw [heq]; exact hxp)
      exact ⟨j, jlt, congrArg Subtype.val heq⟩
  rw [← image, Finset.card_map]
  change (Finset.univ.filter fun j : Fin (allBankSize K) => j.val < i.val).card = _
  rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]

theorem allPrimeAtRank_eval (K : ℕ) (i : Fin (allBankSize K)) :
    allPrimeAtRank.eval (padding K) i.val = allSortedPrime K i := by
  change selectOuter.eval (allMask (padding K)) i.val = _
  rw [← allSortedPrime_hits K i]
  have member := (allSortedBank K i).property
  have len : (allMask (padding K)).length = K + 1 := maskLength_eval _
  apply selectOuter_eval
  · rw [len]; exact Nat.lt_succ_of_le (Nat.mem_primesLE.mp member).1
  · rw [allMask_read]
    exact decide_eq_true member

theorem allPrimeModulusAtRank_eval (K : ℕ) (i : Fin (allBankSize K)) :
    allPrimeModulusAtRank.eval (padding K) i.val = allSortedModulus K i := by
  change maximalPowerQuery.eval (padding K) (allPrimeAtRank.eval (padding K) i.val) = _
  rw [allPrimeAtRank_eval K i]
  have member := (allSortedBank K i).property
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp member
  exact maximalPowerQuery_eval (padding K) (allSortedPrime K i) hprime.two_le hle

/-! ## Section 3: CRT parameter queries from `nQ` -/

def crtLimitQ (nQ : Query) : Query :=
  let n := constQ nQ
  maxQ (smallQuery 7) (addQ (addQ (mulQ n n) n) (smallQuery 1))

def crtPadK (nQ : Query) : Transducer :=
  blankLength (crtLimitQ nQ)

theorem crtLimitQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtLimitQ nQ).eval t i = maskCRTLimit n := by
  simp only [crtLimitQ, maxQ_eval, smallQuery_eval, addQ_eval, mulQ_eval, constQ_eval, hn]
  rfl

theorem crtPadK_output (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    (crtPadK nQ).output t = padding (maskCRTLimit n) := by
  apply Input.eq_of_read (crtLimitQ_eval nQ t hn 0)
  intro i
  by_cases hi : i < maskCRTLimit n <;>
    simp [crtPadK, blankLength, Transducer.output, Input.read, padding,
      crtLimitQ_eval nQ t hn 0, Query.eval, CounterMachine.eval, Code.run, hi]

def crtSizeQ (nQ : Query) : Query :=
  constQ (.pullback allPrimeCount (crtPadK nQ).lengthQuery (crtPadK nQ).bitQuery)

def crtModulusAtQ (nQ : Query) : Query :=
  .pullback allPrimeModulusAtRank (crtPadK nQ).lengthQuery (crtPadK nQ).bitQuery

def crtDigitsQ (nQ : Query) : Query := clog2SuccQ (crtLimitQ nQ)
def crtQuotBitsQ (nQ : Query) : Query := clog2SuccQ (crtSizeQ nQ)
def crtRoundBitsQ (nQ : Query) : Query := addQ (crtQuotBitsQ nQ) (smallQuery 2)
def crtRoundedWidthQ (nQ : Query) : Query := addQ (crtQuotBitsQ nQ) (crtRoundBitsQ nQ)

def crtScaleQ (nQ : Query) : Query :=
  twoPowBoundedQ (mulQ (smallQuery 8) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtRoundBitsQ nQ)

theorem crtSizeQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtSizeQ nQ).eval t i = maskCRTSize n := by
  rw [crtSizeQ, constQ_eval]
  change allPrimeCount.eval ((crtPadK nQ).output t) 0 = _
  rw [crtPadK_output nQ t hn, allPrimeCount_eval]
  rfl

theorem crtModulusAtQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n)
    (i : Fin (maskCRTSize n)) :
    (crtModulusAtQ nQ).eval t i.val = allSortedModulus (maskCRTLimit n) i := by
  change allPrimeModulusAtRank.eval ((crtPadK nQ).output t) i.val = _
  rw [crtPadK_output nQ t hn]
  exact allPrimeModulusAtRank_eval (maskCRTLimit n) i

theorem crtDigitsQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtDigitsQ nQ).eval t i = maskCRTDigits n := by
  rw [crtDigitsQ, clog2SuccQ_eval, crtLimitQ_eval nQ t hn 0]; rfl

theorem crtQuotBitsQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtQuotBitsQ nQ).eval t i = maskCRTQuotientBits n := by
  rw [crtQuotBitsQ, clog2SuccQ_eval, crtSizeQ_eval nQ t hn 0]; rfl

theorem crtRoundBitsQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtRoundBitsQ nQ).eval t i = maskCRTRoundBits n := by
  rw [crtRoundBitsQ, addQ_eval, crtQuotBitsQ_eval nQ t hn i, smallQuery_eval]; rfl

theorem crtRoundedWidthQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtRoundedWidthQ nQ).eval t i = maskCRTRoundedWidth n := by
  rw [crtRoundedWidthQ, addQ_eval, crtQuotBitsQ_eval nQ t hn i, crtRoundBitsQ_eval nQ t hn i]; rfl

theorem two_pow_clog_le_two_mul {a : ℕ} (ha : 1 ≤ a) :
    2 ^ Nat.clog 2 a ≤ 2 * a := by
  by_cases h1 : a = 1
  · subst h1; decide
  · have hge : 2 ≤ a := by omega
    have hpos : 0 < Nat.clog 2 a := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 a - 1) < a :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have heq : 2 ^ Nat.clog 2 a = 2 * 2 ^ (Nat.clog 2 a - 1) := by
      conv_lhs => rw [show Nat.clog 2 a = (Nat.clog 2 a - 1) + 1 by omega, pow_succ']
    omega

theorem crtScaleQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) (i : ℕ) :
    (crtScaleQ nQ).eval t i = maskCRTScale n := by
  unfold crtScaleQ
  rw [twoPowBoundedQ_eval]
  · rw [crtRoundBitsQ_eval nQ t hn i]; rfl
  · rw [crtRoundBitsQ_eval nQ t hn i, mulQ_eval, smallQuery_eval, addQ_eval,
      crtLimitQ_eval nQ t hn 0, smallQuery_eval]
    change 2 ^ (maskCRTQuotientBits n + 2) ≤ 8 * (maskCRTLimit n + 2) + 2
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
    have h1 := two_pow_clog_le_two_mul (a := maskCRTSize n + 1) (by omega)
    have h2 := maskCRTSize_bound n
    change 2 ^ Nat.clog 2 (maskCRTSize n + 1) * 4 ≤ _
    omega

theorem maskCRTSize_pos (n : ℕ) : 0 < maskCRTSize n := by
  have h2 : 2 ∈ Nat.primesLE (maskCRTLimit n) :=
    Nat.mem_primesLE.mpr ⟨(by unfold maskCRTLimit; omega), Nat.prime_two⟩
  have hcard : 0 < (Nat.primesLE (maskCRTLimit n)).card := Finset.card_pos.mpr ⟨2, h2⟩
  simpa [maskCRTSize, Fintype.card_coe] using hcard

theorem maskCRTDigits_pos (n : ℕ) : 0 < maskCRTDigits n := by
  unfold maskCRTDigits
  have hK : 7 ≤ maskCRTLimit n := le_max_left _ _
  exact Nat.clog_pos (by decide) (by omega)

/-! ## Section 4: Virtual `operandTape` and direct `W_i⁻¹ % q_i` counter machine -/

def crtFactors (n : ℕ) : Fin (maskCRTSize n) → BitVec (maskCRTDigits n) :=
  fun i => BitVec.ofNat (maskCRTDigits n) (allSortedModulus (maskCRTLimit n) i)

def crtDivisor (n : ℕ) : BitVec (maskCRTLimit n) := 0

theorem crtFactors_toNat (n : ℕ) (i : Fin (maskCRTSize n)) :
    (crtFactors n i).toNat = allSortedModulus (maskCRTLimit n) i := by
  rw [crtFactors, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hb := (allSortedModulus_bounds n i).2
  have hpow : maskCRTLimit n + 1 ≤ 2 ^ maskCRTDigits n := Nat.le_pow_clog (by decide) _
  omega

/-- Strict-logspace `Transducer` producing `operandTape (crtFactors n) (crtDivisor n)`. -/
def crtOperandTape (nQ : Query) : Transducer :=
  let s := crtSizeQ nQ
  let d := crtDigitsQ nQ
  let K := crtLimitQ nQ
  let sd := mulQ s d
  let p1 := addQ s (smallQuery 1)
  let p2 := addQ p1 (addQ d (smallQuery 1))
  let p3 := addQ p2 sd
  let p4 := addQ p3 K
  let lenQ := addQ (addQ p4 (smallQuery 1)) K
  let pos := positionQuery lenQ.outputDegree
  let off := subQ pos p2
  let row := divQ off d
  let bit := modQ off d
  let qAtRow := .reindex (crtModulusAtQ nQ) row
  let factorBit := bitAtBoundedQ (mulQ (smallQuery 4) (addQ K (smallQuery 2))) qAtRow bit
  let bitQ : Query :=
    chooseLtQ pos s (smallQuery 1)
      (chooseLtQ pos p1 (smallQuery 0)
        (chooseLtQ pos (addQ p1 d) (smallQuery 1)
          (chooseLtQ pos p2 (smallQuery 0)
            (chooseLtQ pos p3 factorBit
              (chooseLtQ pos p4 (smallQuery 1) (smallQuery 0))))))
  ⟨lenQ, bitQ⟩

theorem crtOperandTape_output (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    (crtOperandTape nQ).output t = operandTape (crtFactors n) (crtDivisor n) := by
  let s := maskCRTSize n
  let d := maskCRTDigits n
  let K := maskCRTLimit n
  have hs_eq : allBankSize K = s := allBankSize_eq_maskCRTSize n
  have hs_pos : 0 < s := maskCRTSize_pos n
  have hd_pos : 0 < d := maskCRTDigits_pos n
  have hsd_pos : 0 < s * d := Nat.mul_pos hs_pos hd_pos
  have hlen : ((crtOperandTape nQ).output t).length = (operandTape (crtFactors n) (crtDivisor n)).length := by
    rw [operandTape_length]
    change (crtOperandTape nQ).lengthQuery.eval t 0 = _
    simp only [crtOperandTape, addQ_eval, mulQ_eval, smallQuery_eval,
      crtSizeQ_eval nQ t hn 0, crtDigitsQ_eval nQ t hn 0, crtLimitQ_eval nQ t hn 0]
    omega
  apply Input.eq_of_read hlen
  intro j
  by_cases hj : j < (operandTape (crtFactors n) (crtDivisor n)).length
  · have hj' : j < ((crtOperandTape nQ).output t).length := by omega
    rw [Input.read, dite_eq_left hj', Input.read, dite_eq_left hj]
    have hK_len : (operandTape (crtFactors n) (crtDivisor n)).length = s + d + 3 + s * d + 2 * K :=
      operandTape_length (crtFactors n) (crtDivisor n)
    have hpos_j : (positionQuery (crtOperandTape nQ).lengthQuery.outputDegree).eval t j = j := by
      apply positionQuery_eval
      have hlen_lt : ((crtOperandTape nQ).output t).length <
          (t.length + 2) ^ (crtOperandTape nQ).lengthQuery.outputDegree :=
        (crtOperandTape nQ).lengthQuery.eval_lt t 0
      have hpow_le : (t.length + 2) ^ (crtOperandTape nQ).lengthQuery.outputDegree ≤
          (t.length + 2) ^ ((crtOperandTape nQ).lengthQuery.outputDegree + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      omega
    change ((crtOperandTape nQ).bitQuery.eval t j).testBit 0 = _
    have hread_lhs : ((crtOperandTape nQ).bitQuery.eval t j).testBit 0 =
        if j < s then true
        else if j < s + 1 then false
        else if j < s + 1 + d then true
        else if j < s + 1 + (d + 1) then false
        else if h5 : j < s + 1 + (d + 1) + s * d then
          (allSortedModulus K ⟨(j - (s + 1 + (d + 1))) / d,
            (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [hs_eq]; omega)⟩).testBit
            ((j - (s + 1 + (d + 1))) % d)
        else if j < s + 1 + (d + 1) + s * d + K then true
        else false := by
      have hpos_j' : (positionQuery (addQ (addQ (addQ (addQ (addQ (addQ (crtSizeQ nQ) (smallQuery 1))
          (addQ (crtDigitsQ nQ) (smallQuery 1))) (mulQ (crtSizeQ nQ) (crtDigitsQ nQ))) (crtLimitQ nQ))
          (smallQuery 1)) (crtLimitQ nQ)).outputDegree).eval t j = j := hpos_j
      simp only [crtOperandTape, chooseLtQ_eval, addQ_eval, subQ_eval, mulQ_eval,
        divQ_eval, modQ_eval, smallQuery_eval, hpos_j',
        crtSizeQ_eval nQ t hn j, crtDigitsQ_eval nQ t hn j, crtLimitQ_eval nQ t hn j]
      by_cases h1 : j < s
      · have h1' : j < maskCRTSize n := h1
        simp only [h1, h1', ite_true]; rfl
      · have h1' : ¬(j < maskCRTSize n) := h1
        simp only [h1, h1', ite_false]
        by_cases h2 : j < s + 1
        · have h2' : j < maskCRTSize n + 1 := h2
          simp only [h2, h2', ite_true]; rfl
        · have h2' : ¬(j < maskCRTSize n + 1) := h2
          simp only [h2, h2', ite_false]
          by_cases h3 : j < s + 1 + d
          · have h3' : j < maskCRTSize n + 1 + maskCRTDigits n := h3
            simp only [h3, h3', ite_true]; rfl
          · have h3' : ¬(j < maskCRTSize n + 1 + maskCRTDigits n) := h3
            simp only [h3, h3', ite_false]
            by_cases h4 : j < s + 1 + (d + 1)
            · have h4' : j < maskCRTSize n + 1 + (maskCRTDigits n + 1) := h4
              simp only [h4, h4', ite_true]; rfl
            · have h4' : ¬(j < maskCRTSize n + 1 + (maskCRTDigits n + 1)) := h4
              simp only [h4, h4', ite_false]
              by_cases h5 : j < s + 1 + (d + 1) + s * d
              · have h5' : j < maskCRTSize n + 1 + (maskCRTDigits n + 1) + maskCRTSize n * maskCRTDigits n := h5
                simp only [h5, h5', ite_true, dite_true]
                have hrow_lt : (j - (s + 1 + (d + 1))) / d < s :=
                  (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
                have hrow_lt' : (j - (s + 1 + (d + 1))) / d < allBankSize K := by omega
                have hbit_lt : (j - (s + 1 + (d + 1))) % d < d := Nat.mod_lt _ hd_pos
                have hpow_fit : 2 ^ ((j - (s + 1 + (d + 1))) % d) ≤ 4 * (K + 2) + 2 := by
                  have hp1 : 2 ^ ((j - (s + 1 + (d + 1))) % d) ≤ 2 ^ d :=
                    Nat.pow_le_pow_right (by decide) hbit_lt.le
                  have hp2 : 2 ^ d ≤ 2 * (K + 1) := two_pow_clog_le_two_mul (by omega)
                  omega
                let posQ := positionQuery (addQ (addQ (addQ (addQ (addQ (addQ (crtSizeQ nQ) (smallQuery 1))
                  (addQ (crtDigitsQ nQ) (smallQuery 1))) (mulQ (crtSizeQ nQ) (crtDigitsQ nQ))) (crtLimitQ nQ))
                  (smallQuery 1)) (crtLimitQ nQ)).outputDegree
                have hbt := bitAtBoundedQ_eval
                  (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2)))
                  (Query.reindex (crtModulusAtQ nQ)
                    (divQ (subQ posQ (addQ (addQ (crtSizeQ nQ) (smallQuery 1))
                      (addQ (crtDigitsQ nQ) (smallQuery 1)))) (crtDigitsQ nQ)))
                  (modQ (subQ posQ (addQ (addQ (crtSizeQ nQ) (smallQuery 1))
                    (addQ (crtDigitsQ nQ) (smallQuery 1)))) (crtDigitsQ nQ))
                  t j (by
                    simp only [modQ_eval, subQ_eval, addQ_eval, mulQ_eval, smallQuery_eval,
                      posQ, hpos_j', crtSizeQ_eval nQ t hn, crtDigitsQ_eval nQ t hn,
                      crtLimitQ_eval nQ t hn]
                    exact hpow_fit)
                rw [hbt]
                have hqval : (Query.reindex (crtModulusAtQ nQ)
                    (divQ (subQ posQ (addQ (addQ (crtSizeQ nQ) (smallQuery 1))
                      (addQ (crtDigitsQ nQ) (smallQuery 1)))) (crtDigitsQ nQ))).eval t j =
                    allSortedModulus K ⟨(j - (s + 1 + (d + 1))) / d, hrow_lt'⟩ := by
                  change (crtModulusAtQ nQ).eval t _ = _
                  simp only [divQ_eval, subQ_eval, addQ_eval, smallQuery_eval, posQ, hpos_j',
                    crtSizeQ_eval nQ t hn, crtDigitsQ_eval nQ t hn]
                  exact crtModulusAtQ_eval nQ t hn ⟨(j - (s + 1 + (d + 1))) / d, hrow_lt⟩
                rw [hqval]
                simp only [modQ_eval, subQ_eval, addQ_eval, smallQuery_eval, posQ, hpos_j',
                  crtSizeQ_eval nQ t hn, crtDigitsQ_eval nQ t hn]
                change (((allSortedModulus K ⟨(j - (s + 1 + (d + 1))) / d, hrow_lt'⟩).testBit
                    ((j - (s + 1 + (d + 1))) % d)).toNat).testBit 0 =
                  (allSortedModulus K ⟨(j - (s + 1 + (d + 1))) / d, hrow_lt'⟩).testBit
                    ((j - (s + 1 + (d + 1))) % d)
                cases (allSortedModulus K ⟨(j - (s + 1 + (d + 1))) / d, hrow_lt'⟩).testBit
                    ((j - (s + 1 + (d + 1))) % d) <;> rfl
              · have h5' : ¬(j < maskCRTSize n + 1 + (maskCRTDigits n + 1) + maskCRTSize n * maskCRTDigits n) := h5
                simp only [h5, h5', ite_false, dite_false]
                by_cases h6 : j < s + 1 + (d + 1) + s * d + K
                · have h6' : j < maskCRTSize n + 1 + (maskCRTDigits n + 1) + maskCRTSize n * maskCRTDigits n + maskCRTLimit n := h6
                  simp only [h6, h6', ite_true]; rfl
                · have h6' : ¬(j < maskCRTSize n + 1 + (maskCRTDigits n + 1) + maskCRTSize n * maskCRTDigits n + maskCRTLimit n) := h6
                  simp only [h6, h6', ite_false]; rfl
    rw [hread_lhs]
    -- Now evaluate RHS from `operandTape` / `factorTape`
    let tail := putNat K ++ List.ofFn (fun k : Fin K => (crtDivisor n).getLsbD k.val)
    let bits : Fin s × Fin d → Bool := fun ij => (crtFactors n ij.1).getLsbD ij.2.val
    let rows := List.ofFn (bits ∘ (finProdFinEquiv : Fin s × Fin d ≃ Fin (s * d)).symm)
    have hft : (operandTape (crtFactors n) (crtDivisor n)).bit ⟨j, hj⟩ =
        (putNat s ++ putNat d ++ rows ++ tail)[j]'(by simpa [operandTape, factorTape, Input.ofList, rows, tail, bits] using hj) := rfl
    rw [hft]
    have hls : (putNat s).length = s + 1 := putNat_length s
    have hld : (putNat d).length = d + 1 := putNat_length d
    have hlr : rows.length = s * d := by simp [rows]
    have hlK : (putNat K).length = K + 1 := putNat_length K
    have hlen1 : (putNat s ++ putNat d).length = s + 1 + (d + 1) := by
      simp only [List.length_append, hls, hld]
    have hlen2 : (putNat s ++ putNat d ++ rows).length = s + 1 + (d + 1) + s * d := by
      simp only [List.length_append, hls, hld, hlr]
    by_cases h1 : j < s
    · rw [ite_eq_left h1]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega)]
      simp only [putNat]
      rw [List.getElem_append_left (by simp [h1])]
      simp
    · rw [ite_eq_right h1]
      by_cases h2 : j < s + 1
      · rw [ite_eq_left h2]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega)]
        have hjs : j = s := by omega
        simp only [putNat, hjs]
        rw [List.getElem_append_right (by simp)]
        simp
      · rw [ite_eq_right h2]
        by_cases h3 : j < s + 1 + d
        · rw [ite_eq_left h3]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)]
          have hsub : j - (putNat s).length < d := by omega
          simp only [putNat]
          rw [List.getElem_append_left (by rw [List.length_replicate]; exact hsub)]
          simp
        · rw [ite_eq_right h3]
          by_cases h4 : j < s + 1 + (d + 1)
          · rw [ite_eq_left h4]
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_append_right (by omega)]
            have hjd : (putNat d)[j - (putNat s).length]'(by omega) = (putNat d)[d]'(by simp [putNat]) :=
              getElem_congr_idx (by omega)
            rw [hjd]
            simp [putNat]
          · rw [ite_eq_right h4]
            by_cases h5 : j < s + 1 + (d + 1) + s * d
            · rw [dite_eq_left h5]
              let off := j - (s + 1 + (d + 1))
              have hoff : off < s * d := by omega
              let row : Fin s := ⟨off / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr hoff⟩
              let bit : Fin d := ⟨off % d, Nat.mod_lt off hd_pos⟩
              have hj_eq : j = s + d + 2 + d * row.val + bit.val := by
                have := Nat.div_add_mod off d
                dsimp [row, bit, off] at *; omega
              have hfr := factorTape_read bits tail row bit
              rw [Input.read, dite_eq_left (by rw [← hj_eq]; exact hj)] at hfr
              have heq_bit : (putNat s ++ putNat d ++ rows ++ tail)[j]'(by
                    simpa [operandTape, factorTape, Input.ofList, rows, tail, bits] using hj) =
                  (factorTape bits tail).bit ⟨s + d + 2 + d * row.val + bit.val, by
                    rw [← hj_eq]; exact hj⟩ := by
                change (putNat s ++ putNat d ++ rows ++ tail)[j]'_ =
                  (putNat s ++ putNat d ++ rows ++ tail)[s + d + 2 + d * row.val + bit.val]'_
                exact getElem_congr_idx hj_eq
              rw [heq_bit, hfr]
              change _ = (crtFactors n row).getLsbD bit.val
              rw [BitVec.getLsbD_eq_getElem bit.isLt, BitVec.getElem_eq_testBit_toNat, crtFactors_toNat]
            · rw [dite_eq_right h5]
              rw [List.getElem_append_right (by omega)]
              by_cases h6 : j < s + 1 + (d + 1) + s * d + K
              · rw [ite_eq_left h6]
                dsimp only [tail]
                rw [List.getElem_append_left (by omega)]
                have hsub : j - (putNat s ++ putNat d ++ rows).length < K := by omega
                simp only [putNat]
                rw [List.getElem_append_left (by rw [List.length_replicate]; exact hsub)]
                simp
              · rw [ite_eq_right h6]
                dsimp only [tail]
                by_cases h7 : j = s + 1 + (d + 1) + s * d + K
                · rw [List.getElem_append_left (by omega)]
                  have hjk : (putNat K)[j - (putNat s ++ putNat d ++ rows).length]'(by omega) =
                      (putNat K)[K]'(by simp [putNat]) := getElem_congr_idx (by omega)
                  rw [hjk]
                  simp [putNat]
                · rw [List.getElem_append_right (by omega)]
                  simp [crtDivisor, BitVec.getLsbD_ofNat]
  · rw [Input.read, dite_eq_right (by omega), Input.read, dite_eq_right hj]

/-! ### Direct `W_i⁻¹ % q_i` counter machine on `operandTape` -/

/-- Read row `rowExpr` (of width `reg 2` bits starting at `reg 0`) into `outReg`,
using scratch registers `7` (bit cursor) and `8` (power-of-2 weight). -/
def readRowStep (outReg : Fin 9) : Code 9 :=
  .seq (.set outReg (.arith .add (.reg outReg) (.arith .mul (.reg 8) (.bit (.reg 7)))))
    (.seq (.set 8 (.arith .mul (.const 2) (.reg 8))) (bump 7))

def readRowCode (rowExpr : Expr 9) (outReg : Fin 9) : Code 9 :=
  .seq (.set outReg (.const 0))
    (.seq (.set 7 (.arith .add (.reg 0) (.arith .mul rowExpr (.reg 2))))
      (.seq (.set 8 (.const 1))
        (.repeat (.reg 2) (readRowStep outReg))))

/-- Product step over rows `j = reg 5`, skipping `j = position`, accumulating
`reg 4 = (reg 4 * (rowVal j % reg 3)) % reg 3`. -/
def opWeightStep : Code 9 :=
  let neqPos : Expr 9 :=
    .arith .add (.arith .less (.reg 5) .position) (.arith .less .position (.reg 5))
  .seq (.branch neqPos
      (.seq (readRowCode (.reg 5) 6)
        (.set 4 (.arith .mod (.arith .mul (.reg 4) (.arith .mod (.reg 6) (.reg 3))) (.reg 3))))
      .skip)
    (bump 5)

/-- Search `u = reg 5 ∈ [0, reg 3)` for `(reg 4 * u) % reg 3 = 1 % reg 3`, storing in `reg 6`. -/
def opInvStep : Code 9 :=
  let lhs : Expr 9 := .arith .mod (.arith .mul (.reg 4) (.reg 5)) (.reg 3)
  let rhs : Expr 9 := .arith .mod (.const 1) (.reg 3)
  let neq : Expr 9 := .arith .add (.arith .less lhs rhs) (.arith .less rhs lhs)
  .seq (.branch neq .skip (.set 6 (.reg 5))) (bump 5)

def operandWeightInvCode : Code 9 :=
  .seq (unary 0 1)
    (.seq (unary 0 2)
      (.seq (readRowCode .position 3)
        (.seq (.set 4 (.arith .mod (.const 1) (.reg 3)))
          (.seq (.set 5 (.const 0))
            (.seq (.repeat (.reg 1) opWeightStep)
              (.seq (.set 5 (.const 0))
                (.seq (.set 6 (.reg 3))
                  (.seq (.repeat (.reg 3) opInvStep)
                    (.set 0 (.reg 6))))))))))

/-- Counter machine on `operandTape` computing `inverseResidue (factors i).toNat (maskCRTWeight ... i)`
directly at position `i`. -/
def operandWeightInv : Query := .counter ⟨8, 2, operandWeightInvCode⟩

private theorem readRowCode_correct {r w b cap : ℕ}
    (factors : Fin r → BitVec w) (divisor : BitVec b) (pos : ℕ)
    (hpos : 0 < cap) (h2 : 2 < cap)
    (hfit_len : (operandTape factors divisor).length < cap)
    (hpow : 2 ^ (w + 1) < cap)
    (rowExpr : Expr 9) (outReg : Fin 9) (h0 : outReg ≠ 0) (h1 : outReg ≠ 1) (h2r : outReg ≠ 2)
    (h7 : outReg ≠ 7) (h8 : outReg ≠ 8)
    (row : Fin r) (s : Fin 9 → Fin cap)
    (hs0 : (s 0).val = r + w + 2) (hs2 : (s 2).val = w)
    (hrow : (rowExpr.eval hpos (operandTape factors divisor) pos s).val = row.val)
    (hrow_eval_indep : ∀ s' : Fin 9 → Fin cap, (∀ k : Fin 9, k ≠ outReg → s' k = s k) →
      (rowExpr.eval hpos (operandTape factors divisor) pos s').val = row.val) :
    let t := operandTape factors divisor
    let u := (readRowCode rowExpr outReg).run hpos t pos s
    (u outReg).val = (factors row).toNat ∧
      ∀ k : Fin 9, k ≠ outReg → k ≠ 7 → k ≠ 8 → u k = s k := by
  let t := operandTape factors divisor
  have hfit_t : t.length < cap := hfit_len
  have h1c : 1 < cap := by omega
  have hlen : t.length = r + w + 3 + r * w + 2 * b := operandTape_length factors divisor
  have hbase_row : r + w + 2 + row.val * w + w ≤ t.length := by
    have hmul : (row.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w (show row.val + 1 ≤ r by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hrow_mul_lt : row.val * w < cap := by omega
  have hstart_lt : r + w + 2 + row.val * w < cap := by omega
  let a1 := (.set outReg (.const 0) : Code 9).run hpos t pos s
  have ha1_row : (rowExpr.eval hpos t pos a1).val = row.val :=
    hrow_eval_indep a1 (fun k hk => Function.update_of_ne hk _ _)
  have ha1_0 : (a1 0).val = r + w + 2 := by simpa [a1, Code.run, Function.update_of_ne h0.symm] using hs0
  have ha1_2 : (a1 2).val = w := by simpa [a1, Code.run, Function.update_of_ne h2r.symm] using hs2
  let a2 := (.set 7 (.arith .add (.reg 0) (.arith .mul rowExpr (.reg 2))) : Code 9).run hpos t pos a1
  let a3 := (.set 8 (.const 1) : Code 9).run hpos t pos a2
  have ha2_7 : (a2 7).val = r + w + 2 + row.val * w := by
    simp only [a2, Code.run, Function.update_self, Expr.eval, Arith.eval, ha1_0, ha1_row, ha1_2,
      Nat.mod_eq_of_lt hrow_mul_lt, Nat.mod_eq_of_lt hstart_lt]
  have ha3_out : (a3 outReg).val = 0 := by
    simp [a3, a2, a1, Code.run, Expr.eval, Function.update_of_ne h7, Function.update_of_ne h8]
  have ha3_7 : (a3 7).val = r + w + 2 + row.val * w := by
    simpa [a3, Code.run, Function.update_of_ne (by decide : (7 : Fin 9) ≠ 8)] using ha2_7
  have ha3_8 : (a3 8).val = 1 := by
    simp [a3, Code.run, Expr.eval, Nat.mod_eq_of_lt h1c]
  have ha3_2 : (a3 2).val = w := by
    simpa [a3, a2, Code.run, Function.update_of_ne (by decide : (2 : Fin 9) ≠ 8),
      Function.update_of_ne (by decide : (2 : Fin 9) ≠ 7)] using ha1_2
  have ha3_other (k : Fin 9) (hko : k ≠ outReg) (hk7 : k ≠ 7) (hk8 : k ≠ 8) : a3 k = s k := by
    simp [a3, a2, a1, Code.run, Function.update_of_ne hk8, Function.update_of_ne hk7,
      Function.update_of_ne hko]
  let f := (readRowStep outReg).run hpos t pos
  let pref (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, 2 ^ j * ((factors row).toNat.testBit j).toNat
  have hpref_lt (k : ℕ) (hk : k ≤ w) : pref k < 2 ^ k := by
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      rw [show pref (k + 1) = pref k + 2 ^ k * ((factors row).toNat.testBit k).toNat from
        Finset.sum_range_succ _ k]
      have h1 := ih (by omega)
      have hb : ((factors row).toNat.testBit k).toNat ≤ 1 := by
        cases (factors row).toNat.testBit k <;> decide
      have hmul : 2 ^ k * ((factors row).toNat.testBit k).toNat ≤ 2 ^ k := by
        simpa using Nat.mul_le_mul_left (2 ^ k) hb
      rw [pow_succ, Nat.mul_two]; omega
  have hinv : ∀ k ≤ w,
      ((f^[k] a3) outReg).val = pref k ∧
      ((f^[k] a3) 7).val = r + w + 2 + row.val * w + k ∧
      ((f^[k] a3) 8).val = 2 ^ k ∧
      (∀ m : Fin 9, m ≠ outReg → m ≠ 7 → m ≠ 8 → (f^[k] a3) m = s m) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simpa [pref] using ha3_out, by simpa using ha3_7, by simpa using ha3_8, ha3_other⟩
    | succ k ih =>
      intro hk
      obtain ⟨hout, h7k, h8k, hoth⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hk_lt : k < w := by omega
      have hread : t.read (r + w + 2 + row.val * w + k) = (factors row).toNat.testBit k := by
        have hfr := factorTape_read
          (fun ij : Fin r × Fin w => (factors ij.1).getLsbD ij.2.val)
          (putNat b ++ List.ofFn (fun j : Fin b => divisor.getLsbD j.val))
          row ⟨k, hk_lt⟩
        have hidx : r + w + 2 + w * row.val + k = r + w + 2 + row.val * w + k := by
          rw [Nat.mul_comm]
        rw [hidx] at hfr
        have hfr' : t.read (r + w + 2 + row.val * w + k) = (factors row).getLsbD k := hfr
        rw [hfr', BitVec.getLsbD_eq_getElem hk_lt, BitVec.getElem_eq_testBit_toNat]
      have hbit_lt : (t.read (r + w + 2 + row.val * w + k)).toNat < cap := by
        cases t.read _ <;> simp [h1c, hpos]
      have h2k_le : 2 ^ (k + 1) < cap :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hpow
      have h2k_lt : 2 ^ k < cap := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hpow
      have hmul_le : 2 ^ k * (t.read (r + w + 2 + row.val * w + k)).toNat ≤ 2 ^ k := by
        cases t.read _ <;> simp
      have hmul_lt : 2 ^ k * (t.read (r + w + 2 + row.val * w + k)).toNat < cap := by omega
      have hsum_lt : pref k + 2 ^ k * (t.read (r + w + 2 + row.val * w + k)).toNat < cap := by
        have := hpref_lt k (by omega)
        have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
        omega
      have hnext7 : r + w + 2 + row.val * w + k + 1 < cap := by omega
      let st := f^[k] a3
      let g1 := (.set outReg (.arith .add (.reg outReg) (.arith .mul (.reg 8) (.bit (.reg 7)))) : Code 9).run hpos t pos st
      let g2 := (.set 8 (.arith .mul (.const 2) (.reg 8)) : Code 9).run hpos t pos g1
      let g3 := (bump 7 : Code 9).run hpos t pos g2
      have hstep_eq : f st = g3 := rfl
      have hg1_out : (g1 outReg).val = pref (k + 1) := by
        simp only [g1, st, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hout, h8k, h7k]
        rw [Nat.mod_eq_of_lt hbit_lt, Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hsum_lt, hread]
        dsimp only [pref]
        exact (Finset.sum_range_succ (fun j => 2 ^ j * ((factors row).toNat.testBit j).toNat) k).symm
      have hg1_7 : (g1 7).val = r + w + 2 + row.val * w + k := by
        simpa [g1, Code.run, Function.update_of_ne h7.symm] using h7k
      have hg1_8 : (g1 8).val = 2 ^ k := by
        simpa [g1, Code.run, Function.update_of_ne h8.symm] using h8k
      have hg2_out : (g2 outReg).val = pref (k + 1) := by
        simpa [g2, Code.run, Function.update_of_ne h8] using hg1_out
      have hg2_7 : (g2 7).val = r + w + 2 + row.val * w + k := by
        simpa [g2, Code.run, Function.update_of_ne (by decide : (7 : Fin 9) ≠ 8)] using hg1_7
      have hg2_8 : (g2 8).val = 2 ^ (k + 1) := by
        simp only [g2, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hg1_8,
          Nat.mod_eq_of_lt h2, ← pow_succ', Nat.mod_eq_of_lt h2k_le]
      have hg3_out : (g3 outReg).val = pref (k + 1) := by
        simpa [g3, bump, Code.run, Function.update_of_ne h7] using hg2_out
      have hg3_7 : (g3 7).val = r + w + 2 + row.val * w + (k + 1) := by
        simp only [g3, bump, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hg2_7,
          Nat.mod_eq_of_lt h1c]
        rw [Nat.mod_eq_of_lt hnext7, Nat.add_assoc]
      have hg3_8 : (g3 8).val = 2 ^ (k + 1) := by
        simpa [g3, bump, Code.run, Function.update_of_ne (by decide : (8 : Fin 9) ≠ 7)] using hg2_8
      have hg3_oth (m : Fin 9) (hmo : m ≠ outReg) (hm7 : m ≠ 7) (hm8 : m ≠ 8) : g3 m = s m := by
        simpa [g3, g2, g1, bump, Code.run, Function.update_of_ne hm7,
          Function.update_of_ne hm8, Function.update_of_ne hmo] using hoth m hmo hm7 hm8
      exact ⟨by rw [show f (f^[k] a3) = g3 from hstep_eq]; exact hg3_out,
        by rw [show f (f^[k] a3) = g3 from hstep_eq]; exact hg3_7,
        by rw [show f (f^[k] a3) = g3 from hstep_eq]; exact hg3_8,
        fun m hmo hm7 hm8 => by rw [show f (f^[k] a3) = g3 from hstep_eq]; exact hg3_oth m hmo hm7 hm8⟩
  have hfin := hinv w le_rfl
  change ((f^[(a3 2).val] a3) outReg).val = _ ∧
    ∀ k : Fin 9, k ≠ outReg → k ≠ 7 → k ≠ 8 → (f^[(a3 2).val] a3) k = s k
  rw [ha3_2]
  refine ⟨?_, hfin.2.2.2⟩
  rw [hfin.1]
  have hsum_fin : pref w = ∑ j : Fin w, 2 ^ j.val * ((factors row).toNat.testBit j.val).toNat := by
    dsimp [pref]; exact (Fin.sum_univ_eq_sum_range _ w).symm
  rw [hsum_fin]
  exact maskBinary_weight w (factors row).toNat (factors row).isLt

theorem operandWeightInv_eval (n : ℕ) (i : Fin (maskCRTSize n)) :
    operandWeightInv.eval (operandTape (crtFactors n) (crtDivisor n)) i.val =
      inverseResidue (allSortedModulus (maskCRTLimit n) i)
        (maskCRTWeight (allSortedModulus (maskCRTLimit n)) i)
        (maskCRTWeight_coprime _ (allSortedModulus_pair n) i) := by
  let s := maskCRTSize n
  let d := maskCRTDigits n
  let K := maskCRTLimit n
  let t := operandTape (crtFactors n) (crtDivisor n)
  let L := t.length
  let cap := (L + 2) ^ 3
  have hL : L = s + d + 3 + s * d + 2 * K := operandTape_length (crtFactors n) (crtDivisor n)
  have hK7 : 7 ≤ K := le_max_left _ _
  have hs_pos : 0 < s := maskCRTSize_pos n
  have hd_pos : 0 < d := maskCRTDigits_pos n
  have h2d : 2 ^ d ≤ 2 * (K + 1) := two_pow_clog_le_two_mul (by omega)
  have hpow_cap : 2 ^ (d + 1) < cap := by
    have h1 : 2 ^ (d + 1) ≤ 4 * (K + 1) := by rw [pow_succ]; omega
    have h2 : 4 * (K + 1) < (L + 2) ^ 2 := by rw [pow_two]; nlinarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by decide)))
  have hpos : 0 < cap := by positivity
  have h1 : 1 < cap := by
    have : 2 ^ 3 ≤ cap := Nat.pow_le_pow_left (by omega) 3; omega
  have h2 : 2 < cap := by
    have : 2 ^ 3 ≤ cap := Nat.pow_le_pow_left (by omega) 3; omega
  have hL_lt : L < cap := by
    have : L + 2 ≤ cap := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _; omega
  let qFn : Fin s → ℕ := allSortedModulus K
  let qi := qFn i
  have hqi_pos : 0 < qi := (allSortedModulus_bounds n i).1
  have hqi_le : qi ≤ K := (allSortedModulus_bounds n i).2
  have hqi_lt : qi < cap := by omega
  have hqi_sq : qi * qi < cap := by
    have h1' : qi * qi ≤ K * K := Nat.mul_le_mul hqi_le hqi_le
    have hKL : K < L + 2 := by omega
    have h2' : K * K < (L + 2) ^ 2 := by rw [pow_two]; nlinarith
    exact lt_of_le_of_lt h1' (lt_of_lt_of_le h2' (Nat.pow_le_pow_right (by omega) (by decide)))
  have hi_lt : i.val < cap := by have := i.isLt; omega
  let z : Fin 9 → Fin cap := fun _ => ⟨0, hpos⟩
  let u1 := (unary 0 1 : Code 9).run hpos t i.val z
  let u2 := (unary 0 2 : Code 9).run hpos t i.val u1
  let bitsTail := List.ofFn (fun k : Fin (s * d) =>
    (crtFactors n (finProdFinEquiv.symm k).1).getLsbD (finProdFinEquiv.symm k).2.val) ++
    (putNat K ++ List.ofFn (fun k : Fin K => (crtDivisor n).getLsbD k.val))
  have ht_raw1 : t = Input.ofList ([] ++ putNat s ++ (putNat d ++ bitsTail)) := by
    simp only [t, operandTape, factorTape, bitsTail, Function.comp_def, List.nil_append, List.append_assoc]; rfl
  have ht_raw2 : t = Input.ofList (putNat s ++ putNat d ++ bitsTail) := by
    simp only [t, operandTape, factorTape, bitsTail, Function.comp_def, List.append_assoc]; rfl
  obtain ⟨hu1_0, hu1_1, hu1_rest⟩ := unary_correct t i.val h1 z 0 1 (by decide) []
    (putNat d ++ bitsTail) s ht_raw1 hL_lt rfl
  obtain ⟨hu2_0, hu2_2, hu2_rest⟩ := unary_correct t i.val h1 u1 0 2 (by decide) (putNat s)
    bitsTail d ht_raw2 hL_lt (by simpa [putNat_length] using hu1_0)
  have hu2_0' : (u2 0).val = s + d + 2 := by
    change (u2 0).val = (putNat s).length + (putNat d).length at hu2_0
    rw [putNat_length, putNat_length] at hu2_0; omega
  have hu2_1 : (u2 1).val = s := by
    have h12 : u2 1 = u1 1 := hu2_rest 1 (by decide) (by decide)
    rw [h12]; exact hu1_1
  -- Step 1: read row i into reg 3
  let u3 := (readRowCode .position 3).run hpos t i.val u2
  obtain ⟨hu3_3, hu3_oth⟩ := readRowCode_correct (crtFactors n) (crtDivisor n) i.val
    hpos h2 hL_lt hpow_cap .position 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    i u2 hu2_0' hu2_2 (by simp [Expr.eval, Nat.mod_eq_of_lt hi_lt])
    (fun _ _ => by simp [Expr.eval, Nat.mod_eq_of_lt hi_lt])
  have hu3_3' : (u3 3).val = qi := hu3_3.trans (crtFactors_toNat n i)
  have hu3_0 : (u3 0).val = s + d + 2 := (congrArg Fin.val (hu3_oth 0 (by decide) (by decide) (by decide))).trans hu2_0'
  have hu3_1 : (u3 1).val = s := (congrArg Fin.val (hu3_oth 1 (by decide) (by decide) (by decide))).trans hu2_1
  have hu3_2 : (u3 2).val = d := (congrArg Fin.val (hu3_oth 2 (by decide) (by decide) (by decide))).trans hu2_2
  -- Step 2: compute W_i % qi in reg 4
  let u4 := (.set 4 (.arith .mod (.const 1) (.reg 3)) : Code 9).run hpos t i.val u3
  let u5 := (.set 5 (.const 0) : Code 9).run hpos t i.val u4
  have hu5_0 : (u5 0).val = s + d + 2 := by
    simp only [u5, u4, Code.run, Function.update_of_ne (by decide : (0 : Fin 9) ≠ 5),
      Function.update_of_ne (by decide : (0 : Fin 9) ≠ 4)]; exact hu3_0
  have hu5_1 : (u5 1).val = s := by
    simp only [u5, u4, Code.run, Function.update_of_ne (by decide : (1 : Fin 9) ≠ 5),
      Function.update_of_ne (by decide : (1 : Fin 9) ≠ 4)]; exact hu3_1
  have hu5_2 : (u5 2).val = d := by
    simp only [u5, u4, Code.run, Function.update_of_ne (by decide : (2 : Fin 9) ≠ 5),
      Function.update_of_ne (by decide : (2 : Fin 9) ≠ 4)]; exact hu3_2
  have hu5_3 : (u5 3).val = qi := by
    simp only [u5, u4, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5),
      Function.update_of_ne (by decide : (3 : Fin 9) ≠ 4)]; exact hu3_3'
  have hu5_4 : (u5 4).val = 1 % qi := by
    simp only [u5, u4, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5),
      Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hu3_3',
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ((Nat.mod_lt 1 hqi_pos).trans hqi_lt)]
  have hu5_5 : (u5 5).val = 0 := by simp only [u5, Code.run, Function.update_self, Expr.eval, Fin.val_mk, Nat.zero_mod]
  let fW := opWeightStep.run hpos t i.val
  let prodPref (k : ℕ) : ℕ :=
    ∏ j : Fin s, if j.val < k ∧ j ≠ i then qFn j else 1
  have hprod_zero : prodPref 0 = 1 := by simp [prodPref]
  have hprod_succ (k : ℕ) (hk : k < s) :
      prodPref (k + 1) = prodPref k * (if k = i.val then 1 else qFn ⟨k, hk⟩) := by
    let kf : Fin s := ⟨k, hk⟩
    have hsplit : ∀ j : Fin s,
        (if j.val < k + 1 ∧ j ≠ i then qFn j else 1) =
        (if j.val < k ∧ j ≠ i then qFn j else 1) *
          (if j = kf ∧ k ≠ i.val then qFn j else 1) := by
      intro j
      by_cases hjk : j = kf
      · subst hjk
        have hlt : ¬ (k < k) := Nat.lt_irrefl k
        by_cases hki : k = i.val
        · have hji : kf = i := Fin.ext hki
          simp [kf, hki, hji]
        · have hji : kf ≠ i := fun h => hki (congrArg Fin.val h)
          simp [kf, hki, hji]
      · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hjk, hiff]
    dsimp only [prodPref]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hki : k = i.val
    · simp [hki]
    · rw [Finset.prod_eq_single kf]
      · simp [hki, kf]
      · intro j _ hj; simp [hj]
      · simp
  have hprod_all : prodPref s = maskCRTWeight qFn i := by
    change (∏ j : Fin s, if j.val < s ∧ j ≠ i then qFn j else 1) =
      ∏ j ∈ Finset.univ.erase i, qFn j
    rw [show Finset.univ.erase i = Finset.univ.filter (fun j : Fin s => j ≠ i) by ext; simp,
      Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    simp [j.isLt]
  have hinvW : ∀ k ≤ s,
      ((fW^[k] u5) 0).val = s + d + 2 ∧
      ((fW^[k] u5) 1).val = s ∧
      ((fW^[k] u5) 2).val = d ∧
      ((fW^[k] u5) 3).val = qi ∧
      ((fW^[k] u5) 4).val = prodPref k % qi ∧
      ((fW^[k] u5) 5).val = k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Function.iterate_zero_apply, hprod_zero]
      exact ⟨hu5_0, hu5_1, hu5_2, hu5_3, hu5_4, hu5_5⟩
    | succ k ih =>
      intro hk
      obtain ⟨h0k, h1k, h2k, h3k, h4k, h5k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      let st := fW^[k] u5
      have h5st : (st 5).val = k := h5k
      have hk_lt : k < s := by omega
      have hk_cap : k < cap := by omega
      have hk1_cap : k + 1 < cap := by omega
      have hneq_eval : (((.arith .add (.arith .less (.reg 5) .position) (.arith .less .position (.reg 5)) : Expr 9).eval hpos t i.val st).val) =
          if k = i.val then 0 else 1 := by
        simp only [Expr.eval, Arith.eval, Fin.val_mk, h5st, Nat.mod_eq_of_lt hi_lt]
        rcases lt_trichotomy k i.val with h | h | h
        · simp [h, Nat.not_lt_of_ge h.le, Nat.mod_eq_of_lt h1, h.ne]
        · simp [h]
        · simp [h, Nat.not_lt_of_ge h.le, Nat.mod_eq_of_lt h1, h.ne.symm]
      by_cases hki : k = i.val
      · have hbr : fW st = (bump 5 : Code 9).run hpos t i.val st := by
          dsimp only [fW, opWeightStep, Code.run]
          rw [hneq_eval, ite_eq_left hki, ite_eq_left rfl]
        have hb0 : (((bump 5 : Code 9).run hpos t i.val st) 0).val = s + d + 2 := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (0 : Fin 9) ≠ 5)]; exact h0k
        have hb1 : (((bump 5 : Code 9).run hpos t i.val st) 1).val = s := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (1 : Fin 9) ≠ 5)]; exact h1k
        have hb2 : (((bump 5 : Code 9).run hpos t i.val st) 2).val = d := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (2 : Fin 9) ≠ 5)]; exact h2k
        have hb3 : (((bump 5 : Code 9).run hpos t i.val st) 3).val = qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5)]; exact h3k
        have hb4 : (((bump 5 : Code 9).run hpos t i.val st) 4).val = prodPref (k + 1) % qi := by
          rw [hprod_succ k hk_lt, ite_eq_left hki, Nat.mul_one]
          simp only [bump, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5)]; exact h4k
        have hb5 : (((bump 5 : Code 9).run hpos t i.val st) 5).val = k + 1 := by
          simp only [bump, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, h5st,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk1_cap]
        change (fW st 0).val = _ ∧ (fW st 1).val = _ ∧ (fW st 2).val = _ ∧
          (fW st 3).val = _ ∧ (fW st 4).val = _ ∧ (fW st 5).val = _
        rw [hbr]; exact ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
      · let kf : Fin s := ⟨k, hk_lt⟩
        let rd := (readRowCode (.reg 5) 6).run hpos t i.val st
        obtain ⟨hrd6, hrd_oth⟩ := readRowCode_correct (crtFactors n) (crtDivisor n) i.val
          hpos h2 hL_lt hpow_cap (.reg 5) 6 (by decide) (by decide) (by decide) (by decide) (by decide)
          kf st h0k h2k h5k (fun s' hs' => by
            change (s' 5).val = k; rw [hs' 5 (by decide)]; exact h5k)
        have hrd6' : (rd 6).val = qFn kf := hrd6.trans (crtFactors_toNat n kf)
        have hrd0 : (rd 0).val = s + d + 2 := (congrArg Fin.val (hrd_oth 0 (by decide) (by decide) (by decide))).trans h0k
        have hrd1 : (rd 1).val = s := (congrArg Fin.val (hrd_oth 1 (by decide) (by decide) (by decide))).trans h1k
        have hrd2 : (rd 2).val = d := (congrArg Fin.val (hrd_oth 2 (by decide) (by decide) (by decide))).trans h2k
        have hrd3 : (rd 3).val = qi := (congrArg Fin.val (hrd_oth 3 (by decide) (by decide) (by decide))).trans h3k
        have hrd4 : (rd 4).val = prodPref k % qi := (congrArg Fin.val (hrd_oth 4 (by decide) (by decide) (by decide))).trans h4k
        have hrd5 : (rd 5).val = k := (congrArg Fin.val (hrd_oth 5 (by decide) (by decide) (by decide))).trans h5k
        let acc := (.set 4 (.arith .mod (.arith .mul (.reg 4) (.arith .mod (.reg 6) (.reg 3))) (.reg 3)) : Code 9).run hpos t i.val rd
        have hbr : fW st = (bump 5 : Code 9).run hpos t i.val acc := by
          dsimp only [fW, opWeightStep, Code.run]
          rw [hneq_eval, ite_eq_right hki, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
          rfl
        have h4_lt : prodPref k % qi < qi := Nat.mod_lt _ hqi_pos
        have h6_lt : qFn kf % qi < qi := Nat.mod_lt _ hqi_pos
        have hmul_lt : (prodPref k % qi) * (qFn kf % qi) < cap :=
          (Nat.mul_lt_mul_of_lt_of_le h4_lt h6_lt.le hqi_pos).trans hqi_sq
        have hacc4 : (acc 4).val = prodPref (k + 1) % qi := by
          simp only [acc, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hrd4, hrd6', hrd3,
            Nat.mod_eq_of_lt (h6_lt.trans hqi_lt), Nat.mod_eq_of_lt hmul_lt,
            Nat.mod_eq_of_lt ((Nat.mod_lt _ hqi_pos).trans hqi_lt),
            hprod_succ k hk_lt, ite_eq_right hki, ← Nat.mul_mod]
          rfl
        have hacc5 : (acc 5).val = k := by
          simp only [acc, Code.run, Function.update_of_ne (by decide : (5 : Fin 9) ≠ 4)]; exact hrd5
        have hb0 : (((bump 5 : Code 9).run hpos t i.val acc) 0).val = s + d + 2 := by
          simp only [bump, acc, Code.run, Function.update_of_ne (by decide : (0 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (0 : Fin 9) ≠ 4)]; exact hrd0
        have hb1 : (((bump 5 : Code 9).run hpos t i.val acc) 1).val = s := by
          simp only [bump, acc, Code.run, Function.update_of_ne (by decide : (1 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (1 : Fin 9) ≠ 4)]; exact hrd1
        have hb2 : (((bump 5 : Code 9).run hpos t i.val acc) 2).val = d := by
          simp only [bump, acc, Code.run, Function.update_of_ne (by decide : (2 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (2 : Fin 9) ≠ 4)]; exact hrd2
        have hb3 : (((bump 5 : Code 9).run hpos t i.val acc) 3).val = qi := by
          simp only [bump, acc, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (3 : Fin 9) ≠ 4)]; exact hrd3
        have hb4 : (((bump 5 : Code 9).run hpos t i.val acc) 4).val = prodPref (k + 1) % qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5)]; exact hacc4
        have hb5 : (((bump 5 : Code 9).run hpos t i.val acc) 5).val = k + 1 := by
          simp only [bump, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, hacc5,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk1_cap]
        change (fW st 0).val = _ ∧ (fW st 1).val = _ ∧ (fW st 2).val = _ ∧
          (fW st 3).val = _ ∧ (fW st 4).val = _ ∧ (fW st 5).val = _
        rw [hbr]; exact ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
  let u6 := fW^[(u5 1).val] u5
  have hu6_eq : u6 = fW^[s] u5 := by dsimp only [u6]; rw [hu5_1]
  have hu6 := hinvW s le_rfl
  have hu6_3 : (u6 3).val = qi := by rw [hu6_eq]; exact hu6.2.2.2.1
  have hu6_4 : (u6 4).val = maskCRTWeight qFn i % qi := by rw [hu6_eq, hu6.2.2.2.2.1, hprod_all]
  -- Step 3: search inverse u < qi in reg 6
  let u7 := (.set 5 (.const 0) : Code 9).run hpos t i.val u6
  let u8 := (.set 6 (.reg 3) : Code 9).run hpos t i.val u7
  have hu8_3 : (u8 3).val = qi := by
    simp only [u8, u7, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 6),
      Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5)]; exact hu6_3
  have hu8_4 : (u8 4).val = maskCRTWeight qFn i % qi := by
    simp only [u8, u7, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5)]; exact hu6_4
  have hu8_5 : (u8 5).val = 0 := by
    simp only [u8, u7, Code.run, Function.update_of_ne (by decide : (5 : Fin 9) ≠ 6),
      Function.update_self, Expr.eval, Fin.val_mk, Nat.zero_mod]
  have hu8_6 : (u8 6).val = qi := by
    simp only [u8, u7, Code.run, Function.update_self, Expr.eval,
      Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5)]; exact hu6_3
  let invVal := inverseResidue qi (maskCRTWeight qFn i) (maskCRTWeight_coprime qFn (allSortedModulus_pair n) i)
  obtain ⟨hinv_lt, hinv_uniq⟩ := inverseResidue_match qi (maskCRTWeight qFn i)
    (maskCRTWeight_coprime qFn (allSortedModulus_pair n) i) hqi_pos
  let fI := opInvStep.run hpos t i.val
  have hinvI : ∀ k ≤ qi,
      ((fI^[k] u8) 3).val = qi ∧
      ((fI^[k] u8) 4).val = maskCRTWeight qFn i % qi ∧
      ((fI^[k] u8) 5).val = k ∧
      ((fI^[k] u8) 6).val = if invVal < k then invVal else qi := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Function.iterate_zero_apply, Nat.not_lt_zero, ite_false]
      exact ⟨hu8_3, hu8_4, hu8_5, hu8_6⟩
    | succ k ih =>
      intro hk
      obtain ⟨h3k, h4k, h5k, h6k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      let st := fI^[k] u8
      have h3st : (st 3).val = qi := h3k
      have h4st : (st 4).val = maskCRTWeight qFn i % qi := h4k
      have h5st : (st 5).val = k := h5k
      have hk_lt : k < qi := by omega
      have h4_lt : maskCRTWeight qFn i % qi < qi := Nat.mod_lt _ hqi_pos
      have hmul_lt : (maskCRTWeight qFn i % qi) * k < cap :=
        (Nat.mul_lt_mul_of_lt_of_le h4_lt hk_lt.le hqi_pos).trans hqi_sq
      have hm_lt : ((maskCRTWeight qFn i % qi) * k) % qi < cap := (Nat.mod_lt _ hqi_pos).trans hqi_lt
      have hg_lt : 1 % qi < cap := (Nat.mod_lt _ hqi_pos).trans hqi_lt
      have hneq_eval : (((.arith .add (.arith .less
            (.arith .mod (.arith .mul (.reg 4) (.reg 5)) (.reg 3))
            (.arith .mod (.const 1) (.reg 3)))
          (.arith .less (.arith .mod (.const 1) (.reg 3))
            (.arith .mod (.arith .mul (.reg 4) (.reg 5)) (.reg 3))) : Expr 9).eval hpos t i.val st).val) =
          if ((maskCRTWeight qFn i % qi) * k) % qi = 1 % qi then 0 else 1 := by
        simp only [Expr.eval, Arith.eval, Fin.val_mk, h3st, h4st, h5st, Nat.mod_eq_of_lt h1,
          Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hg_lt]
        rcases lt_trichotomy (((maskCRTWeight qFn i % qi) * k) % qi) (1 % qi) with h | h | h
        · simp only [h, Nat.not_lt_of_ge h.le, h.ne, ↓reduceIte, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt h1]
        · simp only [h, lt_self_iff_false, ↓reduceIte, Nat.zero_mod, Nat.add_zero]
        · simp only [h, Nat.not_lt_of_ge h.le, h.ne.symm, ↓reduceIte, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt h1]
      have hiff := hinv_uniq k hk_lt
      have hk1_cap : k + 1 < cap := by omega
      by_cases hmatch : k = invVal
      · have hmod_eq : ((maskCRTWeight qFn i % qi) * k) % qi = 1 % qi := hiff.mpr hmatch
        have hstep : fI st =
            (bump 5 : Code 9).run hpos t i.val ((.set 6 (.reg 5) : Code 9).run hpos t i.val st) := by
          dsimp only [fI, opInvStep, Code.run]
          rw [hneq_eval, ite_eq_left hmod_eq, ite_eq_left rfl]
        have hi3 : (((bump 5 : Code 9).run hpos t i.val ((.set 6 (.reg 5) : Code 9).run hpos t i.val st)) 3).val = qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (3 : Fin 9) ≠ 6)]; exact h3k
        have hi4 : (((bump 5 : Code 9).run hpos t i.val ((.set 6 (.reg 5) : Code 9).run hpos t i.val st)) 4).val =
            maskCRTWeight qFn i % qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5),
            Function.update_of_ne (by decide : (4 : Fin 9) ≠ 6)]; exact h4k
        have hi5 : (((bump 5 : Code 9).run hpos t i.val ((.set 6 (.reg 5) : Code 9).run hpos t i.val st)) 5).val = k + 1 := by
          simp only [bump, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk,
            Function.update_of_ne (by decide : (5 : Fin 9) ≠ 6), h5st,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk1_cap]
        have hi6 : (((bump 5 : Code 9).run hpos t i.val ((.set 6 (.reg 5) : Code 9).run hpos t i.val st)) 6).val =
            if invVal < k + 1 then invVal else qi := by
          rw [ite_eq_left (by omega)]
          simp only [bump, Code.run, Function.update_of_ne (by decide : (6 : Fin 9) ≠ 5),
            Function.update_self, Expr.eval]
          exact h5k.trans hmatch
        change (fI st 3).val = _ ∧ (fI st 4).val = _ ∧ (fI st 5).val = _ ∧ (fI st 6).val = _
        rw [hstep]; exact ⟨hi3, hi4, hi5, hi6⟩
      · have hmod_ne : ((maskCRTWeight qFn i % qi) * k) % qi ≠ 1 % qi := fun h => hmatch (hiff.mp h)
        have hstep : fI st = (bump 5 : Code 9).run hpos t i.val st := by
          dsimp only [fI, opInvStep, Code.run]
          rw [hneq_eval, ite_eq_right hmod_ne, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
        have hi3 : (((bump 5 : Code 9).run hpos t i.val st) 3).val = qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (3 : Fin 9) ≠ 5)]; exact h3k
        have hi4 : (((bump 5 : Code 9).run hpos t i.val st) 4).val = maskCRTWeight qFn i % qi := by
          simp only [bump, Code.run, Function.update_of_ne (by decide : (4 : Fin 9) ≠ 5)]; exact h4k
        have hi5 : (((bump 5 : Code 9).run hpos t i.val st) 5).val = k + 1 := by
          simp only [bump, Code.run, Function.update_self, Expr.eval, Arith.eval, Fin.val_mk, h5st,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk1_cap]
        have hi6 : (((bump 5 : Code 9).run hpos t i.val st) 6).val =
            if invVal < k + 1 then invVal else qi := by
          by_cases hlt : invVal < k
          · rw [ite_eq_left (by omega : invVal < k + 1)]
            simp only [bump, Code.run, Function.update_of_ne (by decide : (6 : Fin 9) ≠ 5)]
            rw [h6k, ite_eq_left hlt]
          · rw [ite_eq_right (by omega : ¬(invVal < k + 1))]
            simp only [bump, Code.run, Function.update_of_ne (by decide : (6 : Fin 9) ≠ 5)]
            rw [h6k, ite_eq_right hlt]
        change (fI st 3).val = _ ∧ (fI st 4).val = _ ∧ (fI st 5).val = _ ∧ (fI st 6).val = _
        rw [hstep]; exact ⟨hi3, hi4, hi5, hi6⟩
  have hfinal_eq : operandWeightInv.eval t i.val = ((fI^[(u8 3).val] u8) 6).val := rfl
  rw [hfinal_eq, hu8_3, (hinvI qi le_rfl).2.2.2, ite_eq_left hinv_lt]

/-! ## Section 5: Combined CRT table-bit queries & permutation agreement -/

/-- `crtWeightInvQ nQ` evaluated at `i < maskCRTSize n` returns `W_i⁻¹ % q_i` in sorted order. -/
def crtWeightInvQ (nQ : Query) : Query :=
  .pullback operandWeightInv (crtOperandTape nQ).lengthQuery (crtOperandTape nQ).bitQuery

theorem crtWeightInvQ_eval (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n)
    (i : Fin (maskCRTSize n)) :
    (crtWeightInvQ nQ).eval t i.val =
      inverseResidue (allSortedModulus (maskCRTLimit n) i)
        (maskCRTWeight (allSortedModulus (maskCRTLimit n)) i)
        (maskCRTWeight_coprime _ (allSortedModulus_pair n) i) := by
  change operandWeightInv.eval ((crtOperandTape nQ).output t) i.val = _
  rw [crtOperandTape_output nQ t hn]
  exact operandWeightInv_eval n i

/-- Virtual padding tape of length `B = maskCRTLimit n + n + 4` for `pow2ModMachine` and `geomSumMachine`. -/
def crtSmallPad (nQ : Query) : Transducer :=
  blankLength (addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4))

theorem crtSmallPad_output (nQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n) :
    (crtSmallPad nQ).output t = padding (maskCRTLimit n + n + 4) := by
  have hlen : ((crtSmallPad nQ).output t).length = maskCRTLimit n + n + 4 := by
    change (addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4)).eval t 0 = _
    simp only [addQ_eval, crtLimitQ_eval nQ t hn 0, constQ_eval, hn, smallQuery_eval]
  apply Input.eq_of_read hlen
  intro i
  by_cases hi : i < maskCRTLimit n + n + 4 <;>
    simp [crtSmallPad, blankLength, Transducer.output, Input.read, padding,
      addQ_eval, crtLimitQ_eval nQ t hn 0, constQ_eval, hn, smallQuery_eval,
      Query.eval, CounterMachine.eval, Code.run, hi]

/-- Strict-logspace query computing `2^j % q_i` for `i < s, j ≤ n`. -/
def crtPow2ModQ (nQ iQ jQ : Query) : Query :=
  let B := addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4)
  let q := .reindex (crtModulusAtQ nQ) iQ
  let pos := addQ (mulQ jQ (addQ B (smallQuery 1))) q
  .reindex (.pullback pow2ModMachine (crtSmallPad nQ).lengthQuery (crtSmallPad nQ).bitQuery) pos

theorem crtPow2ModQ_eval (nQ iQ jQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n)
    (idx : ℕ) (i : Fin (maskCRTSize n)) (j : ℕ)
    (hi : iQ.eval t idx = i.val) (hj : jQ.eval t idx = j) (hj_le : j ≤ n) :
    (crtPow2ModQ nQ iQ jQ).eval t idx = 2 ^ j % allSortedModulus (maskCRTLimit n) i := by
  change pow2ModMachine.eval ((crtSmallPad nQ).output t) _ = _
  rw [crtSmallPad_output nQ t hn]
  have hpos : (addQ (mulQ jQ (addQ (addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4))
      (smallQuery 1))) (.reindex (crtModulusAtQ nQ) iQ)).eval t idx =
      j * (maskCRTLimit n + n + 4 + 1) + allSortedModulus (maskCRTLimit n) i := by
    simp only [addQ_eval, mulQ_eval, crtLimitQ_eval nQ t hn idx, constQ_eval, hn,
      smallQuery_eval, hj]
    congr 1
    change (crtModulusAtQ nQ).eval t (iQ.eval t idx) = _
    rw [hi]; exact crtModulusAtQ_eval nQ t hn i
  rw [hpos]
  obtain ⟨hqpos, hqle⟩ := allSortedModulus_bounds n i
  exact pow2ModMachine_eval (maskCRTLimit n + n + 4) j _ hqpos (by omega) (by omega)

/-- Strict-logspace query computing `(∑ k ∈ range n, (u % q_i)^k) % q_i` for `i < s`. -/
def crtGeomSumQ (nQ iQ uQ : Query) : Query :=
  let B := addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4)
  let B1 := addQ B (smallQuery 1)
  let q := .reindex (crtModulusAtQ nQ) iQ
  let uMod := modQ uQ q
  let pos := addQ (mulQ (addQ (mulQ (constQ nQ) B1) q) B1) uMod
  .reindex (.pullback geomSumMachine (crtSmallPad nQ).lengthQuery (crtSmallPad nQ).bitQuery) pos

theorem crtGeomSumQ_eval (nQ iQ uQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n)
    (idx : ℕ) (i : Fin (maskCRTSize n)) (u : ℕ)
    (hi : iQ.eval t idx = i.val) (hu : uQ.eval t idx = u) :
    (crtGeomSumQ nQ iQ uQ).eval t idx =
      (∑ k ∈ Finset.range n, (u % allSortedModulus (maskCRTLimit n) i) ^ k) %
        allSortedModulus (maskCRTLimit n) i := by
  change geomSumMachine.eval ((crtSmallPad nQ).output t) _ = _
  rw [crtSmallPad_output nQ t hn]
  obtain ⟨hqpos, hqle⟩ := allSortedModulus_bounds n i
  have hq : (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx = allSortedModulus (maskCRTLimit n) i := by
    change (crtModulusAtQ nQ).eval t (iQ.eval t idx) = _
    rw [hi]; exact crtModulusAtQ_eval nQ t hn i
  have hpos : (addQ (mulQ (addQ (mulQ (constQ nQ)
        (addQ (addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4)) (smallQuery 1)))
        (Query.reindex (crtModulusAtQ nQ) iQ))
      (addQ (addQ (addQ (crtLimitQ nQ) (constQ nQ)) (smallQuery 4)) (smallQuery 1)))
      (modQ uQ (Query.reindex (crtModulusAtQ nQ) iQ))).eval t idx =
      (n * (maskCRTLimit n + n + 4 + 1) + allSortedModulus (maskCRTLimit n) i) *
        (maskCRTLimit n + n + 4 + 1) + (u % allSortedModulus (maskCRTLimit n) i) := by
    simp only [addQ_eval, mulQ_eval, modQ_eval, crtLimitQ_eval nQ t hn idx, constQ_eval, hn,
      smallQuery_eval, hq, hu]
  rw [hpos]
  exact geomSumMachine_eval (maskCRTLimit n + n + 4) n _ _ hqpos (by omega) (by omega)
    ((Nat.mod_lt u hqpos).le.trans (by omega))

/-- Sorted CRT arm value `arm_i(u, w) < q_i`, matching `maskCRTArmValue` in sorted order. -/
def crtArmValQ (nQ iQ uQ wQ : Query) : Query :=
  let q := Query.reindex (crtModulusAtQ nQ) iQ
  let inv := Query.reindex (crtWeightInvQ nQ) iQ
  let g := crtGeomSumQ nQ iQ uQ
  modQ (mulQ (modQ (mulQ (modQ wQ q) g) q) inv) q

theorem crtArmValQ_eval (nQ iQ uQ wQ : Query) (t : Input) {n : ℕ} (hn : nQ.eval t 0 = n)
    (idx : ℕ) (i : Fin (maskCRTSize n)) (u w : ℕ)
    (hi : iQ.eval t idx = i.val) (hu : uQ.eval t idx = u) (hw : wQ.eval t idx = w) :
    (crtArmValQ nQ iQ uQ wQ).eval t idx =
      maskCRTArmValue n (allSortedModulus (maskCRTLimit n)) (allSortedModulus_pair n) i
        (u % allSortedModulus (maskCRTLimit n) i) (w % allSortedModulus (maskCRTLimit n) i) := by
  let q := allSortedModulus (maskCRTLimit n) i
  let W := maskCRTWeight (allSortedModulus (maskCRTLimit n)) i
  have hqpos : 0 < q := (allSortedModulus_bounds n i).1
  have hq : (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx = q := by
    change (crtModulusAtQ nQ).eval t (iQ.eval t idx) = _
    rw [hi]; exact crtModulusAtQ_eval nQ t hn i
  have hinv : (Query.reindex (crtWeightInvQ nQ) iQ).eval t idx =
      inverseResidue q W (maskCRTWeight_coprime _ (allSortedModulus_pair n) i) := by
    change (crtWeightInvQ nQ).eval t (iQ.eval t idx) = _
    rw [hi]; exact crtWeightInvQ_eval nQ t hn i
  have hg := crtGeomSumQ_eval nQ iQ uQ t hn idx i u hi hu
  change (((wQ.eval t idx % (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx) *
      ((crtGeomSumQ nQ iQ uQ).eval t idx)) % (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx *
      ((Query.reindex (crtWeightInvQ nQ) iQ).eval t idx)) % (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx = _
  rw [hw, hq, hg, hinv]
  have hmod : (((w % q) * ((∑ k ∈ Finset.range n, (u % q) ^ k) % q)) % q *
      inverseResidue q W (maskCRTWeight_coprime _ (allSortedModulus_pair n) i)) % q =
      coefficient q (inverseResidue q W (maskCRTWeight_coprime _ (allSortedModulus_pair n) i))
        ((w % q) * ∑ k ∈ Finset.range n, (u % q) ^ k) := by
    unfold coefficient
    congr 1; congr 1
    rw [Nat.mul_mod (w % q) ((∑ k ∈ Finset.range n, (u % q) ^ k) % q),
      Nat.mod_mod (∑ k ∈ Finset.range n, (u % q) ^ k) q, ← Nat.mul_mod]
  rw [hmod, coefficient_eq_maskCRTTable q W _ (maskCRTWeight_coprime _ (allSortedModulus_pair n) i) hqpos]
  unfold maskCRTArmValue maskCRTTable
  congr 1; congr 1
  simp [ZMod.natCast_mod]

/-- Helper query extracting bit `bitQ` of `scaleQ * ∏_{j ≠ delQ} q_j` from `crtOperandTape nQ`. -/
def crtProductBitQ (nQ delQ scaleQ bitQ : Query) : Query :=
  let tape := crtOperandTape nQ
  let L2 := addQ (constQ tape.lengthQuery) (smallQuery 2)
  let divPos := addQ (mulQ delQ L2) scaleQ
  let digPos := addQ (mulQ divPos (powQ L2 2)) bitQ
  Query.reindex (.pullback sourceProductBit tape.lengthQuery tape.bitQuery) digPos

theorem crtProductBitQ_eval (nQ delQ scaleQ bitQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (idx : ℕ) {del sc bt : ℕ}
    (hdel : delQ.eval t idx = del) (hsc : scaleQ.eval t idx = sc) (hbt : bitQ.eval t idx = bt)
    (hdel_le : del ≤ maskCRTSize n)
    (hsc_le : sc ≤ (operandTape (crtFactors n) (crtDivisor n)).length)
    (hbt_lt : bt < ((operandTape (crtFactors n) (crtDivisor n)).length + 2) ^ 2) :
    ((crtProductBitQ nQ delQ scaleQ bitQ).eval t idx).testBit 0 =
      (sc * ∏ j : Fin (maskCRTSize n), selectedFactors (crtFactors n) del j).testBit bt := by
  let tOp := operandTape (crtFactors n) (crtDivisor n)
  have hlen : (crtOperandTape nQ).lengthQuery.eval t 0 = tOp.length :=
    congrArg Input.length (crtOperandTape_output nQ t hn)
  change (sourceProductBit.eval ((crtOperandTape nQ).output t) _).testBit 0 = _
  rw [crtOperandTape_output nQ t hn]
  have hpos : (addQ (mulQ (addQ (mulQ delQ (addQ (constQ (crtOperandTape nQ).lengthQuery) (smallQuery 2)))
      scaleQ) (powQ (addQ (constQ (crtOperandTape nQ).lengthQuery) (smallQuery 2)) 2)) bitQ).eval t idx =
      digitPosition tOp del sc bt := by
    simp only [addQ_eval, mulQ_eval, powQ_eval, constQ_eval, smallQuery_eval, hlen, hdel, hsc, hbt]
    rfl
  rw [hpos]
  exact sourceProductBit_eval (crtFactors n) (crtDivisor n) del sc bt hdel_le hsc_le hbt_lt

/-- Bit `j` (`j < h + n`) of the sorted CRT arm `(T_i, S_i)` given packed `(u, w)` where
`v = u + 2^d * w` (`v < 2^(2*d)`). -/
def crtArmTableBitQ (nQ iQ vQ jQ : Query) : Query :=
  let K := crtLimitQ nQ
  let d := crtDigitsQ nQ
  let h := crtRoundedWidthQ nQ
  let D := crtScaleQ nQ
  let twoD := twoPowBoundedQ (mulQ (smallQuery 4) (addQ K (smallQuery 2))) d
  let u := modQ vQ twoD
  let w := divQ vQ twoD
  let q := Query.reindex (crtModulusAtQ nQ) iQ
  let arm := crtArmValQ nQ iQ u w
  let roundVal := divQ (subQ (addQ (mulQ D arm) q) (smallQuery 1)) q
  let tBit := bitAtBoundedQ (powQ (mulQ (smallQuery 8) (addQ K (smallQuery 4))) 2) roundVal jQ
  let sBit := crtProductBitQ nQ iQ arm (subQ jQ h)
  chooseLtQ jQ h tBit (modQ sBit (smallQuery 2))

theorem crtArmTableBitQ_eval (nQ iQ vQ jQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (hn_pos : 0 < n) (idx : ℕ)
    (i : Fin (maskCRTSize n)) (u w : ℕ) (hu_lt : u < 2 ^ maskCRTDigits n)
    (hv : vQ.eval t idx = u + 2 ^ maskCRTDigits n * w)
    (hi : iQ.eval t idx = i.val) (j : Fin (maskCRTRoundedWidth n + n))
    (hj : jQ.eval t idx = j.val) :
    let qFn := allSortedModulus (maskCRTLimit n)
    let arm := maskCRTArmValue n qFn (allSortedModulus_pair n) i (u % qFn i) (w % qFn i)
    (crtArmTableBitQ nQ iQ vQ jQ).eval t idx =
      (if j.val < maskCRTRoundedWidth n then
        (⌈(maskCRTScale n : ℝ) * (arm : ℝ) / (qFn i : ℝ)⌉₊).testBit j.val
      else
        (arm * maskCRTWeight qFn i).testBit (j.val - maskCRTRoundedWidth n)).toNat := by
  let K := maskCRTLimit n
  let s := maskCRTSize n
  let d := maskCRTDigits n
  let h := maskCRTRoundedWidth n
  let D := maskCRTScale n
  let qFn : Fin s → ℕ := allSortedModulus K
  let qi := qFn i
  have hqpos : 0 < qi := (allSortedModulus_bounds n i).1
  have hqle : qi ≤ K := (allSortedModulus_bounds n i).2
  have hK7 : 7 ≤ K := le_max_left _ _
  have h2d_le : 2 ^ d ≤ 2 * (K + 1) := two_pow_clog_le_two_mul (by omega)
  have htwoD_eval : (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2)))
      (crtDigitsQ nQ)).eval t idx = 2 ^ d := by
    rw [twoPowBoundedQ_eval]
    · exact congrArg (2 ^ ·) (crtDigitsQ_eval nQ t hn idx)
    · simp only [crtDigitsQ_eval nQ t hn idx, mulQ_eval, smallQuery_eval, addQ_eval,
        crtLimitQ_eval nQ t hn 0]; dsimp only [K, d] at *; omega
  have hu_eval : (modQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2)))
      (crtDigitsQ nQ))).eval t idx = u := by
    rw [modQ_eval, hv, htwoD_eval, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
  have hw_eval : (divQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2)))
      (crtDigitsQ nQ))).eval t idx = w := by
    rw [divQ_eval, hv, htwoD_eval, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hu_lt, Nat.zero_add]
  let arm := maskCRTArmValue n qFn (allSortedModulus_pair n) i (u % qi) (w % qi)
  have harm_eval := crtArmValQ_eval nQ iQ
    (modQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))
    (divQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))
    t hn idx i u w hi hu_eval hw_eval
  have harm_lt : arm < qi :=
    (maskCRTArmValue_bounds n qFn (allSortedModulus_pair n) (fun r => (allSortedModulus_bounds n r).1)
      i u w).1
  have hq_eval : (Query.reindex (crtModulusAtQ nQ) iQ).eval t idx = qi := by
    change (crtModulusAtQ nQ).eval t (iQ.eval t idx) = _; rw [hi]; exact crtModulusAtQ_eval nQ t hn i
  unfold crtArmTableBitQ
  rw [chooseLtQ_eval, hj, crtRoundedWidthQ_eval nQ t hn idx]
  by_cases hjh : j.val < h
  · rw [ite_eq_left hjh]
    have hpow_j : 2 ^ j.val ≤ (8 * (K + 4)) ^ 2 + 2 := by
      have h1 : 2 ^ j.val ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hjh.le
      have h2 : 2 ^ h = 2 ^ maskCRTQuotientBits n * (2 ^ maskCRTQuotientBits n * 4) := by
        dsimp [h, maskCRTRoundedWidth, maskCRTRoundBits]; rw [pow_add, pow_add]; rfl
      have h3 : 2 ^ maskCRTQuotientBits n ≤ 2 * (s + 1) := two_pow_clog_le_two_mul (by omega)
      have h4 : s ≤ K + 1 := maskCRTSize_bound n
      have h5 : 2 ^ maskCRTQuotientBits n ≤ 2 * (K + 2) := by omega
      have hsq : 2 ^ maskCRTQuotientBits n * 2 ^ maskCRTQuotientBits n ≤
          (2 * (K + 2)) * (2 * (K + 2)) := Nat.mul_le_mul h5 h5
      calc 2 ^ j.val ≤ 2 ^ h := h1
        _ = 2 ^ maskCRTQuotientBits n * (2 ^ maskCRTQuotientBits n * 4) := h2
        _ ≤ (8 * (K + 4)) ^ 2 + 2 := by nlinarith
    rw [bitAtBoundedQ_eval _ _ _ t idx (by
      simp only [hj, powQ_eval, mulQ_eval, smallQuery_eval, addQ_eval, crtLimitQ_eval nQ t hn 0]
      exact hpow_j)]
    have hrv : (divQ (subQ (addQ (mulQ (crtScaleQ nQ)
          (crtArmValQ nQ iQ (modQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))
            (divQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))))
          (Query.reindex (crtModulusAtQ nQ) iQ)) (smallQuery 1)) (Query.reindex (crtModulusAtQ nQ) iQ)).eval t idx =
        (D * arm + qi - 1) / qi := by
      simp only [divQ_eval, subQ_eval, addQ_eval, mulQ_eval, crtScaleQ_eval nQ t hn idx,
        harm_eval, hq_eval, smallQuery_eval]
      rfl
    rw [hrv, hj]
    have hceil : (D * arm + qi - 1) / qi = ⌈(D : ℝ) * (arm : ℝ) / (qi : ℝ)⌉₊ := by
      have hinv1 := rounded_eq_real qi 1 D arm hqpos
      have hcoeff1 : coefficient qi 1 arm = arm := by
        simp [coefficient, Nat.mod_eq_of_lt harm_lt]
      simpa [rounded, hcoeff1] using hinv1
    rw [hceil]
    dsimp only
    rw [ite_eq_left hjh]
  · rw [ite_eq_right hjh, modQ_eval, smallQuery_eval]
    have hL := operandTape_length (crtFactors n) (crtDivisor n)
    have hsc_le : arm ≤ (operandTape (crtFactors n) (crtDivisor n)).length := by omega
    have hbt_lt : j.val - h < ((operandTape (crtFactors n) (crtDivisor n)).length + 2) ^ 2 := by
      have hj_lt : j.val - h < n := by have := j.isLt; omega
      have hn_le : n ≤ K := le_trans (by nlinarith) (le_max_right 7 _)
      rw [pow_two]; nlinarith
    let armQ := crtArmValQ nQ iQ
      (modQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))
      (divQ vQ (twoPowBoundedQ (mulQ (smallQuery 4) (addQ (crtLimitQ nQ) (smallQuery 2))) (crtDigitsQ nQ)))
    have hpb := crtProductBitQ_eval nQ iQ armQ
      (subQ jQ (crtRoundedWidthQ nQ)) t hn idx hi harm_eval
      (by simp only [subQ_eval, hj, crtRoundedWidthQ_eval nQ t hn idx]; rfl)
      i.isLt.le hsc_le hbt_lt
    have hsel : (∏ r : Fin s, selectedFactors (crtFactors n) i.val r) = maskCRTWeight qFn i := by
      rw [selectedProduct_erase (crtFactors n) i]
      unfold maskCRTWeight
      apply Finset.prod_congr rfl
      intro r _; exact crtFactors_toNat n r
    rw [hsel] at hpb
    have hbit_eq : ((crtProductBitQ nQ iQ armQ (subQ jQ (crtRoundedWidthQ nQ))).eval t idx % 2) =
        (((crtProductBitQ nQ iQ armQ (subQ jQ (crtRoundedWidthQ nQ))).eval t idx).testBit 0).toNat := by
      rw [Nat.testBit_zero]
      have hlt2 : (crtProductBitQ nQ iQ armQ (subQ jQ (crtRoundedWidthQ nQ))).eval t idx % 2 < 2 :=
        Nat.mod_lt _ (by decide)
      interval_cases ((crtProductBitQ nQ iQ armQ (subQ jQ (crtRoundedWidthQ nQ))).eval t idx % 2) <;> rfl
    rw [hbit_eq, hpb]
    dsimp only
    rw [ite_eq_right hjh]

/-- Bit `j < n` of `k * M` (for `k < 2 ^ maskCRTQuotientBits n`), where `M = ∏ i, maskCRTModulus n i`. -/
def crtCorrBitQ (nQ kQ jQ : Query) : Query :=
  modQ (crtProductBitQ nQ (crtSizeQ nQ) kQ jQ) (smallQuery 2)

theorem crtCorrBitQ_eval (nQ kQ jQ : Query) (t : Input) {n : ℕ}
    (hn : nQ.eval t 0 = n) (idx : ℕ) {k : ℕ} (j : Fin n)
    (hk : kQ.eval t idx = k) (hj : jQ.eval t idx = j.val)
    (hk_lt : k < 2 ^ maskCRTQuotientBits n) :
    (crtCorrBitQ nQ kQ jQ).eval t idx =
      ((k * ∏ i : Fin (maskCRTSize n), maskCRTModulus n i).testBit j.val).toNat := by
  let K := maskCRTLimit n
  let s := maskCRTSize n
  have hL := operandTape_length (crtFactors n) (crtDivisor n)
  have hK7 : 7 ≤ K := le_max_left _ _
  have hs_le : s ≤ K + 1 := maskCRTSize_bound n
  have h2q : 2 ^ maskCRTQuotientBits n ≤ 2 * (s + 1) := two_pow_clog_le_two_mul (by omega)
  have hd_pos : 0 < maskCRTDigits n := maskCRTDigits_pos n
  have hs_pos : 0 < s := maskCRTSize_pos n
  have hsd : s ≤ s * maskCRTDigits n := Nat.le_mul_of_pos_right s hd_pos
  have hk_le : k ≤ (operandTape (crtFactors n) (crtDivisor n)).length := by omega
  have hj_lt : j.val < ((operandTape (crtFactors n) (crtDivisor n)).length + 2) ^ 2 := by
    have hn_le : n ≤ K := le_trans (by nlinarith) (le_max_right 7 _)
    have := j.isLt
    rw [pow_two]; nlinarith
  have hpb := crtProductBitQ_eval nQ (crtSizeQ nQ) kQ jQ t hn idx
    (crtSizeQ_eval nQ t hn idx) hk hj le_rfl hk_le hj_lt
  have hsel : (∏ i : Fin s, selectedFactors (crtFactors n) s i) =
      ∏ i : Fin s, maskCRTModulus n i := by
    rw [selectedProduct_all (crtFactors n)]
    have h1 : (∏ i : Fin s, (crtFactors n i).toNat) = ∏ i : Fin s, allSortedModulus K i :=
      Finset.prod_congr rfl fun i _ => crtFactors_toNat n i
    rw [h1, allSortedModulus_prod n]
  rw [hsel] at hpb
  unfold crtCorrBitQ
  rw [modQ_eval, smallQuery_eval]
  have hbit_eq : (crtProductBitQ nQ (crtSizeQ nQ) kQ jQ).eval t idx % 2 =
      (((crtProductBitQ nQ (crtSizeQ nQ) kQ jQ).eval t idx).testBit 0).toNat := by
    rw [Nat.testBit_zero]
    have hlt2 : (crtProductBitQ nQ (crtSizeQ nQ) kQ jQ).eval t idx % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases ((crtProductBitQ nQ (crtSizeQ nQ) kQ jQ).eval t idx % 2) <;> rfl
  rw [hbit_eq, hpb]

/-- Sorted sums agree literally with `maskCRTConcreteT` and `maskCRTConcreteS`. -/
theorem sorted_crt_sums_eq (n a c : ℕ) :
    (∑ i : Fin (maskCRTSize n),
        ⌈(maskCRTScale n : ℝ) *
          (maskCRTArmValue n (allSortedModulus (maskCRTLimit n)) (allSortedModulus_pair n) i
            (a % allSortedModulus (maskCRTLimit n) i) (c % allSortedModulus (maskCRTLimit n) i) : ℝ) /
          (allSortedModulus (maskCRTLimit n) i : ℝ)⌉₊) = maskCRTConcreteT n a c ∧
    (∑ i : Fin (maskCRTSize n),
        maskCRTArmValue n (allSortedModulus (maskCRTLimit n)) (allSortedModulus_pair n) i
          (a % allSortedModulus (maskCRTLimit n) i) (c % allSortedModulus (maskCRTLimit n) i) *
          maskCRTWeight (allSortedModulus (maskCRTLimit n)) i) = maskCRTConcreteS n a c := by
  have harm_eq (i : Fin (maskCRTSize n)) :
      maskCRTArmValue n (allSortedModulus (maskCRTLimit n)) (allSortedModulus_pair n) i
        (a % allSortedModulus (maskCRTLimit n) i) (c % allSortedModulus (maskCRTLimit n) i) =
      maskCRTConcreteArm n a c (maskCRTSortedPerm n i) := by
    unfold maskCRTConcreteArm
    unfold maskCRTArmValue maskCRTTable
    generalize_proofs hp1 hp2
    have hq := allSortedModulus_reindex n i
    have hW := allSortedModulus_weight n i
    generalize allSortedModulus (maskCRTLimit n) i = q1 at hq hp1 ⊢
    generalize maskCRTWeight (allSortedModulus (maskCRTLimit n)) i = W1 at hW hp1 ⊢
    subst hq; subst hW
    rfl
  constructor
  · unfold maskCRTConcreteT
    apply Fintype.sum_equiv (maskCRTSortedPerm n)
    intro i
    rw [harm_eq i, allSortedModulus_reindex]
  · unfold maskCRTConcreteS
    apply Fintype.sum_equiv (maskCRTSortedPerm n)
    intro i
    rw [harm_eq i, allSortedModulus_weight]

end DepthReduction.Uniform.CatalyticQFTUniform
