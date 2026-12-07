module

public import DepthReduction.Uniform.ShorCRTInverse

/-! # Bounded primality and maximal powers for the odd CRT bank

The tape length is the bank bound. Its contents are unused. Trial
division checks each smaller candidate divisor. A separate bounded
loop multiplies by the chosen prime until the next power exceeds the
bank bound.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTBankQuery

open SerializedScan
open DepthReduction.Exact.ShorModExp

/-- The queries need only the padded length, rather than advice bits. -/
def padding (K : ℕ) : Input := ⟨K, fun _ => false⟩

/-- Register one is the current divisor. Register zero records whether
all tested divisors have failed. -/
def trialStep : Code 2 :=
  .seq (.branch (.arith .mod .position (.reg 1)) .skip (.set 0 (.const 0))) (bump 1)

def primeScan : Code 2 :=
  .branch (.arith .less .position (.const 2)) (.set 0 (.const 0))
    (.seq (.set 0 (.const 1)) (.seq (.set 1 (.const 2))
      (.repeat (.arith .sub .position (.const 2)) trialStep)))

def primeQuery : Query := .counter ⟨1, 1, primeScan⟩

/-- Omitting two gives the membership predicate of the checked bank. -/
def oddPrimeQuery : Query :=
  .counter ⟨1, 1, .branch (.arith .sub .position (.const 2)) primeScan (.set 0 (.const 0))⟩

private theorem trialStep_run {cap : ℕ} (input : Input) (p : ℕ) (positive : 0 < cap)
    (one : 1 < cap) (pCap : p < cap) (s : Fin 2 → Fin cap) (d : ℕ)
    (hd : (s 1).val = d) (dCap : d+1 < cap) :
    let t := trialStep.run positive input p s
    (t 1).val = d+1 ∧ (t 0).val = if d ∣ p then 0 else (s 0).val := by
  have rem : p%d < cap := (Nat.mod_le _ _).trans_lt pCap
  simp only [trialStep, Code.run, Expr.eval, Arith.eval, hd, Nat.mod_eq_of_lt pCap,
    Nat.mod_eq_of_lt rem, Nat.dvd_iff_mod_eq_zero]
  split <;>
    simp [bump, Code.run, Expr.eval, Arith.eval, hd, Function.update_of_ne,
      Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt dCap]

private theorem primeScan_run {cap : ℕ} (input : Input) (p : ℕ)
    (positive : 0 < cap) (large : 2 < cap) (pCap : p < cap) (s : Fin 2 → Fin cap) :
    (primeScan.run positive input p s 0).val = (decide p.Prime).toNat := by
  let f := trialStep.run positive input p
  have one : 1 < cap := by omega
  have evaluate : ((.arith .less .position (.const 2) : Expr 2).eval positive input p s).val =
      if p < 2 then 1 else 0 := by
    simp only [Expr.eval, Arith.eval, Nat.mod_eq_of_lt pCap, Nat.mod_eq_of_lt large]
    split <;> simp [Nat.mod_eq_of_lt one]
  by_cases small : p < 2
  · have np : ¬p.Prime := fun hp => (Nat.not_le_of_lt small) hp.two_le
    simp only [primeScan, Code.run, evaluate, ite_eq_left small]
    simp [np, Expr.eval]
  · have pn : 2 ≤ p := by omega
    let z := ((.set 0 (.const 1) : Code 2).seq (.set 1 (.const 2))).run positive input p s
    have z0 : (z 0).val = 1 := by
      simp [z, Code.run, Expr.eval, Nat.mod_eq_of_lt one]
    have z1 : (z 1).val = 2 := by
      simp [z, Code.run, Expr.eval, Nat.mod_eq_of_lt large]
    let good (k : ℕ) := ∀ d, 2 ≤ d → d < k+2 → ¬ d ∣ p
    have good_succ (k : ℕ) : good (k+1) ↔ good k ∧ ¬ (k+2) ∣ p := by
      constructor
      · intro h
        exact ⟨fun d h2 hlt => h d h2 (by omega), h (k+2) (by omega) (by omega)⟩
      · rintro ⟨hi,hl⟩ d h2 hlt
        rcases eq_or_lt_of_le (show d ≤ k+2 by omega) with rfl | low
        · exact hl
        · exact hi d h2 low
    have inv : ∀ k ≤ p-2,
        ((f^[k] z) 1).val = k+2 ∧ ((f^[k] z) 0).val = if good k then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        have done : good 0 := by intro d h2 hlt; omega
        simp [z0, z1, done]
      | succ k ih =>
        intro hk
        obtain ⟨d, a⟩ := ih (by omega)
        obtain ⟨rd, ra⟩ := trialStep_run input p positive one pCap (f^[k] z) (k+2) d (by omega)
        rw [Function.iterate_succ_apply']
        refine ⟨rd.trans (by omega), ?_⟩
        rw [show (f (f^[k] z) 0).val = _ from ra, a]
        by_cases hd : k+2 ∣ p <;> simp [good_succ, hd]
    have n : ((.arith .sub .position (.const 2) : Expr 2).eval positive input p z).val = p-2 := by
      simp [Expr.eval, Arith.eval, Nat.mod_eq_of_lt pCap, Nat.mod_eq_of_lt large,
        Nat.mod_eq_of_lt (show p-2 < cap by omega)]
    have evalPrime : (primeScan.run positive input p s 0).val = ((f^[p-2] z) 0).val := by
      simp only [primeScan, Code.run, evaluate, small, ite_false]
      change ((f^[((.arith .sub .position (.const 2) : Expr 2).eval positive input p z).val] z) 0).val = _
      rw [n]
    have equiv : p.Prime ↔ good (p-2) := by
      rw [Nat.prime_def_lt']
      simp only [pn, true_and]
      change _ ↔ ∀ d, 2 ≤ d → d < p-2+2 → ¬ d ∣ p
      rw [Nat.sub_add_cancel pn]
    rw [evalPrime, (inv _ le_rfl).2]
    by_cases pp : p.Prime <;> simp [pp, ← equiv]

theorem primeQuery_eval (input : Input) (p : ℕ) (hp : p ≤ input.length) :
    primeQuery.eval input p = (decide p.Prime).toNat := by
  have capBound : input.length+2 ≤ (input.length+2)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold primeQuery Query.eval CounterMachine.eval
  apply primeScan_run
  · change 2 < (input.length+2)^2
    rw [pow_two]
    nlinarith
  · exact lt_of_lt_of_le (by omega) capBound

theorem oddPrimeQuery_eval (input : Input) (p : ℕ) (hp : p ≤ input.length) :
    oddPrimeQuery.eval input p = (decide (p.Prime ∧ p ≠ 2)).toNat := by
  let cap := (input.length+2)^2
  have capBound : input.length+2 ≤ cap := by
    dsimp [cap]
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have large : 2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have positive : 0 < cap := by omega
  let z : Fin 2 → Fin cap := fun _ => ⟨0, positive⟩
  have pCap : p < cap := lt_of_lt_of_le (by omega) capBound
  have ltSub : p-2 < cap := by omega
  change (((.branch (.arith .sub .position (.const 2)) primeScan (.set 0 (.const 0))) : Code 2).run positive input p z 0).val = _
  have h : ((.arith .sub .position (.const 2) : Expr 2).eval positive input p z).val = p-2 := by
    simp [Expr.eval, Arith.eval, Nat.mod_eq_of_lt pCap, Nat.mod_eq_of_lt large, Nat.mod_eq_of_lt ltSub]
  simp only [Code.run, h]
  by_cases low : p ≤ 2
  · have no : ¬ (p.Prime ∧ p ≠ 2) := fun ⟨pr,ne⟩ => ne (Nat.le_antisymm low pr.two_le)
    simp [Nat.sub_eq_zero_of_le low, Expr.eval, no]
  · have pos : p-2 ≠ 0 := by omega
    have notTwo : p ≠ 2 := by omega
    simp only [ite_eq_right pos]
    rw [primeScan_run input p _ large pCap z]
    simp [notTwo]

/-- Odd-prime membership from just the dimension (K). -/
theorem oddPrimeQuery_bank (K p : ℕ) (hp : p ≤ K) :
    (oddPrimeQuery.eval (padding K) p).testBit 0 =
      decide (p ∈ (Nat.primesLE K).erase 2) := by
  rw [oddPrimeQuery_eval _ _ hp]
  have eq : p.Prime ∧ p ≠ 2 ↔ p ∈ (Nat.primesLE K).erase 2 := by
    rw [Finset.mem_erase, Nat.mem_primesLE]
    tauto
  rw [decide_eq_decide.mpr eq]
  cases decide (p ∈ (Nat.primesLE K).erase 2) <;> rfl

theorem oddPrimeQuery_space (n : ℕ) :
    oddPrimeQuery.workspaceBits n ≤ (oddPrimeQuery.workWords*4) * Nat.clog 2 (n+2) :=
  oddPrimeQuery.workspaceBits_le n

def nextPower : Expr 2 := .arith .mul (.reg 0) .position

def powerStep : Code 2 :=
  .branch (.arith .less .length nextPower) .skip (.seq (.set 0 nextPower) (bump 1))

def powerScan : Code 2 :=
  .seq (.set 0 (.const 1)) (.seq (.set 1 (.const 0)) (.repeat .length powerStep))

/-- Returns the largest power of the candidate `p` that is at most `K`,
for `2 ≤ p ≤ K`, with `K` the length of the tape. -/
def maximalPowerQuery : Query := .counter ⟨1, 1, powerScan⟩

/-- Returns the exponent of that power. -/
def maximalExponentQuery : Query := .counter ⟨1, 1, .seq powerScan (.set 0 (.reg 1))⟩

private theorem powerStep_run {cap : ℕ} (input : Input) (p : ℕ)
    (positive : 0 < cap) (one : 1 < cap) (pCap : p < cap) (lengthCap : input.length < cap)
    (s : Fin 2 → Fin cap) (x e : ℕ) (hx : (s 0).val = x) (he : (s 1).val = e)
    (productCap : x*p < cap) (succCap : e+1 < cap) :
    let t := powerStep.run positive input p s
    (t 0).val = (if input.length < x*p then x else x*p) ∧
      (t 1).val = (if input.length < x*p then e else e+1) := by
  have power : (nextPower.eval positive input p s).val = x*p := by
    simp [nextPower, Expr.eval, Arith.eval, hx, Nat.mod_eq_of_lt pCap,
      Nat.mod_eq_of_lt productCap]
  have test : ((.arith .less .length nextPower : Expr 2).eval positive input p s).val =
      if input.length < x*p then 1 else 0 := by
    change (Arith.less.eval (input.length % cap) (nextPower.eval positive input p s).val) % cap = _
    rw [power, Nat.mod_eq_of_lt lengthCap]
    by_cases h : input.length < x*p <;> simp [Arith.eval, h, Nat.mod_eq_of_lt one]
  simp only [powerStep, Code.run, test]
  by_cases done : input.length < x*p
  · simp [done, hx, he]
  · simp [done, power, bump, Code.run, Expr.eval, Arith.eval, he,
      Nat.mod_eq_of_lt succCap, Nat.mod_eq_of_lt one, Function.update_of_ne]

private theorem powerScan_run (input : Input) (p : ℕ) (low : 2 ≤ p)
    (high : p ≤ input.length) (positive : 0 < (input.length+2)^2)
    (s : Fin 2 → Fin ((input.length+2)^2)) :
    let t := powerScan.run positive input p s
    (t 0).val = p^(p.log input.length) ∧ (t 1).val = p.log input.length := by
  let K := input.length
  let cap := (K+2)^2
  let log := p.log K
  have large : (K+1) < cap := by
    dsimp [cap]
    rw [pow_two]
    nlinarith
  have pCap : p < cap := by omega
  have one : 1 < (input.length+2)^2 := by change 1 < cap; omega
  have lengthCap : input.length < (input.length+2)^2 := by change K < cap; omega
  have kp : K ≠ 0 := by omega
  have pl : 1 < p := by omega
  have logBound : log ≤ K := Nat.log_le_self _ _
  have maxPower : p^log ≤ K := Nat.pow_log_le_self _ kp
  have tooLarge : K < p^(log+1) := Nat.lt_pow_succ_log_self pl _
  let f := powerStep.run positive input p
  let z := ((.set 0 (.const 1) : Code 2).seq (.set 1 (.const 0))).run positive input p s
  have z0 : (z 0).val = 1 := by simp [z, Code.run, Expr.eval, Nat.mod_eq_of_lt one]
  have z1 : (z 1).val = 0 := by simp [z, Code.run, Expr.eval]
  have inv (j : ℕ) : ((f^[j] z) 0).val = p^(min j log) ∧
      ((f^[j] z) 1).val = min j log := by
    induction j with
    | zero => simp [z0, z1]
    | succ j ih =>
      have lo : min j log ≤ log := min_le_right ..
      have powBound : p^(min j log) ≤ K :=
        (Nat.pow_le_pow_right (by omega) lo).trans maxPower
      have productCap : p^(min j log)*p < cap := by
        apply lt_of_le_of_lt (Nat.mul_le_mul powBound high)
        dsimp [cap]
        rw [pow_two]
        nlinarith
      have succCap : min j log+1 < cap := by omega
      obtain ⟨a,b⟩ := powerStep_run input p positive one pCap lengthCap
        (f^[j] z) _ _ ih.1 ih.2 productCap succCap
      rw [Function.iterate_succ_apply']
      change (powerStep.run positive input p (f^[j] z) 0).val = _ ∧ _
      rw [a,b]
      change (if K < p^(min j log)*p then p^(min j log) else p^(min j log)*p) = _ ∧
        (if K < p^(min j log)*p then min j log else min j log+1) = _
      by_cases advancing : j < log
      · have first : min j log = j := min_eq_left advancing.le
        have second : min (j+1) log = j+1 := min_eq_left (by omega)
        have next : p^(j+1) ≤ K :=
          (Nat.pow_le_pow_right (by omega) (by omega)).trans maxPower
        simp only [first, second, ← Nat.pow_succ, ite_eq_right (not_lt_of_ge next), and_self]
      · have first : min j log = log := min_eq_right (by omega)
        have second : min (j+1) log = log := min_eq_right (by omega)
        simp only [first, second, ← Nat.pow_succ, ite_eq_left tooLarge, and_self]
  have steps : ((.length : Expr 2).eval positive input p z).val = K := by
    simp [Expr.eval, K, Nat.mod_eq_of_lt lengthCap]
  let k := ((.length : Expr 2).eval positive input p z).val
  change ((f^[k] z) 0).val = _ ∧ ((f^[k] z) 1).val = _
  change k = K at steps
  simpa only [steps, min_eq_right logBound] using inv K

theorem maximalPowerQuery_eval (input : Input) (p : ℕ) (low : 2 ≤ p)
    (high : p ≤ input.length) : maximalPowerQuery.eval input p = p^(p.log input.length) := by
  unfold maximalPowerQuery Query.eval CounterMachine.eval
  exact (powerScan_run input p low high _ _).1

theorem maximalExponentQuery_eval (input : Input) (p : ℕ) (low : 2 ≤ p)
    (high : p ≤ input.length) : maximalExponentQuery.eval input p = p.log input.length := by
  unfold maximalExponentQuery Query.eval CounterMachine.eval
  simp only [Code.run, Expr.eval, Function.update_self]
  exact (powerScan_run input p low high _ _).2

theorem maximalQueries_bank (K : ℕ) (i : Fin (oddBankSize K)) :
    maximalPowerQuery.eval (padding K) (oddBankPrime K i) = oddBankModulus K i ∧
      maximalExponentQuery.eval (padding K) (oddBankPrime K i) = oddBankExponent K i := by
  have member := ((Fintype.equivFin (OddBankPrime K)).symm i).property
  obtain ⟨high, prime⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp member).2
  exact ⟨maximalPowerQuery_eval _ _ prime.two_le high, maximalExponentQuery_eval _ _ prime.two_le high⟩

theorem maximalQueries_space (n : ℕ) :
    maximalPowerQuery.workspaceBits n ≤ (maximalPowerQuery.workWords*4) * Nat.clog 2 (n+2) ∧
      maximalExponentQuery.workspaceBits n ≤
        (maximalExponentQuery.workWords*4) * Nat.clog 2 (n+2) :=
  ⟨maximalPowerQuery.workspaceBits_le n, maximalExponentQuery.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorCRTBankQuery
