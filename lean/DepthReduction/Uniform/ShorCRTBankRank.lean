module

public import DepthReduction.Uniform.ShorCRTBankQuery

/-! # Ascending coordinates of the odd CRT bank

A virtual tape answers each primality bit by trial division. Fixed
counter queries scan that tape to count odd primes or find a prime
of a given ascending rank.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTBankRank

open SerializedScan ShorCRTBankQuery
open DepthReduction.Exact.ShorModExp

def oddPrimes (K : ℕ) : Finset ℕ := (Nat.primesLE K).erase 2

def sortedBank (K : ℕ) : Fin (oddBankSize K) ≃o OddBankPrime K :=
  (oddPrimes K).orderIsoOfFin (Fintype.card_coe (oddPrimes K)).symm

def sortedPrime (K : ℕ) (i : Fin (oddBankSize K)) : ℕ := (sortedBank K i).val

/-- The sorted coordinates differ from the checked CRT bank only by a permutation. -/
noncomputable def sortedPermutation (K : ℕ) : Equiv.Perm (Fin (oddBankSize K)) :=
  (sortedBank K).toEquiv.trans (Fintype.equivFin (OddBankPrime K))

theorem sortedPrime_reindex (K : ℕ) (i : Fin (oddBankSize K)) :
    sortedPrime K i = oddBankPrime K (sortedPermutation K i) := by
  change (sortedBank K i).val = ((Fintype.equivFin (OddBankPrime K)).symm
    ((Fintype.equivFin (OddBankPrime K)) (sortedBank K i))).val
  rw [Equiv.symm_apply_apply]

def maskLength : Query := .counter ⟨0, 1, .set 0 (.arith .add .length (.const 1))⟩

theorem maskLength_eval (t : Input) : maskLength.eval t 0 = t.length+1 := by
  let c := (t.length+2)^2
  have h : t.length+1 < c := by dsimp [c]; nlinarith
  change ((t.length % c)+(1%c))%c = _
  simp [Nat.mod_eq_of_lt (show t.length < c by omega), Nat.mod_eq_of_lt (show 1 < c by omega),
    Nat.mod_eq_of_lt h]

def mask (t : Input) : Input :=
  ⟨maskLength.eval t 0, fun j => (oddPrimeQuery.eval t j.val).testBit 0⟩

theorem mask_read (K p : ℕ) : (mask (padding K)).read p = decide (p ∈ oddPrimes K) := by
  have len : (mask (padding K)).length = K+1 := maskLength_eval _
  by_cases hp : p ≤ K
  · have inside : p < (mask (padding K)).length := by omega
    rw [Input.read, dite_eq_left inside]
    exact oddPrimeQuery_bank K p hp
  · have out : ¬ p < (mask (padding K)).length := by omega
    have nonmember : p ∉ oddPrimes K := fun h => hp (Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2).1
    simp [Input.read, out, nonmember]

/-- Number of one bits strictly before the argument. -/
def hits (t : Input) (n : ℕ) : ℕ := ((Finset.range n).filter fun j => t.read j).card

private theorem hits_zero (t : Input) : hits t 0 = 0 := by simp [hits]

private theorem hits_succ (t : Input) (n : ℕ) : hits t (n+1) = hits t n + (t.read n).toNat := by
  rw [hits, Finset.range_add_one, Finset.filter_insert]
  by_cases h : t.read n = true
  · have absent : n ∉ (Finset.range n).filter (fun j => t.read j) := by simp
    simp [h, Finset.card_insert_of_notMem absent, hits]
  · have f : t.read n = false := Bool.eq_false_of_not_eq_true h
    simp [f, hits]

private theorem hits_le (t : Input) (n : ℕ) : hits t n ≤ n := by
  simpa [hits] using Finset.card_filter_le (s := Finset.range n) (p := fun j => t.read j)

private theorem hits_mono (t : Input) : Monotone (hits t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hits_succ]
  omega

/-- Registers one and two hold the cursor and preceding hit count.
Register zero records the position of the requested hit. -/
def recordHit : Code 3 := .branch
  (.arith .add (.arith .less (.reg 2) .position) (.arith .less .position (.reg 2)))
  .skip (.set 0 (.reg 1))

def maskStep : Code 3 :=
  .seq (.branch (.bit (.reg 1)) (.seq recordHit (bump 2)) .skip) (bump 1)

def maskScan : Code 3 := .repeat .length maskStep

def selectOuter : Query := .counter ⟨2, 1, maskScan⟩

def countOuter : Query := .counter ⟨2, 1, .seq maskScan (.set 0 (.reg 2))⟩

def primeAtRank : Query := .pullback selectOuter maskLength oddPrimeQuery

def oddPrimeCount : Query := .pullback countOuter maskLength oddPrimeQuery

private theorem maskStep_run {c : ℕ} (t : Input) (i : ℕ) (pos : 0 < c)
    (two : 2 < c) (ic : i < c) (s : Fin 3 → Fin c)
    (k r : ℕ) (ck : (s 1).val = k) (cr : (s 2).val = r) (kc : k+1 < c) (rc : r+1 < c) :
    let q := maskStep.run pos t i s
    (q 1).val = k+1 ∧ (q 2).val = r+(t.read k).toNat ∧
      (q 0).val = if t.read k = true ∧ r = i then k else (s 0).val := by
  have one : 1 < c := by omega
  have bit : ((.bit (.reg 1) : Expr 3).eval pos t i s).val = (t.read k).toNat := by
    cases h : t.read k <;> simp [Expr.eval, ck, h, Nat.mod_eq_of_lt one]
  have record : recordHit.run pos t i s = if r = i then Function.update s 0 (s 1) else s := by
    have eval : ((.arith .add (.arith .less (.reg 2) .position) (.arith .less .position (.reg 2))
        : Expr 3).eval pos t i s).val = if r = i then 0 else 1 := by
      rcases lt_trichotomy r i with lo | rfl | hi
      · simp [Expr.eval, Arith.eval, cr, Nat.mod_eq_of_lt ic, Nat.mod_eq_of_lt one, lo,
          not_lt_of_ge lo.le, ne_of_lt lo]
      · simp [Expr.eval, Arith.eval, cr, Nat.mod_eq_of_lt ic]
      · simp [Expr.eval, Arith.eval, cr, Nat.mod_eq_of_lt ic, Nat.mod_eq_of_lt one, hi,
          not_lt_of_ge hi.le, ne_of_gt hi]
    simp only [recordHit, Code.run, eval]
    split <;> simp [Expr.eval]
  simp only [maskStep, Code.run, bit]
  cases t.read k <;> by_cases matchRank : r = i <;>
    simp [matchRank, record, bump, Code.run, Expr.eval, Arith.eval, ck, cr,
      Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt kc, Nat.mod_eq_of_lt rc, Function.update_of_ne]
  exact Nat.mod_eq_of_lt (matchRank ▸ rc)

private theorem scan_index {t : Input} {i : ℕ} (ic : i ≤ t.length)
    (k : ℕ) (hk : k ≤ t.length) :
    let c := (t.length+2)^2
    let positive : 0 < c := by positivity
    let z : Fin 3 → Fin c := fun _ => ⟨0, positive⟩
    let q := (maskStep.run positive t i)^[k] z
    (q 1).val = k ∧ (q 2).val = hits t k ∧
      ∀ p, t.read p = true → hits t p = i → (q 0).val = if p < k then p else 0 := by
  let c := (t.length+2)^2
  have big : t.length+1 < c := by dsimp [c]; nlinarith
  let positive : 0 < c := by omega
  let z : Fin 3 → Fin c := fun _ => ⟨0, positive⟩
  let f := maskStep.run positive t i
  change ((f^[k] z) 1).val = k ∧ ((f^[k] z) 2).val = hits t k ∧ _
  induction k with
  | zero => simp [z, hits_zero]
  | succ k ih =>
    obtain ⟨ck, cr, out⟩ := ih (by omega)
    have countBound := hits_le t k
    obtain ⟨cursor, rank, last⟩ := maskStep_run t i positive (by omega) (by omega)
      (f^[k] z) k (hits t k) ck cr (by omega) (by omega)
    change ((f^[k+1] z) 1).val = k+1 ∧ ((f^[k+1] z) 2).val = hits t (k+1) ∧
      ∀ p, t.read p = true → hits t p = i → ((f^[k+1] z) 0).val = if p < k+1 then p else 0
    rw [Function.iterate_succ_apply']
    refine ⟨cursor, rank.trans (hits_succ _ _).symm, ?_⟩
    intro p hp hr
    have test : t.read k = true ∧ hits t k = i ↔ p = k := by
      constructor
      · rintro ⟨hk', he⟩
        rcases lt_trichotomy p k with l | e | l
        · have h1 := hits_mono t (show p+1 ≤ k by omega)
          rw [hits_succ, hp, hr, he] at h1
          simp at h1
        · exact e
        · have h1 := hits_mono t (show k+1 ≤ p by omega)
          rw [hits_succ, hk', hr, he] at h1
          simp at h1
      · rintro rfl
        exact ⟨hp, hr⟩
    change (maskStep.run positive t i (f^[k] z) 0).val = _
    rw [last, out p hp hr]
    simp only [test]
    by_cases e : p = k
    · subst p
      simp
    · have h : p < k+1 ↔ p < k := by omega
      simp [e, h]

private theorem maskScan_correct (t : Input) (i : ℕ) (ic : i ≤ t.length) :
    let c := (t.length+2)^2
    let positive : 0 < c := by positivity
    let z : Fin 3 → Fin c := fun _ => ⟨0, positive⟩
    let q := maskScan.run positive t i z
    (q 2).val = hits t t.length ∧
      ∀ p, p < t.length → t.read p = true → hits t p = i → (q 0).val = p := by
  let c := (t.length+2)^2
  have len : t.length < c := by dsimp [c]; nlinarith
  let positive : 0 < c := by positivity
  let z : Fin 3 → Fin c := fun _ => ⟨0, positive⟩
  have steps : ((.length : Expr 3).eval positive t i z).val = t.length := by
    simp [Expr.eval, Nat.mod_eq_of_lt len]
  change let q := (maskStep.run positive t i)^[((.length : Expr 3).eval positive t i z).val] z
    (q 2).val = hits t t.length ∧
      ∀ p, p < t.length → t.read p = true → hits t p = i → (q 0).val = p
  rw [steps]
  obtain ⟨_, hc, hh⟩ := scan_index ic t.length le_rfl
  exact ⟨hc, fun p lt hit rank => (hh p hit rank).trans (ite_eq_left lt)⟩

theorem countOuter_eval (t : Input) : countOuter.eval t 0 = hits t t.length := by
  unfold countOuter Query.eval CounterMachine.eval
  simp only [Code.run, Expr.eval, Function.update_self]
  exact (maskScan_correct t 0 (Nat.zero_le _)).1

theorem selectOuter_eval (t : Input) (p : ℕ) (inside : p < t.length) (hit : t.read p = true) :
    selectOuter.eval t (hits t p) = p := by
  exact (maskScan_correct t _ ((hits_le t p).trans inside.le)).2 p inside hit rfl

theorem oddPrimeCount_eval (K : ℕ) : oddPrimeCount.eval (padding K) 0 = oddBankSize K := by
  change countOuter.eval (mask (padding K)) 0 = _
  rw [countOuter_eval]
  have len : (mask (padding K)).length = K+1 := maskLength_eval _
  rw [hits, len]
  have set : (Finset.range (K+1)).filter (fun j => (mask (padding K)).read j) = oddPrimes K := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, mask_read, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨Nat.lt_succ_of_le
      (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).1, hp⟩⟩
  rw [set]
  exact (Fintype.card_coe (oddPrimes K)).symm

theorem sortedPrime_hits (K : ℕ) (i : Fin (oddBankSize K)) :
    hits (mask (padding K)) (sortedPrime K i) = i.val := by
  rw [hits]
  let s := oddPrimes K
  let p := sortedPrime K i
  have set : (Finset.range p).filter (fun j => (mask (padding K)).read j) = s.filter (· < p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, mask_read, decide_eq_true_eq]
    exact and_comm
  change ((Finset.range p).filter _).card = _
  rw [set]
  let f : Fin (oddBankSize K) ↪ ℕ := (s.orderEmbOfFin (Fintype.card_coe s).symm).toEmbedding
  have image : Finset.map f (Finset.univ.filter (· < i)) = s.filter (· < p) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have le : sortedBank K j < sortedBank K i := (sortedBank K).lt_iff_lt.mpr hj
      exact ⟨(sortedBank K j).property, le⟩
    · rintro ⟨hx, hxp⟩
      let a : OddBankPrime K := ⟨x, hx⟩
      let j := (sortedBank K).symm a
      have heq : sortedBank K j = a := (sortedBank K).apply_symm_apply a
      have jlt : j < i := (sortedBank K).lt_iff_lt.mp (by rw [heq]; exact hxp)
      exact ⟨j, jlt, congrArg Subtype.val heq⟩
  rw [← image, Finset.card_map]
  change (Finset.univ.filter fun j : Fin (oddBankSize K) => j.val < i.val).card = _
  rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]

theorem primeAtRank_eval (K : ℕ) (i : Fin (oddBankSize K)) :
    primeAtRank.eval (padding K) i.val = sortedPrime K i := by
  change selectOuter.eval (mask (padding K)) i.val = _
  rw [← sortedPrime_hits K i]
  have member := (sortedBank K i).property
  have len : (mask (padding K)).length = K+1 := maskLength_eval _
  apply selectOuter_eval
  · rw [len]
    exact Nat.lt_succ_of_le (Nat.mem_primesLE.mp (Finset.mem_erase.mp member).2).1
  · simp [mask_read, show sortedPrime K i ∈ oddPrimes K from member]

/-- The three fields of a sorted bank coordinate match one coordinate
of the existing CRT bank. All three queries use only the bank bound. -/
theorem primeAtRank_fields (K : ℕ) (i : Fin (oddBankSize K)) :
    let p := primeAtRank.eval (padding K) i.val
    let j := sortedPermutation K i
    p = oddBankPrime K j ∧
      maximalPowerQuery.eval (padding K) p = oddBankModulus K j ∧
      maximalExponentQuery.eval (padding K) p = oddBankExponent K j := by
  rw [primeAtRank_eval, sortedPrime_reindex]
  exact ⟨rfl, maximalQueries_bank K (sortedPermutation K i)⟩

theorem bankRank_workspace (n : ℕ) :
    (primeAtRank.workspaceBits n ≤
      primeAtRank.workWords*primeAtRank.workDegree*Nat.clog 2 (n+2)) ∧
    (oddPrimeCount.workspaceBits n ≤
      oddPrimeCount.workWords*oddPrimeCount.workDegree*Nat.clog 2 (n+2)) :=
  ⟨primeAtRank.workspaceBits_le n, oddPrimeCount.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorCRTBankRank
