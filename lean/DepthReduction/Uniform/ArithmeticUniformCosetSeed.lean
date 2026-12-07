module

public import DepthReduction.Uniform.ArithmeticUniformGates
public import DepthReduction.Uniform.ShorCountingSeed
public import DepthReduction.Exact.SumCosetPrep

/-! # Canonical arithmetic ABIs, coset seed emitter, and in-place modular adders/subtractors

Defines the canonical flat-wire ABIs used throughout `ArithmeticUniform`:
- `zeroTestWord m`: all-zero XOR test on `Fin (m + 1)`
- `adderWord w` / `subtractorWord w`: out-of-place modular `2^w` XOR adder / subtractor on `Fin (3 * w)`
- `inPlaceAddInv w` / `inPlaceSubInv w`: inverse basis permutations for in-place `|d, tgt⟩ ↦ |d, tgt ± d⟩`
- `cosetBankWidth u` / `cosetBankKet u` / `cosetBankSeedKet u`: uniform padded `K × (u + 1) × K` signed-coset bank

And provides exact, depth- and bit-length-bounded strict-logspace emitters:
- `emitMaskXIndexed`: 4-clock masked `X` on arbitrary disjoint indexed wires
- `emitCosetSeed`: 3-clock H/S seed bank preparation for `cosetBankSeedKet u`
- `emitSingleCosetSeed`: 3-clock H/S seed preparation for `Exact.SumCosetPrep.signedSeed s k`
- `emitSubtractorFromAdder`: 1-adder out-of-place subtractor (`depth + 8`)
- `emitInPlaceAdderFromAdder` / `emitInPlaceSubtractorFromAdder`: 2-adder in-place add/sub (`2*depth + 11 / 19`)
- `emitInPlaceAddModPow2Bank` / `emitInPlaceSubModPow2Bank`: `R`-parallel site-parametric mod-`2^(k_s + 1)`
  in-place add/sub using a SINGLE `Add(K)` circuit (`4*depth + 21 / 29`). -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank BigOperators
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Little-endian binary words and `ZMod (2^w)` lemmas -/

/-- Little-endian natural value of a `w`-bit word. -/
def wordVal {w : ℕ} (x : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, (x i).toNat * 2 ^ i.val

theorem wordVal_lt {w : ℕ} (x : Fin w → Bool) : wordVal x < 2 ^ w := by
  induction w with
  | zero => simp [wordVal]
  | succ w ih =>
    unfold wordVal
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin w, (x i.castSucc).toNat * 2 ^ i.val) < 2 ^ w := ih (fun i => x i.castSucc)
    have hlast : (x (Fin.last w)).toNat * 2 ^ w ≤ 2 ^ w := by cases x (Fin.last w) <;> simp
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

theorem wordVal_testBit {w : ℕ} (x : Fin w → Bool) (j : Fin w) :
    (wordVal x).testBit j.val = x j := by
  induction w with
  | zero => exact Fin.elim0 j
  | succ w ih =>
    unfold wordVal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := ∑ i : Fin w, (x i.castSucc).toNat * 2 ^ i.val
    have hlo_lt : lo < 2 ^ w := wordVal_lt (fun i => x i.castSucc)
    have hbit_add : ∀ k : ℕ, (lo + (x (Fin.last w)).toNat * 2 ^ w).testBit k =
        if k < w then lo.testBit k else (k = w ∧ x (Fin.last w) = true) := by
      intro k
      cases hx : x (Fin.last w)
      · simp only [Bool.toNat_false, zero_mul, add_zero, Bool.false_eq_true, and_false,
          decide_false]
        split
        · rfl
        · exact Nat.testBit_lt_two_pow (hlo_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp only [Bool.toNat_true, one_mul, and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        split
        · rename_i hkw
          have hdvd : 2 ^ k ∣ 2 ^ w := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hdvd
          have hq_even : 2 ∣ q := by
            have : 2 ^ (k + 1) ∣ 2 ^ w := Nat.pow_dvd_pow 2 (by omega)
            rw [pow_succ, hq] at this
            exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ k)).mp this
          obtain ⟨r, rfl⟩ := hq_even
          rw [hq, show lo + 2 ^ k * (2 * r) = lo + (2 * r) * 2 ^ k by ring,
            Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ k),
            show (lo / 2 ^ k + 2 * r) % 2 = (lo / 2 ^ k) % 2 by omega]
        · rename_i hge
          by_cases heq : k = w
          · subst heq
            rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hlo_lt]
            simp
          · have hlt : lo + 2 ^ w < 2 ^ k := by
              have hle : 2 ^ (w + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ] at hle
              omega
            rw [Nat.div_eq_of_lt hlt]
            simp [heq]
    rw [hbit_add j.val]
    by_cases hj : j.val < w
    · rw [ite_eq_left hj]
      exact ih (fun i => x i.castSucc) ⟨j.val, hj⟩
    · have heq : j = Fin.last w := Fin.ext (by simp only [Fin.val_last]; omega)
      subst heq
      simp

theorem wordVal_of_testBit (w n : ℕ) :
    wordVal (fun i : Fin w => n.testBit i.val) = n % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · rw [wordVal_testBit (fun i : Fin w => n.testBit i.val) ⟨k, hk⟩, Nat.testBit_mod_two_pow]
    simp [hk]
  · rw [Nat.testBit_lt_two_pow ((wordVal_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_mod_two_pow]
    simp [hk]

theorem wordVal_complement {w : ℕ} (x : Fin w → Bool) :
    wordVal (fun i => !(x i)) + wordVal x = 2 ^ w - 1 := by
  induction w with
  | zero => simp [wordVal]
  | succ w ih =>
    unfold wordVal
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev := ih (fun i => x i.castSucc)
    unfold wordVal at hprev
    dsimp only at hprev
    have hbit : (!(x (Fin.last w))).toNat * 2 ^ w + (x (Fin.last w)).toNat * 2 ^ w = 2 ^ w := by
      cases x (Fin.last w) <;> simp
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

theorem wordVal_mod_pow2 {k w : ℕ} (h : k ≤ w) (x : Fin w → Bool) :
    wordVal (fun i : Fin k => x ⟨i.val, i.isLt.trans_le h⟩) = wordVal x % 2 ^ k := by
  rw [← wordVal_of_testBit k (wordVal x)]
  congr 1
  funext i
  exact (wordVal_testBit x ⟨i.val, i.isLt.trans_le h⟩).symm

theorem wordVal_eq_binary_val {w : ℕ} (x : Fin w → Bool) :
    ((Catalyst.Encoding.binary w).symm x).val = wordVal x := by
  have hfe : ∀ (n : ℕ) [NeZero n] (z : ZMod n), ((ZMod.finEquiv n).symm z).val = z.val := by
    intro n hn z
    cases n with
    | zero => exact absurd rfl hn.out
    | succ m => rfl
  have hbits (j : Fin w) : (((Catalyst.Encoding.binary w).symm x).val).testBit j.val = x j := by
    have h1 := congrFun ((Catalyst.Encoding.binary w).apply_symm_apply x) j
    let z := (Catalyst.Encoding.binary w).symm x
    have h2 : Catalyst.Encoding.binary w z j = z.val.testBit j.val := by
      change ((ZMod.finEquiv (2 ^ w)).symm z).val.testBit j.val = z.val.testBit j.val
      rw [hfe (2 ^ w) z]
    exact h2.symm.trans h1
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · rw [hbits ⟨k, hk⟩, wordVal_testBit x ⟨k, hk⟩]
  · have h1 : ((Catalyst.Encoding.binary w).symm x).val < 2 ^ w := ZMod.val_lt _
    have h2 : wordVal x < 2 ^ w := wordVal_lt x
    have hle : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (h1.trans_le hle), Nat.testBit_lt_two_pow (h2.trans_le hle)]

theorem binary_symm_eq_natCast {w : ℕ} (x : Fin w → Bool) :
    (Catalyst.Encoding.binary w).symm x = (wordVal x : ZMod (2 ^ w)) := by
  apply ZMod.val_injective
  rw [wordVal_eq_binary_val, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt x)]

theorem binary_apply_natCast {w : ℕ} (n : ℕ) (j : Fin w) :
    Catalyst.Encoding.binary w (n : ZMod (2 ^ w)) j = n.testBit j.val := by
  have h : (Catalyst.Encoding.binary w).symm (fun i : Fin w => n.testBit i.val) = (n : ZMod (2 ^ w)) := by
    rw [binary_symm_eq_natCast, wordVal_of_testBit]
    apply ZMod.val_injective
    simp [ZMod.val_natCast]
  rw [← h, Equiv.apply_symm_apply]

theorem zmod_sub_testBit_complement {w : ℕ} (a b : Fin w → Bool) (j : Fin w) :
    (!((wordVal (fun i => !(a i)) + wordVal b).testBit j.val)) =
      (((wordVal a : ZMod (2 ^ w)) - (wordVal b : ZMod (2 ^ w))).val).testBit j.val := by
  let s : Fin w → Bool := fun i => (wordVal (fun r => !(a r)) + wordVal b).testBit i.val
  have hs_val : (wordVal s : ZMod (2 ^ w)) = (wordVal (fun i => !(a i)) : ZMod (2 ^ w)) + (wordVal b : ZMod (2 ^ w)) := by
    rw [wordVal_of_testBit]
    apply ZMod.val_injective
    simp [ZMod.val_natCast, ZMod.val_add]
  have hcomp_zmod (u : Fin w → Bool) :
      (wordVal (fun i => !(u i)) : ZMod (2 ^ w)) = -(wordVal u : ZMod (2 ^ w)) - 1 := by
    have hc := wordVal_complement u
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hcast : ((wordVal (fun i => !(u i)) + wordVal u + 1 : ℕ) : ZMod (2 ^ w)) = 0 := by
      rw [hc, Nat.sub_add_cancel hpos, ZMod.natCast_self]
    push_cast at hcast
    linear_combination hcast
  have hns : (wordVal (fun i => !(s i)) : ZMod (2 ^ w)) =
      (wordVal a : ZMod (2 ^ w)) - (wordVal b : ZMod (2 ^ w)) := by
    rw [hcomp_zmod s, hs_val, hcomp_zmod a]
    ring
  have hval_eq : wordVal (fun i => !(s i)) = ((wordVal a : ZMod (2 ^ w)) - (wordVal b : ZMod (2 ^ w))).val := by
    rw [← hns, ZMod.val_natCast, Nat.mod_eq_of_lt (wordVal_lt _)]
  rw [← hval_eq, wordVal_testBit]

theorem wordVal_add_testBit_trunc {m K : ℕ} (hm : m ≤ K) (a b : Fin K → Bool) (j : Fin m) :
    (wordVal a + wordVal b).testBit j.val =
      (wordVal (fun r : Fin m => a ⟨r.val, r.isLt.trans_le hm⟩) +
       wordVal (fun r : Fin m => b ⟨r.val, r.isLt.trans_le hm⟩)).testBit j.val := by
  have h1 := Nat.testBit_mod_two_pow (wordVal a + wordVal b) m j.val
  have h2 := Nat.testBit_mod_two_pow
    (wordVal (fun r : Fin m => a ⟨r.val, r.isLt.trans_le hm⟩) +
     wordVal (fun r : Fin m => b ⟨r.val, r.isLt.trans_le hm⟩)) m j.val
  simp only [j.isLt, decide_true, Bool.true_and] at h1 h2
  rw [← h1, ← h2, Nat.add_mod, ← wordVal_mod_pow2 hm a, ← wordVal_mod_pow2 hm b]

theorem zmod_sub_testBit_trunc {m K : ℕ} (hm : m ≤ K) (a b : Fin K → Bool) (j : Fin m) :
    (((wordVal a : ZMod (2 ^ K)) - (wordVal b : ZMod (2 ^ K))).val).testBit j.val =
      (((wordVal (fun r : Fin m => a ⟨r.val, r.isLt.trans_le hm⟩) : ZMod (2 ^ m)) -
        (wordVal (fun r : Fin m => b ⟨r.val, r.isLt.trans_le hm⟩) : ZMod (2 ^ m))).val).testBit j.val := by
  rw [← zmod_sub_testBit_complement a b ⟨j.val, j.isLt.trans_le hm⟩,
      ← zmod_sub_testBit_complement (fun r : Fin m => a ⟨r.val, r.isLt.trans_le hm⟩)
        (fun r : Fin m => b ⟨r.val, r.isLt.trans_le hm⟩) j]
  exact congrArg (!·) (wordVal_add_testBit_trunc hm (fun i => !(a i)) b j)

/-! ## Section 2: Canonical flat-wire ABIs -/

/-- All-zero XOR test on `Fin (m + 1)`: wires `0..m-1` are data `x`, wire `m` is target `y`. -/
def zeroTestWord (m : ℕ) (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  Function.update x ⟨m, Nat.lt_succ_self m⟩
    (xor (x ⟨m, Nat.lt_succ_self m⟩) (decide (∀ i : Fin m, x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false)))

theorem zeroTestWord_involutive (m : ℕ) : Function.Involutive (zeroTestWord m) := by
  intro x
  funext q
  by_cases hq : q = ⟨m, Nat.lt_succ_self m⟩
  · subst hq
    have hdata : ∀ i : Fin m, zeroTestWord m x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
        x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := fun i => by
      unfold zeroTestWord
      exact Function.update_of_ne (show (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, _⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega) _ _
    have htop : zeroTestWord m x ⟨m, Nat.lt_succ_self m⟩ =
        xor (x ⟨m, Nat.lt_succ_self m⟩) (decide (∀ i : Fin m, x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false)) := by
      unfold zeroTestWord; exact Function.update_self ..
    have hpred : decide (∀ i : Fin m, zeroTestWord m x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false) =
        decide (∀ i : Fin m, x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false) := by
      simp only [hdata]
    change Function.update (zeroTestWord m x) ⟨m, Nat.lt_succ_self m⟩
      (xor (zeroTestWord m x ⟨m, Nat.lt_succ_self m⟩)
        (decide (∀ i : Fin m, zeroTestWord m x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false)))
      ⟨m, Nat.lt_succ_self m⟩ = x ⟨m, Nat.lt_succ_self m⟩
    rw [Function.update_self, htop, hpred, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · unfold zeroTestWord
    rw [Function.update_of_ne hq, Function.update_of_ne hq]

/-- Extract the three `w`-bit words `(a, b, c)` from `Fin (3 * w) → Bool`. -/
def wordA {w : ℕ} (x : Fin (3 * w) → Bool) : Fin w → Bool := fun j => x ⟨j.val, by omega⟩
def wordB {w : ℕ} (x : Fin (3 * w) → Bool) : Fin w → Bool := fun j => x ⟨w + j.val, by omega⟩
def wordC {w : ℕ} (x : Fin (3 * w) → Bool) : Fin w → Bool := fun j => x ⟨2 * w + j.val, by omega⟩

/-- Out-of-place modular `2^w` XOR adder on `Fin (3 * w)`: `|a, b, c⟩ ↦ |a, b, c ⊕ (a + b mod 2^w)⟩`. -/
def adderWord (w : ℕ) (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool :=
  fun q =>
    if 2 * w ≤ q.val then
      xor (x q) ((wordVal (wordA x) + wordVal (wordB x)).testBit (q.val - 2 * w))
    else x q

theorem adderWord_involutive (w : ℕ) : Function.Involutive (adderWord w) := by
  intro x
  have hA : wordA (adderWord w x) = wordA x := by
    funext j; simp [wordA, adderWord, show ¬ (2 * w ≤ j.val) by omega]
  have hB : wordB (adderWord w x) = wordB x := by
    funext j; simp [wordB, adderWord, show ¬ (2 * w ≤ w + j.val) by omega]
  funext q
  by_cases hq : 2 * w ≤ q.val
  · change (if 2 * w ≤ q.val then
        xor (adderWord w x q) ((wordVal (wordA (adderWord w x)) + wordVal (wordB (adderWord w x))).testBit (q.val - 2 * w))
      else adderWord w x q) = x q
    rw [ite_eq_left hq, hA, hB]
    unfold adderWord
    rw [ite_eq_left hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [adderWord, hq]

/-- Out-of-place modular `2^w` XOR subtractor on `Fin (3 * w)`: `|a, b, c⟩ ↦ |a, b, c ⊕ (a - b mod 2^w)⟩`. -/
def subtractorWord (w : ℕ) (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool :=
  fun q =>
    if 2 * w ≤ q.val then
      xor (x q) (((wordVal (wordA x) : ZMod (2 ^ w)) - (wordVal (wordB x) : ZMod (2 ^ w))).val.testBit (q.val - 2 * w))
    else x q

theorem subtractorWord_involutive (w : ℕ) : Function.Involutive (subtractorWord w) := by
  intro x
  have hA : wordA (subtractorWord w x) = wordA x := by
    funext j; simp [wordA, subtractorWord, show ¬ (2 * w ≤ j.val) by omega]
  have hB : wordB (subtractorWord w x) = wordB x := by
    funext j; simp [wordB, subtractorWord, show ¬ (2 * w ≤ w + j.val) by omega]
  funext q
  by_cases hq : 2 * w ≤ q.val
  · change (if 2 * w ≤ q.val then
        xor (subtractorWord w x q)
          (((wordVal (wordA (subtractorWord w x)) : ZMod (2 ^ w)) -
            (wordVal (wordB (subtractorWord w x)) : ZMod (2 ^ w))).val.testBit (q.val - 2 * w))
      else subtractorWord w x q) = x q
    rw [ite_eq_left hq, hA, hB]
    unfold subtractorWord
    rw [ite_eq_left hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [subtractorWord, hq]

/-- Inverse permutation for in-place addition `|d, tgt⟩ ↦ |d, (tgt + d) mod 2^w⟩`:
maps `(d, tgt)` to `(d, (tgt - d) mod 2^w)`. -/
def inPlaceAddInv (w : ℕ) (x : Fin (2 * w) → Bool) : Fin (2 * w) → Bool :=
  fun q =>
    if w ≤ q.val then
      (((wordVal (fun j : Fin w => x ⟨w + j.val, by omega⟩) : ZMod (2 ^ w)) -
        (wordVal (fun j : Fin w => x ⟨j.val, by omega⟩) : ZMod (2 ^ w))).val).testBit (q.val - w)
    else x q

/-- Inverse permutation for in-place subtraction `|d, tgt⟩ ↦ |d, (tgt - d) mod 2^w⟩`:
maps `(d, tgt)` to `(d, (tgt + d) mod 2^w)`. -/
def inPlaceSubInv (w : ℕ) (x : Fin (2 * w) → Bool) : Fin (2 * w) → Bool :=
  fun q =>
    if w ≤ q.val then
      ((wordVal (fun j : Fin w => x ⟨w + j.val, by omega⟩) +
        wordVal (fun j : Fin w => x ⟨j.val, by omega⟩))).testBit (q.val - w)
    else x q

/-- Uniform rectangular width of the signed-coset bank for `u` data bits:
`K × (u + 1) × K` where `K = Nat.clog 2 (u + 1)`. -/
def cosetBankWidth (u : ℕ) : ℕ :=
  let K := Nat.clog 2 (u + 1)
  K * (u + 1) * K

/-- Explicit coordinate chart `(k, row, bit) ↦ (k * (u + 1) + row) * K + bit` for `cosetBankWidth u`. -/
def cosetBankEquiv (u : ℕ) :
    (Fin (Nat.clog 2 (u + 1)) × Fin (u + 1) × Fin (Nat.clog 2 (u + 1))) ≃ Fin (cosetBankWidth u) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

theorem finProdFinEquiv_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).val = a.val * n + b.val := by
  change b.val + n * a.val = a.val * n + b.val
  ring

theorem cosetBankEquiv_val (u : ℕ) (k : Fin (Nat.clog 2 (u + 1))) (row : Fin (u + 1))
    (b : Fin (Nat.clog 2 (u + 1))) :
    (cosetBankEquiv u (k, row, b)).val = (k.val * (u + 1) + row.val) * Nat.clog 2 (u + 1) + b.val := by
  change b.val + Nat.clog 2 (u + 1) * (row.val + (u + 1) * k.val) = _
  ring

/-- Padded `k`-th signed coset state on `(u + 1) × K` bits, with upper bits `> k` fixed at `|0⟩`. -/
noncomputable def paddedSigned (u K : ℕ) (k : Fin K) (x : (Fin (u + 1) × Fin K) → Bool) : ℂ :=
  if ∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → x (row, b) = false then
    Exact.SumCoset.signed (u + 1) k.val
      (fun p => x (p.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) p.2))
  else 0

/-- Canonical target ket of Tag 0 (`CosetBank(u)`): tensor product of `paddedSigned u K k` for `k < K`. -/
noncomputable def cosetBankKet (u : ℕ) : Ket (Fin (cosetBankWidth u)) :=
  fun x => ∏ k : Fin (Nat.clog 2 (u + 1)),
    paddedSigned u (Nat.clog 2 (u + 1)) k (fun p => x (cosetBankEquiv u (k, p.1, p.2)))

/-- Seed ket before subtracting the tail sum from row 0 on each slice `k < K`. -/
noncomputable def cosetBankSeedKet (u : ℕ) : Ket (Fin (cosetBankWidth u)) :=
  fun x => ∏ k : Fin (Nat.clog 2 (u + 1)),
    ShorCountingSeed.paddedSeed u (Nat.clog 2 (u + 1)) k (fun p => x (cosetBankEquiv u (k, p.1, p.2)))

/-- Subtracting the tail sum `∑_{i=1}^u row_i` from `row_0` modulo `2^(k+1)` on every slice `k < K`
maps `cosetBankSeedKet u` to `cosetBankKet u`. -/
theorem cosetBankSeedKet_add_tail_eq (u : ℕ) (x : Fin (cosetBankWidth u) → Bool) :
    let K := Nat.clog 2 (u + 1)
    let x' : Fin (cosetBankWidth u) → Bool := fun q =>
      let idx := (cosetBankEquiv u).symm q
      let k := idx.1
      let row := idx.2.1
      let b := idx.2.2
      if row.val = 0 ∧ b.val ≤ k.val then
        ((wordVal (fun j : Fin (k.val + 1) =>
            x (cosetBankEquiv u (k, 0, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩))) +
          ∑ i : Fin u, wordVal (fun j : Fin (k.val + 1) =>
            x (cosetBankEquiv u (k, i.succ, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩)))).testBit b.val)
      else x q
    cosetBankSeedKet u x' = cosetBankKet u x := by
  intro K x'
  unfold cosetBankSeedKet cosetBankKet
  apply Finset.prod_congr rfl
  intro k _
  have hpad_iff :
      (∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → x' (cosetBankEquiv u (k, row, b)) = false) ↔
      (∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → x (cosetBankEquiv u (k, row, b)) = false) := by
    constructor <;> intro h row b hgt
    · have h1 := h row b hgt
      simp only [x', Equiv.symm_apply_apply, show ¬ (row.val = 0 ∧ b.val ≤ k.val) by omega,
        ↓reduceIte] at h1
      exact h1
    · simp only [x', Equiv.symm_apply_apply, show ¬ (row.val = 0 ∧ b.val ≤ k.val) by omega,
        ↓reduceIte]
      exact h row b hgt
  unfold ShorCountingSeed.paddedSeed paddedSigned
  by_cases hpad : ∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → x (cosetBankEquiv u (k, row, b)) = false
  · rw [ite_eq_left (hpad_iff.mpr hpad), ite_eq_left hpad]
    have hperm := congrFun (Exact.SumCosetPrep.prepare_signed u k.val)
      (fun p : Fin (u + 1) × Fin (k.val + 1) =>
        x (cosetBankEquiv u (k, p.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) p.2)))
    rw [← hperm]
    change Exact.SumCosetPrep.signedSeed u k.val _ = Exact.SumCosetPrep.signedSeed u k.val _
    congr 1
    funext ⟨row, b⟩
    have hb_le : b.val ≤ k.val := Nat.lt_succ_iff.mp b.isLt
    have hwords_symm (g : Fin (u + 1) → ZMod (2 ^ (k.val + 1))) (r : Fin (u + 1)) (c : Fin (k.val + 1)) :
        (Exact.SumCoset.words (u + 1) (k.val + 1)).symm g (r, c) = Catalyst.Encoding.binary (k.val + 1) (g r) c := rfl
    have hwords_apply (f : (Fin (u + 1) × Fin (k.val + 1)) → Bool) (r : Fin (u + 1)) :
        Exact.SumCoset.words (u + 1) (k.val + 1) f r = (Catalyst.Encoding.binary (k.val + 1)).symm (fun c => f (r, c)) := rfl
    change x' (cosetBankEquiv u (k, row, Fin.castLE (Nat.succ_le_of_lt k.isLt) b)) =
      (Exact.SumCoset.words (u + 1) (k.val + 1)).symm
        ((Exact.SumCosetPrep.subtractTail u (k.val + 1)).symm
          (Exact.SumCoset.words (u + 1) (k.val + 1)
            (fun p => x (cosetBankEquiv u (k, p.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) p.2))))) (row, b)
    rw [hwords_symm]
    dsimp only [Exact.SumCosetPrep.subtractTail, Equiv.coe_fn_symm_mk]
    refine Fin.cases ?_ (fun i => ?_) row
    · have hx'_at0 : x' (cosetBankEquiv u (k, 0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b)) =
          ((wordVal (fun j : Fin (k.val + 1) =>
              x (cosetBankEquiv u (k, 0, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩))) +
            ∑ i : Fin u, wordVal (fun j : Fin (k.val + 1) =>
              x (cosetBankEquiv u (k, i.succ, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩)))).testBit b.val) := by
        dsimp only [x']
        have heq : (cosetBankEquiv u).symm (cosetBankEquiv u (k, 0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b)) =
            (k, 0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b) := Equiv.symm_apply_apply _ _
        generalize (cosetBankEquiv u).symm (cosetBankEquiv u (k, 0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b)) = p at heq ⊢
        subst heq
        simp only [Fin.val_zero, Fin.val_castLE, hb_le, and_self, ↓reduceIte]
      rw [hx'_at0]
      simp only [Fin.cons_zero, hwords_apply]
      have hsum_cast :
          (Catalyst.Encoding.binary (k.val + 1)).symm
            (fun j : Fin (k.val + 1) => x (cosetBankEquiv u (k, 0, Fin.castLE (Nat.succ_le_of_lt k.isLt) j))) +
          ∑ i : Fin u, (Catalyst.Encoding.binary (k.val + 1)).symm
            (fun j : Fin (k.val + 1) => x (cosetBankEquiv u (k, i.succ, Fin.castLE (Nat.succ_le_of_lt k.isLt) j))) =
          ((wordVal (fun j : Fin (k.val + 1) =>
              x (cosetBankEquiv u (k, 0, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩))) +
            ∑ i : Fin u, wordVal (fun j : Fin (k.val + 1) =>
              x (cosetBankEquiv u (k, i.succ, ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt k.isLt)⟩))) : ℕ) :
            ZMod (2 ^ (k.val + 1))) := by
        simp only [binary_symm_eq_natCast, Nat.cast_add, Nat.cast_sum]
        rfl
      rw [hsum_cast, binary_apply_natCast]
    · simp only [x', Equiv.symm_apply_apply, Fin.val_succ, Nat.succ_ne_zero, false_and, ↓reduceIte,
        Fin.cons_succ, hwords_apply, Equiv.apply_symm_apply]
  · rw [ite_eq_right (fun h => hpad (hpad_iff.mp h)), ite_eq_right hpad]

/-! ## Section 3: Indexed masked `X` (`emitMaskXIndexed`) and 3-clock coset seed emitters -/

/-- Apply `X = H S S H` (4 clocks) to `wire g` for each `g < count` where `active g ≠ 0`. -/
@[no_expose] def emitMaskXIndexed (W count : Query) (wire active : Query → Query) : Transducer :=
  let hOp (g : Query) : Query := chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 0)
  let sOp (g : Query) : Query := chooseEqQ (active g) (smallQuery 0) (smallQuery 4) (smallQuery 1)
  let hClk := emitSingleGateClock W count hOp wire
  let sClk := emitSingleGateClock W count sOp wire
  serialGen hClk (serialGen sClk (serialGen sClk hClk))

private theorem sweep_singleGate_mask_indexed {W : ℕ} (qs : List (Fin W)) (hnd : qs.Nodup)
    (act : Fin W → Bool) (ψ : Ket (Fin W)) :
    let hgs := qs.map fun q => singleGate (if act q then 0 else 4) q
    let sgs := qs.map fun q => singleGate (if act q then 1 else 4) q
    sweep hgs (sweep sgs (sweep sgs (sweep hgs ψ))) =
      fun x => ψ (fun i => if i ∈ qs then xor (x i) (act i) else x i) := by
  induction qs generalizing ψ with
  | nil => simp [sweep_nil]
  | cons q rest ih =>
    obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, sweep_cons]
    let gH := singleGate (if act q then 0 else 4) q
    let gS := singleGate (if act q then 1 else 4) q
    let restH := rest.map fun j => singleGate (if act j then 0 else 4) j
    let restS := rest.map fun j => singleGate (if act j then 1 else 4) j
    have hdisj (g : Gate (Fin W)) (hg : g.support = {q})
        (hs : List (Gate (Fin W))) (hsub : ∀ h ∈ hs, ∃ j ∈ rest, h.support = {j}) :
        ∀ h ∈ hs, Disjoint g.support h.support := by
      intro h hh
      obtain ⟨j, hj, hsup⟩ := hsub h hh
      rw [hg, hsup, Finset.disjoint_singleton]
      exact fun heq => hq_not (heq ▸ hj)
    have hsubH : ∀ h ∈ restH, ∃ j ∈ rest, h.support = {j} := by
      intro h hh; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh; exact ⟨j, hj, singleGate_support _ j⟩
    have hsubS : ∀ h ∈ restS, ∃ j ∈ rest, h.support = {j} := by
      intro h hh; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh; exact ⟨j, hj, singleGate_support _ j⟩
    have hcomm1 (φ : Ket (Fin W)) : sweep restH (gH.act φ) = gH.act (sweep restH φ) := by
      have := ExtractionOrdering.sweep_commute restH [gH] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gH (singleGate_support _ q) restH hsubH a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm2 (φ : Ket (Fin W)) : sweep restS (gH.act φ) = gH.act (sweep restS φ) := by
      have := ExtractionOrdering.sweep_commute restS [gH] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gH (singleGate_support _ q) restS hsubS a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm3 (φ : Ket (Fin W)) : sweep restS (gS.act φ) = gS.act (sweep restS φ) := by
      have := ExtractionOrdering.sweep_commute restS [gS] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gS (singleGate_support _ q) restS hsubS a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hcomm4 (φ : Ket (Fin W)) : sweep restH (gS.act φ) = gS.act (sweep restH φ) := by
      have := ExtractionOrdering.sweep_commute restH [gS] (fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact (hdisj gS (singleGate_support _ q) restH hsubH a ha).symm) φ
      simpa [sweep_cons, sweep_nil] using this
    have hstep1 : sweep restH (gH.act ψ) = gH.act (sweep restH ψ) := hcomm1 ψ
    have hstep2 : sweep restS (gS.act (gH.act (sweep restH ψ))) =
        gS.act (gH.act (sweep restS (sweep restH ψ))) := by rw [hcomm3, hcomm2]
    have hstep3 : sweep restS (gS.act (gS.act (gH.act (sweep restS (sweep restH ψ))))) =
        gS.act (gS.act (gH.act (sweep restS (sweep restS (sweep restH ψ))))) := by
      rw [hcomm3, hcomm3, hcomm2]
    have hstep4 :
        sweep restH (gH.act (gS.act (gS.act (gH.act (sweep restS (sweep restS (sweep restH ψ))))))) =
          gH.act (gS.act (gS.act (gH.act (sweep restH (sweep restS (sweep restS (sweep restH ψ))))))) := by
      rw [hcomm1, hcomm4, hcomm4, hcomm1]
    have hsq : (Slots.scale : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      unfold Slots.scale; norm_cast; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hq_act (φ : Ket (Fin W)) :
        gH.act (gS.act (gS.act (gH.act φ))) =
          fun x => φ (Function.update x q (xor (x q) (act q))) := by
      cases hm : act q
      · simp only [gH, gS, hm, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        rw [singleGate_noop_act 4 (by omega), singleGate_noop_act 4 (by omega),
          singleGate_noop_act 4 (by omega), singleGate_noop_act 4 (by omega)]
        funext x; rw [Function.update_eq_self]
      · simp only [gH, gS, hm, ↓reduceIte, Bool.xor_true]
        funext x
        simp only [singleGate, Gate.act, Slots.H, Slots.phase, Function.update_self, Function.update_idem]
        cases hx : x q
        · have hupd : Function.update x q false = x := by rw [← hx, Function.update_eq_self]
          simp only [hupd, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, mul_one]
          ring_nf; rw [hsq, Complex.I_sq]; ring
        · have hupd : Function.update x q true = x := by rw [← hx, Function.update_eq_self]
          simp only [hupd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, mul_one]
          ring_nf; rw [hsq, Complex.I_sq]; ring
    change sweep restH (gH.act (sweep restS (gS.act (sweep restS (gS.act (sweep restH (gH.act ψ))))))) = _
    rw [hstep1, hstep2, hstep3, hstep4, hq_act, ih hrest]
    funext x; dsimp only; exact congrArg ψ (funext fun i => by
      by_cases hi : i = q
      · subst hi; simp [hq_not]
      · simp [hi])

theorem emitMaskXIndexed_read (W_Q countQ : Query) (wireQ activeQ : Query → Query) (t : Input)
    {W m : ℕ} (wireFn : ℕ → ℕ) (actFn : ℕ → Bool)
    (hW : W_Q.eval t 0 = W) (hm : countQ.eval t 0 = m)
    (hwire : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (wireQ gQ).eval t i = wireFn (gQ.eval t i))
    (hact : ∀ (gQ : Query) (i : ℕ), gQ.eval t i < m → (activeQ gQ).eval t i = (actFn (gQ.eval t i)).toNat)
    (hbound : ∀ j < m, wireFn j < W)
    (hinj : ∀ j₁ j₂, j₁ < m → j₂ < m → wireFn j₁ = wireFn j₂ → j₁ = j₂) :
    ∃ p : Program (Fin W),
      read ((emitMaskXIndexed W_Q countQ wireQ activeQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 4 ∧
      ((emitMaskXIndexed W_Q countQ wireQ activeQ).output t).length ≤ 4 * (W + 4 + m * (W + 8)) ∧
      ∀ ψ : Ket (Fin W), run p ψ = fun x =>
        ψ (fun q =>
          if ∃ j : Fin m, actFn j.val = true ∧ wireFn j.val = q.val then !(x q) else x q) := by
  let hOpFn (j : ℕ) : ℕ := if actFn j then 0 else 4
  let sOpFn (j : ℕ) : ℕ := if actFn j then 1 else 4
  obtain ⟨hH_read, hH_len⟩ := emitSingleGateClock_read W_Q countQ
    (fun g => chooseEqQ (activeQ g) (smallQuery 0) (smallQuery 4) (smallQuery 0)) wireQ t
    hOpFn wireFn hW hm
    (fun gQ i hlt => by
      simp only [chooseEqQ_eval, hact gQ i hlt, smallQuery_eval, hOpFn]
      cases actFn (gQ.eval t i) <;> rfl)
    hwire hbound hinj
  obtain ⟨hS_read, hS_len⟩ := emitSingleGateClock_read W_Q countQ
    (fun g => chooseEqQ (activeQ g) (smallQuery 0) (smallQuery 4) (smallQuery 1)) wireQ t
    sOpFn wireFn hW hm
    (fun gQ i hlt => by
      simp only [chooseEqQ_eval, hact gQ i hlt, smallQuery_eval, sOpFn]
      cases actFn (gQ.eval t i) <;> rfl)
    hwire hbound hinj
  have hpwH : ((List.finRange m).map fun j =>
      singleGate (hOpFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩).Pairwise
      (fun a b => Disjoint a.support b.support) :=
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
      intro h; exact hne (Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val h))))
      (List.nodup_finRange m)
  have hpwS : ((List.finRange m).map fun j =>
      singleGate (sOpFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩).Pairwise
      (fun a b => Disjoint a.support b.support) :=
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]
      intro h; exact hne (Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val h))))
      (List.nodup_finRange m)
  let lH : Layer (Fin W) := ⟨(List.finRange m).map fun j =>
    singleGate (hOpFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩, hpwH⟩
  let lS : Layer (Fin W) := ⟨(List.finRange m).map fun j =>
    singleGate (sOpFn j.val) ⟨wireFn j.val, hbound j.val j.isLt⟩, hpwS⟩
  let p : Program (Fin W) := [lH] ++ ([lS] ++ ([lS] ++ [lH]))
  have hp_read : read ((emitMaskXIndexed W_Q countQ wireQ activeQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ hH_read
      (serialGen_read _ _ t W _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read))
  have hp_len : ((emitMaskXIndexed W_Q countQ wireQ activeQ).output t).length ≤ 4 * (W + 4 + m * (W + 8)) := by
    dsimp only [emitMaskXIndexed]
    have h1 := serialGen_bits_length_le _ _ t _ _ hS_read hH_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read)
    have h3 := serialGen_bits_length_le _ _ t _ _ hH_read
      (serialGen_read _ _ t W _ _ hS_read (serialGen_read _ _ t W _ _ hS_read hH_read))
    omega
  refine ⟨p, hp_read, rfl, hp_len, fun ψ => ?_⟩
  classical
  let qs : List (Fin W) := (List.finRange m).map fun j => ⟨wireFn j.val, hbound j.val j.isLt⟩
  have hqs_nd : qs.Nodup :=
    List.Nodup.map (fun a b h => Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Fin.val h)))
      (List.nodup_finRange m)
  let actWire (q : Fin W) : Bool := decide (∃ j : Fin m, actFn j.val = true ∧ wireFn j.val = q.val)
  have hact_at (j : Fin m) : actWire ⟨wireFn j.val, hbound j.val j.isLt⟩ = actFn j.val := by
    unfold actWire
    cases ha : actFn j.val
    · simp only [decide_eq_false_iff_not]
      rintro ⟨j', hj', heq⟩
      have := hinj j'.val j.val j'.isLt j.isLt heq
      rw [this, ha] at hj'; cases hj'
    · simp only [decide_eq_true_eq]
      exact ⟨j, ha, rfl⟩
  have hH_eq : lH.gates = qs.map fun q => singleGate (if actWire q then 0 else 4) q := by
    simp only [lH, qs, List.map_map]
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, hOpFn, hact_at j]
  have hS_eq : lS.gates = qs.map fun q => singleGate (if actWire q then 1 else 4) q := by
    simp only [lS, qs, List.map_map]
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, sOpFn, hact_at j]
  change sweep lH.gates (sweep lS.gates (sweep lS.gates (sweep lH.gates ψ))) = _
  rw [hH_eq, hS_eq, sweep_singleGate_mask_indexed qs hqs_nd actWire ψ]
  funext x
  exact congrArg ψ (funext fun q => by
    by_cases hq : ∃ j : Fin m, actFn j.val = true ∧ wireFn j.val = q.val
    · obtain ⟨j, hj, heq⟩ := hq
      have hmem : q ∈ qs := by
        simp only [qs, List.mem_map, List.mem_finRange, true_and]
        exact ⟨j, Fin.ext heq⟩
      simp [hmem, actWire, show ∃ j : Fin m, actFn j.val = true ∧ wireFn j.val = q.val from ⟨j, hj, heq⟩]
    · simp [actWire, hq])

/-- Factorized 3-clock H/S seed algebra (generalizing `ShorCountingSeed.wire_run`). -/
private noncomputable def factorKet {W : Type} [Fintype W] (f : W → Bool → ℂ) : Ket W :=
  fun x => ∏ i, f i (x i)

private noncomputable def zeroBit1 : Bool → ℂ := fun b => if b then 0 else 1

private noncomputable def sBitOp (f : Bool → ℂ) (b : Bool) : ℂ :=
  (if b then Complex.I else 1) * f b

private noncomputable def hsBitOp (h : Bool) (f : Bool → ℂ) : Bool → ℂ :=
  if h then Slots.H f else sBitOp f

private theorem factorKet_zero {W : Type} [Fintype W] :
    factorKet (fun _ : W => zeroBit1) = basis (fun _ => false) := by
  classical
  funext x
  by_cases h : x = fun _ => false
  · subst h; simp [factorKet, zeroBit1, basis]
  · simp only [basis, ite_eq_right h, factorKet]
    have hex : ∃ i, x i = true := by
      by_contra hall; push Not at hall; apply h; funext i; cases hi : x i <;> simp_all
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroBit1, hi])

private theorem singleGate_hs_factorKet {W : Type} [Fintype W] [DecidableEq W]
    (f : W → Bool → ℂ) (q : W) (h : Bool) :
    (if h then Gate.H q else Gate.S q).act (factorKet f) =
      factorKet (Function.update f q (hsBitOp h (f q))) := by
  funext x
  let R := ∏ j ∈ (Finset.univ : Finset W).erase q, f j (x j)
  have horig : factorKet f x = f q (x q) * R :=
    (Finset.mul_prod_erase _ (fun j => f j (x j)) (Finset.mem_univ q)).symm
  have hrep (b : Bool) : factorKet f (Function.update x q b) = f q b * R := by
    unfold factorKet
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hrhs : factorKet (Function.update f q (hsBitOp h (f q))) x = hsBitOp h (f q) (x q) * R := by
    unfold factorKet
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hrhs]
  cases h with
  | false =>
    change (if x q then Complex.I else 1) * factorKet f x = ((if x q then Complex.I else 1) * f q (x q)) * R
    rw [horig, mul_assoc]
  | true =>
    change Slots.H (fun b => factorKet f (Function.update x q b)) (x q) = Slots.H (f q) (x q) * R
    rw [Slots.H, Slots.H, hrep false, hrep true]
    ring

private theorem sweep_hs_factorKet {W : ℕ} (s : Fin W → Bool) (qs : List (Fin W)) (hnd : qs.Nodup)
    (f : Fin W → Bool → ℂ) :
    sweep (qs.map fun q => singleGate (if s q then 0 else 1) q) (factorKet f) =
      factorKet (fun j => if j ∈ qs then hsBitOp (s j) (f j) else f j) := by
  induction qs generalizing f with
  | nil => simp [sweep_nil]
  | cons q rest ih =>
    obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, sweep_cons]
    have hg : singleGate (if s q then 0 else 1) q = if s q then Gate.H q else Gate.S q := by
      cases s q <;> rfl
    rw [hg, singleGate_hs_factorKet, ih hrest]
    congr 1; funext j
    by_cases eq : j = q
    · subst eq; simp [hq_not]
    · simp [eq]

private theorem three_tick_hs_wire (isPivot isSignBit isActiveBit : Bool) :
    hsBitOp (if isPivot then false else isActiveBit)
      (hsBitOp (if isPivot then false else isActiveBit)
        (hsBitOp (if isPivot then isSignBit else isActiveBit) zeroBit1)) =
      if isPivot then (if isSignBit then fun b => Slots.scale * Slots.phase b else zeroBit1)
      else (if isActiveBit then fun _ => Slots.scale else zeroBit1) := by
  have hzero : Slots.H zeroBit1 = fun _ => Slots.scale := by
    funext b; simp [Slots.H, zeroBit1]
  have szero : sBitOp zeroBit1 = zeroBit1 := by
    funext b; cases b <;> simp [sBitOp, zeroBit1]
  funext b
  cases isPivot <;> cases isSignBit <;> cases isActiveBit <;> cases b <;>
    simp [hsBitOp, hzero, szero, sBitOp, Slots.H_twice, Slots.phase, zeroBit1, ← mul_assoc, Complex.I_mul_I]

/-- Emit the 3-clock native seed circuit preparing `cosetBankSeedKet u` on `Fin (cosetBankWidth u)`. -/
@[no_expose] def emitCosetSeed (uQ : Query) : Transducer :=
  let u := constQ uQ
  let K := clog2SuccQ u
  let u1 := addQ u (smallQuery 1)
  let W := mulQ (mulQ K u1) K
  let opTick0 (g : Query) : Query :=
    let b := modQ g K
    let q := divQ g K
    let row := modQ q u1
    let k := divQ q u1
    chooseEqQ row (smallQuery 0)
      (chooseEqQ b k (smallQuery 0) (smallQuery 1))
      (chooseLtQ k b (smallQuery 1) (smallQuery 0))
  let opTick12 (g : Query) : Query :=
    let b := modQ g K
    let q := divQ g K
    let row := modQ q u1
    let k := divQ q u1
    chooseEqQ row (smallQuery 0)
      (smallQuery 1)
      (chooseLtQ k b (smallQuery 1) (smallQuery 0))
  let c0 := emitSingleGateClock W W opTick0 id
  let c12 := emitSingleGateClock W W opTick12 id
  serialGen c0 (serialGen c12 c12)

theorem emitCosetSeed_read (uQ : Query) (t : Input) {u : ℕ} (hu : uQ.eval t 0 = u) :
    ∃ p : Program (Fin (cosetBankWidth u)),
      read ((emitCosetSeed uQ).output t).toList = some ⟨cosetBankWidth u, p⟩ ∧
      depth p = 3 ∧
      ((emitCosetSeed uQ).output t).length ≤
        3 * (cosetBankWidth u + 4 + cosetBankWidth u * (cosetBankWidth u + 8)) ∧
      run p (basis (fun _ => false)) = cosetBankSeedKet u := by
  let K := Nat.clog 2 (u + 1)
  let W := cosetBankWidth u
  let u_Q := constQ uQ
  let K_Q := clog2SuccQ u_Q
  let u1_Q := addQ u_Q (smallQuery 1)
  let W_Q := mulQ (mulQ K_Q u1_Q) K_Q
  let opTick0 (g : Query) : Query :=
    let b := modQ g K_Q
    let q := divQ g K_Q
    let row := modQ q u1_Q
    let k := divQ q u1_Q
    chooseEqQ row (smallQuery 0)
      (chooseEqQ b k (smallQuery 0) (smallQuery 1))
      (chooseLtQ k b (smallQuery 1) (smallQuery 0))
  let opTick12 (g : Query) : Query :=
    let b := modQ g K_Q
    let q := divQ g K_Q
    let row := modQ q u1_Q
    let k := divQ q u1_Q
    chooseEqQ row (smallQuery 0)
      (smallQuery 1)
      (chooseLtQ k b (smallQuery 1) (smallQuery 0))
  have hK (i : ℕ) : K_Q.eval t i = K := by
    rw [show K_Q = clog2SuccQ (constQ uQ) from rfl, clog2SuccQ_eval, constQ_eval, hu]
  have hu1 (i : ℕ) : u1_Q.eval t i = u + 1 := by
    simp [u1_Q, u_Q, addQ_eval, constQ_eval, smallQuery_eval, hu]
  have hW (i : ℕ) : W_Q.eval t i = W := by
    simp [W_Q, mulQ_eval, hK, hu1, W, cosetBankWidth, K]
  let tick0Bool (g : Fin W) : Bool :=
    let idx := (cosetBankEquiv u).symm g
    if idx.2.1.val = 0 then decide (idx.2.2.val = idx.1.val)
    else decide (idx.2.2.val ≤ idx.1.val)
  let tick12Bool (g : Fin W) : Bool :=
    let idx := (cosetBankEquiv u).symm g
    if idx.2.1.val = 0 then false
    else decide (idx.2.2.val ≤ idx.1.val)
  have hdiv_mod (g : Fin W) :
      let idx := (cosetBankEquiv u).symm g
      g.val % K = idx.2.2.val ∧ (g.val / K) % (u + 1) = idx.2.1.val ∧ (g.val / K) / (u + 1) = idx.1.val := by
    intro idx
    have hKpos : 0 < K := by
      have hg := g.isLt
      by_contra h0; have : K = 0 := by omega
      simp [W, cosetBankWidth, K, this] at hg
    have hg_eq : g.val = (idx.1.val * (u + 1) + idx.2.1.val) * K + idx.2.2.val := by
      have := congrArg Fin.val ((cosetBankEquiv u).apply_symm_apply g)
      rw [← this, cosetBankEquiv_val]
    have hmodK : g.val % K = idx.2.2.val := by
      rw [hg_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.2.2.isLt]
    have hdivK : g.val / K = idx.1.val * (u + 1) + idx.2.1.val := by
      rw [hg_eq, Nat.mul_comm _ K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt idx.2.2.isLt, Nat.add_zero]
    have hmodU : (g.val / K) % (u + 1) = idx.2.1.val := by
      rw [hdivK, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.2.1.isLt]
    have hdivU : (g.val / K) / (u + 1) = idx.1.val := by
      rw [hdivK, Nat.mul_comm _ (u + 1), Nat.mul_add_div (Nat.succ_pos u), Nat.div_eq_of_lt idx.2.1.isLt, Nat.add_zero]
    exact ⟨hmodK, hmodU, hdivU⟩
  let op0Fn (j : ℕ) : ℕ := if h : j < W then (if tick0Bool ⟨j, h⟩ then 0 else 1) else 1
  let op12Fn (j : ℕ) : ℕ := if h : j < W then (if tick12Bool ⟨j, h⟩ then 0 else 1) else 1
  obtain ⟨h0_read, h0_len⟩ := emitSingleGateClock_read W_Q W_Q opTick0 id t op0Fn id (hW 0) (hW 0)
    (fun gQ i hlt => by
      have hdm := hdiv_mod ⟨gQ.eval t i, hlt⟩
      simp only [opTick0, chooseEqQ_eval, chooseLtQ_eval, modQ_eval, divQ_eval, smallQuery_eval, hK, hu1,
        hdm.1, hdm.2.1, hdm.2.2, op0Fn, hlt, ↓reduceDIte, tick0Bool]
      split
      · split <;> simp_all
      · split <;> [simp_all [show ¬ ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).2.2.val ≤
            ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).1.val by omega];
          simp_all [show ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).2.2.val ≤
            ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).1.val by omega]])
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  obtain ⟨h12_read, h12_len⟩ := emitSingleGateClock_read W_Q W_Q opTick12 id t op12Fn id (hW 0) (hW 0)
    (fun gQ i hlt => by
      have hdm := hdiv_mod ⟨gQ.eval t i, hlt⟩
      simp only [opTick12, chooseEqQ_eval, chooseLtQ_eval, modQ_eval, divQ_eval, smallQuery_eval, hK, hu1,
        hdm.1, hdm.2.1, hdm.2.2, op12Fn, hlt, ↓reduceDIte, tick12Bool]
      split
      · rfl
      · split <;> [simp_all [show ¬ ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).2.2.val ≤
            ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).1.val by omega];
          simp_all [show ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).2.2.val ≤
            ((cosetBankEquiv u).symm ⟨gQ.eval t i, hlt⟩).1.val by omega]])
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  let l0 : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (op0Fn j.val) j,
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)⟩
  let l12 : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (op12Fn j.val) j,
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)⟩
  let p : Program (Fin W) := [l0] ++ ([l12] ++ [l12])
  have hp_read : read ((emitCosetSeed uQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ h0_read (serialGen_read _ _ t W _ _ h12_read h12_read)
  have hp_len : ((emitCosetSeed uQ).output t).length ≤ 3 * (W + 4 + W * (W + 8)) := by
    have h1 := serialGen_bits_length_le _ _ t _ _ h12_read h12_read
    have h2 := serialGen_bits_length_le _ _ t _ _ h0_read (serialGen_read _ _ t W _ _ h12_read h12_read)
    have h3 : ((emitCosetSeed uQ).output t).length ≤
        ((emitSingleGateClock W_Q W_Q opTick0 id).output t).length +
        (((emitSingleGateClock W_Q W_Q opTick12 id).output t).length +
         ((emitSingleGateClock W_Q W_Q opTick12 id).output t).length) :=
      h2.trans (Nat.add_le_add_left h1 _)
    omega
  refine ⟨p, hp_read, rfl, hp_len, ?_⟩
  rw [← factorKet_zero]
  have hl0_eq : l0.gates = (List.finRange W).map fun j => singleGate (if tick0Bool j then 0 else 1) j := by
    apply List.map_congr_left; intro j _; simp [op0Fn, j.isLt]
  have hl12_eq : l12.gates = (List.finRange W).map fun j => singleGate (if tick12Bool j then 0 else 1) j := by
    apply List.map_congr_left; intro j _; simp [op12Fn, j.isLt]
  change sweep l12.gates (sweep l12.gates (sweep l0.gates (factorKet fun _ => zeroBit1))) = cosetBankSeedKet u
  rw [hl0_eq, hl12_eq, sweep_hs_factorKet _ _ (List.nodup_finRange W),
    sweep_hs_factorKet _ _ (List.nodup_finRange W), sweep_hs_factorKet _ _ (List.nodup_finRange W)]
  simp only [List.mem_finRange, ite_true]
  let wireF (k : Fin K) (row : Fin (u + 1)) (b : Fin K) (v : Bool) : ℂ :=
    if row.val = 0 then (if b.val = k.val then Slots.scale * Slots.phase v else zeroBit1 v)
    else (if b.val ≤ k.val then Slots.scale else zeroBit1 v)
  have hwire_eq (g : Fin W) :
      hsBitOp (tick12Bool g) (hsBitOp (tick12Bool g) (hsBitOp (tick0Bool g) zeroBit1)) =
        let idx := (cosetBankEquiv u).symm g
        wireF idx.1 idx.2.1 idx.2.2 := by
    let idx := (cosetBankEquiv u).symm g
    have h3 := three_tick_hs_wire (decide (idx.2.1.val = 0)) (decide (idx.2.2.val = idx.1.val))
      (decide (idx.2.2.val ≤ idx.1.val))
    funext v
    have h3v := congrFun h3 v
    by_cases hr : idx.2.1.val = 0
    · by_cases hb : idx.2.2.val = idx.1.val <;>
        simp only [tick0Bool, tick12Bool, idx, hr, hb, decide_true, decide_false, ↓reduceIte, wireF] at h3v ⊢ <;>
        exact h3v
    · by_cases hb : idx.2.2.val ≤ idx.1.val <;>
        simp only [tick0Bool, tick12Bool, idx, hr, hb, decide_true, decide_false, ↓reduceIte, wireF] at h3v ⊢ <;>
        exact h3v
  funext x
  unfold factorKet cosetBankSeedKet
  simp_rw [hwire_eq]
  rw [← (cosetBankEquiv u).prod_comp]
  simp only [Equiv.symm_apply_apply, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro k _
  let slice : (Fin (u + 1) × Fin K) → Bool := fun p => x (cosetBankEquiv u (k, p.1, p.2))
  change (∏ row : Fin (u + 1), ∏ b : Fin K, wireF k row b (slice (row, b))) =
    ShorCountingSeed.paddedSeed u K k slice
  have hsplit (row : Fin (u + 1)) :
      (∏ b : Fin K, wireF k row b (slice (row, b))) =
        (∏ b : Fin (k.val + 1), wireF k row (Fin.castLE (Nat.succ_le_of_lt k.isLt) b)
            (slice (row, Fin.castLE (Nat.succ_le_of_lt k.isLt) b))) *
        (∏ b ∈ Finset.univ.filter (fun b : Fin K => k.val < b.val), zeroBit1 (slice (row, b))) := by
    let e : Fin (k.val + 1) ↪ Fin K := ⟨Fin.castLE (Nat.succ_le_of_lt k.isLt), Fin.castLE_injective _⟩
    have hfront : Finset.univ.filter (fun b : Fin K => b.val ≤ k.val) = Finset.univ.map e := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hb; exact ⟨⟨b.val, Nat.lt_succ_of_le hb⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact Nat.lt_succ_iff.mp j.isLt
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b : Fin K => b.val ≤ k.val),
      hfront, Finset.prod_map]
    congr 1
    apply Finset.prod_congr (by ext b; simp [not_le])
    intro b hb
    have hgt : k.val < b.val := by simpa using hb
    have hne : b.val ≠ k.val := by omega
    have hle : ¬ (b.val ≤ k.val) := by omega
    by_cases hr : row.val = 0 <;> simp only [wireF, hr, hne, hle, ↓reduceIte]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hhigh :
      (∏ row : Fin (u + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin K => k.val < b.val),
        zeroBit1 (slice (row, b))) =
      if ∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → slice (row, b) = false then 1 else 0 := by
    by_cases hpad : ∀ row : Fin (u + 1), ∀ b : Fin K, k.val < b.val → slice (row, b) = false
    · rw [ite_eq_left hpad]
      exact Finset.prod_eq_one fun row _ => Finset.prod_eq_one fun b hb => by
        rw [hpad row b (by simpa using hb)]; rfl
    · rw [ite_eq_right hpad]
      push Not at hpad
      obtain ⟨row, b, hgt, hne⟩ := hpad
      have ht : slice (row, b) = true := by cases h : slice (row, b) <;> simp_all
      exact Finset.prod_eq_zero (Finset.mem_univ row)
        (Finset.prod_eq_zero (i := b) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgt⟩) (by simp [zeroBit1, ht]))
  have hlow :
      (∏ row : Fin (u + 1), ∏ b : Fin (k.val + 1),
        wireF k row (Fin.castLE (Nat.succ_le_of_lt k.isLt) b)
          (slice (row, Fin.castLE (Nat.succ_le_of_lt k.isLt) b))) =
      Exact.SumCosetPrep.signedSeed u k.val
        (fun p => slice (p.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) p.2)) := by
    rw [Fin.prod_univ_succ, Exact.SumCosetPrep.signedSeed_coord]
    have htail (i : Fin u) (b : Fin (k.val + 1)) :
        wireF k i.succ (Fin.castLE (Nat.succ_le_of_lt k.isLt) b)
          (slice (i.succ, Fin.castLE (Nat.succ_le_of_lt k.isLt) b)) = Slots.scale := by
      simp only [wireF, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castLE, Nat.lt_succ_iff.mp b.isLt]
    rw [Fin.prod_univ_castSucc]
    have hlow0 (b : Fin k.val) :
        wireF k 0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc)
          (slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc)) =
        zeroBit1 (slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc)) := by
      simp [wireF, Nat.ne_of_lt b.isLt]
    have htop0 :
        wireF k 0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val))
          (slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val))) =
        Slots.scale * Slots.phase (slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val))) := by
      simp [wireF]
    simp only [htail, hlow0, htop0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hzeros :
        (∏ b : Fin k.val, zeroBit1 (slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc))) =
        if ∀ b : Fin k.val, slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc) = false then 1 else 0 := by
      simpa only [factorKet, basis, funext_iff] using
        congrFun (factorKet_zero (W := Fin k.val))
          (fun b => slice (0, Fin.castLE (Nat.succ_le_of_lt k.isLt) b.castSucc))
    rw [hzeros]
    simp only [ite_mul, one_mul, zero_mul]
    split_ifs
    · rw [pow_succ]; ring
    · rfl
  rw [hlow, hhigh]
  unfold ShorCountingSeed.paddedSeed
  split <;> simp

/-- Emit the 3-clock native seed circuit preparing `Exact.SumCosetPrep.signedSeed s k` on
`Fin ((s + 1) * (k + 1))` (using `finProdFinEquiv` layout `(row, bit) ↦ row * (k + 1) + bit`). -/
@[no_expose] def emitSingleCosetSeed (sQ kQ : Query) : Transducer :=
  let s1 := addQ (constQ sQ) (smallQuery 1)
  let k1 := addQ (constQ kQ) (smallQuery 1)
  let W := mulQ s1 k1
  let opTick0 (g : Query) : Query :=
    let b := modQ g k1
    let row := divQ g k1
    chooseEqQ row (smallQuery 0)
      (chooseEqQ b (constQ kQ) (smallQuery 0) (smallQuery 1))
      (smallQuery 0)
  let opTick12 (g : Query) : Query :=
    let row := divQ g k1
    chooseEqQ row (smallQuery 0) (smallQuery 1) (smallQuery 0)
  let c0 := emitSingleGateClock W W opTick0 id
  let c12 := emitSingleGateClock W W opTick12 id
  serialGen c0 (serialGen c12 c12)

theorem emitSingleCosetSeed_read (sQ kQ : Query) (t : Input) {s k : ℕ}
    (hs : sQ.eval t 0 = s) (hk : kQ.eval t 0 = k) :
    let W := (s + 1) * (k + 1)
    ∃ p : Program (Fin W),
      read ((emitSingleCosetSeed sQ kQ).output t).toList = some ⟨W, p⟩ ∧
      depth p = 3 ∧
      ((emitSingleCosetSeed sQ kQ).output t).length ≤ 3 * (W + 4 + W * (W + 8)) ∧
      run p (basis (fun _ => false)) =
        relabel finProdFinEquiv (Exact.SumCosetPrep.signedSeed s k) := by
  intro W
  let s1_Q := addQ (constQ sQ) (smallQuery 1)
  let k1_Q := addQ (constQ kQ) (smallQuery 1)
  let W_Q := mulQ s1_Q k1_Q
  let opTick0 (g : Query) : Query :=
    let b := modQ g k1_Q
    let row := divQ g k1_Q
    chooseEqQ row (smallQuery 0)
      (chooseEqQ b (constQ kQ) (smallQuery 0) (smallQuery 1))
      (smallQuery 0)
  let opTick12 (g : Query) : Query :=
    let row := divQ g k1_Q
    chooseEqQ row (smallQuery 0) (smallQuery 1) (smallQuery 0)
  have hs1 (i : ℕ) : s1_Q.eval t i = s + 1 := by
    simp [s1_Q, addQ_eval, constQ_eval, smallQuery_eval, hs]
  have hk1 (i : ℕ) : k1_Q.eval t i = k + 1 := by
    simp [k1_Q, addQ_eval, constQ_eval, smallQuery_eval, hk]
  have hW (i : ℕ) : W_Q.eval t i = W := by
    simp [W_Q, mulQ_eval, hs1, hk1, W]
  let tick0B (g : Fin W) : Bool :=
    let idx := finProdFinEquiv.symm g
    if idx.1.val = 0 then decide (idx.2.val = k) else true
  let tick12B (g : Fin W) : Bool :=
    let idx := finProdFinEquiv.symm g
    decide (idx.1.val ≠ 0)
  have hdm (g : Fin W) :
      let idx := (finProdFinEquiv (m := s + 1) (n := k + 1)).symm g
      g.val % (k + 1) = idx.2.val ∧ g.val / (k + 1) = idx.1.val := by
    intro idx
    have hg : g.val = idx.1.val * (k + 1) + idx.2.val := by
      have := congrArg Fin.val ((finProdFinEquiv (m := s + 1) (n := k + 1)).apply_symm_apply g)
      rw [← this]
      change (finProdFinEquiv (idx.1, idx.2)).val = idx.1.val * (k + 1) + idx.2.val
      exact finProdFinEquiv_val idx.1 idx.2
    exact ⟨by rw [hg, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.2.isLt],
      by rw [hg, Nat.mul_comm _ (k + 1), Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt idx.2.isLt, Nat.add_zero]⟩
  let op0Fn (j : ℕ) : ℕ := if h : j < W then (if tick0B ⟨j, h⟩ then 0 else 1) else 1
  let op12Fn (j : ℕ) : ℕ := if h : j < W then (if tick12B ⟨j, h⟩ then 0 else 1) else 1
  obtain ⟨h0_read, h0_len⟩ := emitSingleGateClock_read W_Q W_Q opTick0 id t op0Fn id (hW 0) (hW 0)
    (fun gQ i hlt => by
      have hd := hdm ⟨gQ.eval t i, hlt⟩
      simp only [opTick0, chooseEqQ_eval, modQ_eval, divQ_eval, constQ_eval, smallQuery_eval, hk, hk1,
        hd.1, hd.2, op0Fn, hlt, ↓reduceDIte, tick0B]
      split
      · split <;> simp_all
      · rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  obtain ⟨h12_read, h12_len⟩ := emitSingleGateClock_read W_Q W_Q opTick12 id t op12Fn id (hW 0) (hW 0)
    (fun gQ i hlt => by
      have hd := hdm ⟨gQ.eval t i, hlt⟩
      simp only [opTick12, chooseEqQ_eval, divQ_eval, smallQuery_eval, hk1, hd.2, op12Fn, hlt, ↓reduceDIte, tick12B]
      split <;> simp_all)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ _ h => h)
  let l0 : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (op0Fn j.val) j,
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)⟩
  let l12 : Layer (Fin W) := ⟨(List.finRange W).map fun j => singleGate (op12Fn j.val) j,
    List.Pairwise.map _ (fun a b hne => by
      rw [singleGate_support, singleGate_support, Finset.disjoint_singleton]; exact hne)
      (List.nodup_finRange W)⟩
  let p : Program (Fin W) := [l0] ++ ([l12] ++ [l12])
  have hp_read : read ((emitSingleCosetSeed sQ kQ).output t).toList = some ⟨W, p⟩ :=
    serialGen_read _ _ t W _ _ h0_read (serialGen_read _ _ t W _ _ h12_read h12_read)
  have hp_len : ((emitSingleCosetSeed sQ kQ).output t).length ≤ 3 * (W + 4 + W * (W + 8)) := by
    have h1 := serialGen_bits_length_le _ _ t _ _ h12_read h12_read
    have h2 := serialGen_bits_length_le _ _ t _ _ h0_read (serialGen_read _ _ t W _ _ h12_read h12_read)
    have h3 : ((emitSingleCosetSeed sQ kQ).output t).length ≤
        ((emitSingleGateClock W_Q W_Q opTick0 id).output t).length +
        (((emitSingleGateClock W_Q W_Q opTick12 id).output t).length +
         ((emitSingleGateClock W_Q W_Q opTick12 id).output t).length) :=
      h2.trans (Nat.add_le_add_left h1 _)
    omega
  refine ⟨p, hp_read, rfl, hp_len, ?_⟩
  rw [← factorKet_zero]
  have hl0_eq : l0.gates = (List.finRange W).map fun j => singleGate (if tick0B j then 0 else 1) j := by
    apply List.map_congr_left; intro j _; simp [op0Fn, j.isLt]
  have hl12_eq : l12.gates = (List.finRange W).map fun j => singleGate (if tick12B j then 0 else 1) j := by
    apply List.map_congr_left; intro j _; simp [op12Fn, j.isLt]
  change sweep l12.gates (sweep l12.gates (sweep l0.gates (factorKet fun _ => zeroBit1))) = _
  rw [hl0_eq, hl12_eq, sweep_hs_factorKet _ _ (List.nodup_finRange W),
    sweep_hs_factorKet _ _ (List.nodup_finRange W), sweep_hs_factorKet _ _ (List.nodup_finRange W)]
  simp only [List.mem_finRange, ite_true]
  let wireF (row : Fin (s + 1)) (b : Fin (k + 1)) (v : Bool) : ℂ :=
    if row.val = 0 then (if b.val = k then Slots.scale * Slots.phase v else zeroBit1 v)
    else Slots.scale
  have hwire (g : Fin W) :
      hsBitOp (tick12B g) (hsBitOp (tick12B g) (hsBitOp (tick0B g) zeroBit1)) =
        wireF (finProdFinEquiv.symm g).1 (finProdFinEquiv.symm g).2 := by
    have h3 := three_tick_hs_wire (decide ((finProdFinEquiv.symm g).1.val = 0))
      (decide ((finProdFinEquiv.symm g).2.val = k)) true
    funext v
    have h3v := congrFun h3 v
    by_cases hr : (finProdFinEquiv.symm g).1.val = 0
    · by_cases hb : (finProdFinEquiv.symm g).2.val = k <;>
        simp only [tick0B, tick12B, hr, hb, ne_eq, not_true_eq_false, decide_true, decide_false,
          ↓reduceIte, wireF] at h3v ⊢ <;>
        exact h3v
    · simp only [tick0B, tick12B, hr, ne_eq, not_false_eq_true, decide_true, decide_false,
        ↓reduceIte, wireF] at h3v ⊢
      exact h3v
  funext x
  unfold factorKet
  simp_rw [hwire]
  rw [← (finProdFinEquiv (m := s + 1) (n := k + 1)).prod_comp]
  simp only [Equiv.symm_apply_apply, Fintype.prod_prod_type, relabel, Function.comp_apply]
  rw [Fin.prod_univ_succ, Exact.SumCosetPrep.signedSeed_coord, Fin.prod_univ_castSucc]
  have htail (i : Fin s) (b : Fin (k + 1)) : wireF i.succ b (x (finProdFinEquiv (i.succ, b))) = Slots.scale := by
    simp [wireF]
  have hlow0 (b : Fin k) : wireF 0 b.castSucc (x (finProdFinEquiv (0, b.castSucc))) =
      zeroBit1 (x (finProdFinEquiv (0, b.castSucc))) := by
    simp [wireF, Nat.ne_of_lt b.isLt]
  have htop0 : wireF 0 (Fin.last k) (x (finProdFinEquiv (0, Fin.last k))) =
      Slots.scale * Slots.phase (x (finProdFinEquiv (0, Fin.last k))) := by
    simp [wireF]
  simp only [htail, hlow0, htop0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hzeros :
      (∏ b : Fin k, zeroBit1 (x (finProdFinEquiv (0, b.castSucc)))) =
      if ∀ b : Fin k, x (finProdFinEquiv (0, b.castSucc)) = false then 1 else 0 := by
    simpa only [factorKet, basis, funext_iff] using
      congrFun (factorKet_zero (W := Fin k)) (fun b => x (finProdFinEquiv (0, b.castSucc)))
  rw [hzeros]
  by_cases hclear : ∀ b : Fin k, x (finProdFinEquiv (0, b.castSucc)) = false
  · simp [hclear, pow_succ]; ring
  · simp [hclear]

/-! ## Section 4: Out-of-place subtractor & in-place adder/subtractor from a single XOR adder -/

/-- Out-of-place modular `2^w` XOR subtractor from an XOR adder `addM` (`depth + 8`, zero extra wires). -/
@[no_expose] def emitSubtractorFromAdder (wQ : Query) (addM : Transducer) : Transducer :=
  let w := constQ wQ
  let W := constQ (declaredCircuitWidth addM)
  let maskA (g : Query) : Query := chooseLtQ g w (smallQuery 1) (smallQuery 0)
  let maskAC (g : Query) : Query :=
    chooseLtQ g w (smallQuery 1)
      (chooseLtQ g (mulQ (smallQuery 2) w) (smallQuery 0)
        (chooseLtQ g (mulQ (smallQuery 3) w) (smallQuery 1) (smallQuery 0)))
  serialGen (emitMaskX W maskA) (serialGen addM (emitMaskX W maskAC))

theorem emitSubtractorFromAdder_read (wQ : Query) (addM : Transducer) (t : Input)
    {w W_add : ℕ} (fits : 3 * w ≤ W_add) (pAdd : Program (Fin W_add))
    (hw : wQ.eval t 0 = w)
    (hAdd_read : read (addM.output t).toList = some ⟨W_add, pAdd⟩)
    (hAdd_act : ∀ φ : Ket (Fin (3 * w)),
      run pAdd (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ adderWord w)) :
    ∃ p : Program (Fin W_add),
      read ((emitSubtractorFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ ∧
      depth p = depth pAdd + 8 ∧
      ((emitSubtractorFromAdder wQ addM).output t).length ≤
        (addM.output t).length + 8 * (W_add + 4 + W_add * (W_add + 8)) ∧
      ∀ φ : Ket (Fin (3 * w)),
        run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ subtractorWord w) := by
  obtain ⟨cl, hbytes, _⟩ := decodedWidthSource addM t pAdd hAdd_read
  have hW : (declaredCircuitWidth addM).eval t 0 = W_add :=
    declaredCircuitWidth_coded addM t ⟨W_add, cl⟩ hbytes 0
  let w_Q := constQ wQ
  let W_Q := constQ (declaredCircuitWidth addM)
  let maskA (g : Query) : Query := chooseLtQ g w_Q (smallQuery 1) (smallQuery 0)
  let maskAC (g : Query) : Query :=
    chooseLtQ g w_Q (smallQuery 1)
      (chooseLtQ g (mulQ (smallQuery 2) w_Q) (smallQuery 0)
        (chooseLtQ g (mulQ (smallQuery 3) w_Q) (smallQuery 1) (smallQuery 0)))
  let mA (q : Fin W_add) : Bool := decide (q.val < w)
  let mAC (q : Fin W_add) : Bool := decide (q.val < w ∨ (2 * w ≤ q.val ∧ q.val < 3 * w))
  obtain ⟨pA, hpA_read, hpA_dep, hpA_len, hpA_act⟩ :=
    emitMaskX_read W_Q maskA t mA (by rw [show W_Q = constQ (declaredCircuitWidth addM) from rfl, constQ_eval, hW])
      (fun gQ i _ => by
        simp only [maskA, w_Q, chooseLtQ_eval, constQ_eval, smallQuery_eval, hw, mA]
        by_cases h1 : gQ.eval t i < w <;> simp [h1])
  obtain ⟨pAC, hpAC_read, hpAC_dep, hpAC_len, hpAC_act⟩ :=
    emitMaskX_read W_Q maskAC t mAC (by rw [show W_Q = constQ (declaredCircuitWidth addM) from rfl, constQ_eval, hW])
      (fun gQ i _ => by
        simp only [maskAC, w_Q, chooseLtQ_eval, mulQ_eval, constQ_eval, smallQuery_eval, hw, mAC]
        by_cases h1 : gQ.eval t i < w
        · simp [h1]
        · by_cases h2 : gQ.eval t i < 2 * w
          · simp [h1, h2, show ¬ (2 * w ≤ gQ.eval t i ∧ gQ.eval t i < 3 * w) by omega]
          · by_cases h3 : gQ.eval t i < 3 * w
            · simp [h1, h2, h3, show 2 * w ≤ gQ.eval t i by omega]
            · simp [h1, h2, h3])
  let p : Program (Fin W_add) := pA ++ (pAdd ++ pAC)
  have hp_read : read ((emitSubtractorFromAdder wQ addM).output t).toList = some ⟨W_add, p⟩ :=
    serialGen_read _ _ t W_add _ _ hpA_read (serialGen_read _ _ t W_add _ _ hAdd_read hpAC_read)
  have hp_len : ((emitSubtractorFromAdder wQ addM).output t).length ≤
      (addM.output t).length + 8 * (W_add + 4 + W_add * (W_add + 8)) := by
    have h1 := serialGen_bits_length_le _ _ t _ _ hAdd_read hpAC_read
    have h2 := serialGen_bits_length_le _ _ t _ _ hpA_read (serialGen_read _ _ t W_add _ _ hAdd_read hpAC_read)
    have h3 : ((emitSubtractorFromAdder wQ addM).output t).length ≤
        ((emitMaskX W_Q maskA).output t).length +
        ((addM.output t).length + ((emitMaskX W_Q maskAC).output t).length) :=
      h2.trans (Nat.add_le_add_left h1 _)
    omega
  have hp_dep : depth p = depth pAdd + 8 := by
    simp only [p, depth, List.length_append]
    have d1 : pA.length = 4 := hpA_dep
    have d2 : pAC.length = 4 := hpAC_dep
    omega
  refine ⟨p, hp_read, hp_dep, hp_len, fun φ => ?_⟩
  let fA (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool := fun q => if q.val < w then !(x q) else x q
  let fAC (x : Fin (3 * w) → Bool) : Fin (3 * w) → Bool :=
    fun q => if q.val < w ∨ (2 * w ≤ q.val ∧ q.val < 3 * w) then !(x q) else x q
  have hmask_clean (mask : Fin W_add → Bool) (f : (Fin (3 * w) → Bool) → (Fin (3 * w) → Bool))
      (hmask_hi : ∀ q : Fin W_add, 3 * w ≤ q.val → mask q = false)
      (hmask_lo : ∀ (x : Fin W_add → Bool) (i : Fin (3 * w)),
        maskFlipWord mask x ⟨i.val, i.isLt.trans_le fits⟩ = f (fun j => x ⟨j.val, j.isLt.trans_le fits⟩) i)
      (ξ : Ket (Fin (3 * w))) :
      cleanPrefix fits ξ ∘ maskFlipWord mask = cleanPrefix fits (ξ ∘ f) := by
    funext x
    have hclean_iff :
        (∀ j : Fin (W_add - 3 * w), maskFlipWord mask x (writePrefixLayout (3 * w) W_add fits (.inr j)) = false) ↔
        (∀ j : Fin (W_add - 3 * w), x (writePrefixLayout (3 * w) W_add fits (.inr j)) = false) := by
      rw [writePrefixClean_iff, writePrefixClean_iff]
      constructor <;> intro h q hq <;> have hq' := h q hq <;>
        simpa [maskFlipWord, hmask_hi q hq] using hq'
    simp only [Function.comp_apply, cleanPrefix, relabel, cleanInput]
    by_cases hc : ∀ j : Fin (W_add - 3 * w), x (writePrefixLayout (3 * w) W_add fits (.inr j)) = false
    · rw [ite_eq_left (hclean_iff.mpr hc), ite_eq_left hc]
      exact congrArg ξ (funext fun i => by
        have hi : writePrefixLayout (3 * w) W_add fits (.inl i) = ⟨i.val, i.isLt.trans_le fits⟩ :=
          Fin.ext (writePrefixLayout_left_val (3 * w) W_add fits i)
        simp only [Function.comp_apply, hi]
        exact hmask_lo x i)
    · rw [ite_eq_right (fun h => hc (hclean_iff.mp h)), ite_eq_right hc]
  simp only [p, run_append, hpA_act, hpAC_act]
  rw [hmask_clean mA fA (fun q hq => by simp [mA]; omega)
      (fun x i => by by_cases h : i.val < w <;> simp [maskFlipWord, mA, fA, h])]
  rw [hAdd_act]
  rw [hmask_clean mAC fAC (fun q hq => by simp [mAC]; omega)
      (fun x i => by
        by_cases h1 : i.val < w <;> by_cases h2 : 2 * w ≤ i.val <;>
          simp [maskFlipWord, mAC, fAC, h1, h2, i.isLt])]
  congr 1; funext x; exact congrArg φ (funext fun q => by
    by_cases h1 : q.val < w
    · simp [fA, adderWord, fAC, subtractorWord, h1, show ¬ (2 * w ≤ q.val) by omega]
    · by_cases h2 : q.val < 2 * w
      · simp [fA, adderWord, fAC, subtractorWord, h1, show ¬ (2 * w ≤ q.val) by omega]
      · have h3 : 2 * w ≤ q.val ∧ q.val < 3 * w := ⟨by omega, q.isLt⟩
        have hA_eq : wordA (fAC x) = fun i => !(wordA x i) := by
          funext i; simp [wordA, fAC, i.isLt]
        have hB_eq : wordB (fAC x) = wordB x := by
          funext i; simp [wordB, fAC, show ¬ (w + i.val < w) by omega, show ¬ (2 * w ≤ w + i.val) by omega]
        simp only [fA, adderWord, fAC, subtractorWord, h1, h3, h3.1, false_or, and_self, ↓reduceIte,
          hA_eq, hB_eq]
        have hbit := zmod_sub_testBit_complement (wordA x) (wordB x) ⟨q.val - 2 * w, by omega⟩
        dsimp at hbit
        rw [Bool.not_xor, ← Bool.xor_not, hbit])

/-- General `R`-copy parallel action of a clean-prefix involutive/bijective circuit `p`. -/
noncomputable def repPlacedInvolutive {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) : Fin W → Bool :=
  fun q =>
    if h : ∃ (s : Fin R) (i : Fin k), e s ⟨i.val, i.isLt.trans_le fits⟩ = q then
      f (fun j => x (e h.choose ⟨j.val, j.isLt.trans_le fits⟩)) h.choose_spec.choose
    else x q

theorem repPlacedInvolutive_at_data {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (s : Fin R) (i : Fin k) :
    repPlacedInvolutive fits e f x (e s ⟨i.val, i.isLt.trans_le fits⟩) =
      f (fun j => x (e s ⟨j.val, j.isLt.trans_le fits⟩)) i := by
  unfold repPlacedInvolutive
  have hex : ∃ (s' : Fin R) (i' : Fin k),
      e s' ⟨i'.val, i'.isLt.trans_le fits⟩ = e s ⟨i.val, i.isLt.trans_le fits⟩ := ⟨s, i, rfl⟩
  rw [dite_eq_left hex]
  have hs : hex.choose = s := by
    by_contra hne
    exact hdisj hex.choose s hne _ _ hex.choose_spec.choose_spec
  have hi : hex.choose_spec.choose = i := by
    let a : Fin k := hex.choose_spec.choose
    have heq : e hex.choose ⟨a.val, a.isLt.trans_le fits⟩ = e s ⟨i.val, i.isLt.trans_le fits⟩ :=
      hex.choose_spec.choose_spec
    rw [hs] at heq
    exact Fin.ext (by simpa using congrArg Fin.val ((e s).injective heq))
  rw [hi, hs]

theorem repPlacedInvolutive_outside {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (f : (Fin k → Bool) → (Fin k → Bool)) (x : Fin W → Bool) (q : Fin W)
    (hq : ∀ (s : Fin R) (i : Fin k), e s ⟨i.val, i.isLt.trans_le fits⟩ ≠ q) :
    repPlacedInvolutive fits e f x q = x q := by
  unfold repPlacedInvolutive
  have hno : ¬ ∃ (s : Fin R) (i : Fin k), e s ⟨i.val, i.isLt.trans_le fits⟩ = q := by
    rintro ⟨s, i, hi⟩; exact hq s i hi
  rw [dite_eq_right hno]

theorem run_repProgram_cleanPrefix_perm {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (p : Program (Fin w)) (f : (Fin k → Bool) → (Fin k → Bool))
    (hp : ∀ φ : Ket (Fin k), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ f))
    (ψ : Ket (Fin W))
    (hclean : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin w), k ≤ j.val ∧ x (e s j) = true) → ψ x = 0) :
    run (repProgram e hdisj p) ψ = ψ ∘ repPlacedInvolutive fits e f := by
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (ss : List (Fin R)), ss.Nodup →
      ∀ φ : Ket (Fin W),
        (∀ x : Fin W → Bool, (∃ s ∈ ss, ∃ j : Fin w, k ≤ j.val ∧ x (e s j) = true) → φ x = 0) →
        run (ss.flatMap fun s => p.map (Layer.rename (e s))) φ =
          fun x => φ (fun q =>
            if h : ∃ s ∈ ss, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q then
              f (fun j => x (e h.choose ⟨j.val, j.isLt.trans_le fits⟩)) h.choose_spec.2.choose
            else x q) := by
    intro ss hnd
    induction ss with
    | nil =>
      intro φ _
      funext x; simp [run_nil]
    | cons s₀ rest ih =>
      obtain ⟨hs₀_not, hrest⟩ := List.nodup_cons.mp hnd
      intro φ hφ_clean
      rw [List.flatMap_cons, run_append]
      rw [placed_cleanPrefix_perm fits (e s₀) p f hp φ
        (fun x ⟨j, hj, hxt⟩ => hφ_clean x ⟨s₀, List.mem_cons_self, j, hj, hxt⟩)]
      have hclean_rest : ∀ x : Fin W → Bool,
          (∃ s ∈ rest, ∃ j : Fin w, k ≤ j.val ∧ x (e s j) = true) →
          (φ ∘ placedInvolutive fits (e s₀) f) x = 0 := by
        intro x ⟨s, hs, j, hj, hxt⟩
        have hne : s ≠ s₀ := fun h => hs₀_not (h ▸ hs)
        have hout : e s j ∉ Set.range (e s₀) := by
          rintro ⟨a, ha⟩; exact hdisj s₀ s hne.symm a j ha
        exact hφ_clean _ ⟨s, List.mem_cons_of_mem _ hs, j, hj, by
          rw [placedInvolutive_outside fits (e s₀) f x (e s j) hout]; exact hxt⟩
      rw [ih hrest _ hclean_rest]
      funext x
      exact congrArg φ (funext fun q => by
        let inner (q' : Fin W) : Bool :=
          if h : ∃ s ∈ rest, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q' then
            f (fun j => x (e h.choose ⟨j.val, j.isLt.trans_le fits⟩)) h.choose_spec.2.choose
          else x q'
        have hs₀_unch (j : Fin k) :
            inner (e s₀ ⟨j.val, j.isLt.trans_le fits⟩) = x (e s₀ ⟨j.val, j.isLt.trans_le fits⟩) := by
          have hno : ¬ ∃ s ∈ rest, ∃ i : Fin k,
              e s ⟨i.val, i.isLt.trans_le fits⟩ = e s₀ ⟨j.val, j.isLt.trans_le fits⟩ := by
            rintro ⟨s, hs, i, hi⟩
            exact hdisj s s₀ (fun h => hs₀_not (h ▸ hs)) _ _ hi
          exact dite_eq_right hno
        change placedInvolutive fits (e s₀) f inner q = _
        by_cases hq0 : ∃ i : Fin k, e s₀ ⟨i.val, i.isLt.trans_le fits⟩ = q
        · obtain ⟨i, rfl⟩ := hq0
          rw [placedInvolutive_at_data]
          have harg : (fun j : Fin k => inner (e s₀ ⟨j.val, j.isLt.trans_le fits⟩)) =
              (fun j : Fin k => x (e s₀ ⟨j.val, j.isLt.trans_le fits⟩)) := funext hs₀_unch
          rw [harg]
          have hex : ∃ s ∈ s₀ :: rest, ∃ i' : Fin k,
              e s ⟨i'.val, i'.isLt.trans_le fits⟩ = e s₀ ⟨i.val, i.isLt.trans_le fits⟩ :=
            ⟨s₀, List.mem_cons_self, i, rfl⟩
          rw [dite_eq_left hex]
          have hs : hex.choose = s₀ := by
            by_contra hne
            exact hdisj hex.choose s₀ hne _ _ hex.choose_spec.2.choose_spec
          have hi : hex.choose_spec.2.choose = i := by
            let a : Fin k := hex.choose_spec.2.choose
            have heq : e hex.choose ⟨a.val, a.isLt.trans_le fits⟩ = e s₀ ⟨i.val, i.isLt.trans_le fits⟩ :=
              hex.choose_spec.2.choose_spec
            rw [hs] at heq
            have hv : (⟨a.val, a.isLt.trans_le fits⟩ : Fin w).val = (⟨i.val, i.isLt.trans_le fits⟩ : Fin w).val :=
              congrArg Fin.val ((e s₀).injective heq)
            exact Fin.ext hv
          rw [hi, hs]
        · have hno_s₀ : placedInvolutive fits (e s₀) f inner q = inner q := by
            unfold placedInvolutive; exact dite_eq_right hq0
          rw [hno_s₀]
          by_cases hrest_ex : ∃ s ∈ rest, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q
          · have hex : ∃ s ∈ s₀ :: rest, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q :=
              let ⟨s, hs, h⟩ := hrest_ex; ⟨s, List.mem_cons_of_mem _ hs, h⟩
            rw [dite_eq_left hex]
            have hs : hex.choose = hrest_ex.choose := by
              by_contra hne
              exact hdisj hex.choose hrest_ex.choose hne _ _
                (hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm)
            have hi : hex.choose_spec.2.choose = hrest_ex.choose_spec.2.choose := by
              let a : Fin k := hex.choose_spec.2.choose
              let b : Fin k := hrest_ex.choose_spec.2.choose
              have heq : e hex.choose ⟨a.val, a.isLt.trans_le fits⟩ = e hrest_ex.choose ⟨b.val, b.isLt.trans_le fits⟩ :=
                hex.choose_spec.2.choose_spec.trans hrest_ex.choose_spec.2.choose_spec.symm
              rw [hs] at heq
              have hv : (⟨a.val, a.isLt.trans_le fits⟩ : Fin w).val = (⟨b.val, b.isLt.trans_le fits⟩ : Fin w).val :=
                congrArg Fin.val ((e hrest_ex.choose).injective heq)
              exact Fin.ext hv
            rw [hi, hs]
            exact (dite_eq_left hrest_ex)
          · have hno : ¬ ∃ s ∈ s₀ :: rest, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q := by
              rintro ⟨s, hs, i, hi⟩
              rcases List.mem_cons.mp hs with rfl | hs
              · exact hq0 ⟨i, hi⟩
              · exact hrest_ex ⟨s, hs, i, hi⟩
            rw [dite_eq_right hno]
            exact dite_eq_right hrest_ex)
  rw [hrec (List.finRange R) (List.nodup_finRange R) ψ
    (fun x ⟨s, _, j, hj, hxt⟩ => hclean x ⟨s, j, hj, hxt⟩)]
  funext x
  exact congrArg ψ (funext fun q => by
    unfold repPlacedInvolutive
    by_cases h : ∃ (s : Fin R) (i : Fin k), e s ⟨i.val, i.isLt.trans_le fits⟩ = q
    · have h' : ∃ s ∈ List.finRange R, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q :=
        let ⟨s, i, hi⟩ := h; ⟨s, List.mem_finRange s, i, hi⟩
      rw [dite_eq_left h, dite_eq_left h']
      have hs : h'.choose = h.choose := by
        by_contra hne
        exact hdisj h'.choose h.choose hne _ _
          (h'.choose_spec.2.choose_spec.trans h.choose_spec.choose_spec.symm)
      have hi : h'.choose_spec.2.choose = h.choose_spec.choose := by
        let a : Fin k := h'.choose_spec.2.choose
        let b : Fin k := h.choose_spec.choose
        have heq : e h'.choose ⟨a.val, a.isLt.trans_le fits⟩ = e h.choose ⟨b.val, b.isLt.trans_le fits⟩ :=
          h'.choose_spec.2.choose_spec.trans h.choose_spec.choose_spec.symm
        rw [hs] at heq
        have hv : (⟨a.val, a.isLt.trans_le fits⟩ : Fin w).val = (⟨b.val, b.isLt.trans_le fits⟩ : Fin w).val :=
          congrArg Fin.val ((e h.choose).injective heq)
        exact Fin.ext hv
      rw [hi, hs]
    · have h' : ¬ ∃ s ∈ List.finRange R, ∃ i : Fin k, e s ⟨i.val, i.isLt.trans_le fits⟩ = q :=
        fun ⟨s, _, i, hi⟩ => h ⟨s, i, hi⟩
      rw [dite_eq_right h, dite_eq_right h'])

/-- General `R`-copy parallel state-preparation action for a clean-prefix circuit `p`. -/
theorem run_repProgram_cleanPrefix_prep {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (p : Program (Fin w)) (target : Ket (Fin k))
    (hp : run p (basis (fun _ => false)) = cleanPrefix fits target)
    (ψ : Ket (Fin W))
    (hzeroIn : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin w), x (e s j) = true) → ψ x = 0) :
    run (repProgram e hdisj p) ψ = fun x =>
      (∏ s : Fin R, cleanPrefix fits target (x ∘ e s)) *
        ψ (fun q => if ∃ s : Fin R, q ∈ Set.range (e s) then false else x q) := by
  classical
  rw [run_repProgram_eq_seq]
  have hrec : ∀ (ss : List (Fin R)), ss.Nodup →
      ∀ φ : Ket (Fin W),
        (∀ x : Fin W → Bool, (∃ s ∈ ss, ∃ j : Fin w, x (e s j) = true) → φ x = 0) →
        run (ss.flatMap fun s => p.map (Layer.rename (e s))) φ = fun x =>
          (ss.map fun s => cleanPrefix fits target (x ∘ e s)).prod *
            φ (fun q => if ∃ s ∈ ss, q ∈ Set.range (e s) then false else x q) := by
    intro ss hnd
    induction ss with
    | nil =>
      intro φ _
      funext x; simp [run_nil]
    | cons s₀ rest ih =>
      obtain ⟨hs₀_not, hrest⟩ := List.nodup_cons.mp hnd
      intro φ hφ_zero
      rw [List.flatMap_cons, run_append]
      rw [placed_cleanPrefix_prep fits (e s₀) p target hp φ
        (fun x ⟨j, hjt⟩ => hφ_zero x ⟨s₀, List.mem_cons_self, j, hjt⟩)]
      have hrest_zero : ∀ x : Fin W → Bool,
          (∃ s ∈ rest, ∃ j : Fin w, x (e s j) = true) →
          cleanPrefix fits target (x ∘ e s₀) *
            φ (fun q => if q ∈ Set.range (e s₀) then false else x q) = 0 := by
        intro x ⟨s, hs, j, hjt⟩
        have hnot0 : e s j ∉ Set.range (e s₀) := by
          rintro ⟨a, ha⟩; exact hdisj s₀ s (fun h => hs₀_not (h.symm ▸ hs)) a j ha
        have hφ0 : φ (fun q => if q ∈ Set.range (e s₀) then false else x q) = 0 :=
          hφ_zero _ ⟨s, List.mem_cons_of_mem _ hs, j, by simp [hnot0, hjt]⟩
        rw [hφ0, mul_zero]
      rw [ih hrest _ hrest_zero]
      funext x
      have hcomp_s₀ : (fun q => if ∃ s ∈ rest, q ∈ Set.range (e s) then false else x q) ∘ e s₀ =
          x ∘ e s₀ := by
        funext j
        have hno : ¬ ∃ s ∈ rest, e s₀ j ∈ Set.range (e s) := by
          rintro ⟨s, hs, a, ha⟩; exact hdisj s s₀ (fun h => hs₀_not (h ▸ hs)) a j ha
        dsimp only [Function.comp_apply]
        exact ite_eq_right hno
      have hword : (fun q => if q ∈ Set.range (e s₀) then false
            else if ∃ s ∈ rest, q ∈ Set.range (e s) then false else x q) =
          (fun q => if ∃ s ∈ s₀ :: rest, q ∈ Set.range (e s) then false else x q) := by
        funext q
        by_cases h0 : q ∈ Set.range (e s₀)
        · have h0' : ∃ s ∈ s₀ :: rest, q ∈ Set.range (e s) := ⟨s₀, List.mem_cons_self, h0⟩
          rw [ite_eq_left h0, ite_eq_left h0']
        · by_cases hr : ∃ s ∈ rest, q ∈ Set.range (e s)
          · obtain ⟨s, hs, hsq⟩ := hr
            have hr' : ∃ s ∈ rest, q ∈ Set.range (e s) := ⟨s, hs, hsq⟩
            have hsr : ∃ s ∈ s₀ :: rest, q ∈ Set.range (e s) := ⟨s, List.mem_cons_of_mem _ hs, hsq⟩
            rw [ite_eq_right h0, ite_eq_left hr', ite_eq_left hsr]
          · have hno : ¬ ∃ s ∈ s₀ :: rest, q ∈ Set.range (e s) := by
              rintro ⟨s, hs, hsq⟩
              rcases List.mem_cons.mp hs with rfl | hs
              · exact h0 hsq
              · exact hr ⟨s, hs, hsq⟩
            rw [ite_eq_right h0, ite_eq_right hr, ite_eq_right hno]
      rw [hcomp_s₀, hword, List.map_cons, List.prod_cons]
      ring
  rw [hrec (List.finRange R) (List.nodup_finRange R) ψ (fun x ⟨s, _, j, hjt⟩ => hzeroIn x ⟨s, j, hjt⟩)]
  funext x
  have hprod : ((List.finRange R).map fun s => cleanPrefix fits target (x ∘ e s)).prod =
      ∏ s : Fin R, cleanPrefix fits target (x ∘ e s) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
    have hperm : (Finset.univ : Finset (Fin R)).toList.Perm (List.finRange R) :=
      (List.perm_ext_iff_of_nodup (Finset.univ : Finset (Fin R)).nodup_toList (List.nodup_finRange R)).mpr
        (fun _ => by simp)
    exact (hperm.map _).prod_eq.symm
  rw [hprod]
  congr 2; funext q; simp

/-- Inverse of `run_repProgram_cleanPrefix_prep`. -/
theorem run_repProgram_cleanPrefix_unprep {k w W R : ℕ} (fits : k ≤ w) (e : Fin R → (Fin w ↪ Fin W))
    (hdisj : ∀ s₁ s₂ : Fin R, s₁ ≠ s₂ → ∀ a b, e s₁ a ≠ e s₂ b)
    (p : Program (Fin w)) (target : Ket (Fin k))
    (hp : run p (basis (fun _ => false)) = cleanPrefix fits target)
    (ψ : Ket (Fin W))
    (hzeroIn : ∀ x : Fin W → Bool, (∃ (s : Fin R) (j : Fin w), x (e s j) = true) → ψ x = 0) :
    run (repProgram e hdisj (InversePaddedNative.program p))
      (fun x => (∏ s : Fin R, cleanPrefix fits target (x ∘ e s)) *
        ψ (fun q => if ∃ s : Fin R, q ∈ Set.range (e s) then false else x q)) = ψ := by
  rw [← run_repProgram_cleanPrefix_prep fits e hdisj p target hp ψ hzeroIn]
  rw [run_repProgram_eq_seq, run_repProgram_eq_seq]
  have hrec : ∀ (ss : List (Fin R)), ss.Nodup →
      ∀ φ : Ket (Fin W),
        run (ss.flatMap fun s => (InversePaddedNative.program p).map (Layer.rename (e s)))
          (run (ss.flatMap fun s => p.map (Layer.rename (e s))) φ) = φ := by
    intro ss hnd
    induction ss with
    | nil => intro φ; simp [run_nil]
    | cons s₀ rest ih =>
      obtain ⟨hs₀_not, hrest⟩ := List.nodup_cons.mp hnd
      intro φ
      simp only [List.flatMap_cons, run_append]
      -- Commute `Inverse(p)@s₀` past `p@rest`!
      have hcomm : ∀ (χ : Ket (Fin W)),
          run ((InversePaddedNative.program p).map (Layer.rename (e s₀)))
            (run (rest.flatMap fun s => p.map (Layer.rename (e s))) χ) =
          run (rest.flatMap fun s => p.map (Layer.rename (e s)))
            (run ((InversePaddedNative.program p).map (Layer.rename (e s₀))) χ) := by
        have hdisj_progs : ∀ (q₁ q₂ : Program (Fin W)),
            (∀ l₁ ∈ q₁, ∀ l₂ ∈ q₂, GatesDisjoint l₁.gates l₂.gates) →
            ∀ χ, run q₁ (run q₂ χ) = run q₂ (run q₁ χ) := by
          intro q₁
          induction q₁ with
          | nil => intro q₂ _ χ; simp [run_nil]
          | cons l₁ q₁ ih₁ =>
            intro q₂ hd χ
            simp only [run_cons]
            have hsw : ∀ (r : Program (Fin W)), (∀ l₂ ∈ r, GatesDisjoint l₁.gates l₂.gates) →
                ∀ ξ, sweep l₁.gates (run r ξ) = run r (sweep l₁.gates ξ) := by
              intro r
              induction r with
              | nil => intro _ ξ; simp [run_nil]
              | cons l₂ r ihr =>
                intro hdr ξ
                simp only [run_cons]
                rw [ihr (fun l hl => hdr l (List.mem_cons_of_mem _ hl)),
                  ExtractionOrdering.sweep_commute l₁.gates l₂.gates (hdr l₂ List.mem_cons_self)]
            rw [hsw q₂ (fun l₂ hl₂ => hd l₁ List.mem_cons_self l₂ hl₂),
              ih₁ q₂ (fun l₁' hl₁' l₂ hl₂ => hd l₁' (List.mem_cons_of_mem _ hl₁') l₂ hl₂)]
        intro χ
        apply hdisj_progs
        intro l₁ hl₁ l₂ hl₂ g hg h hh
        obtain ⟨l₁₀, _, rfl⟩ := List.mem_map.mp hl₁
        obtain ⟨s, hs, hl₂'⟩ := List.mem_flatMap.mp hl₂
        obtain ⟨l₂₀, _, rfl⟩ := List.mem_map.mp hl₂'
        obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hh
        exact disjoint_renamed_gates (e s₀) (e s) (hdisj s₀ s (fun h => hs₀_not (h ▸ hs))) g₀ h₀
      rw [hcomm, InversePaddedNative.program_rename, InversePaddedNative.program_cancel, ih hrest]
  exact hrec (List.finRange R) (List.nodup_finRange R) ψ


end DepthReduction.Uniform.ArithmeticUniform
