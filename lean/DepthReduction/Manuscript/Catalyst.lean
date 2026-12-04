module

public import DepthReduction.Catalyst
public import DepthReduction.FourierSlots
public import DepthReduction.Parallel
public import DepthReduction.NativeCatalyst
public import DepthReduction.Teleportation

/-! # Catalyst splitting (lem:catalyst, lem:catalyst-bell)

This file states the catalyst gadget of `sec:catalyst-gadget` (teleportation.tex) in the
manuscript's notation: data `x ∈ {0,1}^k` as `Fin k → Bool`, nonempty subsets `S ⊆ [k]` as
`Finset (Fin k)`, one one-hot `ℤ_N` register `κ_S` (`N = 2^k`) per nonempty subset, and
`k ≥ 1` as an explicit hypothesis (no off-by-one arity shift, except in the preparation, which
is transported from the existing arity-`k+1` construction).

* `signed_parity_sum`: `∑_{∅≠S⊆[k]} (-1)^{|S|-1} ⊕_{i∈S} x_i = 2^{k-1} x_1 ⋯ x_k`.
* `layers`, `B_A_S`, `Aperm_cycleType`, `Bperm_cycleType`: the swap layers `A_±`, `B`,
  `B A_± = ±1`, and the swap counts `N/2 - 1` and `N/2`.
* `catalyst_sign`, `catalyst_sign_layers`: the catalyst amplitude `[∑ = 0] - [∑ = N/2]`
  picks up `(-1)^{x_1⋯x_k}`.
* `catalyst_splitting`: `(∏_S V_S) |ψ⟩|κ⟩ = (C_k Z |ψ⟩)|κ⟩` on one-hot qubits, coherent data,
  any ordering of the blocks.
* `catalyst_bell`: lem:catalyst-bell.
* `catalyst_preparation`, `kappa_normalized`: `|κ⟩` is normalized and has an exact clean
  native preparation whose size depends only on `k`.

The swap layers and the parity controls are modelled as operators on amplitude functions
(`Ket`), i.e. as the controlled qubit permutations of the manuscript; they are not compiled
to the native gate set here (no controlled-SWAP gate exists in `Circuit.Gate`), and the
computation of `p_S` on auxiliary qubits by `CNOT`s is not part of these statements: the
control `p_S` is read directly from the data qubits.
-/

@[expose] public section

namespace DepthReduction.Manuscript.CatalystSplitting

open DepthReduction.Circuit
open DepthReduction.Slots (scale phase)

/-! ## The parities and the signed-parity identity -/

/-- The subset parity `p_S(x) = ⊕_{i ∈ S} x_i`. -/
def parity {k : ℕ} (x : Fin k → Bool) (S : Finset (Fin k)) : Bool :=
  Nat.bodd (∑ i ∈ S, (x i).toNat)

theorem parity_empty {k : ℕ} (x : Fin k → Bool) : parity x ∅ = false := by simp [parity]

theorem parity_insert {k : ℕ} (x : Fin k → Bool) {a : Fin k} {S : Finset (Fin k)} (h : a ∉ S) :
    parity x (insert a S) = xor (x a) (parity x S) := by
  unfold parity
  rw [Finset.sum_insert h, Nat.bodd_add]
  cases x a <;> rfl

/-- `1 - 2 p_S = ∏_{i ∈ S} (1 - 2 x_i)` over the integers. -/
theorem one_sub_two_parity {k : ℕ} (x : Fin k → Bool) (S : Finset (Fin k)) :
    (1 : ℤ) - 2 * ((parity x S).toNat : ℤ) = ∏ i ∈ S, (1 - 2 * ((x i).toNat : ℤ)) := by
  induction S using Finset.induction_on with
  | empty => simp [parity_empty]
  | insert a S h ih =>
    rw [Finset.prod_insert h, ← ih, parity_insert x h]
    cases x a <;> cases parity x S <;> norm_num

/-- **lem:catalyst**, the integer identity
`∑_{∅ ≠ S ⊆ [k]} (-1)^{|S|-1} ⊕_{i∈S} x_i = 2^{k-1} x_1 ⋯ x_k` for `k ≥ 1`. -/
theorem signed_parity_sum {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (·.Nonempty),
        (-1 : ℤ) ^ (S.card - 1) * ((parity x S).toNat : ℤ) =
      2 ^ (k - 1) * ∏ i, ((x i).toNat : ℤ) := by
  -- Every term equals `-(-1)^{|S|} p_S`; the empty set contributes `0`.
  have term (S : Finset (Fin k)) :
      (if S.Nonempty then (-1 : ℤ) ^ (S.card - 1) * ((parity x S).toNat : ℤ) else 0) =
        -((-1 : ℤ) ^ S.card * ((parity x S).toNat : ℤ)) := by
    split_ifs with h
    · obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := h.card_pos; omega⟩
      rw [hn, pow_succ]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp [parity_empty]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun S _ => term S), Finset.sum_neg_distrib]
  -- Twice the alternating sum is `∏ (1 - y_i) - ∑ (-1)^{|S|}` with `y_i = 1 - 2 x_i`.
  have two : (2 : ℤ) * ∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card * ((parity x S).toNat : ℤ) =
      ∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card -
        ∑ S : Finset (Fin k), ∏ i ∈ S, (-(1 - 2 * ((x i).toNat : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg, ← one_sub_two_parity]
    ring
  have alt : ∑ S : Finset (Fin k), (-1 : ℤ) ^ S.card = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (x := (Finset.univ : Finset (Fin k))) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    simpa [Finset.powerset_univ] using this
  have prod : ∑ S : Finset (Fin k), ∏ i ∈ S, (-(1 - 2 * ((x i).toNat : ℤ))) =
      2 ^ k * ∏ i, ((x i).toNat : ℤ) := by
    have h := Finset.prod_one_add (f := fun i => -(1 - 2 * ((x i).toNat : ℤ)))
      (Finset.univ : Finset (Fin k))
    rw [Finset.powerset_univ] at h
    rw [← h]
    have : ∀ i, (1 : ℤ) + -(1 - 2 * ((x i).toNat : ℤ)) = 2 * ((x i).toNat : ℤ) := fun i => by ring
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have pk : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [alt, prod, pk] at two
  linarith


/-! ## Registers, swap layers and the catalyst sign -/

/-- The nonempty subsets `∅ ≠ S ⊆ [k]`; they index the catalyst registers `κ_S`. -/
abbrev Subsets (k : ℕ) := {S : Finset (Fin k) // S.Nonempty}

theorem card_subsets (k : ℕ) : Fintype.card (Subsets k) = 2 ^ k - 1 := by
  have h := Fintype.card_subtype_compl (fun S : Finset (Fin k) => S = ∅)
  simp only [Fintype.card_finset, Fintype.card_fin, Fintype.card_unique] at h
  rw [← h]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun S => Finset.nonempty_iff_ne_empty)

/-- The half `N/2 = 2^{k-1}` of `ℤ_N`, `N = 2^k`. -/
def half (k : ℕ) : ZMod (2 ^ k) := 2 ^ (k - 1)

theorem half_add_half {k : ℕ} (hk : 1 ≤ k) : half k + half k = 0 := by
  unfold half
  rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
  exact_mod_cast ZMod.natCast_self (2 ^ k)

theorem half_ne_zero {k : ℕ} (hk : 1 ≤ k) : half k ≠ 0 := by
  intro h
  have lt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hh := congrArg ZMod.val h
  rw [show half k = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) by simp [half], ZMod.val_natCast,
    Nat.mod_eq_of_lt lt, ZMod.val_zero] at hh
  exact absurd hh (by positivity)

/-- The first swap layer `A_S`: `A_+ (j) = -j` if `|S|` is odd and `A_- (j) = 2 - j` if `|S|`
is even (the sign of `S` is `(-1)^{|S|-1}`). -/
def A_S {k : ℕ} (S : Finset (Fin k)) : ZMod (2 ^ k) → ZMod (2 ^ k) :=
  DepthReduction.Catalyst.A (decide (Odd S.card))

/-- **lem:catalyst**: `A_+ (j) = -j`, `A_- (j) = 2 - j`, `B (j) = 1 - j` (the existing
`Catalyst.A`/`Catalyst.B`), and `B A_+ = +1`, `B A_- = -1`. -/
theorem layers {N : ℕ} (j : ZMod N) :
    DepthReduction.Catalyst.A true j = -j ∧ DepthReduction.Catalyst.A false j = 2 - j ∧
      DepthReduction.Catalyst.B j = 1 - j ∧
      DepthReduction.Catalyst.B (DepthReduction.Catalyst.A true j) = j + 1 ∧
      DepthReduction.Catalyst.B (DepthReduction.Catalyst.A false j) = j - 1 := by
  refine ⟨by simp [DepthReduction.Catalyst.A], rfl, rfl, ?_, ?_⟩
  · simpa using DepthReduction.Catalyst.shift (N := N) true j
  · simpa [sub_eq_add_neg] using DepthReduction.Catalyst.shift (N := N) false j

/-- `B A_S` adds `(-1)^{|S|-1}`. -/
theorem B_A_S {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (j : ZMod (2 ^ k)) :
    DepthReduction.Catalyst.B (A_S S j) = j + (-1) ^ (S.card - 1) := by
  unfold A_S
  rw [DepthReduction.Catalyst.shift]
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  rw [hn, Nat.add_sub_cancel]
  by_cases h : Odd (n + 1)
  · have : Even n := by rcases h with ⟨m, hm⟩; exact ⟨m, by omega⟩
    simp [h, this.neg_one_pow]
  · have : Odd n := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn'
      · exact absurd ⟨m, by omega⟩ h
      · exact hn'
    simp [h, this.neg_one_pow]

/-- The signed shift `(-1)^{|S|-1} p_S(x) ∈ ℤ_N` added to register `κ_S`. -/
def signedShift {k : ℕ} (x : Fin k → Bool) (S : Subsets k) : ZMod (2 ^ k) :=
  (-1) ^ (S.1.card - 1) * ((parity x S.1).toNat : ZMod (2 ^ k))

/-- The signed shifts add up to `2^{k-1} x_1 ⋯ x_k = (N/2) x_1 ⋯ x_k` in `ℤ_N`. -/
theorem sum_signedShift {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) :
    ∑ S, signedShift x S = if ∀ i, x i = true then half k else 0 := by
  have h := congrArg (fun z : ℤ => (z : ZMod (2 ^ k))) (signed_parity_sum hk x)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_prod, Int.cast_ofNat] at h
  rw [Finset.sum_subtype _ (p := fun S : Finset (Fin k) => S.Nonempty) (fun S => by simp)] at h
  unfold signedShift
  rw [h]
  by_cases hx : ∀ i, x i = true
  · simp [hx, half]
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp_all)]
    simp [hx]

/-- **lem:catalyst**, catalyst sign: with one `ℤ_N` register per nonempty subset,
adding `(-1)^{|S|-1} p_S(x)` to every register `S` multiplies the catalyst amplitude
`[∑ = 0] - [∑ = N/2]` by `(-1)^{x_1 ⋯ x_k}`. -/
theorem catalyst_sign {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) (r : Subsets k → ZMod (2 ^ k)) :
    DepthReduction.Catalyst.amplitude (half k) (∑ S, (r S + signedShift x S)) =
      (if ∀ i, x i = true then -1 else 1) *
        DepthReduction.Catalyst.amplitude (half k) (∑ S, r S) := by
  have h := DepthReduction.Catalyst.catalyst_action (half_add_half hk) r (signedShift x)
    (decide (∀ i, x i = true)) (by simpa using sum_signedShift hk x)
  simpa using h

/-- The same sign, with the shift performed by the two controlled swap layers
`(B A_S)^{p_S}` on each register value. -/
theorem catalyst_sign_layers {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool)
    (r : Subsets k → ZMod (2 ^ k)) :
    DepthReduction.Catalyst.amplitude (half k)
        (∑ S, if parity x S.1 then DepthReduction.Catalyst.B (A_S S.1 (r S)) else r S) =
      (if ∀ i, x i = true then -1 else 1) *
        DepthReduction.Catalyst.amplitude (half k) (∑ S, r S) := by
  rw [← catalyst_sign hk x r]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [B_A_S S.2]
  rcases h : parity x S.1 with _ | _ <;> simp [signedShift, h]

/-! ### Swap counts -/

/-- **lem:catalyst**, sizes: `(2^k - 1) 2^k < 4^k` catalyst qubits, and
`(2^k - 1)(N - 1) = (2^k - 1)^2 < 4^k` controlled swaps in total (`N/2 - 1` for `A_S` plus
`N/2` for `B`, per block). -/
theorem sizes {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k - 1) * 2 ^ k < 4 ^ k ∧
      (2 ^ k - 1) * ((2 ^ (k - 1) - 1) + 2 ^ (k - 1)) = (2 ^ k - 1) ^ 2 ∧
      (2 ^ k - 1) ^ 2 < 4 ^ k := by
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have p4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · rw [p4]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · rw [sq]; congr 1; omega
  · rw [p4, sq]; exact Nat.mul_lt_mul'' (by omega) (by omega)

/-- An involution is a product of `|support|/2` disjoint swaps. -/
theorem cycleType_involutive {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (h : σ * σ = 1) : σ.cycleType = Multiset.replicate (σ.support.card / 2) 2 := by
  have all2 : ∀ n ∈ σ.cycleType, n = 2 := by
    intro n hn
    have h1 := Equiv.Perm.dvd_of_mem_cycleType hn
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hn
    have ho : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    have := Nat.le_of_dvd two_pos (dvd_trans h1 ho)
    omega
  have rep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, all2⟩
  have sum := Equiv.Perm.sum_cycleType σ
  rw [rep, Multiset.sum_replicate, smul_eq_mul] at sum
  rw [rep]
  congr 1
  omega

/-- `A_±` and `B` as permutations of the qubits `e_j`, `j ∈ ℤ_N`. -/
def Aperm {N : ℕ} (positive : Bool) : Equiv.Perm (ZMod N) :=
  (DepthReduction.Catalyst.A_involution positive).toPerm _

def Bperm {N : ℕ} : Equiv.Perm (ZMod N) :=
  (DepthReduction.Catalyst.B_involution (N := N)).toPerm _

theorem two_mul_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (j : ZMod (2 ^ k)) :
    2 * j = 0 ↔ j = 0 ∨ j = half k := by
  constructor
  · intro h
    have h' : ((2 * j.val : ℕ) : ZMod (2 ^ k)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h'
    obtain ⟨c, hc⟩ := h'
    have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have hc' : 2 * j.val = 2 * (2 ^ (k - 1) * c) := by rw [← mul_assoc, ← pk]; exact hc
    have hv : j.val = 2 ^ (k - 1) * c := Nat.eq_of_mul_eq_mul_left (by norm_num) hc'
    have lt : j.val < 2 ^ k := ZMod.val_lt j
    have c2 : c < 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (k - 1))
      rw [← hv, mul_comm, ← pk]; exact lt
    rw [← ZMod.natCast_zmod_val j, hv]
    interval_cases c
    · left; simp
    · right; simp [half]
  · rintro (rfl | rfl)
    · simp
    · rw [two_mul]; exact half_add_half hk

theorem card_support_Aperm {k : ℕ} (hk : 1 ≤ k) (positive : Bool) :
    (Aperm (N := 2 ^ k) positive).support.card = 2 ^ k - 2 := by
  set c : ZMod (2 ^ k) := if positive then 0 else 1
  have fixed : (Finset.univ.filter fun j : ZMod (2 ^ k) => Aperm positive j = j) =
      {c, c + half k} := by
    ext j
    have e : Aperm positive j = j ↔ 2 * (j - c) = 0 := by
      change DepthReduction.Catalyst.A positive j = j ↔ _
      cases positive <;>
        simp only [DepthReduction.Catalyst.A, c, Bool.false_eq_true, ite_true, ite_false] <;>
        constructor <;> intro h <;>
        first | linear_combination h | linear_combination -h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, two_mul_eq_zero_iff hk,
      Finset.mem_insert, Finset.mem_singleton, sub_eq_iff_eq_add, zero_add]
    rw [add_comm (half k)]
  have two : ({c, c + half k} : Finset (ZMod (2 ^ k))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using half_ne_zero hk), Finset.card_singleton]
  have total := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (2 ^ k)))) (fun j => Aperm positive j = j)
  rw [fixed, two, Finset.card_univ, ZMod.card] at total
  have : (Aperm (N := 2 ^ k) positive).support =
      Finset.univ.filter fun j => ¬ Aperm positive j = j := by
    ext j; simp [Equiv.Perm.mem_support]
  rw [this]
  omega

theorem card_support_Bperm {k : ℕ} (hk : 1 ≤ k) :
    (Bperm (N := 2 ^ k)).support.card = 2 ^ k := by
  have : (Bperm (N := 2 ^ k)).support = Finset.univ := by
    ext j
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    change 1 - j = j at h
    have hd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have := congrArg (ZMod.castHom hd (ZMod 2)) (show (1 : ZMod (2 ^ k)) = 2 * j by
      linear_combination h)
    simp only [map_one, map_mul, map_ofNat] at this
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at this
    exact absurd this (by decide)
  rw [this, Finset.card_univ, ZMod.card]

/-- **lem:catalyst**, swap counts: each of `A_±` is a product of `N/2 - 1` disjoint swaps. -/
theorem Aperm_cycleType {k : ℕ} (hk : 1 ≤ k) (positive : Bool) :
    (Aperm (N := 2 ^ k) positive).cycleType = Multiset.replicate (2 ^ (k - 1) - 1) 2 := by
  rw [cycleType_involutive _ (Equiv.ext fun j => DepthReduction.Catalyst.A_involution _ j),
    card_support_Aperm hk]
  congr 1
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- **lem:catalyst**, swap counts: `B` is a product of `N/2` disjoint swaps (a perfect
matching). -/
theorem Bperm_cycleType {k : ℕ} (hk : 1 ≤ k) :
    (Bperm (N := 2 ^ k)).cycleType = Multiset.replicate (2 ^ (k - 1)) 2 := by
  rw [cycleType_involutive _ (Equiv.ext fun j => DepthReduction.Catalyst.B_involution j),
    card_support_Bperm hk]
  congr 1
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-! ## The operator form on one-hot registers -/

/-- The qubits `e_j` (`j ∈ ℤ_N`) of the registers `κ_S`. -/
abbrev Reg (k : ℕ) := Subsets k × ZMod (2 ^ k)

/-- Data qubits `x_1, …, x_k` followed by the catalyst qubits. -/
abbrev Wire (k : ℕ) := Fin k ⊕ Reg k

/-- Relabel each register value `j` of `κ_S` by `f S j`. -/
def regMap {k : ℕ} (f : Subsets k → ZMod (2 ^ k) → ZMod (2 ^ k)) (w : Reg k) : Reg k :=
  (w.1, f w.1 w.2)

/-- The qubit permutation layer `M` (a matching `e_j ↔ e_{M j}` for an involution `M`)
on the register `κ_S`, acting on amplitude functions. -/
def layer {k : ℕ} (S : Subsets k) (M : ZMod (2 ^ k) → ZMod (2 ^ k)) (Φ : Ket (Wire k)) :
    Ket (Wire k) :=
  fun y => Φ (y ∘ Sum.map id (regMap fun T => if T = S then M else id))

/-- `U` controlled by the parity `p_S` of the data qubits. -/
def controlled {k : ℕ} (S : Subsets k) (U : Ket (Wire k) → Ket (Wire k)) (Φ : Ket (Wire k)) :
    Ket (Wire k) :=
  fun y => if parity (y ∘ Sum.inl) S.1 then U Φ y else Φ y

/-- The shift block `V_S = (B A_S)^{p_S}`: first the swap layer `A_S`, then `B`, both
controlled by `p_S`. -/
def V {k : ℕ} (S : Subsets k) : Ket (Wire k) → Ket (Wire k) :=
  controlled S fun Φ => layer S DepthReduction.Catalyst.B (layer S (A_S S.1) Φ)

/-- The product of the blocks `V_S` for `S` in the list `L` (the last element acts first). -/
def blocks {k : ℕ} (L : List (Subsets k)) : Ket (Wire k) → Ket (Wire k) :=
  L.foldr (fun S U => V S ∘ U) id

/-- The one-hot encoding: qubit `e_j` of `κ_S` is `1` iff `q_S = j`. -/
def oneHot {k : ℕ} (q : Subsets k → ZMod (2 ^ k)) (w : Reg k) : Bool := decide (q w.1 = w.2)

theorem oneHot_injective {k : ℕ} : Function.Injective (oneHot (k := k)) := by
  intro q r h
  funext S
  have := congrFun h (S, q S)
  simpa [oneHot, eq_comm] using this

/-- Normalization `2^{-1/2} N^{-(R-1)/2}` of `|κ⟩` with `R = 2^k - 1` registers. -/
noncomputable def coeff (k : ℕ) : ℂ := scale ^ (1 + k * (2 ^ k - 2))

/-- The catalyst `|κ⟩ = (|C_0⟩ - |C_{N/2}⟩)/√2` on one-hot registers, where `|C_j⟩` is the
uniform superposition of the tuples `(κ_S)_S` with `∑_S κ_S = j`. -/
noncomputable def kappa (k : ℕ) : Ket (Reg k) := fun z =>
  ∑ q : Subsets k → ZMod (2 ^ k),
    if z = oneHot q then coeff k * (DepthReduction.Catalyst.amplitude (half k) (∑ S, q S) : ℂ)
    else 0

theorem kappa_oneHot {k : ℕ} (q : Subsets k → ZMod (2 ^ k)) :
    kappa k (oneHot q) =
      coeff k * (DepthReduction.Catalyst.amplitude (half k) (∑ S, q S) : ℂ) := by
  unfold kappa
  rw [Finset.sum_eq_single q]
  · simp
  · intro r _ hr
    simp [oneHot_injective.eq_iff, Ne.symm hr]
  · simp

theorem kappa_off {k : ℕ} {z : Reg k → Bool} (h : ∀ q, z ≠ oneHot q) : kappa k z = 0 := by
  simp [kappa, h]

/-- The `C_k Z` gate `|x⟩ ↦ (-1)^{x_1 ⋯ x_k} |x⟩` on amplitude functions. -/
def CkZ {k : ℕ} (ψ : Ket (Fin k)) : Ket (Fin k) :=
  fun x => phase (decide (∀ i, x i = true)) * ψ x

/-- Translating every register `κ_S` by `s_S` with `∑_S s_S ∈ {0, N/2}` multiplies `|κ⟩` by the
corresponding sign. -/
theorem kappa_translate {k : ℕ} (hk : 1 ≤ k) (z : Reg k → Bool) (s : Subsets k → ZMod (2 ^ k))
    (g : Bool) (hs : ∑ S, s S = if g then half k else 0) :
    kappa k (fun w => z (w.1, w.2 + s w.1)) = phase g * kappa k z := by
  have iff (q : Subsets k → ZMod (2 ^ k)) :
      ((fun w : Reg k => z (w.1, w.2 + s w.1)) = oneHot q) ↔ z = oneHot (q + s) := by
    constructor
    · intro h
      funext w
      have := congrFun h (w.1, w.2 - s w.1)
      simp only [sub_add_cancel] at this
      rw [this]
      simp [oneHot, eq_sub_iff_add_eq]
    · intro h
      funext w
      rw [h]
      simp [oneHot]
  unfold kappa
  simp only [iff]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun q => ?_)
  by_cases hz : z = oneHot (q + s)
  · have neg : ∑ S, -s S = if g then half k else 0 := by
      rw [Finset.sum_neg_distrib, hs]
      cases g
      · simp
      · simp only [ite_true]; exact neg_eq_of_add_eq_zero_left (half_add_half hk)
    have h := DepthReduction.Catalyst.catalyst_action (half_add_half hk) (q + s) (-s) g neg
    simp only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_right] at h
    simp only [Equiv.coe_addRight, hz, ite_true, Pi.add_apply, h]
    cases g <;> simp [phase]
  · simp [hz]

/-- The product of controlled layers `∏_{S ∈ L} controlled_S (layer_S M_S)` relabels the
catalyst qubits by `M_S` on each register whose parity fires. -/
theorem foldr_controlled {k : ℕ} (M : Subsets k → ZMod (2 ^ k) → ZMod (2 ^ k))
    (L : List (Subsets k)) (hL : L.Nodup) (Φ : Ket (Wire k)) (y : Wire k → Bool) :
    L.foldr (fun S U => controlled S (layer S (M S)) ∘ U) id Φ y =
      Φ (y ∘ Sum.map id (regMap fun T =>
        if T ∈ L ∧ parity (y ∘ Sum.inl) T.1 = true then M T else id)) := by
  induction L generalizing y with
  | nil =>
    simp only [List.foldr_nil, id, List.not_mem_nil, false_and, ite_false]
    congr 1
    funext w
    rcases w with i | ⟨T, j⟩ <;> rfl
  | cons S L ih =>
    obtain ⟨hS, hL⟩ := List.nodup_cons.mp hL
    simp only [List.foldr_cons, Function.comp_apply, controlled, layer]
    split_ifs with hp
    · rw [ih hL]
      congr 1
      funext w
      rcases w with i | ⟨T, j⟩
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, regMap]
        by_cases hT : T = S
        · subst hT
          have : (y ∘ Sum.map id (regMap fun T' => if T' = T then M T else id)) ∘ Sum.inl =
              y ∘ Sum.inl := rfl
          simp [hS, hp]
        · have : (y ∘ Sum.map id (regMap fun T' => if T' = S then M S else id)) ∘ Sum.inl =
              y ∘ Sum.inl := rfl
          simp [hT, this]
    · rw [ih hL]
      congr 1
      funext w
      rcases w with i | ⟨T, j⟩
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, regMap]
        by_cases hT : T = S
        · subst hT; simp [hS, hp]
        · simp [hT]

theorem layer_layer {k : ℕ} (S : Subsets k) (M M' : ZMod (2 ^ k) → ZMod (2 ^ k))
    (Φ : Ket (Wire k)) : layer S M (layer S M' Φ) = layer S (M ∘ M') Φ := by
  funext y
  simp only [layer]
  congr 1
  funext w
  rcases w with i | ⟨T, j⟩
  · rfl
  · by_cases hT : T = S <;> simp [regMap, hT]

theorem V_eq {k : ℕ} (S : Subsets k) :
    V S = controlled S (layer S (DepthReduction.Catalyst.B ∘ A_S S.1)) := by
  funext Φ
  simp only [V, layer_layer]

/-- The blocks act on a basis word by translating each fired register by its signed shift. -/
theorem blocks_apply {k : ℕ} (L : List (Subsets k)) (hL : L.Nodup) (hall : ∀ S, S ∈ L)
    (Φ : Ket (Wire k)) (y : Wire k → Bool) :
    blocks L Φ y = Φ (Sum.elim (y ∘ Sum.inl)
      (fun w => y (.inr (w.1, w.2 + signedShift (y ∘ Sum.inl) w.1)))) := by
  have hb : blocks L = L.foldr
      (fun S U => controlled S (layer S (DepthReduction.Catalyst.B ∘ A_S S.1)) ∘ U) id := by
    unfold blocks; simp only [V_eq]
  rw [hb, foldr_controlled _ L hL]
  congr 1
  funext w
  rcases w with i | ⟨T, j⟩
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, regMap, Sum.elim_inr, hall, true_and]
    rcases h : parity (y ∘ Sum.inl) T.1 with _ | _
    · simp [signedShift, h]
    · simp [signedShift, h, B_A_S T.2]

/-- **lem:catalyst**, operator form: for every ordering `L` of the nonempty subsets, the
product of the shift blocks `V_S = (B A_S)^{p_S}` acting on `|ψ⟩|κ⟩` (coherent data `ψ`)
gives `(C_k Z |ψ⟩)|κ⟩`. In particular the blocks commute and return the catalyst.

Deviation: `V_S` is the controlled qubit permutation as an operator on amplitude functions
(`controlled`/`layer`), with control `p_S` read off the data qubits; the `CNOT` computation of
`p_S` on auxiliary qubits and the compilation of controlled swaps into native gates are not
part of this statement (a native circuit for the same action, with pre-copied parities, is
`Efficient.TerminalBellBank.coherent_exact`, arity `k+1`). -/
theorem catalyst_splitting {k : ℕ} (hk : 1 ≤ k) (L : List (Subsets k)) (hL : L.Nodup)
    (hall : ∀ S, S ∈ L) (ψ : Ket (Fin k)) :
    blocks L (DepthReduction.Circuit.tensor ψ (kappa k)) =
      DepthReduction.Circuit.tensor (CkZ ψ) (kappa k) := by
  funext y
  rw [blocks_apply L hL hall]
  simp only [DepthReduction.Circuit.tensor, Sum.elim_comp_inl, Sum.elim_comp_inr, CkZ]
  have hs := sum_signedShift hk (y ∘ Sum.inl)
  have h := kappa_translate hk (y ∘ Sum.inr) _ (decide (∀ i, (y ∘ Sum.inl) i = true))
    (by simpa using hs)
  simp only [Function.comp_apply] at h
  rw [h]
  simp only [Function.comp_apply]
  ring

/-- **lem:catalyst** on a basis state: `(∏_S V_S) |x⟩|κ⟩ = (-1)^{x_1 ⋯ x_k} |x⟩|κ⟩`. -/
theorem catalyst_splitting_basis {k : ℕ} (hk : 1 ≤ k) (L : List (Subsets k)) (hL : L.Nodup)
    (hall : ∀ S, S ∈ L) (x : Fin k → Bool) :
    blocks L (DepthReduction.Circuit.tensor (NativeBank.basis x) (kappa k)) =
      phase (decide (∀ i, x i = true)) •
        DepthReduction.Circuit.tensor (NativeBank.basis x) (kappa k) := by
  rw [catalyst_splitting hk L hL hall]
  funext y
  simp only [DepthReduction.Circuit.tensor, CkZ, Pi.smul_apply, smul_eq_mul, NativeBank.basis]
  split_ifs with h
  · subst h; ring
  · simp

/-! ## Bell readout (lem:catalyst-bell) -/

/-- The pairs of `B` on a register: the `τ`-th pair is `(e_{2τ}, e_{B(2τ)}) = (e_{2τ}, e_{1-2τ})`,
`τ < N/2`. -/
def evenEnd {k : ℕ} (τ : Fin (2 ^ (k - 1))) : ZMod (2 ^ k) := 2 * (τ.val : ZMod (2 ^ k))

def oddEnd {k : ℕ} (τ : Fin (2 ^ (k - 1))) : ZMod (2 ^ k) :=
  DepthReduction.Catalyst.B (evenEnd τ)

/-- The endpoint `e_{2τ}` (`false`) or `e_{1-2τ}` (`true`) of the `τ`-th pair of `B`. -/
def pairEnd {k : ℕ} (e : Fin (2 ^ (k - 1)) × Bool) : ZMod (2 ^ k) :=
  if e.2 then oddEnd e.1 else evenEnd e.1

/-- The pairs `{e_{2τ}, e_{1-2τ}}`, `τ < N/2`, are exactly the `N/2` swaps of `B`: they
partition the register, so `⟨γ|` below is a product of Bell bras along the matching `B`. -/
theorem pairEnd_bijective {k : ℕ} (hk : 1 ≤ k) : Function.Bijective (pairEnd (k := k)) := by
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have even_eq (τ σ : Fin (2 ^ (k - 1))) (h : evenEnd (k := k) τ = evenEnd σ) : τ = σ := by
    unfold evenEnd at h
    have h' : ((2 * τ.val : ℕ) : ZMod (2 ^ k)) = ((2 * σ.val : ℕ) : ZMod (2 ^ k)) := by
      push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext (by omega)
  have mixed (τ σ : Fin (2 ^ (k - 1))) : evenEnd (k := k) τ ≠ oddEnd σ := by
    intro h
    unfold oddEnd DepthReduction.Catalyst.B evenEnd at h
    have hd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have := congrArg (ZMod.castHom hd (ZMod 2)) (show (1 : ZMod (2 ^ k)) =
      2 * ((τ.val : ZMod (2 ^ k)) + σ.val) by linear_combination -h)
    simp only [map_one, map_mul, map_add, map_ofNat] at this
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at this
    exact absurd this (by decide)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, a⟩ ⟨σ, b⟩ h
    cases a <;> cases b <;> simp only [pairEnd, ite_true, Bool.false_eq_true, ite_false] at h
    · rw [even_eq τ σ h]
    · exact absurd h (mixed τ σ)
    · exact absurd h.symm (mixed σ τ)
    · unfold oddEnd at h
      rw [even_eq τ σ (DepthReduction.Catalyst.B_involution.injective h)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    omega

/-- The Bell bra `⟨Φ_{αβ}|` of sec:pauli-frame on a pair `(a, b)`: the Bell vector
`(X^β Z^α ⊗ I)|Φ^+⟩` has amplitude `[a ⊕ b = β] (-1)^{α b} / √2`. Here `α` is the `XX`
eigenbit and `β` the `ZZ` eigenbit. -/
noncomputable def bellBra (α β a b : Bool) : ℂ :=
  if xor a b = β then scale * phase (α && b) else 0

/-- The swap of a pair has eigenvalue `(-1)^{α β}` on each Bell bra; the singlet
(`α = β = 1`) is the only one with eigenvalue `-1`. -/
theorem bellBra_swap (α β a b : Bool) : bellBra α β b a = phase (α && β) * bellBra α β a b := by
  cases α <;> cases β <;> cases a <;> cases b <;> simp [bellBra, phase]

/-- Relation with the bra `Teleportation.bra μ ν` of lem:shared-port (`μ = β`, `ν = α`). -/
theorem bellBra_eq_bra (α β a b : Bool) :
    bellBra α β a b = phase (α && β) * DepthReduction.Teleportation.bra β α a b := by
  cases α <;> cases β <;> cases a <;> cases b <;>
    simp [bellBra, DepthReduction.Teleportation.bra, phase]

/-- A Bell outcome `γ`: the bits `(α_τ, β_τ)` for every pair `τ` of `B` on every register. -/
abbrev Outcome (k : ℕ) := Subsets k → Fin (2 ^ (k - 1)) → Bool × Bool

/-- The product Bell bra `⟨γ|` on all registers, along the pairs of `B`. -/
noncomputable def gammaBra {k : ℕ} (γ : Outcome k) (r : Reg k → Bool) : ℂ :=
  ∏ S, ∏ τ, bellBra (γ S τ).1 (γ S τ).2 (r (S, evenEnd τ)) (r (S, oddEnd τ))

/-- The singlet parity `m_S = ∑_τ α_τ β_τ mod 2` on `κ_S`. -/
def singlet {k : ℕ} (γ : Outcome k) (S : Subsets k) : Bool :=
  Nat.bodd (∑ τ, ((γ S τ).1 && (γ S τ).2).toNat)

/-- The Pauli frame `z_i = ∑_{S ∋ i} m_S mod 2`. -/
def zCorr {k : ℕ} (γ : Outcome k) (i : Fin k) : Bool :=
  Nat.bodd (∑ S ∈ Finset.univ.filter (fun S : Subsets k => i ∈ S.1), (singlet γ S).toNat)

/-- `∏_i Z_i^{z_i}` on the data. -/
def Zframe {k : ℕ} (z : Fin k → Bool) (ψ : Ket (Fin k)) : Ket (Fin k) :=
  fun x => (∏ i, phase (z i && x i)) * ψ x

/-- The first layers only: `∏_{S ∈ L} A_S^{p_S}`. -/
def firstLayers {k : ℕ} (L : List (Subsets k)) : Ket (Wire k) → Ket (Wire k) :=
  L.foldr (fun S U => controlled S (layer S (A_S S.1)) ∘ U) id

/-- Contract the catalyst qubits of `Φ` with `⟨γ|`, leaving a ket on the data. -/
noncomputable def braContract {k : ℕ} (γ : Outcome k) (Φ : Ket (Wire k)) : Ket (Fin k) :=
  fun x => ∑ r, gammaBra γ r * Φ (Sum.elim x r)

/-- `⟨γ|φ⟩` for a ket `φ` on the catalyst qubits. -/
noncomputable def overlap {k : ℕ} (γ : Outcome k) (φ : Ket (Reg k)) : ℂ :=
  ∑ r, gammaBra γ r * φ r

theorem phase_eq (b : Bool) : phase b = (-1) ^ b.toNat := by cases b <;> simp [phase]

theorem phase_bodd (n : ℕ) : phase (Nat.bodd n) = (-1) ^ n := by
  rw [phase_eq, neg_one_pow_eq_pow_mod_two (n := n), Nat.mod_two_of_bodd]

theorem phase_and (a b : Bool) : phase (a && b) = phase a ^ b.toNat := by
  cases a <;> cases b <;> simp [phase]

theorem prod_phase {ι : Type*} (s : Finset ι) (c : ι → Bool) :
    ∏ i ∈ s, phase (c i) = phase (Nat.bodd (∑ i ∈ s, (c i).toNat)) := by
  rw [phase_bodd, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => phase_eq _

/-- `B` on the fired registers multiplies `⟨γ|` by `(-1)^{m_S}` per fired register. -/
theorem gammaBra_B {k : ℕ} (γ : Outcome k) (fire : Subsets k → Bool) (r : Reg k → Bool) :
    gammaBra γ (r ∘ regMap fun T => if fire T then DepthReduction.Catalyst.B else id) =
      (∏ T, if fire T then phase (singlet γ T) else 1) * gammaBra γ r := by
  unfold gammaBra
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun T _ => ?_
  rcases h : fire T with _ | _
  · simp [regMap, h]
  · simp only [Function.comp_apply, regMap, h, ite_true]
    have hB (τ : Fin (2 ^ (k - 1))) : DepthReduction.Catalyst.B (oddEnd (k := k) τ) = evenEnd τ :=
      DepthReduction.Catalyst.B_involution _
    have hE (τ : Fin (2 ^ (k - 1))) : DepthReduction.Catalyst.B (evenEnd (k := k) τ) = oddEnd τ :=
      rfl
    simp only [hB, hE]
    rw [Finset.prod_congr rfl fun τ _ => bellBra_swap _ _ _ _, Finset.prod_mul_distrib,
      prod_phase]
    rfl

/-- `∏_S (-1)^{m_S p_S} = ∏_i (-1)^{z_i x_i}` with `z_i = ∑_{S ∋ i} m_S`. -/
theorem readSign {k : ℕ} (γ : Outcome k) (x : Fin k → Bool) :
    (∏ T : Subsets k, if parity x T.1 then phase (singlet γ T) else 1) =
      ∏ i, phase (zCorr γ i && x i) := by
  have lhs (T : Subsets k) : (if parity x T.1 then phase (singlet γ T) else 1) =
      (-1 : ℂ) ^ ((∑ i ∈ T.1, (x i).toNat) * (singlet γ T).toNat) := by
    rw [pow_mul, ← phase_bodd]
    unfold parity
    rcases Nat.bodd (∑ i ∈ T.1, (x i).toNat) with _ | _ <;>
      rcases singlet γ T with _ | _ <;> simp [phase]
  have rhs (i : Fin k) : phase (zCorr γ i && x i) =
      (-1 : ℂ) ^ ((∑ S ∈ Finset.univ.filter (fun S : Subsets k => i ∈ S.1),
        (singlet γ S).toNat) * (x i).toNat) := by
    rw [phase_and, pow_mul, ← phase_bodd]
    rfl
  simp only [lhs, rhs, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun i => Finset.univ.filter (fun S : Subsets k => i ∈ S.1))
    (fun T i => by simp)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ => ?_
  ring

theorem A_S_eq {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) (j : ZMod (2 ^ k)) :
    A_S S j = DepthReduction.Catalyst.B (j + (-1) ^ (S.card - 1)) := by
  rw [← B_A_S hS, DepthReduction.Catalyst.B_involution]

/-- **lem:catalyst-bell**: apply only the first layers `∏_S A_S^{p_S}` to `|ψ⟩|κ⟩` and
project every register on the Bell bras `⟨γ|` along the pairs of `B`. The data are left in
`⟨γ|κ⟩ · ∏_i Z_i^{z_i} C_k Z |ψ⟩` with `z_i = ∑_{S ∋ i} m_S`. Coherent data `ψ`; any ordering
`L` of the nonempty subsets.

Conventions: the Bell measurement is modelled by the projection on the product bra `⟨γ|`
(`braContract`), with `⟨Φ_{αβ}|` of sec:pauli-frame on each pair `(e_{2τ}, e_{1-2τ})` of `B`
(`pairEnd_bijective`: these pairs partition the register); the first-listed qubit of a pair
is the one carrying `X^β Z^α` (the manuscript leaves this order open; it changes neither `m_S`
nor the statement). The layers `A_S^{p_S}` are operators as in `catalyst_splitting`. -/
theorem catalyst_bell {k : ℕ} (hk : 1 ≤ k) (L : List (Subsets k)) (hL : L.Nodup)
    (hall : ∀ S, S ∈ L) (γ : Outcome k) (ψ : Ket (Fin k)) :
    braContract γ (firstLayers L (DepthReduction.Circuit.tensor ψ (kappa k))) =
      overlap γ (kappa k) • Zframe (zCorr γ) (CkZ ψ) := by
  funext x
  -- the first layers relabel the fired registers by `A_S`
  have first (r : Reg k → Bool) :
      firstLayers L (DepthReduction.Circuit.tensor ψ (kappa k)) (Sum.elim x r) =
        ψ x * kappa k (r ∘ regMap fun T => if parity x T.1 then A_S T.1 else id) := by
    unfold firstLayers
    rw [foldr_controlled _ L hL]
    simp only [DepthReduction.Circuit.tensor, Sum.elim_comp_inl, hall, true_and,
      Sum.elim_comp_map]
    rfl
  -- `A_S = B (B A_S)`: split off the full blocks, which act by the catalyst sign
  set fire : Subsets k → Bool := fun T => parity x T.1
  set b : Subsets k → ZMod (2 ^ k) → ZMod (2 ^ k) :=
    fun T => if fire T then DepthReduction.Catalyst.B else id
  have split (r : Reg k → Bool) :
      kappa k (r ∘ regMap fun T => if parity x T.1 then A_S T.1 else id) =
        phase (decide (∀ i, x i = true)) * kappa k (r ∘ regMap b) := by
    have h := kappa_translate hk (r ∘ regMap b) (signedShift x)
      (decide (∀ i, x i = true)) (by simpa using sum_signedShift hk x)
    rw [← h]
    congr 1
    funext w
    obtain ⟨T, j⟩ := w
    simp only [Function.comp_apply, regMap, b, fire]
    by_cases hp : parity x T.1 = true
    · simp [signedShift, hp, A_S_eq T.2]
    · simp [signedShift, hp]
  have binv : Function.Involutive fun r : Reg k → Bool => r ∘ regMap b := by
    intro r
    funext w
    obtain ⟨T, j⟩ := w
    simp only [Function.comp_apply, regMap, b]
    split_ifs
    · rw [DepthReduction.Catalyst.B_involution]
    · rfl
  have moved : ∑ r, gammaBra γ r * kappa k (r ∘ regMap b) =
      ∑ r, gammaBra γ (r ∘ regMap b) * kappa k r := by
    refine Fintype.sum_equiv (binv.toPerm _) _ _ (fun r => ?_)
    simp only [Function.Involutive.coe_toPerm]
    have hr := binv r
    simp only at hr
    rw [hr]
  unfold braContract
  simp only [first, split]
  rw [show (∑ r, gammaBra γ r * (ψ x * (phase (decide (∀ i, x i = true)) *
        kappa k (r ∘ regMap b)))) =
      ψ x * phase (decide (∀ i, x i = true)) *
        ∑ r, gammaBra γ r * kappa k (r ∘ regMap b) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring]
  rw [moved]
  simp only [b, gammaBra_B γ fire, readSign γ x, fire]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, Zframe, CkZ, overlap]
  ring

/-- **lem:catalyst-bell**, outcome statistics: the squared norm of the post-measurement data
state is `|⟨γ|κ⟩|² ‖ψ‖²`, so outcome `γ` has probability `|⟨γ|κ⟩|²`, independent of the data. -/
theorem catalyst_bell_probability {k : ℕ} (hk : 1 ≤ k) (L : List (Subsets k)) (hL : L.Nodup)
    (hall : ∀ S, S ∈ L) (γ : Outcome k) (ψ : Ket (Fin k)) :
    ∑ x, Complex.normSq
        (braContract γ (firstLayers L (DepthReduction.Circuit.tensor ψ (kappa k))) x) =
      Complex.normSq (overlap γ (kappa k)) * ∑ x, Complex.normSq (ψ x) := by
  have hp (b : Bool) : Complex.normSq (phase b) = 1 := by cases b <;> simp [phase]
  rw [catalyst_bell hk L hL hall, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Zframe, CkZ, map_prod, hp]

/-- **lem:catalyst-bell** on a basis state `|x⟩`:
`⟨γ| (∏_S A_S^{p_S}) |x⟩|κ⟩ = ⟨γ|κ⟩ (-1)^{x_1 ⋯ x_k} ∏_i Z_i^{z_i} |x⟩`. -/
theorem catalyst_bell_basis {k : ℕ} (hk : 1 ≤ k) (L : List (Subsets k)) (hL : L.Nodup)
    (hall : ∀ S, S ∈ L) (γ : Outcome k) (x : Fin k → Bool) :
    braContract γ (firstLayers L (DepthReduction.Circuit.tensor (NativeBank.basis x) (kappa k))) =
      (overlap γ (kappa k) * phase (decide (∀ i, x i = true)) *
        ∏ i, phase (zCorr γ i && x i)) • NativeBank.basis x := by
  rw [catalyst_bell hk L hL hall]
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, Zframe, CkZ, NativeBank.basis]
  split_ifs with h
  · subst h; ring
  · simp

/-! ## Preparation of the catalyst -/

/-- The register used to balance the sum in the existing preparation: `S = {0}`. -/
def pivot (k : ℕ) : Subsets (k + 1) := ⟨{0}, Finset.singleton_nonempty 0⟩

theorem card_input (k : ℕ) :
    Fintype.card (DepthReduction.Catalyst.Encoding.Input (pivot k) k) =
      1 + (2 ^ (k + 1) - 2) * (k + 1) := by
  simp only [DepthReduction.Catalyst.Encoding.Input, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_fin]
  have h1 : Fintype.card {S : Subsets (k + 1) // S ≠ pivot k} = 2 ^ (k + 1) - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_subsets]; omega
  rw [h1]

theorem card_reg (k : ℕ) : Fintype.card (Reg k) = (2 ^ k - 1) * 2 ^ k := by
  simp [Reg, card_subsets, ZMod.card]

/-- The catalyst ket coincides with the state prepared by the existing native circuit
`Catalyst.Encoding.prepare` (arity `k + 1`). -/
theorem kappa_eq_imageState (k : ℕ) :
    kappa (k + 1) = DepthReduction.Catalyst.Encoding.imageState (pivot k) k := by
  funext z
  by_cases h : ∃ q, z = oneHot q
  · obtain ⟨q, rfl⟩ := h
    have e := DepthReduction.Catalyst.Encoding.imageState_oneHot (pivot k) k q
    change _ = DepthReduction.Catalyst.Encoding.imageState (pivot k) k
      (DepthReduction.Catalyst.Encoding.oneHot k q)
    rw [e, kappa_oneHot, card_input]
    have hh : half (k + 1) = DepthReduction.Catalyst.Encoding.half k := by
      simp [half, DepthReduction.Catalyst.Encoding.half]
    rw [hh, coeff, mul_comm (2 ^ (k + 1) - 2)]
  · push Not at h
    rw [kappa_off h, DepthReduction.Catalyst.Encoding.imageState_off]
    intro q hq
    exact h q hq.symm

/-- `|κ⟩` is normalized. -/
theorem kappa_normalized {k : ℕ} (hk : 1 ≤ k) : ∑ y, Complex.normSq (kappa k y) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [kappa_eq_imageState]
  exact DepthReduction.Catalyst.Encoding.imageState_normalized _ _

/-- The ancilla wires of the existing preparation: its binary seed and its workspace. -/
abbrev PrepInput (k : ℕ) := DepthReduction.Catalyst.Encoding.Input (pivot k) k
abbrev PrepWork (k : ℕ) :=
  ResourceEncoding.Work (DepthReduction.Catalyst.Encoding.embedding (pivot k) k)

noncomputable instance prepWorkEq (k : ℕ) : DecidableEq (PrepWork k) :=
  ResourceEncoding.workEq _
noncomputable instance prepWorkFin (k : ℕ) : Fintype (PrepWork k) := ResourceEncoding.workFin _
instance prepInputEq (k : ℕ) : DecidableEq (PrepInput k) := inferInstance
instance regEq (k : ℕ) : DecidableEq (Reg k) := inferInstance
noncomputable instance prepAncEq (k : ℕ) : DecidableEq (PrepInput k ⊕ PrepWork k) :=
  @instDecidableEqSum _ _ (prepInputEq k) (prepWorkEq k)
noncomputable instance regAncEq (k : ℕ) :
    DecidableEq (Reg (k + 1) ⊕ (PrepInput k ⊕ PrepWork k)) :=
  @instDecidableEqSum _ _ (regEq (k + 1)) (prepAncEq k)
/-- The instance used by `Catalyst.Encoding.prepare`. -/
noncomputable instance prepPhysicalEq (k : ℕ) :
    DecidableEq ((PrepInput k ⊕ Reg (k + 1)) ⊕ PrepWork k) :=
  DepthReduction.Catalyst.Encoding.physicalEq (pivot k) k

/-- Move the catalyst wires to the front. -/
def prepEquiv (k : ℕ) :
    (PrepInput k ⊕ Reg (k + 1)) ⊕ PrepWork k ≃ Reg (k + 1) ⊕ (PrepInput k ⊕ PrepWork k) :=
  (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

/-- Size parameter of the preparation: binary seed wires plus one-hot catalyst wires. -/
def prepWires (k : ℕ) : ℕ := (1 + (2 ^ k - 2) * k) + (2 ^ k - 1) * 2 ^ k

/-- **lem:catalyst**, preparation of `|κ⟩`: there is an exact clean native Clifford+T circuit
(gates `H, S, T, CNOT, fanout`) that maps the all-zero state to `|κ⟩` on the `(2^k - 1) 2^k`
catalyst qubits and returns all its ancillas to zero; its depth and width (hence its size)
are bounded by explicit functions of `k` alone.

Deviation: the circuit is the existing `Catalyst.Encoding.prepare` (Hadamards on free binary
registers plus a separate sign bit, the dependent register defined as `sector - ∑ others`,
and a generic reversible truth-table loader that writes the one-hot words and erases the
binary seed), not the manuscript's recipe (`X·H` on the most significant bit of the last
binary register, reversible modular subtraction, multi-controlled-`X` one-hot conversion
and `CNOT` erasure). The prepared state is the same. -/
theorem catalyst_preparation {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Anc : Type) (_ : Fintype Anc) (_ : DecidableEq Anc) (P : Program (Reg k ⊕ Anc)),
      run P (cleanInput (NativeBank.basis fun _ : Reg k => false)) = cleanInput (kappa k) ∧
      depth P ≤ 6 + 2 * (74 * (prepWires k + 1) + 14) ∧
      Fintype.card (Reg k ⊕ Anc) ≤
        2 * prepWires k + 2 * (prepWires k * 3 ^ prepWires k * (2 * (prepWires k + 1) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨PrepInput k ⊕ PrepWork k, inferInstance, inferInstance,
    (DepthReduction.Catalyst.Encoding.prepare (pivot k) k).map
      (Layer.rename (prepEquiv k).toEmbedding), ?_, ?_, ?_⟩
  · have start : (cleanInput (NativeBank.basis fun _ : Reg (k + 1) => false) :
        Ket (Reg (k + 1) ⊕ (PrepInput k ⊕ PrepWork k))) =
        relabel (prepEquiv k) (cleanInput (cleanInput (A := Reg (k + 1))
          (NativeBank.basis fun _ : PrepInput k => false))) := by
      funext x
      have h1 : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inl = fun i => x (.inr (.inl i)) := rfl
      have h3 (a : PrepWork k) : (x ∘ prepEquiv k) (Sum.inr a) = x (.inr (.inr a)) := rfl
      have h4 (a : Reg (k + 1)) : ((x ∘ prepEquiv k) ∘ Sum.inl) (Sum.inr a) = x (.inl a) := rfl
      simp only [relabel, cleanInput, NativeBank.basis, h1, h3, h4, funext_iff,
        Function.comp_apply, Sum.forall]
      split_ifs <;> simp_all
    rw [start, rename_run, DepthReduction.Catalyst.Encoding.prepare_exact,
      ← kappa_eq_imageState]
    funext x
    simp only [relabel, cleanInput, DepthReduction.Circuit.tensor, NativeBank.basis]
    have h1 : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inl = fun i => x (.inr (.inl i)) := rfl
    have h2 : ((x ∘ prepEquiv k) ∘ Sum.inl) ∘ Sum.inr = x ∘ Sum.inl := rfl
    have h3 (a : PrepWork k) : (x ∘ prepEquiv k) (Sum.inr a) = x (.inr (.inr a)) := rfl
    simp only [h1, h2, h3, funext_iff, Sum.forall]
    split_ifs <;> simp_all
  · obtain ⟨hd, -⟩ := DepthReduction.Catalyst.Encoding.prepare_resources (pivot k) k
    simp only [depth, List.length_map] at hd ⊢
    have hm : Fintype.card (PrepInput k) + Fintype.card (DepthReduction.Catalyst.Encoding.Output
        (Subsets (k + 1)) k) = prepWires (k + 1) := by
      rw [card_input]; unfold prepWires; rw [← card_reg]
    simpa only [hm] using hd
  · obtain ⟨-, hw⟩ := DepthReduction.Catalyst.Encoding.prepare_resources (pivot k) k
    have hm : Fintype.card (PrepInput k) + Fintype.card (DepthReduction.Catalyst.Encoding.Output
        (Subsets (k + 1)) k) = prepWires (k + 1) := by
      rw [card_input]; unfold prepWires; rw [← card_reg]
    rw [Fintype.card_congr (prepEquiv k).symm]
    simpa only [hm] using hw

end DepthReduction.Manuscript.CatalystSplitting
