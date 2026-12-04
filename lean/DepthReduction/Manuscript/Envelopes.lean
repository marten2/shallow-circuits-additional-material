module

public import Mathlib.Tactic
public import DepthReduction.Bounds

/-! # Width envelopes for `thm:hd-compression` and `thm:main`

Pure arithmetic. It turns the explicit width bounds of
the assembled construction into the two envelopes of `thm:main`
(`introduction.tex`):

* `W_T(n,d,ℓ) ≤ poly(n) ℓ^{O(d²)}` (the `T`-depth clause), as
  `spreadPolynomial K n d * (ℓ+2)^(spreadConstant K * (d+1)^2)`;
* `W_ord(n,D) ≤ poly(n) 2^{O(D²)}` (the ordinary-depth clause), as
  `ordinaryPolynomial K n D * 2^(ordinaryConstant K * (D+1)^2)`.

Here `K ≥ 1` is the per-pass constant of `lem:pass-compose`(b)/`lem:count`
(`MergeSpec.K`). The prefactors are polynomials in `n` and `d` only; the
dependence on `K` and the spread `ℓ` is in the exponent (`logFactor K` is
`O(log K)`, the base is `ℓ + 2`).

Contents.
* `Counts.merge_term`, `Counts.sites_le`, `Counts.merge_sum`: the per-pass
  fresh width `K L_j a_j^5` of `lem:pass-compose` summed over the passes, via
  `Counts.envelopes` (`log a_J = O(4^J log a_0)`, `log L_J ≤ log L_0 + O(4^J log a_0)`).
* `hd_width`: the width of `thm:hd-compression` after the final Clifford
  compilation, `W ≤ poly(w₀ + L₀) · (K(a₀+1))^{O((m+1)^2)}`, for the explicit
  quadratic compiler bound `205 s + 258 s² + 25 L_J` of
  `PaperCompiled.certified_retained_banks` (`s = 12 L_J + |v_J|`).
* `spread_width`: `hd_width` instantiated at the parameters of
  `cor:main-from-hd` (flagged source `Ũ` with `N' ≤ n + 1 + 6nd`, `m = 3d+1`,
  spread `ℓ' = 196(ℓ+1)`, `lem:relayed`(e),(f),(h)), giving the `T`-depth envelope.
* `length_le_iterate`, `length_final`: block counts `m_J ≤ 4` after
  `J = passes m` passes when `m_{k+1} ≤ pairCount m_k` (`MergeSpec.length`).
* `ordinary_le`: the ordinary clause from the `T`-depth clause at spread `4`
  (`Source.ofOrdinary`, `d = D`).
-/

@[expose] public section

namespace DepthReduction.Manuscript

namespace Envelopes

/-! ## Closed forms -/

/-- `c(K) = log₂(2·10⁵ K) + 2`: `K (a₀ + 1) ≤ (ℓ + 2)^{c(K)}` for the relayed
incidence `a₀ ≤ 8 (108 ℓ' + 2) + 1`, `ℓ' = 196 (ℓ + 1)`. -/
def logFactor (K : ℕ) : ℕ := (200000 * K).log2 + 2

/-- The exponent constant of the `T`-depth clause: `ℓ^{O(d²)}` with
`O(·) = 130 c(K)`. -/
def spreadConstant (K : ℕ) : ℕ := 130 * logFactor K

/-- The polynomial prefactor of the `T`-depth clause, `poly(n, d)`; it does
not depend on `K` (all of `K` is in `spreadConstant`). -/
def spreadPolynomial (_K n d : ℕ) : ℕ := 10 ^ 17 * ((n + 1) * (d + 1)) ^ 10

/-- The polynomial prefactor of the ordinary-depth clause. -/
def ordinaryPolynomial (K n D : ℕ) : ℕ := spreadPolynomial K n D

/-- The exponent constant of the ordinary-depth clause: `6 ≤ 2^3`. -/
def ordinaryConstant (K : ℕ) : ℕ := 3 * spreadConstant K

theorem two_le_logFactor (K : ℕ) : 2 ≤ logFactor K := by
  unfold logFactor; omega

end Envelopes

/-! ## Iterating `lem:pass-compose`(b): the per-pass fresh widths -/

namespace Counts

open DepthReduction.Counts

variable {K : ℕ}

/-- `L_k ≤ L_0 B^{7·4^k}` with `B = K (a_0 + 1)`. -/
theorem sites_le (c : DepthReduction.Counts K) (hK : 1 ≤ K) (k : ℕ) :
    c.sites k ≤ c.sites 0 * (K * (c.incidence 0 + 1)) ^ (7 * 4 ^ k) := by
  have hB : 1 ≤ K * (c.incidence 0 + 1) := Nat.mul_pos (by omega) (by omega)
  refine (c.envelopes hK k).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB ?_))
  omega

/-- The fresh width of one merge pass, `K L_k a_k^5 ≤ L_0 B^{7·4^k}`. -/
theorem merge_term (c : DepthReduction.Counts K) (hK : 1 ≤ K) (k : ℕ) :
    K * c.sites k * c.incidence k ^ 5 ≤ c.sites 0 * (K * (c.incidence 0 + 1)) ^ (7 * 4 ^ k) := by
  set B := K * (c.incidence 0 + 1) with hBdef
  have hB : 1 ≤ B := Nat.mul_pos (by omega) (by omega)
  obtain ⟨ha, hL⟩ := c.envelopes hK k
  have hK5 : K ≤ K ^ 5 := by simpa using Nat.pow_le_pow_right hK (show 1 ≤ 5 by decide)
  calc K * c.sites k * c.incidence k ^ 5 = c.sites k * (K * c.incidence k ^ 5) := by ring
    _ ≤ c.sites k * (K * c.incidence k) ^ 5 := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK5)
    _ ≤ (c.sites 0 * B ^ (2 * (4 ^ k - 1))) * (B ^ (4 ^ k)) ^ 5 :=
        Nat.mul_le_mul hL (Nat.pow_le_pow_left ha _)
    _ ≤ c.sites 0 * B ^ (7 * 4 ^ k) := by
        rw [mul_assoc, ← pow_mul, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))

/-- The merge passes' fresh widths summed, `Σ_{k<J} K L_k a_k^5 ≤ J L_0 B^{7·4^J}`. -/
theorem merge_sum (c : DepthReduction.Counts K) (hK : 1 ≤ K) (J : ℕ) :
    ∑ k ∈ Finset.range J, K * c.sites k * c.incidence k ^ 5 ≤
      J * (c.sites 0 * (K * (c.incidence 0 + 1)) ^ (7 * 4 ^ J)) := by
  have hB : 1 ≤ K * (c.incidence 0 + 1) := Nat.mul_pos (by omega) (by omega)
  have := Finset.sum_le_card_nsmul (Finset.range J) (fun k => K * c.sites k * c.incidence k ^ 5)
    (c.sites 0 * (K * (c.incidence 0 + 1)) ^ (7 * 4 ^ J)) (by
      intro k hk
      refine (merge_term c hK k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB ?_))
      have : 4 ^ k ≤ 4 ^ J := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk).le
      omega)
  simpa using this

end Counts

namespace Envelopes

/-! ## Block counts along the passes (`thm:hd-compression`, `m_{j+1} ≤ ⌈m_j/2⌉ + 1`) -/

theorem pairCount_mono : Monotone pairCount := by
  intro a b h; unfold pairCount; omega

/-- A block count sequence with `m_0 ≤ m` and `m_{k+1} ≤ pairCount m_k` stays
below the worst case `pairCount^[k] m`. -/
theorem length_le_iterate (len : ℕ → ℕ) (m : ℕ) (h0 : len 0 ≤ m)
    (hs : ∀ k, len (k + 1) ≤ pairCount (len k)) (k : ℕ) : len k ≤ pairCount^[k] m := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hs k).trans (pairCount_mono ih)

/-- After `passes m` passes at most four blocks remain (`final_banks`). -/
theorem length_final (len : ℕ → ℕ) (m : ℕ) (h0 : len 0 ≤ m)
    (hs : ∀ k, len (k + 1) ≤ pairCount (len k)) : len (passes m) ≤ 4 :=
  (length_le_iterate len m h0 hs _).trans (final_banks m)

/-! ## `thm:hd-compression`: the width envelope -/

/-- **Width of `thm:hd-compression`.** After `J` merge passes with
`4^J ≤ (m+1)^2` (`passes_square`), a spectator register
`|v_J| ≤ w₀ + Σ_{k<J} K L_k a_k^5` (`final_width` with the per-pass bound of
`MergeSpec.width`) and the compiler bound `205 s + 258 s² + 25 L_J` with
`s = 12 L_J + |v_J|` (`certified_retained_banks`), the total width is
`poly(w₀ + L₀) · (K (a₀+1))^{14 (m+1)^2} = poly(w₀ + L₀) 2^{O((m+1)^2 log a₀)}`. -/
theorem hd_width {K : ℕ} (hK : 1 ≤ K) (c : DepthReduction.Counts K) (m J w₀ v : ℕ)
    (hJ : 4 ^ J ≤ (m + 1) ^ 2)
    (hv : v ≤ w₀ + ∑ k ∈ Finset.range J, K * c.sites k * c.incidence k ^ 5) :
    205 * (12 * c.sites J + v) + 258 * (12 * c.sites J + v) ^ 2 + 25 * c.sites J ≤
      488 * ((12 + (m + 1) ^ 2) * (w₀ + c.sites 0)) ^ 2 *
        (K * (c.incidence 0 + 1)) ^ (14 * (m + 1) ^ 2) := by
  set B := K * (c.incidence 0 + 1) with hBdef
  have hB : 1 ≤ B := Nat.mul_pos (by omega) (by omega)
  set E := B ^ (7 * (m + 1) ^ 2) with hEdef
  have hE : 1 ≤ E := Nat.one_le_pow _ _ hB
  set L₀ := c.sites 0
  have hBJ : B ^ (7 * 4 ^ J) ≤ E := Nat.pow_le_pow_right hB (by omega)
  have hLJ : c.sites J ≤ L₀ * E :=
    (Counts.sites_le c hK J).trans (Nat.mul_le_mul_left _ hBJ)
  have hJle : J ≤ (m + 1) ^ 2 := (Nat.lt_pow_self (by decide : 1 < 4)).le.trans hJ
  have hsum : ∑ k ∈ Finset.range J, K * c.sites k * c.incidence k ^ 5 ≤ (m + 1) ^ 2 * (L₀ * E) :=
    (Counts.merge_sum c hK J).trans (Nat.mul_le_mul hJle (Nat.mul_le_mul_left _ hBJ))
  set X := (12 + (m + 1) ^ 2) * (w₀ + L₀) * E with hXdef
  have hw : w₀ ≤ w₀ * E := Nat.le_mul_of_pos_right _ hE
  have hs : 12 * c.sites J + v ≤ X := by
    have hX : X = (12 + (m + 1) ^ 2) * (w₀ * E) + 12 * (L₀ * E) + (m + 1) ^ 2 * (L₀ * E) := by
      rw [hXdef]; ring
    have h1 : w₀ * E ≤ (12 + (m + 1) ^ 2) * (w₀ * E) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hLX : c.sites J ≤ X := by
    have : 12 * c.sites J ≤ X := by omega
    omega
  have hXX : X ≤ X ^ 2 := by rw [sq]; exact Nat.le_mul_self X
  have hsq : (12 * c.sites J + v) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hs 2
  have hfin : X ^ 2 = ((12 + (m + 1) ^ 2) * (w₀ + L₀)) ^ 2 * B ^ (14 * (m + 1) ^ 2) := by
    rw [hXdef, hEdef, mul_pow, ← pow_mul]; ring_nf
  calc 205 * (12 * c.sites J + v) + 258 * (12 * c.sites J + v) ^ 2 + 25 * c.sites J
      ≤ 488 * X ^ 2 := by omega
    _ = _ := by rw [hfin]; ring

/-! ## `cor:main-from-hd`: the `T`-depth envelope -/

/-- The base `B = K (a₀ + 1)` of the relayed chain is at most `(ℓ+2)^{c(K)}`. -/
theorem base_le {K ℓ a : ℕ} (ha : a ≤ 8 * (108 * (196 * (ℓ + 1)) + 2) + 1) :
    K * (a + 1) ≤ (ℓ + 2) ^ logFactor K := by
  have hu : 2 ≤ ℓ + 2 := by omega
  have h1 : a + 1 ≤ 200000 * (ℓ + 2) := by omega
  have h2 : 200000 * K ≤ (ℓ + 2) ^ ((200000 * K).log2 + 1) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_left hu _)
  calc K * (a + 1) ≤ K * (200000 * (ℓ + 2)) := Nat.mul_le_mul_left _ h1
    _ = (200000 * K) * (ℓ + 2) := by ring
    _ ≤ (ℓ + 2) ^ ((200000 * K).log2 + 1) * (ℓ + 2) := Nat.mul_le_mul_right _ h2
    _ = (ℓ + 2) ^ logFactor K := by rw [logFactor, ← pow_succ]

/-- `w₀ + L₀ = O(((n+1)(d+1))^3 (ℓ+2))` at the parameters of `cor:main-from-hd`:
the logical, driver and flag-pass wires (`N' ≤ n + 1 + 6nd`, flag resources
`2τ + 4 t_max ≤ 6nd`), the relay's fresh register (`lem:relayed`(f)) and the
relayed monomials (`lem:relayed`(e)), for the flagged source with `m = 3d+1`
blocks and spread `ℓ' = 196 (ℓ+1)`. -/
theorem initial_le (n d ℓ N' F R L₀ : ℕ)
    (hN : N' ≤ n + 1 + 6 * (n * d)) (hF : F ≤ 6 * (n * d))
    (hL : L₀ ≤ (3 * d + 1) * (2 * N' * ((1 + 6 * (196 * (ℓ + 1))) * 9)))
    (hR : R ≤ (3 * d + 1) * (344 * N' ^ 2 + 2 * N' * (196 * (ℓ + 1)) + 160 * N')) :
    n + 1 + (F + R) + L₀ ≤ 507073 * ((n + 1) * (d + 1)) ^ 3 * (ℓ + 2) := by
  set A := (n + 1) * (d + 1) with hAdef
  set u := ℓ + 2 with hudef
  have hA : 1 ≤ A := Nat.mul_pos (by omega) (by omega)
  have hu : 1 ≤ u := by omega
  have hnd : n * d ≤ A := Nat.mul_le_mul (by omega) (by omega)
  have hn1 : n + 1 ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  have hd1 : d + 1 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hN7 : N' ≤ 7 * A := by omega
  have hd3 : 3 * d + 1 ≤ 3 * A := by omega
  have hl : ℓ + 1 ≤ u := by omega
  have hR' : R ≤ 3 * A * (344 * (7 * A) ^ 2 + 2 * (7 * A) * (196 * u) + 160 * (7 * A)) :=
    hR.trans (by gcongr)
  have hL' : L₀ ≤ 3 * A * (2 * (7 * A) * ((1 + 6 * (196 * u)) * 9)) := hL.trans (by gcongr)
  have hAA : A ≤ A ^ 2 := by nlinarith
  have hA2 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have e1 : A ^ 3 ≤ A ^ 3 * u := Nat.le_mul_of_pos_right _ hu
  have e2 : A ^ 2 * u ≤ A ^ 3 * u := Nat.mul_le_mul_right _ hA2
  have e3 : A ≤ A ^ 3 * u := hAA.trans (hA2.trans e1)
  have e4 : A ^ 2 ≤ A ^ 3 * u := hA2.trans e1
  have hR'' : R ≤ 62160 * (A ^ 3 * u) := by
    refine hR'.trans ?_
    have : 3 * A * (344 * (7 * A) ^ 2 + 2 * (7 * A) * (196 * u) + 160 * (7 * A)) =
        50568 * A ^ 3 + 8232 * (A ^ 2 * u) + 3360 * A ^ 2 := by ring
    rw [this]; omega
  have hL'' : L₀ ≤ 444906 * (A ^ 3 * u) := by
    refine hL'.trans ?_
    have : 3 * A * (2 * (7 * A) * ((1 + 6 * (196 * u)) * 9)) =
        378 * A ^ 2 + 444528 * (A ^ 2 * u) := by ring
    rw [this]; omega
  have : 507073 * A ^ 3 * u = 507073 * (A ^ 3 * u) := by ring
  rw [this]
  omega

/-- **The `T`-depth envelope of `thm:main`** (`cor:main-from-hd`): the
explicit width of the assembled circuit for a source of `T`-depth `d` and spread
`ℓ` on `n` wires is at most `spreadPolynomial K n d · (ℓ+2)^{spreadConstant K (d+1)^2}`.

Hypotheses, as produced by the assembly: `J = passes (3d+1)` merge passes
(`passes_square`); the flagged width `N'` (`Flag.width_le`, `τ ≤ nd`), the flag
pass's fresh register `F = 2τ + 4 t_max` (`Flag.pass_width`), the relayed chain's
`L₀` (`relayed_sites`), `a₀` (`relayed_incidence`) and fresh register `R`
(`relayPass_width`), all at spread `196 (ℓ+1)` (`flag_sparse`) and `3d + 1`
blocks (`flag_tDepth`); the merge passes' fresh registers `M` (`MergeSpec.width`);
the spectator register `v` (`final_width`). -/
theorem spread_width {K : ℕ} (hK : 1 ≤ K) (c : DepthReduction.Counts K) (n d ℓ J N' F R M v : ℕ)
    (hJ : 4 ^ J ≤ (3 * d + 1 + 1) ^ 2)
    (hN : N' ≤ n + 1 + 6 * (n * d)) (hF : F ≤ 6 * (n * d))
    (hL : c.sites 0 ≤ (3 * d + 1) * (2 * N' * ((1 + 6 * (196 * (ℓ + 1))) * 9)))
    (ha : c.incidence 0 ≤ 8 * (108 * (196 * (ℓ + 1)) + 2) + 1)
    (hR : R ≤ (3 * d + 1) * (344 * N' ^ 2 + 2 * N' * (196 * (ℓ + 1)) + 160 * N'))
    (hM : M ≤ ∑ k ∈ Finset.range J, K * c.sites k * c.incidence k ^ 5)
    (hv : v ≤ n + 1 + (F + R + M)) :
    205 * (12 * c.sites J + v) + 258 * (12 * c.sites J + v) ^ 2 + 25 * c.sites J ≤
      spreadPolynomial K n d * (ℓ + 2) ^ (spreadConstant K * (d + 1) ^ 2) := by
  have hw := hd_width hK c (3 * d + 1) J (n + 1 + (F + R)) v hJ (by omega)
  refine hw.trans ?_
  set A := (n + 1) * (d + 1) with hAdef
  set u := ℓ + 2 with hudef
  set cK := logFactor K with hcK
  have hu : 1 ≤ u := by omega
  have hA : 1 ≤ A := Nat.mul_pos (by omega) (by omega)
  have hd1 : d + 1 ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hc2 : 2 ≤ cK := two_le_logFactor K
  -- the polynomial part
  have h0 := initial_le n d ℓ N' F R (c.sites 0) hN hF hL hR
  have hm : 12 + (3 * d + 1 + 1) ^ 2 ≤ 21 * A ^ 2 := by
    have : (3 * d + 1 + 1) ^ 2 ≤ 9 * A ^ 2 := by
      have h3 : 3 * d + 1 + 1 ≤ 3 * A := by omega
      calc (3 * d + 1 + 1) ^ 2 ≤ (3 * A) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = 9 * A ^ 2 := by ring
    have : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA
    omega
  have hpoly : 488 * ((12 + (3 * d + 1 + 1) ^ 2) * (n + 1 + (F + R) + c.sites 0)) ^ 2 ≤
      10 ^ 17 * A ^ 10 * u ^ 2 := by
    calc 488 * ((12 + (3 * d + 1 + 1) ^ 2) * (n + 1 + (F + R) + c.sites 0)) ^ 2
        ≤ 488 * ((21 * A ^ 2) * (507073 * A ^ 3 * u)) ^ 2 := by gcongr
      _ = 488 * 10648533 ^ 2 * A ^ 10 * u ^ 2 := by ring
      _ ≤ 10 ^ 17 * A ^ 10 * u ^ 2 := by gcongr; norm_num
  -- the exponential part
  have hB := base_le (K := K) ha
  have hexp : cK * (14 * (3 * d + 1 + 1) ^ 2) ≤ 126 * cK * (d + 1) ^ 2 := by
    have h3 : (3 * d + 1 + 1) ^ 2 ≤ (3 * (d + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc cK * (14 * (3 * d + 1 + 1) ^ 2) ≤ cK * (14 * (3 * (d + 1)) ^ 2) := by gcongr
      _ = 126 * cK * (d + 1) ^ 2 := by ring
  have hpow : (K * (c.incidence 0 + 1)) ^ (14 * (3 * d + 1 + 1) ^ 2) ≤
      u ^ (126 * cK * (d + 1) ^ 2) := by
    calc (K * (c.incidence 0 + 1)) ^ (14 * (3 * d + 1 + 1) ^ 2)
        ≤ (u ^ cK) ^ (14 * (3 * d + 1 + 1) ^ 2) := Nat.pow_le_pow_left hB _
      _ = u ^ (cK * (14 * (3 * d + 1 + 1) ^ 2)) := by rw [← pow_mul]
      _ ≤ u ^ (126 * cK * (d + 1) ^ 2) := Nat.pow_le_pow_right hu hexp
  have hfin : 2 + 126 * cK * (d + 1) ^ 2 ≤ spreadConstant K * (d + 1) ^ 2 := by
    have : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hX : 2 * 1 ≤ cK * (d + 1) ^ 2 := Nat.mul_le_mul hc2 this
    have e1 : 126 * cK * (d + 1) ^ 2 = 126 * (cK * (d + 1) ^ 2) := by ring
    have e2 : spreadConstant K * (d + 1) ^ 2 = 130 * (cK * (d + 1) ^ 2) := by
      rw [spreadConstant, ← hcK]; ring
    rw [e1, e2]; omega
  calc 488 * ((12 + (3 * d + 1 + 1) ^ 2) * (n + 1 + (F + R) + c.sites 0)) ^ 2 *
        (K * (c.incidence 0 + 1)) ^ (14 * (3 * d + 1 + 1) ^ 2)
      ≤ (10 ^ 17 * A ^ 10 * u ^ 2) * u ^ (126 * cK * (d + 1) ^ 2) := Nat.mul_le_mul hpoly hpow
    _ = spreadPolynomial K n d * u ^ (2 + 126 * cK * (d + 1) ^ 2) := by
        rw [spreadPolynomial, pow_add]; ring
    _ ≤ spreadPolynomial K n d * u ^ (spreadConstant K * (d + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu hfin)

/-! ## The ordinary-depth envelope -/

/-- **The ordinary-depth envelope of `thm:main`**: the `T`-depth envelope at
spread `4` (`Source.ofOrdinary`, `d = D`) is `poly(n, D) 2^{O(D^2)}`, since
`6 ≤ 2^3`. -/
theorem ordinary_le (K n D : ℕ) :
    spreadPolynomial K n D * (4 + 2) ^ (spreadConstant K * (D + 1) ^ 2) ≤
      ordinaryPolynomial K n D * 2 ^ (ordinaryConstant K * (D + 1) ^ 2) := by
  rw [ordinaryPolynomial]
  apply Nat.mul_le_mul_left
  have e : 2 ^ (ordinaryConstant K * (D + 1) ^ 2) = (2 ^ 3) ^ (spreadConstant K * (D + 1) ^ 2) := by
    rw [← pow_mul, ordinaryConstant, mul_assoc]
  rw [e]
  exact Nat.pow_le_pow_left (by norm_num) _

end Envelopes

end DepthReduction.Manuscript
