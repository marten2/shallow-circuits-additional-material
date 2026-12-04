module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

/-- Each column is split into two base-`R` digits, with high digits shifted
by one place. This identity allows a single binary addition after all
column counts have been computed independently. -/
theorem mask_radix_pack {I : Type} (s : Finset I) (j : I → ℕ) (R : ℕ) (d : I → ℕ) :
    (∑ i ∈ s, d i * R^j i) =
      (∑ i ∈ s, (d i % R)*R^j i) + (∑ i ∈ s, (d i / R)*R^(j i+1)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  calc
    d i * R^j i = ((d i % R) + R*(d i/R))*R^j i := by rw [Nat.mod_add_div]
    _ = _ := by ring

/-- The weighted digit sum of `m` radix-`R` digits occupies at most two
digits whenever the chosen base exceeds the row count. -/
theorem mask_radix_column_bounds {m R : ℕ} (hm : m < R) (a : Fin m → ℕ)
    (digits : ∀ i, a i < R) :
    (∑ i, a i) < R*R ∧ (∑ i, a i) % R < R ∧ (∑ i, a i) / R < R := by
  have pos : 0 < R := by omega
  have h : (∑ i, a i) ≤ m*R := by
    calc
      _ ≤ ∑ _ : Fin m, R := Finset.sum_le_sum (fun i _ => (digits i).le)
      _ = _ := by simp
  have upper := h.trans_lt (Nat.mul_lt_mul_of_pos_right hm pos)
  exact ⟨upper,Nat.mod_lt _ pos,(Nat.div_lt_iff_lt_mul pos).mpr upper⟩

/-- A bound for the nonnegative integer whose low word implements the
odd quotient. It uses the truncated powers of the unsigned representative
of `1-b`, so no signed reconstruction is needed. -/
theorem mask_quotient_integer_bound (n a c : ℕ) (hn : 0 < n) (ha : a < 2^n) (hc : c < 2^n) :
    c * (∑ j ∈ Finset.range n, a^j) < 2^(n*n+n) := by
  have rows : (∑ j ∈ Finset.range n, a^j) ≤ 2^(n*n) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, 2^(n*(n-1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have jl : j ≤ n-1 := by have := Finset.mem_range.mp hj; omega
        calc
          a^j ≤ (2^n)^j := Nat.pow_le_pow_left ha.le _
          _ ≤ (2^n)^(n-1) := Nat.pow_le_pow_right (by positivity) jl
          _ = _ := by rw [pow_mul]
      _ = n*2^(n*(n-1)) := by simp
      _ ≤ 2^n*2^(n*(n-1)) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
      _ = _ := by rw [← pow_add, Nat.mul_sub, Nat.mul_one]; congr 1; have := Nat.le_mul_self n; omega
  calc
    _ ≤ c*2^(n*n) := Nat.mul_le_mul_left _ rows
    _ < 2^n*2^(n*n) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [← pow_add,add_comm n]

/-- Every prime-power modulus is bounded by the table parameter and
the modulus product exceeds the reconstruction range. -/
theorem mask_prime_power_range (K : ℕ) (hK : 7 ≤ K) :
    (∀ p ∈ Nat.primesLE K, p^(p.log K) ≤ K) ∧
      2^K ≤ ∏ p ∈ Nat.primesLE K, p^(p.log K) := by
  constructor
  · intro p _
    exact Nat.pow_log_le_self _ (by omega)
  · rw [← Nat.lcmUpto_eq_prod_pow_log]
    exact Chebyshev.two_pow_le_lcmUpto hK

/-- If the CRT sum equals `t*M+X`, rounding each fractional term up
at scale `D` still recovers `t` by integer division. This version
takes the per-modulus table values as exact integer upper roundings. -/
theorem mask_crt_rounding {I : Type} [Fintype I] (v : I → ℝ) (u : I → ℕ)
    (D t : ℕ) (x : ℝ) (d : 0 < D) (budget : 4*Fintype.card I ≤ D)
    (x0 : 0 ≤ x) (xHalf : x < 1/2)
    (reconstruct : ∑ i, v i = D*((t : ℝ)+x))
    (lo : ∀ i, v i ≤ u i) (hi : ∀ i, (u i : ℝ) ≤ v i+1) :
    (∑ i, u i) / D = t := by
  have dr : (0 : ℝ) < D := by exact_mod_cast d
  have bd : 4*(Fintype.card I : ℝ) ≤ D := by exact_mod_cast budget
  have lower : (t : ℝ)*D ≤ ∑ i, (u i : ℝ) := by
    apply LE.le.trans ?_ (Finset.sum_le_sum (fun i _ => lo i))
    rw [reconstruct]
    nlinarith
  have upper : (∑ i, (u i : ℝ)) < (t+1 : ℝ)*D := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => hi i))
    rw [Finset.sum_add_distrib,reconstruct]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    nlinarith
  have a : t*D ≤ ∑ i, u i := by exact_mod_cast lower
  have b : (∑ i, u i) < (t+1)*D := by exact_mod_cast upper
  have low := (Nat.le_div_iff_mul_le d).mpr a
  have high := (Nat.div_lt_iff_lt_mul d).mpr b
  omega


/-- The nonuniform residue table can evaluate the geometric expression
from the two reduced input residues alone. -/
theorem mask_geometric_modEq (n q a c : ℕ) :
    (c%q)*(∑ j ∈ Finset.range n, (a%q)^j) ≡
      c*(∑ j ∈ Finset.range n, a^j) [MOD q] := by
  apply (Nat.mod_modEq c q).mul
  apply Nat.ModEq.sum
  intro j _
  exact (Nat.mod_modEq a q).pow j

/-- Pairwise-coprime reconstruction. The table for the (i)-th summand
chooses a representative whose weighted residue equals the input residue. -/
theorem mask_crt_sum_modEq {I : Type} [DecidableEq I] (s : Finset I)
    (q u : I → ℕ) (X : ℕ)
    (coprime : s.toList.Pairwise (fun i j => (q i).Coprime (q j)))
    (representative : ∀ i ∈ s, u i * (∏ j ∈ s.erase i, q j) ≡ X [MOD q i]) :
    (∑ i ∈ s, u i * (∏ j ∈ s.erase i, q j)) ≡ X [MOD ∏ i ∈ s, q i] := by
  have prod : (s.toList.map q).prod = ∏ i ∈ s, q i := by
    simp
  rw [← prod]
  apply (Nat.modEq_list_map_prod_iff coprime).mpr
  intro i hi
  have his : i ∈ s := Finset.mem_toList.mp hi
  let value := fun j => u j * (∏ l ∈ s.erase j, q l)
  have modsum : (∑ j ∈ s, value j) ≡ ∑ j ∈ s, (if j = i then X else 0) [MOD q i] := by
    apply Nat.ModEq.sum
    intro j hjs
    by_cases hji : j = i
    · subst j
      simpa only [ite_true] using representative i his
    · rw [ite_eq_right hji,Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨Ne.symm hji,his⟩)) _
  simpa only [Finset.sum_ite_eq',his,ite_true,value] using modsum

/-- The CRT difference is a nonnegative multiple with the exact quotient
recovered by the rounding stage. -/
theorem mask_crt_split (S M X : ℕ) (range : X < M) (congruent : S ≡ X [MOD M]) :
    S = (S/M)*M+X := by
  have h := Nat.mod_add_div S M
  have eq : S%M = X := (show S%M = X%M from congruent).trans (Nat.mod_eq_of_lt range)
  rw [eq] at h
  nlinarith only [h,show (S/M)*M = M*(S/M) by ring]


/-- The diagonal CRT modulus family is pairwise coprime. -/
theorem mask_prime_power_coprime (K : ℕ) :
    (Nat.primesLE K).toList.Pairwise
      (fun p q => (p^(p.log K)).Coprime (q^(q.log K))) := by
  apply (Finset.nodup_toList _).imp_of_mem
  intro p q hp hq ne
  have pp := (Nat.mem_primesLE.mp (Finset.mem_toList.mp hp)).2
  have pq := (Nat.mem_primesLE.mp (Finset.mem_toList.mp hq)).2
  exact ((Nat.coprime_primes pp pq).mpr ne).pow _ _

/-- Concrete numerical CRT rounding on arbitrary positive moduli. The
ceilings are small table entries because their arguments have the form
(D u_i/q_i) with (u_i<q_i). -/
theorem mask_crt_ceil_quotient {I : Type} [Fintype I] [DecidableEq I]
    (q u : I → ℕ) (D X : ℕ)
    (qpos : ∀ i, 0 < q i) (dpos : 0 < D) (budget : 4*Fintype.card I ≤ D)
    (small : 2*X < ∏ i, q i)
    (congruent : (∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)) ≡ X [MOD ∏ i, q i]) :
    let M := ∏ i, q i
    let S := ∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)
    (∑ i, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊) / D = S/M := by
  dsimp only
  let M := ∏ i, q i
  let S := ∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)
  let t := S/M
  let x := (X : ℝ)/M
  let v (i : I) := (D : ℝ)*(u i : ℝ)/(q i : ℝ)
  have Mp : 0 < (M : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun i _ => qpos i : 0 < ∏ i, q i)
  have range : X < M := by dsimp [M] at *; omega
  have split : (S : ℝ) = t*M+X := by exact_mod_cast mask_crt_split S M X range congruent
  have half : x < 1/2 := by
    dsimp [x]
    have hs : (2 : ℝ)*X < M := by exact_mod_cast small
    apply (div_lt_iff₀ Mp).2
    linarith
  have reconstruct : ∑ i, v i = D*((t : ℝ)+x) := by
    have one (i : I) : v i = (D : ℝ)/M * ((u i : ℝ)*(∏ j ∈ Finset.univ.erase i, q j : ℕ)) := by
      have prod : ((q i : ℕ) : ℝ) * ((∏ j ∈ Finset.univ.erase i, q j : ℕ) : ℝ) = M := by
        exact_mod_cast Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
      have qi : (0 : ℝ) < q i := by exact_mod_cast qpos i
      dsimp only [v]
      field_simp
      rw [← prod]
      ring
    simp_rw [one,← Finset.mul_sum]
    have castS : (S : ℝ) = ∑ i, (u i : ℝ)*((∏ j ∈ Finset.univ.erase i, q j : ℕ) : ℝ) := by
      dsimp [S]
      push_cast
      rfl
    rw [← castS]
    rw [split]
    dsimp only [x]
    field_simp
  exact mask_crt_rounding v (fun i => ⌈v i⌉₊) D t x dpos budget (by dsimp [x]; positivity)
    half reconstruct (fun i => Nat.le_ceil _) (fun i => (Nat.ceil_lt_add_one (by dsimp [v]; positivity)).le)


/-- The quotient correction only needs the low bits of the summands
and of the symmetric CRT modulus. -/
theorem mask_crt_lowWord {I : Type} [Fintype I] [DecidableEq I]
    (q u : I → ℕ) (D X n : ℕ)
    (qpos : ∀ i, 0 < q i) (dpos : 0 < D) (budget : 4*Fintype.card I ≤ D)
    (small : 2*X < ∏ i, q i)
    (congruent : (∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)) ≡ X [MOD ∏ i, q i]) :
    let M := ∏ i, q i
    let T := ∑ i, ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
    (∑ i, (u i : ZMod (2^n)) * (∏ j ∈ Finset.univ.erase i, q j : ℕ)) -
      (T/D : ℕ) * (M : ZMod (2^n)) = (X : ZMod (2^n)) := by
  dsimp only
  rw [mask_crt_ceil_quotient q u D X qpos dpos budget small congruent]
  let S := ∑ i, u i * (∏ j ∈ Finset.univ.erase i, q j)
  let M := ∏ i, q i
  have range : X < M := by dsimp [M] at *; omega
  have split := congrArg (fun a : ℕ => (a : ZMod (2^n))) (mask_crt_split S M X range congruent)
  push_cast at split
  have castS : (S : ZMod (2^n)) =
      ∑ i, (u i : ZMod (2^n))*(∏ j ∈ Finset.univ.erase i, q j : ℕ) := by
    dsimp [S]
    push_cast
    rfl
  rw [← castS,split]
  ring

/-- Precompute the small coefficient using the fixed product of the
other moduli. The table output is a canonical unsigned residue. -/
noncomputable def maskCRTTable (q Q r : ℕ) (h : Q.Coprime q) : ℕ :=
  (↑((ZMod.unitOfCoprime Q h)⁻¹) * (r : ZMod q)).val

set_option linter.style.haveILetI false in
theorem maskCRTTable_modEq (q Q r : ℕ) (h : Q.Coprime q) (qp : 0 < q) :
    maskCRTTable q Q r h < q ∧ maskCRTTable q Q r h * Q ≡ r [MOD q] := by
  letI : NeZero q := ⟨qp.ne'⟩
  refine ⟨ZMod.val_lt _,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  change ((↑((↑((ZMod.unitOfCoprime Q h)⁻¹) * (r : ZMod q)).val) : ZMod q) *
    (Q : ZMod q)) = (r : ZMod q)
  rw [ZMod.natCast_zmod_val,← ZMod.coe_unitOfCoprime Q h]
  let b := ZMod.unitOfCoprime Q h
  change ((↑(b⁻¹) : ZMod q) * (r : ZMod q))*↑b = _
  calc
    _ = ((↑(b⁻¹) : ZMod q)*↑b)*(r : ZMod q) := by ring
    _ = _ := by simp

end DepthReduction.Exact.CatalyticQFT
