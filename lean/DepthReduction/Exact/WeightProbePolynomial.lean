module

public import DepthReduction.Exact.WeightTranslation

/-! # Polynomial width for the constant-depth supplied-coset weight test -/

@[expose] public section

namespace DepthReduction.Exact.WeightProbe

open Circuit BigOperators Manuscript.Assembly

private theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem square_le_exp (r : ℕ) : (r + 1)^2 ≤ 4 * 2^r := by
  induction r with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 2
    · have c : n = 0 ∨ n = 1 := by omega
      rcases c with rfl | rfl <;> decide
    · have step : (n + 2)^2 ≤ 2 * (n + 1)^2 := by nlinarith
      calc
        (n + 1 + 1)^2 ≤ 2 * (n + 1)^2 := by simpa only [Nat.add_assoc] using step
        _ ≤ 2 * (4 * 2^n) := Nat.mul_le_mul_left _ ih
        _ = 4 * 2^(n + 1) := by rw [pow_succ]; ring

private theorem pow_clog_le_twice (n : ℕ) (h : 1 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hp := Nat.pow_pred_clog_lt_self 2 h
  change 2 ^ (Nat.clog 2 n - 1) < n at hp
  have hpos : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using h)
  rw [show Nat.clog 2 n = Nat.clog 2 n - 1 + 1 by omega, pow_succ]
  omega

private theorem width_local_bound (k : ℕ) : ControlledAddition.widthBudget k + 2 ≤ 32 * (k + 3)^3 := by
  unfold ControlledAddition.widthBudget ControlledAddition.scratchBudget
  have ha : k + 1 ≤ k + 3 := by omega
  have hb : 2 * (k + 3) + 1 ≤ 3 * (k + 3) := by omega
  calc
    _ ≤ 2 * (k + 3) + 2 * (2 * (k + 3)^2 * (3 * (k + 3))) + 2 := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (k^3)]

private theorem row_depth_log (k : ℕ) : rowDepth k ≤ 1000 * (Nat.clog 2 (k + 3) + 1) := by
  let r := Nat.clog 2 (k + 3)
  have hn : k + 3 ≤ 2^r := Nat.le_pow_clog (by decide) _
  have hw : ControlledAddition.widthBudget k ≤ 2^(5 + 3*r) := by
    calc
      _ ≤ 32 * (k + 3)^3 := (Nat.le_add_right _ _).trans (width_local_bound k)
      _ ≤ 32 * (2^r)^3 := by gcongr
      _ = _ := by
        rw [pow_add, ← pow_mul 2 r 3, show r * 3 = 3 * r by omega, pow_mul 2 3 r]
        rfl
  have hlog := Nat.clog_le_of_le_pow hw
  change Nat.clog 2 (ControlledAddition.widthBudget k) ≤ 5 + 3*r at hlog
  unfold rowDepth ControlledAddition.depthBudget
  change 200 * r + 8 * Nat.clog 2 (ControlledAddition.widthBudget k) + 333 +
    20 * (2 * r + 1) ≤ 1000 * (r + 1)
  omega

private theorem readout_depth_log (k : ℕ) :
    SmallArithmetic.depthBudget k ≤ 1000 * (Nat.clog 2 (k + 3) + 1) := by
  let r := Nat.clog 2 (k + 3)
  have hk : Nat.clog 2 k ≤ r := Nat.clog_mono_right _ (by omega)
  have hw : 3 * k + 1 ≤ 2^(2 + r) := by
    have hn : k + 3 ≤ 2^r := Nat.le_pow_clog (by decide) _
    rw [pow_add]
    change 3 * k + 1 ≤ 4 * 2^r
    omega
  have hlog := Nat.clog_le_of_le_pow hw
  unfold SmallArithmetic.depthBudget
  change 100 * Nat.clog 2 k + 4 * Nat.clog 2 (3 * k + 1) + 67 ≤ 1000 * (r + 1)
  omega

private def expScale : ℕ := ordinaryExponent * (1001^2 * 8)
private def localFactor : ℕ := widthConstant * (33 * 2002)^8
private def localDegree : ℕ := 32 + 5 * expScale

private theorem local_width (u M D : ℕ)
    (hm : M ≤ 32 * (Nat.clog 2 (u + 1) + 3)^3)
    (hd : D ≤ 1000 * (Nat.clog 2 (Nat.clog 2 (u + 1) + 3) + 1)) :
    ordinaryPolynomial M D * 2^(ordinaryExponent * (D + 1)^2) ≤
      localFactor * (u + 4)^localDegree := by
  let K := Nat.clog 2 (u + 1)
  let r := Nat.clog 2 (K + 3)
  let N := u + 4
  let L := (u + 2).log2
  have hK : K ≤ u + 1 := clog_le_self _
  have hKN : K + 3 ≤ N := by dsimp [N]; omega
  have hR : r ≤ K + 3 := clog_le_self _
  have hL : K ≤ L + 1 := by
    apply Nat.clog_le_of_le_pow
    exact (by omega : u + 1 ≤ u + 2).trans (Nat.lt_log2_self (n := u + 2)).le
  have hN : 1 ≤ N := by dsimp [N]; omega
  have Mplus : M + 1 ≤ 33 * N^3 := by
    have h := hm.trans (show 32 * (K + 3)^3 ≤ 32 * N^3 by gcongr)
    have p : 1 ≤ N^3 := Nat.one_le_pow _ _ hN
    omega
  have Dplus : D + 1 ≤ 2002 * N := by
    change D ≤ 1000 * (r + 1) at hd
    omega
  have square : (D + 1)^2 ≤ (1001^2 * 8) * (K + 3) := by
    have hD : D + 1 ≤ 1001 * (r + 1) := by
      change D ≤ 1000 * (r + 1) at hd
      omega
    have hpow : 2^r ≤ 2*(K+3) := pow_clog_le_twice _ (by omega)
    calc
      (D + 1)^2 ≤ (1001 * (r + 1))^2 := by gcongr
      _ = 1001^2 * (r + 1)^2 := by ring
      _ ≤ 1001^2 * (4 * 2^r) := Nat.mul_le_mul_left _ (square_le_exp r)
      _ ≤ 1001^2 * (4 * (2 * (K + 3))) := by gcongr
      _ = _ := by ring
  have expBound : 2 ^ (ordinaryExponent * (D + 1)^2) ≤ N^(5 * expScale) := by
    have hl₀ : 1 ≤ L := (Nat.le_log2 (by omega)).mpr (by omega)
    have scaled : K + 3 ≤ L * 5 := by omega
    calc
      _ ≤ 2 ^ (ordinaryExponent * ((1001^2 * 8) * (K + 3))) := by gcongr
      _ = 2^(expScale * (K + 3)) := by
        unfold expScale
        rw [Nat.mul_assoc ordinaryExponent]
      _ ≤ 2^((L * 5) * expScale) := Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_comm (L * 5)]
        exact Nat.mul_le_mul_left _ scaled)
      _ = (2^L)^(5 * expScale) := by rw [Nat.mul_assoc, pow_mul 2 L]
      _ ≤ _ := by
        apply Nat.pow_le_pow_left
        exact (Nat.log2_self_le (by omega : u + 2 ≠ 0)).trans (by dsimp [N]; omega)
  have polyBound : ordinaryPolynomial M D ≤ widthConstant * (33 * 2002)^8 * N^32 := by
    unfold ordinaryPolynomial mainPolynomial
    calc
      _ ≤ widthConstant * ((33 * N^3) * (2002 * N))^8 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (widthConstant * (33 * 2002)^8 * N^32) * N^(5 * expScale) :=
      Nat.mul_le_mul polyBound expBound
    _ = _ := by unfold localFactor localDegree; change _ = _ * N^(32 + 5 * expScale)
                rw [pow_add, Nat.mul_assoc]

private theorem row_poly (u : ℕ) :
    compiledRowWidth (Nat.clog 2 (u + 1)) ≤ localFactor * (u + 4)^localDegree :=
  local_width _ _ _ (width_local_bound _) (row_depth_log _)

private theorem readout_poly (u : ℕ) :
    compiledReadoutWidth (Nat.clog 2 (u + 1)) ≤ localFactor * (u + 4)^localDegree := by
  apply local_width
  · nlinarith [Nat.zero_le ((Nat.clog 2 (u + 1))^3)]
  · exact readout_depth_log _

private theorem family_poly (u C E R S : ℕ) (row : R ≤ C * (u + 4)^E)
    (readout : S ≤ C * (u + 4)^E) :
    familyWidth u R + S ≤ (2 * C + 5) * (u + 4)^(E + 3) := by
  let K := Nat.clog 2 (u + 1)
  let N := u + 4
  let P := N^(E + 3)
  have hK : K ≤ u + 1 := clog_le_self _
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNP : N ≤ P := by exact (pow_one N ▸ Nat.pow_le_pow_right hN (by omega : 1 ≤ E + 3))
  have h3 : N^3 ≤ P := Nat.pow_le_pow_right hN (by omega)
  have h2 : N^(E + 2) ≤ P := Nat.pow_le_pow_right hN (by omega)
  have hp : N^E ≤ P := Nat.pow_le_pow_right hN (by omega)
  change (K + 1 + u) + K * (u + 1) * (K + 2 + R) +
    S ≤ (2 * C + 5) * P
  have hl : K + 1 + u ≤ 3 * N := by dsimp [N]; omega
  have hk : K ≤ N := by dsimp [N]; omega
  have hu : u + 1 ≤ N := by dsimp [N]; omega
  have hplus : K + 2 ≤ 2 * N := by dsimp [N]; omega
  calc
    _ ≤ 3 * N + N * N * (2 * N + C * N^E) +
        C * N^E := by
      gcongr
    _ = 3 * N + 2 * N^3 + C * N^(E + 2) + C * N^E := by
      rw [pow_add N E 2]
      generalize N^E = t
      ring
    _ ≤ 3 * P + 2 * P + C * P + C * P := by gcongr
    _ = _ := by ring

/-- The uniform weight-test width bound is polynomial in the input size. -/
theorem online_width_polynomial :
    ∃ C E : ℕ, ∀ u,
      familyWidth u (compiledRowWidth (Nat.clog 2 (u + 1))) +
        compiledReadoutWidth (Nat.clog 2 (u + 1)) ≤ C * (u + 4)^E :=
  ⟨2 * localFactor + 5, localDegree + 3, fun u =>
    family_poly u localFactor localDegree _ _ (row_poly u) (readout_poly u)⟩

/-- Constant native depth and polynomial width for supplied-coset weight equality. -/
theorem online_polynomial :
    ∃ C E : ℕ, ∀ {u j : ℕ}, j ≤ u →
      ∃ (a : Paper.Composition.Register) (p : Program (Wires u ⊕ a.Wire)) (z : ℂ),
        ‖z‖ = 1 ∧ depth p ≤ 6 * Manuscript.depthBound + 20 ∧
        Fintype.card (Wires u ⊕ a.Wire) ≤ C * (u + 4)^E ∧
        ∀ ψ : Ket (Data u), run p (cleanInput (input ψ)) =
          z • cleanInput (input (weightXor j ψ)) := by
  obtain ⟨C, E, bounds⟩ := online_width_polynomial
  refine ⟨C, E, fun {u j} hj => ?_⟩
  obtain ⟨a, p, z, hz, dep, width, eq⟩ := online_weight_test_constant_depth hj
  exact ⟨a, p, z, hz, dep, width.trans (bounds u), eq⟩

end DepthReduction.Exact.WeightProbe
