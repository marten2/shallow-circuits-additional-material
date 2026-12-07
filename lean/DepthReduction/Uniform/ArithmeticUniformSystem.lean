module

public import DepthReduction.Uniform.ArithmeticUniformSystemBase

/-! # Stage A: 3-Tag Contracting Mutual Recursion `(CosetBank, ZT, Add)`

Constructs the 3-tag (`CosetBank`, `ZT`, `Add`), 4-child quadratically contracting mutual recursion
system `arithSystem : ContractingStack.ContractingSystem` with strictly acyclic constants:
1. `H₀ := MainUniform.uniformDepthBound`, `D_cs := max 1 compileStep.lengthQuery.outputDegree`,
   `F_eff := 4 * D_cs + 1`;
2. Polynomial scale encodings `scaleZT m := (m + 2) ^ (2 * F_eff)` and
   `scaleAdd w := (scaleZT (w + 1) + 2) ^ (2 * F_eff)`;
3. Dynamic radix exponent `bOf u := Nat.clog 2 (u + 1) / C_radix` with fixed tree-height cap
   `R_FIXED := 2 * C_radix` (`C_radix := 16 * F_eff + 4`);
4. `child_0`-free online sub-transducers `step0OnlineTransducer` (degree `D_0`) and
   `step1OnlineTransducer` (degree `D_1`);
5. Threshold `N₀` (depending ONLY on `F_eff, C_radix, D_cs, D_0, D_1`);
6. Base transducers `base0, base1, base2` (compiled via `MainUniform.compileToConstDepth`) and step
   transducers `step0, step1, step2` (compiled via `MainUniform.compileStep`);
7. Output exponent `outExp := 4 * M_exp` chosen strictly last.

Compiles via `ContractingStack.tieTransducers` into strict `O(log N)`-space transducers
`cosetBankSystemTransducer`, `zeroTestSystemTransducer`, and `adderSystemTransducer` producing
exact phase-1 clean native circuits of constant depth `≤ MainUniform.uniformDepthBound` and
polynomial width. -/

@[expose] public section

namespace DepthReduction.Uniform.ArithmeticUniform

open Circuit CircuitCode NativeBank
open TerminalSeedSerialize SerializedCircuitRoute SerializedCircuitSerial TerminalMergeReceiver
open ContractingStack
open ShorWideCorrectionTape (blankLength)
open ShorParityEmit (serialGen)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ## Section 1: Acyclic Constant Schedule -/

/-- Kernel-opaque `ℕ` seal (via `Classical.choose`) preventing `isDefEq`/`whnf`/`omega`
from reducing giant symbolic transducer degrees or tower-of-exponential threshold bounds. -/
noncomputable def sealNat (n : ℕ) : ℕ :=
  Classical.choose (⟨n, rfl⟩ : ∃ m : ℕ, m = n)

theorem sealNat_eq (n : ℕ) : sealNat n = n :=
  Classical.choose_spec (⟨n, rfl⟩ : ∃ m : ℕ, m = n)

/-- Absolute constant depth bound `H₀ = MainUniform.uniformDepthBound`. -/
abbrev H₀ : ℕ := MainUniform.uniformDepthBound

/-- Positive output degree dominating `MainUniform.compileStep`. -/
noncomputable def D_cs : ℕ := sealNat (max 1 MainUniform.compileStep.lengthQuery.outputDegree)

theorem D_cs_eq : D_cs = max 1 MainUniform.compileStep.lengthQuery.outputDegree := sealNat_eq _

theorem D_cs_pos : 1 ≤ D_cs := by rw [D_cs_eq]; exact le_max_left 1 _

theorem compileStep_deg_le : MainUniform.compileStep.lengthQuery.outputDegree ≤ D_cs := by
  rw [D_cs_eq]; exact le_max_right 1 _

/-- Effective scale-inflation factor `F_eff = 4 * D_cs + 1` (so `2 * F_eff = 8 * D_cs + 2`). -/
noncomputable def F_eff : ℕ := 4 * D_cs + 1

theorem F_eff_ge : 5 ≤ F_eff := by unfold F_eff; have := D_cs_pos; omega

/-- Scale encoding for Tag 1 (`ZT(m)`): `(m + 2) ^ (2 * F_eff)`. -/
noncomputable def scaleZT (m : ℕ) : ℕ := (m + 2) ^ (2 * F_eff)

/-- Scale encoding for Tag 2 (`Add(w)`): `(scaleZT (w + 1) + 2) ^ (2 * F_eff)`. -/
noncomputable def scaleAdd (w : ℕ) : ℕ := (scaleZT (w + 1) + 2) ^ (2 * F_eff)

/-- Exponent dominating `scaleAdd k + 2 ≤ (k + 3) ^ E_add`. -/
noncomputable def E_add : ℕ := (2 * F_eff + 1) * (2 * F_eff) + 1

theorem scaleZT_ge (m : ℕ) : m + 2 ≤ scaleZT m := by
  unfold scaleZT
  have h1 : 1 ≤ 2 * F_eff := by have := F_eff_ge; omega
  calc
    m + 2 = (m + 2) ^ 1 := (pow_one _).symm
    _ ≤ (m + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) h1

theorem scaleZT_le_scaleAdd (k : ℕ) : scaleZT k ≤ scaleAdd k := by
  have h1 : scaleZT k ≤ scaleZT (k + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : scaleZT (k + 1) + 2 ≤ scaleAdd k := by
    unfold scaleAdd
    have hge : 1 ≤ 2 * F_eff := by have := F_eff_ge; omega
    calc
      scaleZT (k + 1) + 2 = (scaleZT (k + 1) + 2) ^ 1 := (pow_one _).symm
      _ ≤ (scaleZT (k + 1) + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) hge
  omega

theorem add_two_le_scaleAdd (w : ℕ) : w + 2 ≤ scaleAdd w :=
  (scaleZT_ge w).trans (scaleZT_le_scaleAdd w)

theorem scaleAdd_add_two_le_pow (k : ℕ) : scaleAdd k + 2 ≤ (k + 3) ^ E_add := by
  have h1 : scaleZT (k + 1) + 2 ≤ (k + 3) ^ (2 * F_eff + 1) := by
    have hge : 2 ≤ (k + 3) ^ (2 * F_eff) :=
      (by omega : 2 ≤ k + 3).trans (scaleZT_ge (k + 1))
    unfold scaleZT
    rw [show k + 1 + 2 = k + 3 by omega, pow_succ]
    have h3 : (k + 3) ^ (2 * F_eff) * 2 ≤ (k + 3) ^ (2 * F_eff) * (k + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 : scaleAdd k ≤ (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) := by
    unfold scaleAdd
    calc
      (scaleZT (k + 1) + 2) ^ (2 * F_eff)
          ≤ ((k + 3) ^ (2 * F_eff + 1)) ^ (2 * F_eff) := Nat.pow_le_pow_left h1 _
      _ = (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) := (pow_mul _ _ _).symm
  have hge2 : 2 ≤ (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) := by
    have hexp : 1 ≤ (2 * F_eff + 1) * (2 * F_eff) := by have := F_eff_ge; nlinarith
    calc
      2 ≤ k + 3 := by omega
      _ = (k + 3) ^ 1 := (pow_one _).symm
      _ ≤ (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) := Nat.pow_le_pow_right (by omega) hexp
  unfold E_add
  rw [pow_succ]
  have h3 : (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) * 2 ≤
      (k + 3) ^ ((2 * F_eff + 1) * (2 * F_eff)) * (k + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Radix-exponent divisor `C_radix = 16 * F_eff + 4`. -/
noncomputable def C_radix : ℕ := 16 * F_eff + 4

/-- Static tree-height cap `R_FIXED = 2 * C_radix` (independent of `u`). -/
noncomputable def R_FIXED : ℕ := 2 * C_radix

theorem C_radix_ge : 84 ≤ C_radix := by unfold C_radix; have := F_eff_ge; omega
theorem R_FIXED_ge : 168 ≤ R_FIXED := by unfold R_FIXED; have := C_radix_ge; omega

/-- Dynamic radix bit-width `bOf u = Nat.clog 2 (u + 1) / C_radix`. -/
noncomputable def bOf (u : ℕ) : ℕ := Nat.clog 2 (u + 1) / C_radix

/-- Dynamic radix `BOf u = 2 ^ bOf u`. -/
noncomputable def BOf (u : ℕ) : ℕ := 2 ^ bOf u

theorem two_mul_bOf_le_clog (u : ℕ) : 2 * bOf u ≤ Nat.clog 2 (u + 1) := by
  unfold bOf
  have hC : 2 ≤ C_radix := by have := C_radix_ge; omega
  have hmul : C_radix * (Nat.clog 2 (u + 1) / C_radix) ≤ Nat.clog 2 (u + 1) :=
    Nat.mul_div_le _ _
  have h2 : 2 * (Nat.clog 2 (u + 1) / C_radix) ≤ C_radix * (Nat.clog 2 (u + 1) / C_radix) :=
    Nat.mul_le_mul_right _ hC
  exact h2.trans hmul

theorem BOf_le_add_two (u : ℕ) : BOf u ≤ u + 2 := by
  unfold BOf bOf
  cases u with
  | zero => simp
  | succ u' =>
    let K := Nat.clog 2 (u' + 2)
    have hK_pos : 1 ≤ K := by
      have : 0 < Nat.clog 2 (u' + 2) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
      exact this
    have hdiv_lt : K / C_radix < K := Nat.div_lt_self hK_pos (by have := C_radix_ge; omega)
    have hpow_lt : 2 ^ (K / C_radix) < u' + 2 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hdiv_lt
    change 2 ^ (K / C_radix) ≤ u' + 1 + 2
    omega

theorem succ_le_BOf_pow_R_FIXED {u : ℕ} (hb : 1 ≤ bOf u) :
    u + 1 ≤ (BOf u) ^ R_FIXED := by
  let K := Nat.clog 2 (u + 1)
  have hCpos : 0 < C_radix := by have := C_radix_ge; omega
  have hK_lt : K < C_radix * (bOf u + 1) := by
    have := Nat.lt_mul_div_succ K hCpos
    simpa only [bOf, mul_comm] using this
  have hK_le : K ≤ R_FIXED * bOf u := by
    unfold R_FIXED
    have : bOf u + 1 ≤ 2 * bOf u := by omega
    have hmul : C_radix * (bOf u + 1) ≤ C_radix * (2 * bOf u) := Nat.mul_le_mul_left _ this
    have heq : C_radix * (2 * bOf u) = 2 * C_radix * bOf u := by ring
    omega
  calc
    u + 1 ≤ 2 ^ K := Nat.le_pow_clog (by decide) (u + 1)
    _ ≤ 2 ^ (R_FIXED * bOf u) := Nat.pow_le_pow_right (by decide) hK_le
    _ = (2 ^ bOf u) ^ R_FIXED := by rw [mul_comm, pow_mul]
    _ = (BOf u) ^ R_FIXED := rfl

theorem BOf_sq_pow_le {u : ℕ} (hb : 4 * F_eff + 1 ≤ bOf u) :
    (BOf u * BOf u + 3) ^ (8 * F_eff) ≤ u + 2 := by
  let K := Nat.clog 2 (u + 1)
  have hb1 : 1 ≤ bOf u := by omega
  have hB1 : 1 ≤ BOf u := Nat.one_le_pow _ _ (by decide)
  have hB2_1 : 1 ≤ BOf u * BOf u := Nat.mul_le_mul hB1 hB1
  have hadd3 : BOf u * BOf u + 3 ≤ 2 ^ (2 * bOf u + 2) := by
    have hpow : 2 ^ (2 * bOf u + 2) = 4 * (BOf u * BOf u) := by
      unfold BOf; rw [pow_add, two_mul, pow_add]; ring
    omega
  have hexp_le : (2 * bOf u + 2) * (8 * F_eff) ≤ K - 1 := by
    have hmul : C_radix * bOf u ≤ K := Nat.mul_div_le K C_radix
    unfold C_radix at hmul
    have h1 : (2 * bOf u + 2) * (8 * F_eff) = 16 * F_eff * bOf u + 16 * F_eff := by ring
    have h2 : (16 * F_eff + 4) * bOf u = 16 * F_eff * bOf u + 4 * bOf u := by ring
    omega
  have hK_pos : 1 ≤ K := by
    have hmul : C_radix * bOf u ≤ K := Nat.mul_div_le K C_radix
    have := C_radix_ge; nlinarith
  have hpow_lt : 2 ^ (K - 1) < u + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : K - 1 < K)
  calc
    (BOf u * BOf u + 3) ^ (8 * F_eff)
        ≤ (2 ^ (2 * bOf u + 2)) ^ (8 * F_eff) := Nat.pow_le_pow_left hadd3 _
    _ = 2 ^ ((2 * bOf u + 2) * (8 * F_eff)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hexp_le
    _ ≤ u + 2 := by omega

theorem cosetBankOnlineBanks_le {u : ℕ} (hb : 1 ≤ bOf u) :
    cosetBankOnlineBanks R_FIXED u (BOf u) ≤ 8 * R_FIXED * (u + 2) ^ 4 := by
  let K := Nat.clog 2 (u + 1)
  have hK_pos : 1 ≤ K := by
    have hmul : C_radix * bOf u ≤ K := Nat.mul_div_le K C_radix
    have := C_radix_ge; nlinarith
  have hpow_lt : 2 ^ (K - 1) < u + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : K - 1 < K)
  have h2K : 2 ^ K ≤ 2 * (u + 1) := by
    rw [show K = (K - 1) + 1 by omega, pow_succ]; omega
  have hK_le : K ≤ u + 2 := by
    have hk2 : K - 1 < 2 ^ (K - 1) := Nat.lt_two_pow_self
    omega
  have hR_le : (R_FIXED + 1) * bOf u ≤ 3 * K := by
    have hmul : C_radix * bOf u ≤ K := Nat.mul_div_le K C_radix
    unfold R_FIXED
    have hC := C_radix_ge
    nlinarith
  have hBpow : (BOf u) ^ (R_FIXED + 1) ≤ 8 * (u + 2) ^ 3 := by
    calc
      (BOf u) ^ (R_FIXED + 1) = 2 ^ ((R_FIXED + 1) * bOf u) := by
        unfold BOf; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (3 * K) := Nat.pow_le_pow_right (by decide) hR_le
      _ = (2 ^ K) ^ 3 := by rw [mul_comm, pow_mul]
      _ ≤ (2 * (u + 1)) ^ 3 := Nat.pow_le_pow_left h2K 3
      _ ≤ (2 * (u + 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (u + 2) ^ 3 := by ring
  have hform : cosetBankOnlineBanks R_FIXED u (BOf u) =
      K * R_FIXED * (BOf u) ^ (R_FIXED + 1) := by
    unfold cosetBankOnlineBanks sumTreeBanks radixNodeBanks
    have hR1 : R_FIXED - 1 + 2 = R_FIXED + 1 := by have := R_FIXED_ge; omega
    calc
      K * ((BOf u) ^ (R_FIXED - 1) * (R_FIXED * (BOf u * BOf u)))
          = K * R_FIXED * ((BOf u) ^ (R_FIXED - 1) * (BOf u) ^ 2) := by ring
      _ = K * R_FIXED * (BOf u) ^ (R_FIXED - 1 + 2) := by rw [← pow_add]
      _ = K * R_FIXED * (BOf u) ^ (R_FIXED + 1) := by rw [hR1]
  rw [hform]
  calc
    K * R_FIXED * (BOf u) ^ (R_FIXED + 1)
        ≤ (u + 2) * R_FIXED * (8 * (u + 2) ^ 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right R_FIXED hK_le) hBpow
    _ = 8 * R_FIXED * (u + 2) ^ 4 := by ring

/-! ## Section 2: `child_0`-Free Online Sub-Transducers and Threshold `N₀` -/

/-- Fixed depth bound of `emitCosetBankOnline R_FIXED` when supplied depth-`≤ H₀` children. -/
noncomputable def D_online0 : ℕ :=
  sealNat (128 * R_FIXED * H₀ + 16 * R_FIXED * H₀ + (4 * R_FIXED + 4) * H₀ + 1816 * R_FIXED + 34)

theorem D_online0_eq :
    D_online0 = 128 * R_FIXED * H₀ + 16 * R_FIXED * H₀ + (4 * R_FIXED + 4) * H₀ + 1816 * R_FIXED + 34 :=
  sealNat_eq _

noncomputable def onlineCompiler0 : Transducer :=
  MainUniform.compileToConstDepth D_online0

/-- Repacks `framedInput u 0 ![c0, c1, c2, c3]` into `framedInput u 0 ![c1, c2, c3]` (dropping `c0`). -/
@[no_expose] def repack0 : Transducer :=
  repackFramed3 framedScaleQuery (constQuery 0)
    (framedChildTransducer 1) (framedChildTransducer 2) (framedChildTransducer 3)

/-- Raw Tag 0 online circuit taking `framedInput u 0 ![zt2b, add2b, addK]`. -/
@[no_expose] noncomputable def step0OnlineRaw : Transducer :=
  let uQ := framedScaleQuery
  let bQ := divQ (clog2SuccQ uQ) (smallQuery C_radix)
  let B_Q := twoPowQ bQ
  emitCosetBankOnline R_FIXED uQ bQ B_Q
    (framedChildTransducer 1) (framedChildTransducer 0) (framedChildTransducer 2)

/-- Compiled Tag 0 online sub-transducer (`depth ≤ H₀`, completely independent of `c0`). -/
noncomputable def step0OnlineTransducer : Transducer :=
  onlineCompiler0.comp step0OnlineRaw

noncomputable def D_0 : ℕ := sealNat (max 1 step0OnlineTransducer.lengthQuery.outputDegree)
theorem D_0_eq : D_0 = max 1 step0OnlineTransducer.lengthQuery.outputDegree := sealNat_eq _
theorem D_0_pos : 1 ≤ D_0 := by rw [D_0_eq]; exact le_max_left 1 _
theorem step0Online_deg_le : step0OnlineTransducer.lengthQuery.outputDegree ≤ D_0 := by
  rw [D_0_eq]; exact le_max_right 1 _

/-- Repacks `framedInput (scaleZT m) m ![c0, c1, c2, c3]` into `framedInput m 0 ![c1, c2]` (dropping `c0`). -/
@[no_expose] def repack1 : Transducer :=
  repackFramed2 framedAuxQuery (constQuery 0)
    (framedChildTransducer 1) (framedChildTransducer 2)

/-- Tag 1 online sub-transducer taking `framedInput m 0 ![ztK, addK]` (`depth ≤ 9 * H₀ + 110`). -/
@[no_expose] def step1OnlineTransducer : Transducer :=
  emitWeightTestBatchOnline framedScaleQuery (smallQuery 1) (fun _ => smallQuery 0)
    (framedChildTransducer 1) (framedChildTransducer 0)

noncomputable def D_1 : ℕ := sealNat (max 1 step1OnlineTransducer.lengthQuery.outputDegree)
theorem D_1_eq : D_1 = max 1 step1OnlineTransducer.lengthQuery.outputDegree := sealNat_eq _
theorem D_1_pos : 1 ≤ D_1 := by rw [D_1_eq]; exact le_max_left 1 _
theorem step1Online_deg_le : step1OnlineTransducer.lengthQuery.outputDegree ≤ D_1 := by
  rw [D_1_eq]; exact le_max_right 1 _

/-- Combined polylog dominance exponent covering Tag 0 and Tag 1 log-scale children. -/
noncomputable def E_dom : ℕ :=
  sealNat (max (8 * D_0 * D_cs * E_add) (max (8 * D_1 * D_cs * E_add) (2 * E_add)))

theorem E_dom_eq : E_dom = max (8 * D_0 * D_cs * E_add) (max (8 * D_1 * D_cs * E_add) (2 * E_add)) :=
  sealNat_eq _

/-- Base-case threshold `N₀` (fixed before `base*` and `outExp`, completely acyclic). -/
noncomputable def N₀ : ℕ :=
  sealNat (max (2 ^ (C_radix * (4 * F_eff + 1))) (2 ^ (2 ^ (4 * max 1 E_dom + 4))))

theorem N₀_eq : N₀ = max (2 ^ (C_radix * (4 * F_eff + 1))) (2 ^ (2 ^ (4 * max 1 E_dom + 4))) :=
  sealNat_eq _

theorem bOf_ge_of_ge_N0 {u : ℕ} (hu : N₀ ≤ u) : 4 * F_eff + 1 ≤ bOf u := by
  rw [N₀_eq] at hu
  have h1 : 2 ^ (C_radix * (4 * F_eff + 1)) ≤ u := (le_max_left _ _).trans hu
  have hlt : C_radix * (4 * F_eff + 1) < Nat.clog 2 (u + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (lt_of_le_of_lt h1 (Nat.lt_succ_self u))
  have hle : C_radix * (4 * F_eff + 1) ≤ Nat.clog 2 (u + 1) := hlt.le
  unfold bOf
  have hCpos : 0 < C_radix := by have := C_radix_ge; omega
  exact (Nat.le_div_iff_mul_le hCpos).mpr (by simpa only [mul_comm] using hle)

theorem clog_E_dom_le_of_ge_N0 {s : ℕ} (hs : N₀ ≤ s) :
    (Nat.clog 2 (s + 1) + 3) ^ E_dom ≤ s + 2 := by
  rw [N₀_eq] at hs
  exact clog_poly_le E_dom s ((le_max_right _ _).trans hs)

theorem scaleAdd_clog_pow_le_of_ge_N0 {s k : ℕ} (hs : N₀ ≤ s) (hk : k ≤ Nat.clog 2 (s + 1))
    {E : ℕ} (hE : E * E_add ≤ E_dom) :
    (scaleAdd k + 2) ^ E ≤ s + 2 := by
  calc
    (scaleAdd k + 2) ^ E
        ≤ ((k + 3) ^ E_add) ^ E := Nat.pow_le_pow_left (scaleAdd_add_two_le_pow k) E
    _ = (k + 3) ^ (E * E_add) := by rw [← pow_mul, mul_comm]
    _ ≤ (Nat.clog 2 (s + 1) + 3) ^ (E * E_add) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Nat.clog 2 (s + 1) + 3) ^ E_dom := Nat.pow_le_pow_right (by omega) hE
    _ ≤ s + 2 := clog_E_dom_le_of_ge_N0 hs

/-! ## Section 3: Base Transducers, Step Transducers, and Output Exponent `outExp` -/

noncomputable def D_base0 : ℕ :=
  252 * N₀ * Nat.clog 2 (N₀ + 1) + 252 * Nat.clog 2 (N₀ + 1) + 34

noncomputable def D_base1 : ℕ := 22 * Nat.clog 2 N₀ + 15
noncomputable def D_base2 : ℕ := 63 * N₀

noncomputable def base0 : Transducer :=
  (MainUniform.compileToConstDepth D_base0).comp (emitCosetBankBase framedScaleQuery)

noncomputable def base1 : Transducer :=
  (MainUniform.compileToConstDepth D_base1).comp (ShorOrdinaryZeroBodyEmit.emit framedAuxQuery)

noncomputable def base2 : Transducer :=
  (MainUniform.compileToConstDepth D_base2).comp
    (ShorCleanAdder.emitWidth.comp (blankLength framedAuxQuery))

noncomputable def D_base_deg : ℕ :=
  sealNat (max base0.lengthQuery.outputDegree
    (max base1.lengthQuery.outputDegree base2.lengthQuery.outputDegree))

theorem D_base_deg_eq : D_base_deg = max base0.lengthQuery.outputDegree
    (max base1.lengthQuery.outputDegree base2.lengthQuery.outputDegree) := sealNat_eq _

/-- Raw Tag 0 recursive step (`depth ≤ 6 * H₀ ≤ stepDepthCap`). -/
noncomputable def step0Raw : Transducer :=
  let uQ := framedScaleQuery
  let K_Q := clog2SuccQ uQ
  let bQ := divQ K_Q (smallQuery C_radix)
  let B_Q := twoPowQ bQ
  let B2_Q := mulQ B_Q B_Q
  let u_cQ := subQ B2_Q (smallQuery 1)
  let S_Q := mulQ K_Q (mulQ (powQ B_Q (R_FIXED - 1)) (mulQ (smallQuery R_FIXED) B2_Q))
  let dataWQ := mulQ (mulQ K_Q (addQ uQ (smallQuery 1))) K_Q
  wrapCatalyticBanks u_cQ S_Q dataWQ (framedChildTransducer 0) (step0OnlineTransducer.comp repack0)

noncomputable def step0 : Transducer := MainUniform.compileStep.comp step0Raw

/-- Raw Tag 1 recursive step (`depth ≤ 14 * H₀ + 110 ≤ stepDepthCap`). -/
@[no_expose] def step1Raw : Transducer :=
  let mQ := framedAuxQuery
  wrapCatalyticBanks mQ (smallQuery 1) (addQ mQ (smallQuery 1))
    (framedChildTransducer 0) (step1OnlineTransducer.comp repack1)

noncomputable def step1 : Transducer := MainUniform.compileStep.comp step1Raw

/-- Raw Tag 2 recursive step (`depth ≤ 2 * H₀ + 54 ≤ stepDepthCap`). -/
@[no_expose] def step2Raw : Transducer :=
  emitCarryLookaheadFromZT framedAuxQuery (framedChildTransducer 0)

noncomputable def step2 : Transducer := MainUniform.compileStep.comp step2Raw

-- Explicit step multiplicative constants (fixed before `outExp`)
noncomputable def C_0_const : ℕ :=
  sealNat ((512 * (9 * R_FIXED) ^ 2) ^ D_cs * 2 ^ (2 * D_cs) * 10 ^ (2 * D_0 * D_cs))

theorem C_0_const_eq : C_0_const = (512 * (9 * R_FIXED) ^ 2) ^ D_cs * 2 ^ (2 * D_cs) * 10 ^ (2 * D_0 * D_cs) :=
  sealNat_eq _

noncomputable def C_1_const : ℕ :=
  sealNat (2048 ^ D_cs * 2 ^ (2 * D_cs) * 10 ^ (2 * D_1 * D_cs))

theorem C_1_const_eq : C_1_const = 2048 ^ D_cs * 2 ^ (2 * D_cs) * 10 ^ (2 * D_1 * D_cs) :=
  sealNat_eq _

noncomputable def C_2_const : ℕ :=
  sealNat (512 ^ D_cs * 3 ^ (2 * D_cs))

theorem C_2_const_eq : C_2_const = 512 ^ D_cs * 3 ^ (2 * D_cs) :=
  sealNat_eq _

/-- Quarter-exponent `M_exp`, chosen strictly AFTER `N₀`, `base*`, and `step*`. -/
noncomputable def M_exp : ℕ :=
  sealNat (max (max (D_base_deg * Nat.clog 2 (2 * N₀ + 4) + 1)
                    (Nat.clog 2 C_0_const + 8 * D_cs + 2 * D_0 * D_cs + 1))
               (max (Nat.clog 2 C_1_const + 2 * D_1 * D_cs + 1)
                    (Nat.clog 2 C_2_const + D_cs * (2 * carryFixedDeg + 6) + 1)))

theorem M_exp_eq : M_exp =
    max (max (D_base_deg * Nat.clog 2 (2 * N₀ + 4) + 1)
             (Nat.clog 2 C_0_const + 8 * D_cs + 2 * D_0 * D_cs + 1))
        (max (Nat.clog 2 C_1_const + 2 * D_1 * D_cs + 1)
             (Nat.clog 2 C_2_const + D_cs * (2 * carryFixedDeg + 6) + 1)) :=
  sealNat_eq _

/-- Final output-length exponent `outExp = 4 * M_exp`. -/
noncomputable def outExp : ℕ := sealNat (4 * M_exp)

theorem outExp_eq : outExp = 4 * M_exp := sealNat_eq _

/-! ## Section 4: `arithSystem : ContractingStack.ContractingSystem` & Structural Invariants -/

/-- Query computing `scaleZT (q.eval t i)`. -/
noncomputable def scaleZTQ (q : Query) : Query :=
  powQ (addQ q (smallQuery 2)) (2 * F_eff)

/-- Query computing `scaleAdd (q.eval t i)`. -/
noncomputable def scaleAddQ (q : Query) : Query :=
  powQ (addQ (scaleZTQ (addQ q (smallQuery 1))) (smallQuery 2)) (2 * F_eff)

theorem scaleZTQ_eval (q : Query) (t : Input) (i : ℕ) :
    (scaleZTQ q).eval t i = scaleZT (q.eval t i) := by
  simp only [scaleZTQ, powQ_eval, addQ_eval, smallQuery_eval, scaleZT]

theorem scaleAddQ_eval (q : Query) (t : Input) (i : ℕ) :
    (scaleAddQ q).eval t i = scaleAdd (q.eval t i) := by
  simp only [scaleAddQ, powQ_eval, addQ_eval, scaleZTQ_eval, smallQuery_eval, scaleAdd]

/-- The 3-tag, 4-child quadratically contracting mutual recursion system `(CosetBank, ZT, Add)`. -/
noncomputable def arithSystem : ContractingSystem where
  tags := 3
  tags_pos := by decide
  childCount := 4
  baseLimit := N₀
  auxExp := 1
  outExp := outExp
  base t := match t.val with
    | 0 => base0
    | 1 => base1
    | _ => base2
  step t := match t.val with
    | 0 => step0
    | 1 => step1
    | _ => step2
  childTag t c := match t.val, c.val with
    | 0, 0 => smallQuery 0
    | 0, 1 => smallQuery 1
    | 0, 2 => smallQuery 2
    | 0, _ => smallQuery 2
    | 1, 0 => smallQuery 0
    | 1, 1 => smallQuery 1
    | 1, 2 => smallQuery 2
    | 1, _ => smallQuery 0
    | _, 0 => smallQuery 1
    | _, _ => smallQuery 0
  childScale t c := match t.val, c.val with
    | 0, 0 =>
        let B := twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
        subQ (mulQ B B) (smallQuery 1)
    | 0, 1 =>
        let twoB := mulQ (smallQuery 2) (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
        scaleZTQ twoB
    | 0, 2 =>
        let twoB := mulQ (smallQuery 2) (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
        scaleAddQ twoB
    | 0, _ =>
        scaleAddQ (clog2SuccQ framedScaleQuery)
    | 1, 0 => framedAuxQuery
    | 1, 1 => scaleZTQ (clog2SuccQ framedAuxQuery)
    | 1, 2 => scaleAddQ (clog2SuccQ framedAuxQuery)
    | 1, _ => smallQuery 0
    | _, 0 => scaleZTQ (addQ framedAuxQuery (smallQuery 1))
    | _, _ => smallQuery 0
  childAux t c := match t.val, c.val with
    | 0, 0 => smallQuery 0
    | 0, 1 => mulQ (smallQuery 2) (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
    | 0, 2 => mulQ (smallQuery 2) (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
    | 0, _ => clog2SuccQ framedScaleQuery
    | 1, 0 => smallQuery 0
    | 1, 1 => clog2SuccQ framedAuxQuery
    | 1, 2 => clog2SuccQ framedAuxQuery
    | 1, _ => smallQuery 0
    | _, 0 => addQ framedAuxQuery (smallQuery 1)
    | _, _ => smallQuery 0

/-- Domain invariant `arithInv`:
- Tag 0 (`CosetBank`): `aux = 0`
- Tag 1 (`ZT`): `scale = scaleZT aux`
- Tag 2 (`Add`): `scale = scaleAdd aux`. -/
def arithInv : Fin 3 → ℕ → ℕ → Prop
  | ⟨0, _⟩, _, aux => aux = 0
  | ⟨1, _⟩, scale, aux => scale = scaleZT aux
  | ⟨2, _⟩, scale, aux => scale = scaleAdd aux

theorem arith_aux_lt (tag : Fin 3) (scale aux : ℕ) (hinv : arithInv tag scale aux) :
    aux < (scale + 2) ^ arithSystem.auxExp := by
  change aux < (scale + 2) ^ 1
  rw [pow_one]
  fin_cases tag
  · dsimp [arithInv] at hinv; omega
  · dsimp [arithInv] at hinv; have := scaleZT_ge aux; omega
  · dsimp [arithInv] at hinv; have := add_two_le_scaleAdd aux; omega

theorem arith_child_tag_lt (tag : Fin 3) (scale aux : ℕ) (_ : arithInv tag scale aux)
    (_ : arithSystem.baseLimit ≤ scale) (c : Fin 4) :
    (arithSystem.childTag tag c).eval (headerInput scale aux) 0 < arithSystem.tags := by
  fin_cases tag <;> fin_cases c <;> simp [arithSystem, smallQuery_eval]

private theorem twoPowQ_bOf_header (u a : ℕ) :
    (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))).eval (headerInput u a) 0 =
      BOf u := by
  have hb_eval : (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)).eval (headerInput u a) 0 = bOf u := by
    simp only [divQ_eval, clog2SuccQ_eval, framedScaleQuery_header, smallQuery_eval, bOf]
  rw [twoPowQ_eval _ _ 0 (by rw [hb_eval, headerInput_length]; exact (BOf_le_add_two u).trans (by omega)), hb_eval]
  rfl

private theorem twoPowQ_bOf_framed {C : ℕ} (u a : ℕ) (ch : Fin C → Input) (i : ℕ) :
    (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))).eval (framedInput u a ch) i =
      BOf u := by
  have hb_eval : (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)).eval (framedInput u a ch) i = bOf u := by
    simp only [divQ_eval, clog2SuccQ_eval, framedScaleQuery_eval, smallQuery_eval, bOf]
  rw [twoPowQ_eval _ _ i (by
    rw [hb_eval, framedInput_length]
    exact (BOf_le_add_two u).trans (by omega)), hb_eval]
  rfl

theorem arith_child_contract (tag : Fin 3) (scale aux : ℕ) (hinv : arithInv tag scale aux)
    (hstep : arithSystem.baseLimit ≤ scale) (c : Fin 4) :
    ((arithSystem.childScale tag c).eval (headerInput scale aux) 0 + 2) ^ 2 ≤ scale + 2 := by
  have hN0 : N₀ ≤ scale := hstep
  fin_cases tag
  · -- Tag 0 (`scale = u`, `aux = 0`)
    have hb : 4 * F_eff + 1 ≤ bOf scale := bOf_ge_of_ge_N0 hN0
    fin_cases c
    · -- child 0: `BOf scale ^ 2 - 1`
      simp only [arithSystem, subQ_eval, mulQ_eval, smallQuery_eval, twoPowQ_bOf_header]
      have hB2 := BOf_sq_pow_le hb
      have h1 : BOf scale * BOf scale - 1 + 2 ≤ BOf scale * BOf scale + 3 := by omega
      have h2 : 2 ≤ 8 * F_eff := by have := F_eff_ge; omega
      exact ((Nat.pow_le_pow_left h1 2).trans (Nat.pow_le_pow_right (by omega) h2)).trans hB2
    · -- child 1: `scaleZT (2 * bOf scale)`
      simp only [arithSystem, scaleZTQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
        framedScaleQuery_header, smallQuery_eval]
      change (scaleZT (2 * bOf scale) + 2) ^ 2 ≤ scale + 2
      have hle : scaleZT (2 * bOf scale) + 2 ≤ scaleAdd (2 * bOf scale) + 2 :=
        Nat.add_le_add_right (scaleZT_le_scaleAdd _) 2
      have h2E : 2 * E_add ≤ E_dom := by rw [E_dom_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact (Nat.pow_le_pow_left hle 2).trans
        (scaleAdd_clog_pow_le_of_ge_N0 hN0 (two_mul_bOf_le_clog scale) h2E)
    · -- child 2: `scaleAdd (2 * bOf scale)`
      simp only [arithSystem, scaleAddQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
        framedScaleQuery_header, smallQuery_eval]
      change (scaleAdd (2 * bOf scale) + 2) ^ 2 ≤ scale + 2
      have h2E : 2 * E_add ≤ E_dom := by rw [E_dom_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact scaleAdd_clog_pow_le_of_ge_N0 hN0 (two_mul_bOf_le_clog scale) h2E
    · -- child 3: `scaleAdd (Nat.clog 2 (scale + 1))`
      simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedScaleQuery_header]
      have h2E : 2 * E_add ≤ E_dom := by rw [E_dom_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact scaleAdd_clog_pow_le_of_ge_N0 hN0 le_rfl h2E
  · -- Tag 1 (`scale = scaleZT aux`)
    dsimp [arithInv] at hinv
    have haux_le : aux ≤ scale := by rw [hinv]; have := scaleZT_ge aux; omega
    have hK_le : Nat.clog 2 (aux + 1) ≤ Nat.clog 2 (scale + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h2E : 2 * E_add ≤ E_dom := by rw [E_dom_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    fin_cases c
    · -- child 0: `aux`
      simp only [arithSystem, framedAuxQuery_header]
      rw [hinv]; unfold scaleZT
      have h2 : 2 ≤ 2 * F_eff := by have := F_eff_ge; omega
      exact (Nat.pow_le_pow_right (by omega) h2).trans (by omega)
    · -- child 1: `scaleZT K`
      simp only [arithSystem, scaleZTQ_eval, clog2SuccQ_eval, framedAuxQuery_header]
      have hle : scaleZT (Nat.clog 2 (aux + 1)) + 2 ≤ scaleAdd (Nat.clog 2 (aux + 1)) + 2 :=
        Nat.add_le_add_right (scaleZT_le_scaleAdd _) 2
      exact (Nat.pow_le_pow_left hle 2).trans (scaleAdd_clog_pow_le_of_ge_N0 hN0 hK_le h2E)
    · -- child 2: `scaleAdd K`
      simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedAuxQuery_header]
      exact scaleAdd_clog_pow_le_of_ge_N0 hN0 hK_le h2E
    · -- child 3: `0`
      simp only [arithSystem, smallQuery_eval]
      have h4 : 4 ≤ scaleZT aux := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ (aux + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (aux + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) (by have := F_eff_ge; omega)
      rw [hinv]; omega
  · -- Tag 2 (`scale = scaleAdd aux`)
    dsimp [arithInv] at hinv
    fin_cases c
    · -- child 0: `scaleZT (aux + 1)`
      simp only [arithSystem, scaleZTQ_eval, addQ_eval, framedAuxQuery_header, smallQuery_eval]
      rw [hinv]; unfold scaleAdd
      have h2 : 2 ≤ 2 * F_eff := by have := F_eff_ge; omega
      exact (Nat.pow_le_pow_right (by omega) h2).trans (by omega)
    · -- child 1, 2, 3: `0`
      simp only [arithSystem, smallQuery_eval]
      have := add_two_le_scaleAdd aux
      have h4 : 4 ≤ scaleAdd aux := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ (scaleZT (aux + 1) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (scaleZT (aux + 1) + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) (by have := F_eff_ge; omega)
      rw [hinv]; omega
    · simp only [arithSystem, smallQuery_eval]
      have h4 : 4 ≤ scaleAdd aux := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ (scaleZT (aux + 1) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (scaleZT (aux + 1) + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) (by have := F_eff_ge; omega)
      rw [hinv]; omega
    · simp only [arithSystem, smallQuery_eval]
      have h4 : 4 ≤ scaleAdd aux := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ (scaleZT (aux + 1) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (scaleZT (aux + 1) + 2) ^ (2 * F_eff) := Nat.pow_le_pow_right (by omega) (by have := F_eff_ge; omega)
      rw [hinv]; omega

theorem arith_child_inv (tag : Fin 3) (scale aux : ℕ) (hinv : arithInv tag scale aux)
    (hstep : arithSystem.baseLimit ≤ scale) (c : Fin 4) :
    arithInv
      ⟨(arithSystem.childTag tag c).eval (headerInput scale aux) 0,
        arith_child_tag_lt tag scale aux hinv hstep c⟩
      ((arithSystem.childScale tag c).eval (headerInput scale aux) 0)
      ((arithSystem.childAux tag c).eval (headerInput scale aux) 0) := by
  fin_cases tag <;> fin_cases c <;>
    simp only [arithSystem, arithInv, smallQuery_eval, scaleZTQ_eval, scaleAddQ_eval,
      addQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval, framedScaleQuery_header, framedAuxQuery_header]

theorem arith_child_scale_lt (tag : Fin 3) (scale aux : ℕ) (hinv : arithInv tag scale aux)
    (hstep : arithSystem.baseLimit ≤ scale) (c : Fin 4) :
    (arithSystem.childScale tag c).eval (headerInput scale aux) 0 < scale := by
  have hc := arith_child_contract tag scale aux hinv hstep c
  set s' := (arithSystem.childScale tag c).eval (headerInput scale aux) 0
  have hsq : s' + 3 ≤ (s' + 2) ^ 2 := by nlinarith
  omega

/-! ## Section 5: Unified Strong-Induction Semantic & Length Theorem (`arithSystem_specAt`) -/

/-- Combined semantic and length-bound specification at `(tag, scale, aux)`:
1. Tape length `< (scale + 2) ^ outExp`;
2. Decodes to an exact phase-1 clean native circuit of depth `≤ H₀` implementing
   `cosetBankKet` (tag 0), `zeroTestWord` (tag 1), or `adderWord` (tag 2). -/
def SpecAt : Fin 3 → ℕ → ℕ → Prop
  | ⟨0, _⟩, u, _ =>
      (arithSystem.specOutput ⟨0, by decide⟩ u 0).length < (u + 2) ^ outExp ∧
      ∃ (W : ℕ) (fits : cosetBankWidth u ≤ W) (p : Program (Fin W)),
        read (arithSystem.specOutput ⟨0, by decide⟩ u 0).toList = some ⟨W, p⟩ ∧
        depth p ≤ H₀ ∧
        run p (basis fun _ => false) = cleanPrefix fits (cosetBankKet u)
  | ⟨1, _⟩, scale, m =>
      (arithSystem.specOutput ⟨1, by decide⟩ scale m).length < (scale + 2) ^ outExp ∧
      ∃ (W : ℕ) (fits : m + 1 ≤ W) (p : Program (Fin W)),
        read (arithSystem.specOutput ⟨1, by decide⟩ scale m).toList = some ⟨W, p⟩ ∧
        depth p ≤ H₀ ∧
        ∀ φ : Ket (Fin (m + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ zeroTestWord m)
  | ⟨2, _⟩, scale, w =>
      (arithSystem.specOutput ⟨2, by decide⟩ scale w).length < (scale + 2) ^ outExp ∧
      ∃ (W : ℕ) (fits : 3 * w ≤ W) (p : Program (Fin W)),
        read (arithSystem.specOutput ⟨2, by decide⟩ scale w).toList = some ⟨W, p⟩ ∧
        depth p ≤ H₀ ∧
        ∀ φ : Ket (Fin (3 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ adderWord w)

private theorem base_deg_le_M_exp : D_base_deg * Nat.clog 2 (2 * N₀ + 4) ≤ M_exp := by
  rw [M_exp_eq]
  exact (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_left _ _))

private theorem step0_deg_le_M_exp : Nat.clog 2 C_0_const + 8 * D_cs + 2 * D_0 * D_cs ≤ M_exp := by
  rw [M_exp_eq]
  exact (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem step1_deg_le_M_exp : Nat.clog 2 C_1_const + 2 * D_1 * D_cs ≤ M_exp := by
  rw [M_exp_eq]
  exact (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem step2_deg_le_M_exp : Nat.clog 2 C_2_const + D_cs * (2 * carryFixedDeg + 6) ≤ M_exp := by
  rw [M_exp_eq]
  exact (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem le_outExp_of_le_M_exp {a : ℕ} (h : a ≤ M_exp) : a ≤ outExp := by
  rw [outExp_eq]; omega

private theorem add_M_exp_le_outExp {a : ℕ} (h : a ≤ M_exp) : a + M_exp ≤ outExp := by
  rw [outExp_eq]; omega

private theorem base_len_lt_outExp (m : Transducer) (hdeg : m.lengthQuery.outputDegree ≤ D_base_deg)
    {scale aux : ℕ} (haux : aux < scale + 2) (hbase : scale < N₀) :
    (m.output (headerInput scale aux)).length < (scale + 2) ^ outExp := by
  have h1 : (m.output (headerInput scale aux)).length <
      ((headerInput scale aux).length + 2) ^ m.lengthQuery.outputDegree :=
    m.output_length_lt (headerInput scale aux)
  have h2 : (headerInput scale aux).length + 2 ≤ 2 * N₀ + 4 := by
    rw [headerInput_length]; omega
  have h3 : ((headerInput scale aux).length + 2) ^ m.lengthQuery.outputDegree ≤
      (2 * N₀ + 4) ^ D_base_deg :=
    (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) hdeg)
  have h4 : (2 * N₀ + 4) ^ D_base_deg ≤ (scale + 2) ^ outExp := by
    have hc : 2 * N₀ + 4 ≤ 2 ^ Nat.clog 2 (2 * N₀ + 4) := Nat.le_pow_clog (by decide) _
    have hM : D_base_deg * Nat.clog 2 (2 * N₀ + 4) ≤ outExp :=
      le_outExp_of_le_M_exp base_deg_le_M_exp
    calc
      (2 * N₀ + 4) ^ D_base_deg
          ≤ (2 ^ Nat.clog 2 (2 * N₀ + 4)) ^ D_base_deg := Nat.pow_le_pow_left hc _
      _ = 2 ^ (D_base_deg * Nat.clog 2 (2 * N₀ + 4)) := by rw [← pow_mul, mul_comm]
      _ ≤ (scale + 2) ^ (D_base_deg * Nat.clog 2 (2 * N₀ + 4)) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (scale + 2) ^ outExp := Nat.pow_le_pow_right (by omega) hM
  exact lt_of_lt_of_le h1 (h3.trans h4)

private theorem wrapCatalyticBanks_len_quad {S L_on L_bank W_tot L_out : ℕ}
    (hWtot : W_tot ≤ L_on + S * L_bank)
    (hL : L_out ≤ 2 * (W_tot + 2) + L_on + W_tot + 1 +
      (S + 1) * (L_bank + 1) * (W_tot + L_bank + 1) +
      (S + 1) * (16 * (L_bank + 1) + 1) * (W_tot + 16 * (L_bank + 1) + 1)) :
    L_out + 2 ≤ 512 * (S + 1) ^ 2 * (L_on + L_bank + 2) ^ 2 := by
  let M := L_on + L_bank + 2
  have hM : 2 ≤ M := by omega
  have hS1 : 1 ≤ S + 1 := Nat.succ_pos S
  have hSM : 2 ≤ (S + 1) * M := by nlinarith
  have hSM2 : (S + 1) * M ≤ (S + 1) ^ 2 * M ^ 2 := by
    have h1 : 1 ≤ (S + 1) * M := by omega
    calc (S + 1) * M = (S + 1) * M * 1 := (Nat.mul_one _).symm
      _ ≤ (S + 1) * M * ((S + 1) * M) := Nat.mul_le_mul_left _ h1
      _ = (S + 1) ^ 2 * M ^ 2 := by ring
  have hW : W_tot ≤ (S + 1) * M := by
    have : L_on + S * L_bank ≤ (S + 1) * (L_on + L_bank + 2) := by nlinarith
    exact hWtot.trans this
  have hW1 : W_tot + 16 * (L_bank + 1) + 1 ≤ 18 * (S + 1) * M := by
    have : 16 * (L_bank + 1) + 1 ≤ 17 * M := by dsimp [M]; omega
    have : 17 * M ≤ 17 * ((S + 1) * M) := Nat.mul_le_mul_left 17 (Nat.le_mul_of_pos_left M hS1)
    nlinarith
  have hT1 : 2 * (W_tot + 2) + L_on + W_tot + 1 + 2 ≤ 8 * (S + 1) ^ 2 * M ^ 2 := by
    have hLon : L_on ≤ (S + 1) * M := (by dsimp [M]; omega : L_on ≤ M).trans (Nat.le_mul_of_pos_left M hS1)
    have h7 : 7 ≤ 4 * ((S + 1) * M) := by omega
    have hsum : 2 * (W_tot + 2) + L_on + W_tot + 1 + 2 ≤ 8 * ((S + 1) * M) := by omega
    exact hsum.trans (by
      calc 8 * ((S + 1) * M) ≤ 8 * ((S + 1) ^ 2 * M ^ 2) := Nat.mul_le_mul_left 8 hSM2
        _ = 8 * (S + 1) ^ 2 * M ^ 2 := by ring)
  have hT2 : (S + 1) * (L_bank + 1) * (W_tot + L_bank + 1) ≤ 2 * (S + 1) ^ 2 * M ^ 2 := by
    have hb1 : L_bank + 1 ≤ M := by dsimp [M]; omega
    have hw1 : W_tot + L_bank + 1 ≤ 2 * (S + 1) * M := by
      have h1 : L_bank + 1 ≤ (S + 1) * M := hb1.trans (Nat.le_mul_of_pos_left M hS1)
      calc W_tot + L_bank + 1 = W_tot + (L_bank + 1) := by omega
        _ ≤ (S + 1) * M + (S + 1) * M := Nat.add_le_add hW h1
        _ = 2 * (S + 1) * M := by ring
    calc
      (S + 1) * (L_bank + 1) * (W_tot + L_bank + 1)
          ≤ (S + 1) * M * (2 * (S + 1) * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (S + 1) hb1) hw1
      _ = 2 * (S + 1) ^ 2 * M ^ 2 := by ring
  have hT3 : (S + 1) * (16 * (L_bank + 1) + 1) * (W_tot + 16 * (L_bank + 1) + 1) ≤
      306 * (S + 1) ^ 2 * M ^ 2 := by
    have hb1 : 16 * (L_bank + 1) + 1 ≤ 17 * M := by dsimp [M]; omega
    calc
      (S + 1) * (16 * (L_bank + 1) + 1) * (W_tot + 16 * (L_bank + 1) + 1)
          ≤ (S + 1) * (17 * M) * (18 * (S + 1) * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (S + 1) hb1) hW1
      _ = 306 * (S + 1) ^ 2 * M ^ 2 := by ring
  calc
    L_out + 2
        ≤ (2 * (W_tot + 2) + L_on + W_tot + 1 + 2) +
          (S + 1) * (L_bank + 1) * (W_tot + L_bank + 1) +
          (S + 1) * (16 * (L_bank + 1) + 1) * (W_tot + 16 * (L_bank + 1) + 1) := by omega
    _ ≤ 8 * (S + 1) ^ 2 * M ^ 2 + 2 * (S + 1) ^ 2 * M ^ 2 + 306 * (S + 1) ^ 2 * M ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3
    _ = 316 * ((S + 1) ^ 2 * M ^ 2) := by ring
    _ ≤ 512 * ((S + 1) ^ 2 * M ^ 2) := Nat.mul_le_mul_right _ (by decide)
    _ = 512 * (S + 1) ^ 2 * (L_on + L_bank + 2) ^ 2 := by dsimp [M]; ring

private theorem basis_cleanPrefix_zero {n W : ℕ} (fits : n ≤ W) :
    (basis (fun _ : Fin W => false) : Ket (Fin W)) =
      cleanPrefix fits (basis fun _ : Fin n => false) := by
  funext x
  simp only [basis, cleanPrefix, relabel, cleanInput, Function.comp_apply]
  by_cases hx : x = fun _ => false
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left ((writePrefixClean_iff fits _).mpr (fun _ _ => rfl)),
      ite_eq_left (by funext _; rfl : ((fun _ : Fin W => false) ∘ writePrefixLayout n W fits) ∘ Sum.inl = fun _ => false)]
  · rw [ite_eq_right hx]
    by_cases hc : ∀ q' : Fin W, n ≤ q'.val → x q' = false
    · rw [ite_eq_left ((writePrefixClean_iff fits x).mpr hc)]
      have hne : ((x ∘ writePrefixLayout n W fits) ∘ Sum.inl) ≠ fun _ => false := by
        intro heq; apply hx; funext q'
        by_cases hq' : q'.val < n
        · have hval := writePrefixLayout_left_val n W fits ⟨q'.val, hq'⟩
          exact (congrArg x (Fin.ext hval.symm)).trans (congrFun heq ⟨q'.val, hq'⟩)
        · exact hc q' (by omega)
      rw [ite_eq_right hne]
    · rw [ite_eq_right (fun h => hc ((writePrefixClean_iff fits x).mp h))]

private theorem step2_raw_len_le {deg w W_zt L_0 L_out : ℕ}
    (hWzt_lt : W_zt < L_0)
    (hL' : L_out ≤
      5 * (carryJoinWidth w W_zt + 2 + (w + 2) ^ deg *
            (carryJoinWidth w W_zt + (w + 2) ^ deg + 1)) +
      2 * (carryJoinWidth w W_zt + 2 + (w * w + 1) * (L_0 + 1) * (carryJoinWidth w W_zt + L_0 + 1)) +
      8 * (carryJoinWidth w W_zt + 4 + (carryJoinWidth w W_zt + 8)) +
      16 * (carryJoinWidth w W_zt + 4 + (w * w * (w + 1)) * (carryJoinWidth w W_zt + 8))) :
    L_out + 2 ≤ 512 * (w + 2) ^ (2 * deg + 6) * (L_0 + 2) ^ 2 := by
  let W := carryJoinWidth w W_zt
  let Lf := (w + 2) ^ deg
  let B_w := (w + 2) ^ (2 * deg + 6)
  let X := B_w * (L_0 + 2) ^ 2
  have hLf_ge : 1 ≤ Lf := Nat.one_le_pow _ _ (by omega)
  have hw2_ge : 2 ≤ w + 2 := by omega
  have hL02_ge : 2 ≤ L_0 + 2 := by omega
  have hw3_ge : 8 ≤ (w + 2) ^ 3 := Nat.pow_le_pow_left hw2_ge 3
  have hw3L_ge : 16 ≤ (w + 2) ^ 3 * (L_0 + 2) := Nat.mul_le_mul hw3_ge hL02_ge
  have hW_le : W ≤ 7 * (w + 2) ^ 3 * (L_0 + 2) := by
    unfold W carryJoinWidth ShorCarryLookahead.joinWidth ShorCarryLookahead.termBase
    have h1 : 5 * w + 2 + w * w * (w + 1) + w * w ≤ 6 * (w + 2) ^ 3 := by
      have : 6 * (w + 2) ^ 3 = 6 * w ^ 3 + 36 * w ^ 2 + 72 * w + 48 := by ring
      have : w * w * (w + 1) + w * w = w ^ 3 + 2 * w ^ 2 := by ring
      omega
    have h1' : 5 * w + 2 + w * w * (w + 1) + w * w ≤ 6 * (w + 2) ^ 3 * (L_0 + 2) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : w * w * (W_zt - (w + 2)) ≤ (w + 2) ^ 2 * L_0 := by
      have hww : w * w ≤ (w + 2) ^ 2 := by
        have : (w + 2) ^ 2 = w * w + 4 * w + 4 := by ring
        omega
      exact Nat.mul_le_mul hww ((Nat.sub_le _ _).trans hWzt_lt.le)
    have h3 : (w + 2) ^ 2 * L_0 ≤ (w + 2) ^ 3 * (L_0 + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) (by omega)
    calc
      5 * w + 2 + w * w * (w + 1) + w * w + w * w * (W_zt - (w + 2))
          ≤ 6 * (w + 2) ^ 3 * (L_0 + 2) + (w + 2) ^ 3 * (L_0 + 2) := Nat.add_le_add h1' (h2.trans h3)
      _ = 7 * (w + 2) ^ 3 * (L_0 + 2) := by ring
  have hB_w3 : (w + 2) ^ 3 ≤ B_w := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_w5 : (w + 2) ^ 5 ≤ B_w := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_w6 : (w + 2) ^ 6 ≤ B_w := Nat.pow_le_pow_right (by omega) (by omega)
  have hB_ge : 8 ≤ B_w := hw3_ge.trans hB_w3
  have hBL : B_w * (L_0 + 2) ≤ X :=
    Nat.mul_le_mul_left B_w (by calc L_0 + 2 = (L_0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (L_0 + 2) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 2))
  have hX_ge : 16 ≤ X :=
    (by decide : 16 ≤ 8 * 4).trans (Nat.mul_le_mul hB_ge (Nat.pow_le_pow_left hL02_ge 2))
  have hW_X : W ≤ 7 * X := by
    calc W ≤ 7 * (w + 2) ^ 3 * (L_0 + 2) := hW_le
      _ = 7 * ((w + 2) ^ 3 * (L_0 + 2)) := by ring
      _ ≤ 7 * (B_w * (L_0 + 2)) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ hB_w3)
      _ ≤ 7 * X := Nat.mul_le_mul_left 7 hBL
  have hB_lf : Lf * Lf * (w + 2) ^ 3 ≤ B_w := by
    calc Lf * Lf * (w + 2) ^ 3 = (w + 2) ^ (2 * deg + 3) := by
          dsimp [Lf]; rw [← pow_add, ← pow_add, show deg + deg + 3 = 2 * deg + 3 by omega]
      _ ≤ B_w := Nat.pow_le_pow_right (by omega) (by omega)
  have hT1 : 5 * (W + 2 + Lf * (W + Lf + 1)) ≤ 80 * X := by
    have h1 : W + Lf + 1 ≤ 8 * Lf * (w + 2) ^ 3 * (L_0 + 2) := by
      have ha : Lf + 1 ≤ 2 * Lf := by omega
      have hb : 2 * Lf ≤ Lf * ((w + 2) ^ 3 * (L_0 + 2)) := by
        rw [Nat.mul_comm 2 Lf]; exact Nat.mul_le_mul_left Lf (by omega)
      have hc : W ≤ 7 * Lf * (w + 2) ^ 3 * (L_0 + 2) := by
        calc W ≤ 7 * (w + 2) ^ 3 * (L_0 + 2) := hW_le
          _ = 7 * 1 * (w + 2) ^ 3 * (L_0 + 2) := by ring
          _ ≤ 7 * Lf * (w + 2) ^ 3 * (L_0 + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hLf_ge))
      calc W + Lf + 1 = W + (Lf + 1) := by omega
        _ ≤ 7 * Lf * (w + 2) ^ 3 * (L_0 + 2) + Lf * ((w + 2) ^ 3 * (L_0 + 2)) := Nat.add_le_add hc (ha.trans hb)
        _ = 8 * Lf * (w + 2) ^ 3 * (L_0 + 2) := by ring
    have h2 : Lf * (W + Lf + 1) ≤ 8 * X := by
      calc Lf * (W + Lf + 1) ≤ Lf * (8 * Lf * (w + 2) ^ 3 * (L_0 + 2)) := Nat.mul_le_mul_left Lf h1
        _ = 8 * (Lf * Lf * (w + 2) ^ 3) * (L_0 + 2) := by ring
        _ ≤ 8 * B_w * (L_0 + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hB_lf)
        _ = 8 * (B_w * (L_0 + 2)) := by ring
        _ ≤ 8 * X := Nat.mul_le_mul_left 8 hBL
    calc 5 * (W + 2 + Lf * (W + Lf + 1))
        ≤ 5 * (7 * X + X + 8 * X) :=
          Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.add_le_add hW_X (by omega)) h2)
      _ = 80 * X := by ring
  have hT2 : 2 * (W + 2 + (w * w + 1) * (L_0 + 1) * (W + L_0 + 1)) ≤ 32 * X := by
    have hww : w * w + 1 ≤ (w + 2) ^ 2 := by
      have : (w + 2) ^ 2 = w * w + 4 * w + 4 := by ring
      omega
    have hWL : W + L_0 + 1 ≤ 8 * (w + 2) ^ 3 * (L_0 + 2) := by
      have hL1 : L_0 + 1 ≤ (w + 2) ^ 3 * (L_0 + 2) :=
        (by omega : L_0 + 1 ≤ L_0 + 2).trans (Nat.le_mul_of_pos_left _ (by omega))
      calc W + L_0 + 1 = W + (L_0 + 1) := by omega
        _ ≤ 7 * (w + 2) ^ 3 * (L_0 + 2) + (w + 2) ^ 3 * (L_0 + 2) := Nat.add_le_add hW_le hL1
        _ = 8 * (w + 2) ^ 3 * (L_0 + 2) := by ring
    have hprod : (w * w + 1) * (L_0 + 1) * (W + L_0 + 1) ≤ 8 * X := by
      calc (w * w + 1) * (L_0 + 1) * (W + L_0 + 1)
          ≤ (w + 2) ^ 2 * (L_0 + 2) * (8 * (w + 2) ^ 3 * (L_0 + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hww (by omega)) hWL
        _ = 8 * ((w + 2) ^ 5 * (L_0 + 2) ^ 2) := by ring
        _ ≤ 8 * X := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hB_w5)
    calc 2 * (W + 2 + (w * w + 1) * (L_0 + 1) * (W + L_0 + 1))
        ≤ 2 * (7 * X + X + 8 * X) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add hW_X (by omega)) hprod)
      _ = 32 * X := by ring
  have hT3 : 8 * (W + 4 + (W + 8)) ≤ 120 * X := by
    calc 8 * (W + 4 + (W + 8)) = 8 * (W + W + 12) := by ring
      _ ≤ 8 * (7 * X + 7 * X + X) :=
          Nat.mul_le_mul_left 8 (Nat.add_le_add (Nat.add_le_add hW_X hW_X) (by omega))
      _ = 120 * X := by ring
  have hT4 : 16 * (W + 4 + (w * w * (w + 1)) * (W + 8)) ≤ 256 * X := by
    have hww1 : w * w * (w + 1) ≤ (w + 2) ^ 3 := by
      have : (w + 2) ^ 3 = w * w * (w + 1) + 5 * w * w + 12 * w + 8 := by ring
      omega
    have hW8 : W + 8 ≤ 8 * (w + 2) ^ 3 * (L_0 + 2) := by
      calc W + 8 ≤ 7 * (w + 2) ^ 3 * (L_0 + 2) + (w + 2) ^ 3 * (L_0 + 2) :=
            Nat.add_le_add hW_le (by omega)
        _ = 8 * (w + 2) ^ 3 * (L_0 + 2) := by ring
    have hprod : w * w * (w + 1) * (W + 8) ≤ 8 * X := by
      calc w * w * (w + 1) * (W + 8)
          ≤ (w + 2) ^ 3 * (8 * (w + 2) ^ 3 * (L_0 + 2)) := Nat.mul_le_mul hww1 hW8
        _ = 8 * ((w + 2) ^ 6 * (L_0 + 2)) := by ring
        _ ≤ 8 * (B_w * (L_0 + 2)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hB_w6)
        _ ≤ 8 * X := Nat.mul_le_mul_left 8 hBL
    calc 16 * (W + 4 + w * w * (w + 1) * (W + 8))
        ≤ 16 * (7 * X + X + 8 * X) :=
          Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.add_le_add hW_X (by omega)) hprod)
      _ = 256 * X := by ring
  have hL'' : L_out ≤
      5 * (W + 2 + Lf * (W + Lf + 1)) +
      2 * (W + 2 + (w * w + 1) * (L_0 + 1) * (W + L_0 + 1)) +
      8 * (W + 4 + (W + 8)) +
      16 * (W + 4 + (w * w * (w + 1)) * (W + 8)) := hL'
  calc
    L_out + 2
        ≤ (80 * X + 32 * X + 120 * X + 256 * X) + X :=
          Nat.add_le_add (hL''.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3) hT4)) (by omega)
    _ = 489 * X := by ring
    _ ≤ 512 * X := Nat.mul_le_mul_right X (by decide)
    _ = 512 * (w + 2) ^ (2 * deg + 6) * (L_0 + 2) ^ 2 := by dsimp [X, B_w]; ring

/-- Unified strong induction proving BOTH the contracting length bound `< (scale + 2) ^ outExp`
and exact clean phase-1 depth-`≤ H₀` semantics for all three tags at every valid `(scale, aux)`. -/
theorem arithSystem_specAt (scale : ℕ) :
    ∀ (tag : Fin 3) (aux : ℕ), arithInv tag scale aux → SpecAt tag scale aux := by
  induction scale using Nat.strong_induction_on with
  | ind scale ih =>
    intro tag aux hinv
    by_cases hbase : scale < N₀
    · -- ======================== BASE CASES (`scale < N₀`) ========================
      have hspec := arithSystem.specOutput_base tag (aux := aux) (show scale < arithSystem.baseLimit from hbase)
      fin_cases tag
      · -- Tag 0 base case (`u < N₀`)
        dsimp [arithInv] at hinv; subst hinv
        have hlen := base_len_lt_outExp base0 (aux := 0) (by rw [D_base_deg_eq]; exact le_max_left _ _) (by omega) hbase
        dsimp only [SpecAt]; dsimp only at hspec; rw [hspec]
        have hb0 : arithSystem.base ⟨0, by decide⟩ = base0 := rfl
        rw [hb0]
        refine ⟨hlen, ?_⟩
        obtain ⟨pRaw, hRaw_read, hRaw_dep, hRaw_act⟩ :=
          emitCosetBankBase_read framedScaleQuery (headerInput scale 0) (framedScaleQuery_header scale 0 0)
        have hdep_le : depth pRaw ≤ D_base0 := by
          rw [hRaw_dep]
          have hclog : Nat.clog 2 (scale + 1) ≤ Nat.clog 2 (N₀ + 1) := Nat.clog_mono_right 2 (by omega)
          unfold D_base0
          have hm1 : 252 * scale * Nat.clog 2 (scale + 1) ≤ 252 * N₀ * Nat.clog 2 (N₀ + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 252 hbase.le) hclog
          have hm2 : 252 * Nat.clog 2 (scale + 1) ≤ 252 * Nat.clog 2 (N₀ + 1) :=
            Nat.mul_le_mul_left 252 hclog
          omega
        obtain ⟨W, fits, q, hq_read, hq_dep, hq_act⟩ :=
          MainUniform.compileToConstDepth_exact_accepted D_base0 pRaw hRaw_read hdep_le
        refine ⟨W, (cosetBankWidth_le_base scale).trans fits, q, ?_, hq_dep, ?_⟩
        · rw [base0, Transducer.comp_output]
          simpa only [Input.ofList_toList] using hq_read
        · rw [basis_cleanPrefix_zero fits, hq_act, hRaw_act, cleanPrefix_trans]
      · -- Tag 1 base case (`scale = scaleZT aux < N₀`)
        dsimp [arithInv] at hinv
        have haux_lt : aux < scale + 2 := by rw [hinv]; have := scaleZT_ge aux; omega
        have hlen := base_len_lt_outExp base1 (by rw [D_base_deg_eq]; exact (le_max_left _ _).trans (le_max_right _ _)) haux_lt hbase
        dsimp only [SpecAt]; dsimp only at hspec; rw [hspec]
        have hb1 : arithSystem.base ⟨1, by decide⟩ = base1 := rfl
        rw [hb1]
        refine ⟨hlen, ?_⟩
        have hRaw_read : read ((ShorOrdinaryZeroBodyEmit.emit framedAuxQuery).output
            (headerInput scale aux)).toList =
            some ⟨ShorOrdinaryZeroReadout.width aux, ShorOrdinaryZeroBody.program aux⟩ := by
          have hr := ShorOrdinaryZeroBodyEmit.emit_read framedAuxQuery (headerInput scale aux)
          rw [framedAuxQuery_header scale aux 0] at hr
          exact hr
        have hdep_le : depth (ShorOrdinaryZeroBody.program aux) ≤ D_base1 := by
          rw [ShorOrdinaryZeroBody.program_depth]
          unfold ShorOrdinaryZeroReadout.treeHeight
          have haux_le : aux ≤ N₀ := by rw [hinv] at hbase; have := scaleZT_ge aux; omega
          have hclog : Nat.clog 2 aux ≤ Nat.clog 2 N₀ := Nat.clog_mono_right 2 haux_le
          unfold D_base1; omega
        obtain ⟨W, fits, q, hq_read, hq_dep, hq_act⟩ :=
          MainUniform.compileToConstDepth_exact_accepted D_base1 _ hRaw_read hdep_le
        refine ⟨W, (shorOrdinaryZero_width_ge aux).trans fits, q, ?_, hq_dep, fun φ => ?_⟩
        · rw [base1, Transducer.comp_output]
          simpa only [Input.ofList_toList] using hq_read
        · rw [← cleanPrefix_trans (shorOrdinaryZero_width_ge aux) fits φ, hq_act,
            shorOrdinaryZero_cleanPrefix aux φ, cleanPrefix_trans]
      · -- Tag 2 base case (`scale = scaleAdd aux < N₀`)
        dsimp [arithInv] at hinv
        have haux_lt : aux < scale + 2 := by rw [hinv]; have := add_two_le_scaleAdd aux; omega
        have hlen := base_len_lt_outExp base2 (by rw [D_base_deg_eq]; exact (le_max_right _ _).trans (le_max_right _ _)) haux_lt hbase
        dsimp only [SpecAt]; dsimp only at hspec; rw [hspec]
        have hb2 : arithSystem.base ⟨2, by decide⟩ = base2 := rfl
        rw [hb2]
        refine ⟨hlen, ?_⟩
        have hRaw_read : read ((ShorCleanAdder.emitWidth.comp (blankLength framedAuxQuery)).output
            (headerInput scale aux)).toList =
            some ⟨ShorCleanAdder.flatWidth aux, ShorCleanAdder.flatProgram aux⟩ := by
          rw [Transducer.comp_output]
          have hlen_bl : ((blankLength framedAuxQuery).output (headerInput scale aux)).length = aux := by
            change framedAuxQuery.eval (headerInput scale aux) 0 = aux
            exact framedAuxQuery_header scale aux 0
          have hr := ShorCleanAdder.emitWidth_read ((blankLength framedAuxQuery).output (headerInput scale aux))
          rw [hlen_bl] at hr
          exact hr
        have hdep_le : depth (ShorCleanAdder.flatProgram aux) ≤ D_base2 := by
          rw [shorCleanAdder_flatProgram_depth]
          have haux_le : aux ≤ N₀ := by rw [hinv] at hbase; have := add_two_le_scaleAdd aux; omega
          unfold D_base2; omega
        obtain ⟨W, fits, q, hq_read, hq_dep, hq_act⟩ :=
          MainUniform.compileToConstDepth_exact_accepted D_base2 _ hRaw_read hdep_le
        refine ⟨W, (shorCleanAdder_flatWidth_ge aux).trans fits, q, ?_, hq_dep, fun φ => ?_⟩
        · rw [base2, Transducer.comp_output]
          simpa only [Input.ofList_toList] using hq_read
        · rw [← cleanPrefix_trans (shorCleanAdder_flatWidth_ge aux) fits φ, hq_act,
            shorCleanAdder_cleanPrefix aux φ, cleanPrefix_trans]
    · -- ======================== RECURSIVE STEP CASES (`N₀ ≤ scale`) ========================
      have hstep : arithSystem.baseLimit ≤ scale := Nat.le_of_not_lt hbase
      have hTag := arith_child_tag_lt tag scale aux hinv hstep
      have hScale := arith_child_scale_lt tag scale aux hinv hstep
      have hspec := arithSystem.specOutput_step tag hstep hTag hScale
      let ch : Fin 4 → Input := fun c =>
        arithSystem.specOutput
          ⟨(arithSystem.childTag tag c).eval (headerInput scale aux) 0, hTag c⟩
          ((arithSystem.childScale tag c).eval (headerInput scale aux) 0)
          ((arithSystem.childAux tag c).eval (headerInput scale aux) 0)
      let tf := framedInput scale aux ch
      have hch_spec (c : Fin 4) :=
        ih ((arithSystem.childScale tag c).eval (headerInput scale aux) 0) (hScale c)
          ⟨(arithSystem.childTag tag c).eval (headerInput scale aux) 0, hTag c⟩
          ((arithSystem.childAux tag c).eval (headerInput scale aux) 0)
          (arith_child_inv tag scale aux hinv hstep c)
      have hSpec_eq {t₁ t₂ : Fin 3} {s₁ s₂ a₁ a₂ : ℕ}
          (ht : t₁.val = t₂.val) (hs : s₁ = s₂) (ha : a₁ = a₂)
          (h : SpecAt t₁ s₁ a₁) : SpecAt t₂ s₂ a₂ := by
        have ht' : t₁ = t₂ := Fin.ext ht; subst ht'; subst hs; subst ha; exact h
      have hch_eq {c : Fin 4} {t' : Fin 3} {s' a' : ℕ}
          (ht : (arithSystem.childTag tag c).eval (headerInput scale aux) 0 = t'.val)
          (hs : (arithSystem.childScale tag c).eval (headerInput scale aux) 0 = s')
          (ha : (arithSystem.childAux tag c).eval (headerInput scale aux) 0 = a') :
          ch c = arithSystem.specOutput t' s' a' := by
        dsimp only [ch]
        have hfin : (⟨(arithSystem.childTag tag c).eval (headerInput scale aux) 0, hTag c⟩ : Fin 3) = t' := Fin.ext ht
        rw [hfin, hs, ha]
      fin_cases tag
      · -- ==================== TAG 0 STEP (`CosetBank(u)`, `u = scale ≥ N₀`) ====================
        dsimp [arithInv] at hinv; subst hinv
        let u := scale
        let K := Nat.clog 2 (u + 1)
        let b := bOf u
        let B := BOf u
        have hb_ge : 4 * F_eff + 1 ≤ b := bOf_ge_of_ge_N0 hstep
        have hb1 : 1 ≤ b := by omega
        have hu_le : u + 1 ≤ B ^ R_FIXED := succ_le_BOf_pow_R_FIXED hb1
        have hB2_pow : (B * B + 3) ^ (8 * F_eff) ≤ u + 2 := BOf_sq_pow_le hb_ge
        have hS_le : cosetBankOnlineBanks R_FIXED u B ≤ 8 * R_FIXED * (u + 2) ^ 4 :=
          cosetBankOnlineBanks_le hb1
        -- Unpack IH for all 4 children
        have hch0 : ch ⟨0, by decide⟩ = arithSystem.specOutput ⟨0, by decide⟩ (B * B - 1) 0 :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, subQ_eval, mulQ_eval, smallQuery_eval, twoPowQ_bOf_header]; rfl)
            (by simp [arithSystem, smallQuery_eval])
        have hch1 : ch ⟨1, by decide⟩ = arithSystem.specOutput ⟨1, by decide⟩ (scaleZT (2 * b)) (2 * b) :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
        have hch2 : ch ⟨2, by decide⟩ = arithSystem.specOutput ⟨2, by decide⟩ (scaleAdd (2 * b)) (2 * b) :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
        have hch3 : ch ⟨3, by decide⟩ = arithSystem.specOutput ⟨2, by decide⟩ (scaleAdd K) K :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedScaleQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedScaleQuery_header]; rfl)
        have hc0 : SpecAt ⟨0, by decide⟩ (B * B - 1) 0 :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, subQ_eval, mulQ_eval, smallQuery_eval, twoPowQ_bOf_header]; rfl)
            (by simp [arithSystem, smallQuery_eval]) (hch_spec ⟨0, by decide⟩)
        have hc1 : SpecAt ⟨1, by decide⟩ (scaleZT (2 * b)) (2 * b) :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl) (hch_spec ⟨1, by decide⟩)
        have hc2 : SpecAt ⟨2, by decide⟩ (scaleAdd (2 * b)) (2 * b) :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, mulQ_eval, divQ_eval, clog2SuccQ_eval,
              framedScaleQuery_header, smallQuery_eval]; rfl) (hch_spec ⟨2, by decide⟩)
        have hc3 : SpecAt ⟨2, by decide⟩ (scaleAdd K) K :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedScaleQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedScaleQuery_header]; rfl) (hch_spec ⟨3, by decide⟩)
        dsimp only [SpecAt] at hc0 hc1 hc2 hc3
        rw [← hch0] at hc0; rw [← hch1] at hc1; rw [← hch2] at hc2; rw [← hch3] at hc3
        obtain ⟨hL0, W0, fits0, p0, hp0_read, hp0_dep, hp0_act⟩ := hc0
        obtain ⟨hL1, W1, fits1, p1, hp1_read, hp1_dep, hp1_act⟩ := hc1
        obtain ⟨hL2, W2, fits2, p2, hp2_read, hp2_dep, hp2_act⟩ := hc2
        obtain ⟨hL3, W3, fits3, p3, hp3_read, hp3_dep, hp3_act⟩ := hc3
        -- 1. Evaluate `step0OnlineTransducer` on `repack0.output tf`
        let ch_on : Fin 3 → Input := ![ch ⟨1, by decide⟩, ch ⟨2, by decide⟩, ch ⟨3, by decide⟩]
        let tf_on := framedInput u 0 ch_on
        have hrepack0 : repack0.output tf = tf_on := by
          rw [repack0, repackFramed3_output]
          have h1 : (framedChildTransducer 1).output tf = ch ⟨1, by decide⟩ :=
            framedChildTransducer_output scale 0 ch ⟨1, by decide⟩
          have h2 : (framedChildTransducer 2).output tf = ch ⟨2, by decide⟩ :=
            framedChildTransducer_output scale 0 ch ⟨2, by decide⟩
          have h3 : (framedChildTransducer 3).output tf = ch ⟨3, by decide⟩ :=
            framedChildTransducer_output scale 0 ch ⟨3, by decide⟩
          rw [h1, h2, h3]
          simp only [tf, tf_on, ch_on, framedScaleQuery_eval, constQuery_eval]; rfl
        have hch_on0 : (framedChildTransducer 0).output tf_on = ch ⟨1, by decide⟩ := by
          change (framedChildTransducer (⟨0, by decide⟩ : Fin 3).val).output (framedInput u 0 ch_on) = _
          rw [framedChildTransducer_output]
          rfl
        have hch_on1 : (framedChildTransducer 1).output tf_on = ch ⟨2, by decide⟩ := by
          change (framedChildTransducer (⟨1, by decide⟩ : Fin 3).val).output (framedInput u 0 ch_on) = _
          rw [framedChildTransducer_output]
          rfl
        have hch_on2 : (framedChildTransducer 2).output tf_on = ch ⟨3, by decide⟩ := by
          change (framedChildTransducer (⟨2, by decide⟩ : Fin 3).val).output (framedInput u 0 ch_on) = _
          rw [framedChildTransducer_output]
          rfl
        have hOnRaw := emitCosetBankOnline_read R_FIXED framedScaleQuery
          (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))
          (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)))
          (framedChildTransducer 1) (framedChildTransducer 0) (framedChildTransducer 2)
          tf_on (by have := R_FIXED_ge; omega) hb1 rfl hu_le fits2 fits1 fits3 p2 p1 p3
          (framedScaleQuery_eval u 0 _ 0)
          (by simp only [tf_on, divQ_eval, clog2SuccQ_eval, framedScaleQuery_eval, smallQuery_eval]; rfl)
          (twoPowQ_bOf_framed u 0 _ 0)
          (by rw [hch_on1]; exact hp2_read) hp2_act
          (by rw [hch_on0]; exact hp1_read) hp1_act
          (by rw [hch_on2]; exact hp3_read) hp3_act
        obtain ⟨pOnRaw, hpOnRaw_read, hpOnRaw_dep, hpOnRaw_act⟩ := hOnRaw
        have hpOnRaw_dep_le : depth pOnRaw ≤ D_online0 := by
          rw [hpOnRaw_dep, D_online0_eq]
          have h1 : 128 * R_FIXED * depth p2 ≤ 128 * R_FIXED * H₀ := Nat.mul_le_mul_left _ hp2_dep
          have h2 : 16 * R_FIXED * depth p1 ≤ 16 * R_FIXED * H₀ := Nat.mul_le_mul_left _ hp1_dep
          have h3 : (4 * R_FIXED + 4) * depth p3 ≤ (4 * R_FIXED + 4) * H₀ := Nat.mul_le_mul_left _ hp3_dep
          exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _) _
        obtain ⟨W_on, fitsOn, pOn, hpOn_read, hpOn_dep, hpOn_act⟩ :=
          MainUniform.compileToConstDepth_exact_accepted D_online0 pOnRaw hpOnRaw_read hpOnRaw_dep_le
        have hpOn_read' : read ((step0OnlineTransducer.comp repack0).output tf).toList = some ⟨W_on, pOn⟩ := by
          rw [Transducer.comp_output, hrepack0, step0OnlineTransducer, Transducer.comp_output, onlineCompiler0]
          dsimp only [step0OnlineRaw]
          simpa only [Input.ofList_toList] using hpOn_read
        have hLon_lt : ((step0OnlineTransducer.comp repack0).output tf).length <
            (tf_on.length + 2) ^ D_0 := by
          rw [Transducer.comp_output, hrepack0]
          exact (step0OnlineTransducer.output_length_lt tf_on).trans_le
            (Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _)) step0Online_deg_le)
        -- 2. Wrap with `wrapCatalyticBanks` (`step0Raw`)
        let S_tot := cosetBankOnlineBanks R_FIXED u B
        have hlog_on : cosetBankWidth u + S_tot * cosetBankWidth (B * B - 1) ≤ W_on :=
          (cosetBankOnlineLogical_le_width R_FIXED u b B W2 W1 W3).trans fitsOn
        have hch0_tf : (framedChildTransducer 0).output tf = ch ⟨0, by decide⟩ :=
          framedChildTransducer_output scale 0 ch ⟨0, by decide⟩
        obtain ⟨pRaw, hpRaw_read, hpRaw_dep, hpRaw_len, hpRaw_act⟩ :=
          wrapCatalyticBanks_read
            (subQ (mulQ (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)))
              (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)))) (smallQuery 1))
            (mulQ (clog2SuccQ framedScaleQuery)
              (mulQ (powQ (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix))) (R_FIXED - 1))
                (mulQ (smallQuery R_FIXED) (mulQ (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)))
                  (twoPowQ (divQ (clog2SuccQ framedScaleQuery) (smallQuery C_radix)))))))
            (mulQ (mulQ (clog2SuccQ framedScaleQuery) (addQ framedScaleQuery (smallQuery 1)))
              (clog2SuccQ framedScaleQuery))
            (framedChildTransducer 0) (step0OnlineTransducer.comp repack0) tf
            fits0 hlog_on p0 pOn
            (by simp only [tf, subQ_eval, mulQ_eval, smallQuery_eval, twoPowQ_bOf_framed]; rfl)
            (by simp only [tf, mulQ_eval, clog2SuccQ_eval, powQ_eval, smallQuery_eval,
                  framedScaleQuery_eval, twoPowQ_bOf_framed]; rfl)
            (by simp only [tf, mulQ_eval, addQ_eval, clog2SuccQ_eval, framedScaleQuery_eval,
                  smallQuery_eval]; rfl)
            (by rw [hch0_tf]; exact hp0_read) hp0_act hpOn_read'
        have hpRaw_read' : read (step0Raw.output tf).toList = some ⟨_, pRaw⟩ := by
          dsimp only [step0Raw]; exact hpRaw_read
        -- 3. Compile `step0Raw` via `MainUniform.compileStep`
        have hpRaw_dep_cap : depth pRaw ≤ MainUniform.stepDepthCap := by
          rw [hpRaw_dep]; unfold MainUniform.stepDepthCap
          have h1 : depth p0 ≤ MainUniform.uniformDepthBound := hp0_dep
          have h2 : depth pOn ≤ MainUniform.uniformDepthBound := hpOn_dep
          generalize MainUniform.uniformDepthBound = Hv at h1 h2 ⊢
          omega
        obtain ⟨W_fin, fitsFin, qFin, hqFin_read, hqFin_dep, _, hqFin_act⟩ :=
          MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read' hpRaw_dep_cap
        -- 4. Length bound `< (u + 2) ^ outExp`!
        have hlen_step0 : (step0.output tf).length < (u + 2) ^ outExp := by
          have hcomp_lt : (step0.output tf).length < ((step0Raw.output tf).length + 2) ^ D_cs := by
            rw [step0, Transducer.comp_output]
            exact (MainUniform.compileStep.output_length_lt (step0Raw.output tf)).trans_le
              (Nat.pow_le_pow_right (by omega) compileStep_deg_le)
          let L_on := ((step0OnlineTransducer.comp repack0).output tf).length
          let L_0 := (ch ⟨0, by decide⟩).length
          have hWon_lt : W_on < L_on := read_width_lt_length _ pOn hpOn_read'
          have hW0_lt : W0 < L_0 := by
            have := read_width_lt_length (framedChildTransducer 0) p0 (by rw [hch0_tf]; exact hp0_read)
            rwa [hch0_tf] at this
          have hWtot_le : W_on + S_tot * (W0 - cosetBankWidth (B * B - 1)) ≤ L_on + S_tot * L_0 :=
            Nat.add_le_add hWon_lt.le (Nat.mul_le_mul_left S_tot ((Nat.sub_le _ _).trans hW0_lt.le))
          have hRaw_quad : (step0Raw.output tf).length + 2 ≤
              512 * (S_tot + 1) ^ 2 * (L_on + L_0 + 2) ^ 2 := by
            have hL' := hpRaw_len
            rw [hch0_tf] at hL'
            exact wrapCatalyticBanks_len_quad hWtot_le hL'
          -- Bound `L_0 + 2` and `L_on`
          let U := u + 2
          have hU2 : 2 ≤ U := by omega
          have hS1 : S_tot + 1 ≤ 9 * R_FIXED * U ^ 4 := by
            have hR1 : 1 ≤ R_FIXED := by have := R_FIXED_ge; omega
            have hU4 : 1 ≤ U ^ 4 := Nat.one_le_pow 4 U (by omega)
            have h1 : 1 ≤ R_FIXED * U ^ 4 := Nat.mul_le_mul hR1 hU4
            have hS' : S_tot ≤ 8 * R_FIXED * U ^ 4 := hS_le
            have h9 : 8 * R_FIXED * U ^ 4 + 1 ≤ 9 * R_FIXED * U ^ 4 := by linarith
            exact (Nat.add_le_add_right hS' 1).trans h9
          have hL0_pow : (L_0 + 2) ^ (2 * D_cs) ≤ 3 ^ (2 * D_cs) * U ^ M_exp := by
            have hB2_1 : 1 ≤ (B * B - 1 + 2) ^ outExp := Nat.one_le_pow _ _ (by omega)
            have hL0_3 : L_0 + 2 ≤ 3 * (B * B - 1 + 2) ^ outExp := by omega
            have hmul_exp : (B * B - 1 + 2) ^ (outExp * (2 * D_cs)) ≤ U ^ M_exp := by
              have h1 : B * B - 1 + 2 ≤ B * B + 3 := by omega
              have h2 : 8 * D_cs ≤ 8 * F_eff := by unfold F_eff; omega
              have h3 : (B * B + 3) ^ (8 * D_cs) ≤ U :=
                (Nat.pow_le_pow_right (by omega) h2).trans hB2_pow
              calc
                (B * B - 1 + 2) ^ (outExp * (2 * D_cs))
                    ≤ (B * B + 3) ^ ((8 * D_cs) * M_exp) := by
                      rw [show outExp * (2 * D_cs) = (8 * D_cs) * M_exp by rw [outExp_eq]; ring]
                      exact Nat.pow_le_pow_left h1 _
                _ = ((B * B + 3) ^ (8 * D_cs)) ^ M_exp := pow_mul _ _ _
                _ ≤ U ^ M_exp := Nat.pow_le_pow_left h3 M_exp
            calc
              (L_0 + 2) ^ (2 * D_cs)
                  ≤ (3 * (B * B - 1 + 2) ^ outExp) ^ (2 * D_cs) := Nat.pow_le_pow_left hL0_3 _
              _ = 3 ^ (2 * D_cs) * (B * B - 1 + 2) ^ (outExp * (2 * D_cs)) := by rw [mul_pow, ← pow_mul]
              _ ≤ 3 ^ (2 * D_cs) * U ^ M_exp := Nat.mul_le_mul_left _ hmul_exp
          have hLon_pow : L_on ^ (2 * D_cs) ≤ 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) := by
            have hK1 : scaleZT (2 * b) + 2 ≤ scaleAdd K + 2 := by
              have h2b : 2 * b ≤ K := two_mul_bOf_le_clog u
              have h1 : scaleZT (2 * b) ≤ scaleZT K := Nat.pow_le_pow_left (by omega) _
              have h2 := scaleZT_le_scaleAdd K
              omega
            have hK2 : scaleAdd (2 * b) + 2 ≤ scaleAdd K + 2 := by
              have h2b : 2 * b ≤ K := two_mul_bOf_le_clog u
              have h1 : scaleZT (2 * b + 1) ≤ scaleZT (K + 1) := Nat.pow_le_pow_left (by omega) _
              exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) 2
            let P := (scaleAdd K + 2) ^ outExp
            have hL1' : (ch ⟨1, by decide⟩).length < P :=
              hL1.trans_le (Nat.pow_le_pow_left hK1 outExp)
            have hL2' : (ch ⟨2, by decide⟩).length < P :=
              hL2.trans_le (Nat.pow_le_pow_left hK2 outExp)
            have htf_le : tf_on.length + 2 ≤ 10 * max U P := by
              rw [framedInput_length_three]
              have hUmax : U ≤ max U P := le_max_left U P
              have hPmax : P ≤ max U P := le_max_right U P
              omega
            have hP_dom : P ^ (2 * D_0 * D_cs) ≤ U ^ M_exp := by
              have hE0 : (8 * D_0 * D_cs) * E_add ≤ E_dom := by rw [E_dom_eq]; exact le_max_left _ _
              have hdom := scaleAdd_clog_pow_le_of_ge_N0 hstep le_rfl hE0
              calc
                P ^ (2 * D_0 * D_cs) = (scaleAdd K + 2) ^ ((8 * D_0 * D_cs) * M_exp) := by
                  dsimp [P]; rw [← pow_mul, show outExp * (2 * D_0 * D_cs) = (8 * D_0 * D_cs) * M_exp by rw [outExp_eq]; ring]
                _ = ((scaleAdd K + 2) ^ (8 * D_0 * D_cs)) ^ M_exp := pow_mul _ _ _
                _ ≤ U ^ M_exp := Nat.pow_le_pow_left hdom M_exp
            have hmax_pow : (max U P) ^ (2 * D_0 * D_cs) ≤ U ^ (2 * D_0 * D_cs + M_exp) := by
              rcases le_total U P with hUP | hPU
              · rw [max_eq_right hUP]
                exact hP_dom.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left M_exp _))
              · rw [max_eq_left hPU]
                exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ M_exp)
            calc
              L_on ^ (2 * D_cs)
                  ≤ ((tf_on.length + 2) ^ D_0) ^ (2 * D_cs) := Nat.pow_le_pow_left hLon_lt.le _
              _ = (tf_on.length + 2) ^ (2 * D_0 * D_cs) := by rw [← pow_mul, show D_0 * (2 * D_cs) = 2 * D_0 * D_cs by ring]
              _ ≤ (10 * max U P) ^ (2 * D_0 * D_cs) := Nat.pow_le_pow_left htf_le _
              _ = 10 ^ (2 * D_0 * D_cs) * (max U P) ^ (2 * D_0 * D_cs) := mul_pow _ _ _
              _ ≤ 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) := Nat.mul_le_mul_left _ hmax_pow
          have hsum_pow : (L_on + L_0 + 2) ^ (2 * D_cs) ≤
              2 ^ (2 * D_cs) * 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) := by
            have hle : L_on + L_0 + 2 ≤ 2 * max L_on (L_0 + 2) := by omega
            have h3_le : 3 ^ (2 * D_cs) ≤ 10 ^ (2 * D_0 * D_cs) :=
              (Nat.pow_le_pow_left (by decide : 3 ≤ 10) _).trans
                (Nat.pow_le_pow_right (by decide)
                  (calc 2 * D_cs = 2 * 1 * D_cs := by ring
                    _ ≤ 2 * D_0 * D_cs := Nat.mul_le_mul_right D_cs (Nat.mul_le_mul_left 2 D_0_pos)))
            have hL0_pow' : (L_0 + 2) ^ (2 * D_cs) ≤ 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) :=
              hL0_pow.trans (Nat.mul_le_mul h3_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left M_exp _)))
            have hmax_le : (max L_on (L_0 + 2)) ^ (2 * D_cs) ≤
                10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) := by
              rcases le_total L_on (L_0 + 2) with hle' | hle'
              · rw [max_eq_right hle']; exact hL0_pow'
              · rw [max_eq_left hle']; exact hLon_pow
            calc
              (L_on + L_0 + 2) ^ (2 * D_cs)
                  ≤ (2 * max L_on (L_0 + 2)) ^ (2 * D_cs) := Nat.pow_le_pow_left hle _
              _ = 2 ^ (2 * D_cs) * (max L_on (L_0 + 2)) ^ (2 * D_cs) := mul_pow _ _ _
              _ ≤ 2 ^ (2 * D_cs) * (10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp)) :=
                Nat.mul_le_mul_left _ hmax_le
              _ = 2 ^ (2 * D_cs) * 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp) := by ring
          have htot : ((step0Raw.output tf).length + 2) ^ D_cs ≤ U ^ outExp := by
            have hC_pow : C_0_const ≤ U ^ Nat.clog 2 C_0_const :=
              (Nat.le_pow_clog (by decide) C_0_const).trans (Nat.pow_le_pow_left hU2 _)
            have hexp_le : Nat.clog 2 C_0_const + 8 * D_cs + 2 * D_0 * D_cs + M_exp ≤ outExp :=
              add_M_exp_le_outExp step0_deg_le_M_exp
            calc
              ((step0Raw.output tf).length + 2) ^ D_cs
                  ≤ (512 * (S_tot + 1) ^ 2 * (L_on + L_0 + 2) ^ 2) ^ D_cs := Nat.pow_le_pow_left hRaw_quad _
              _ ≤ (512 * (9 * R_FIXED * U ^ 4) ^ 2 * (L_on + L_0 + 2) ^ 2) ^ D_cs :=
                Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hS1 2))) _
              _ = (512 * (9 * R_FIXED) ^ 2) ^ D_cs * U ^ (8 * D_cs) * (L_on + L_0 + 2) ^ (2 * D_cs) := by
                rw [mul_pow, mul_pow (9 * R_FIXED) (U ^ 4) 2, ← mul_assoc 512 ((9 * R_FIXED) ^ 2),
                  mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 4 * (2 * D_cs) = 8 * D_cs by ring]
              _ ≤ (512 * (9 * R_FIXED) ^ 2) ^ D_cs * U ^ (8 * D_cs) *
                    (2 ^ (2 * D_cs) * 10 ^ (2 * D_0 * D_cs) * U ^ (2 * D_0 * D_cs + M_exp)) :=
                Nat.mul_le_mul_left _ hsum_pow
              _ = C_0_const * U ^ (8 * D_cs + 2 * D_0 * D_cs + M_exp) := by
                rw [C_0_const_eq, Nat.add_assoc (8 * D_cs) (2 * D_0 * D_cs) M_exp, pow_add]; ring
              _ ≤ U ^ Nat.clog 2 C_0_const * U ^ (8 * D_cs + 2 * D_0 * D_cs + M_exp) :=
                Nat.mul_le_mul_right _ hC_pow
              _ = U ^ (Nat.clog 2 C_0_const + 8 * D_cs + 2 * D_0 * D_cs + M_exp) := by
                rw [← pow_add, ← Nat.add_assoc, ← Nat.add_assoc]
              _ ≤ U ^ outExp := Nat.pow_le_pow_right (by omega) hexp_le
          exact lt_of_lt_of_le hcomp_lt htot
        -- 5. Assemble SpecAt for Tag 0
        have hspec_tf : arithSystem.specOutput ⟨0, by decide⟩ scale 0 = step0.output tf := hspec
        dsimp only [SpecAt]; rw [hspec_tf]
        refine ⟨hlen_step0, W_fin, (show cosetBankWidth u ≤ W_on + S_tot * (W0 - cosetBankWidth (B * B - 1)) by omega).trans fitsFin,
          qFin, ?_, hqFin_dep, ?_⟩
        · rw [step0, Transducer.comp_output]
          simpa only [Transducer.compute, Input.ofList_toList] using hqFin_read
        · have hOn_cat : run pOn (catalyticInputKet (B * B - 1) S_tot (cosetBankWidth u) W_on hlog_on (basis fun _ => false)) =
              catalyticInputKet (B * B - 1) S_tot (cosetBankWidth u) W_on hlog_on (cosetBankKet u) := by
            dsimp only [S_tot, B, BOf]
            rw [← catalyticInputKet_cleanPrefix (cosetBankOnlineLogical_le_width R_FIXED u b (2 ^ b) W2 W1 W3) fitsOn,
              hpOn_act, hpOnRaw_act, catalyticInputKet_cleanPrefix]
          have hRaw_ket := hpRaw_act (basis fun _ => false) (cosetBankKet u) hOn_cat
          rw [basis_cleanPrefix_zero fitsFin, hqFin_act,
            basis_cleanPrefix_zero (show cosetBankWidth u ≤ W_on + S_tot * (W0 - cosetBankWidth (B * B - 1)) by omega),
            hRaw_ket, cleanPrefix_trans]
      · -- ==================== TAG 1 STEP (`ZT(m)`, `scale = scaleZT m ≥ N₀`) ====================
        dsimp [arithInv] at hinv
        let m := aux
        let K := Nat.clog 2 (m + 1)
        have hm_le_s : m ≤ scale := by rw [hinv]; have := scaleZT_ge aux; dsimp only [m]; omega
        have hK_le : K ≤ Nat.clog 2 (scale + 1) := Nat.clog_mono_right 2 (by omega)
        -- Unpack IH for children 0, 1, 2
        have hch0 : ch ⟨0, by decide⟩ = arithSystem.specOutput ⟨0, by decide⟩ m 0 :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, framedAuxQuery_header]; rfl)
            (by simp [arithSystem, smallQuery_eval])
        have hch1 : ch ⟨1, by decide⟩ = arithSystem.specOutput ⟨1, by decide⟩ (scaleZT K) K :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
        have hch2 : ch ⟨2, by decide⟩ = arithSystem.specOutput ⟨2, by decide⟩ (scaleAdd K) K :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
        have hc0 : SpecAt ⟨0, by decide⟩ m 0 :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, framedAuxQuery_header]; rfl)
            (by simp [arithSystem, smallQuery_eval]) (hch_spec ⟨0, by decide⟩)
        have hc1 : SpecAt ⟨1, by decide⟩ (scaleZT K) K :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedAuxQuery_header]; rfl) (hch_spec ⟨1, by decide⟩)
        have hc2 : SpecAt ⟨2, by decide⟩ (scaleAdd K) K :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleAddQ_eval, clog2SuccQ_eval, framedAuxQuery_header]; rfl)
            (by simp only [arithSystem, clog2SuccQ_eval, framedAuxQuery_header]; rfl) (hch_spec ⟨2, by decide⟩)
        dsimp only [SpecAt] at hc0 hc1 hc2
        rw [← hch0] at hc0; rw [← hch1] at hc1; rw [← hch2] at hc2
        obtain ⟨hL0, W0, fits0, p0, hp0_read, hp0_dep, hp0_act⟩ := hc0
        obtain ⟨hL1, W1, fits1, p1, hp1_read, hp1_dep, hp1_act⟩ := hc1
        obtain ⟨hL2, W2, fits2, p2, hp2_read, hp2_dep, hp2_act⟩ := hc2
        -- 1. Evaluate `step1OnlineTransducer` on `repack1.output tf`
        let ch_on : Fin 2 → Input := ![ch ⟨1, by decide⟩, ch ⟨2, by decide⟩]
        let tf_on := framedInput m 0 ch_on
        have hrepack1 : repack1.output tf = tf_on := by
          rw [repack1, repackFramed2_output]
          have h1 : (framedChildTransducer 1).output tf = ch ⟨1, by decide⟩ :=
            framedChildTransducer_output scale aux ch ⟨1, by decide⟩
          have h2 : (framedChildTransducer 2).output tf = ch ⟨2, by decide⟩ :=
            framedChildTransducer_output scale aux ch ⟨2, by decide⟩
          rw [h1, h2]
          simp only [tf, tf_on, ch_on, framedAuxQuery_eval, constQuery_eval]; rfl
        have hch_on0 : (framedChildTransducer 0).output tf_on = ch ⟨1, by decide⟩ := by
          change (framedChildTransducer (⟨0, by decide⟩ : Fin 2).val).output (framedInput m 0 ch_on) = _
          rw [framedChildTransducer_output]; rfl
        have hch_on1 : (framedChildTransducer 1).output tf_on = ch ⟨2, by decide⟩ := by
          change (framedChildTransducer (⟨1, by decide⟩ : Fin 2).val).output (framedInput m 0 ch_on) = _
          rw [framedChildTransducer_output]; rfl
        have hch0_tf : (framedChildTransducer 0).output tf = ch ⟨0, by decide⟩ :=
          framedChildTransducer_output scale aux ch ⟨0, by decide⟩
        obtain ⟨pOn, hpOn_read, hpOn_dep, _, hpOn_act⟩ :=
          emitWeightTestBatchOnline_read framedScaleQuery (smallQuery 1) (fun _ => smallQuery 0)
            (framedChildTransducer 1) (framedChildTransducer 0) tf_on
            fits2 fits1 p2 p1 (fun _ => 0)
            (framedScaleQuery_eval m 0 _ 0) (smallQuery_eval 1 _ 0)
            (fun _ _ _ => smallQuery_eval 0 _ _) (fun _ _ => Nat.zero_le m)
            (by rw [hch_on1]; exact hp2_read) hp2_act
            (by rw [hch_on0]; exact hp1_read) hp1_act
        let W_on := weightBatchWidth m 1 W2 W1
        have hpOn_read' : read ((step1OnlineTransducer.comp repack1).output tf).toList = some ⟨W_on, pOn⟩ := by
          rw [Transducer.comp_output, hrepack1]; dsimp only [step1OnlineTransducer]; exact hpOn_read
        have hLon_lt : ((step1OnlineTransducer.comp repack1).output tf).length <
            (tf_on.length + 2) ^ D_1 := by
          rw [Transducer.comp_output, hrepack1]
          exact (step1OnlineTransducer.output_length_lt tf_on).trans_le
            (Nat.pow_le_pow_right (by omega) step1Online_deg_le)
        -- 2. Wrap with `wrapCatalyticBanks` (`step1Raw`)
        have hlog_on : m + 1 + 1 * cosetBankWidth m ≤ W_on :=
          weightBatchLogical_le_width m 1 W2 W1
        obtain ⟨pRaw, hpRaw_read, hpRaw_dep, hpRaw_len, hpRaw_act⟩ :=
          wrapCatalyticBanks_read framedAuxQuery (smallQuery 1) (addQ framedAuxQuery (smallQuery 1))
            (framedChildTransducer 0) (step1OnlineTransducer.comp repack1) tf
            fits0 hlog_on p0 pOn
            (framedAuxQuery_eval scale m _ 0) (smallQuery_eval 1 _ 0)
            (by simp only [tf, addQ_eval, framedAuxQuery_eval, smallQuery_eval]; rfl)
            (by rw [hch0_tf]; exact hp0_read) hp0_act hpOn_read'
        have hpRaw_read' : read (step1Raw.output tf).toList = some ⟨_, pRaw⟩ := by
          dsimp only [step1Raw]; exact hpRaw_read
        -- 3. Compile `step1Raw` via `MainUniform.compileStep`
        have hpRaw_dep_cap : depth pRaw ≤ MainUniform.stepDepthCap := by
          rw [hpRaw_dep, hpOn_dep]; unfold MainUniform.stepDepthCap H₀ at *; omega
        obtain ⟨W_fin, fitsFin, qFin, hqFin_read, hqFin_dep, _, hqFin_act⟩ :=
          MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read' hpRaw_dep_cap
        -- 4. Length bound `< (scale + 2) ^ outExp`!
        have hlen_step1 : (step1.output tf).length < (scale + 2) ^ outExp := by
          have hcomp_lt : (step1.output tf).length < ((step1Raw.output tf).length + 2) ^ D_cs := by
            rw [step1, Transducer.comp_output]
            exact (MainUniform.compileStep.output_length_lt (step1Raw.output tf)).trans_le
              (Nat.pow_le_pow_right (by omega) compileStep_deg_le)
          let L_on := ((step1OnlineTransducer.comp repack1).output tf).length
          let L_0 := (ch ⟨0, by decide⟩).length
          have hWon_lt : W_on < L_on := read_width_lt_length _ pOn hpOn_read'
          have hW0_lt : W0 < L_0 := by
            have := read_width_lt_length (framedChildTransducer 0) p0 (by rw [hch0_tf]; exact hp0_read)
            rwa [hch0_tf] at this
          have hWtot_le : W_on + 1 * (W0 - cosetBankWidth m) ≤ L_on + 1 * L_0 :=
            Nat.add_le_add hWon_lt.le (Nat.mul_le_mul_left 1 ((Nat.sub_le _ _).trans hW0_lt.le))
          have hRaw_quad : (step1Raw.output tf).length + 2 ≤ 2048 * (L_on + L_0 + 2) ^ 2 := by
            have hL' := hpRaw_len
            rw [hch0_tf] at hL'
            have hq := wrapCatalyticBanks_len_quad hWtot_le hL'
            dsimp only [step1Raw]
            simpa only [show 512 * (1 + 1) ^ 2 = 2048 by decide] using hq
          let U := scale + 2
          have hU2 : 2 ≤ U := by omega
          have hL0_pow : (L_0 + 2) ^ (2 * D_cs) ≤ 3 ^ (2 * D_cs) * U ^ M_exp := by
            have hm1 : 1 ≤ (m + 2) ^ outExp := Nat.one_le_pow _ _ (by omega)
            have hL0_3 : L_0 + 2 ≤ 3 * (m + 2) ^ outExp := by omega
            have hmul_exp : (m + 2) ^ (outExp * (2 * D_cs)) ≤ U ^ M_exp := by
              have h2F : 8 * D_cs ≤ 2 * F_eff := by unfold F_eff; omega
              have hsc : (m + 2) ^ (8 * D_cs) ≤ U := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ m + 2) h2F
                change (m + 2) ^ (8 * D_cs) ≤ scaleZT m at this
                rw [← hinv] at this; omega
              calc
                (m + 2) ^ (outExp * (2 * D_cs))
                    = ((m + 2) ^ (8 * D_cs)) ^ M_exp := by
                      rw [← pow_mul, show outExp * (2 * D_cs) = (8 * D_cs) * M_exp by rw [outExp_eq]; ring]
                _ ≤ U ^ M_exp := Nat.pow_le_pow_left hsc M_exp
            calc
              (L_0 + 2) ^ (2 * D_cs)
                  ≤ (3 * (m + 2) ^ outExp) ^ (2 * D_cs) := Nat.pow_le_pow_left hL0_3 _
              _ = 3 ^ (2 * D_cs) * (m + 2) ^ (outExp * (2 * D_cs)) := by rw [mul_pow, ← pow_mul]
              _ ≤ 3 ^ (2 * D_cs) * U ^ M_exp := Nat.mul_le_mul_left _ hmul_exp
          have hLon_pow : L_on ^ (2 * D_cs) ≤ 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) := by
            let P := (scaleAdd K + 2) ^ outExp
            have hL1' : (ch ⟨1, by decide⟩).length < P :=
              hL1.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right (scaleZT_le_scaleAdd K) 2) outExp)
            have htf_le : tf_on.length + 2 ≤ 10 * max U P := by
              rw [framedInput_length_two]
              have hUmax : U ≤ max U P := le_max_left U P
              have hPmax : P ≤ max U P := le_max_right U P
              omega
            have hP_dom : P ^ (2 * D_1 * D_cs) ≤ U ^ M_exp := by
              have hE1 : (8 * D_1 * D_cs) * E_add ≤ E_dom := by
                rw [E_dom_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
              have hdom := scaleAdd_clog_pow_le_of_ge_N0 hstep hK_le hE1
              calc
                P ^ (2 * D_1 * D_cs) = (scaleAdd K + 2) ^ ((8 * D_1 * D_cs) * M_exp) := by
                  dsimp [P]; rw [← pow_mul, show outExp * (2 * D_1 * D_cs) = (8 * D_1 * D_cs) * M_exp by rw [outExp_eq]; ring]
                _ = ((scaleAdd K + 2) ^ (8 * D_1 * D_cs)) ^ M_exp := pow_mul _ _ _
                _ ≤ U ^ M_exp := Nat.pow_le_pow_left hdom M_exp
            have hmax_pow : (max U P) ^ (2 * D_1 * D_cs) ≤ U ^ (2 * D_1 * D_cs + M_exp) := by
              rcases le_total U P with hUP | hPU
              · rw [max_eq_right hUP]
                exact hP_dom.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left M_exp _))
              · rw [max_eq_left hPU]
                exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ M_exp)
            calc
              L_on ^ (2 * D_cs)
                  ≤ ((tf_on.length + 2) ^ D_1) ^ (2 * D_cs) := Nat.pow_le_pow_left hLon_lt.le _
              _ = (tf_on.length + 2) ^ (2 * D_1 * D_cs) := by rw [← pow_mul, show D_1 * (2 * D_cs) = 2 * D_1 * D_cs by ring]
              _ ≤ (10 * max U P) ^ (2 * D_1 * D_cs) := Nat.pow_le_pow_left htf_le _
              _ = 10 ^ (2 * D_1 * D_cs) * (max U P) ^ (2 * D_1 * D_cs) := mul_pow _ _ _
              _ ≤ 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) := Nat.mul_le_mul_left _ hmax_pow
          have hsum_pow : (L_on + L_0 + 2) ^ (2 * D_cs) ≤
              2 ^ (2 * D_cs) * 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) := by
            have hle : L_on + L_0 + 2 ≤ 2 * max L_on (L_0 + 2) := by omega
            have h3_le : 3 ^ (2 * D_cs) ≤ 10 ^ (2 * D_1 * D_cs) :=
              (Nat.pow_le_pow_left (by decide : 3 ≤ 10) _).trans
                (Nat.pow_le_pow_right (by decide)
                  (calc 2 * D_cs = 2 * 1 * D_cs := by ring
                    _ ≤ 2 * D_1 * D_cs := Nat.mul_le_mul_right D_cs (Nat.mul_le_mul_left 2 D_1_pos)))
            have hL0_pow' : (L_0 + 2) ^ (2 * D_cs) ≤ 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) :=
              hL0_pow.trans (Nat.mul_le_mul h3_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left M_exp _)))
            have hmax_le : (max L_on (L_0 + 2)) ^ (2 * D_cs) ≤
                10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) := by
              rcases le_total L_on (L_0 + 2) with hle' | hle'
              · rw [max_eq_right hle']; exact hL0_pow'
              · rw [max_eq_left hle']; exact hLon_pow
            calc
              (L_on + L_0 + 2) ^ (2 * D_cs)
                  ≤ (2 * max L_on (L_0 + 2)) ^ (2 * D_cs) := Nat.pow_le_pow_left hle _
              _ = 2 ^ (2 * D_cs) * (max L_on (L_0 + 2)) ^ (2 * D_cs) := mul_pow _ _ _
              _ ≤ 2 ^ (2 * D_cs) * (10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp)) :=
                Nat.mul_le_mul_left _ hmax_le
              _ = 2 ^ (2 * D_cs) * 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp) := by ring
          have htot : ((step1Raw.output tf).length + 2) ^ D_cs ≤ U ^ outExp := by
            have hC_pow : C_1_const ≤ U ^ Nat.clog 2 C_1_const :=
              (Nat.le_pow_clog (by decide) C_1_const).trans (Nat.pow_le_pow_left hU2 _)
            have hexp_le : Nat.clog 2 C_1_const + 2 * D_1 * D_cs + M_exp ≤ outExp :=
              add_M_exp_le_outExp step1_deg_le_M_exp
            calc
              ((step1Raw.output tf).length + 2) ^ D_cs
                  ≤ (2048 * (L_on + L_0 + 2) ^ 2) ^ D_cs := Nat.pow_le_pow_left hRaw_quad _
              _ = 2048 ^ D_cs * (L_on + L_0 + 2) ^ (2 * D_cs) := by rw [mul_pow, ← pow_mul]
              _ ≤ 2048 ^ D_cs * (2 ^ (2 * D_cs) * 10 ^ (2 * D_1 * D_cs) * U ^ (2 * D_1 * D_cs + M_exp)) :=
                Nat.mul_le_mul_left _ hsum_pow
              _ = C_1_const * U ^ (2 * D_1 * D_cs + M_exp) := by rw [C_1_const_eq]; ring
              _ ≤ U ^ Nat.clog 2 C_1_const * U ^ (2 * D_1 * D_cs + M_exp) := Nat.mul_le_mul_right _ hC_pow
              _ = U ^ (Nat.clog 2 C_1_const + 2 * D_1 * D_cs + M_exp) := by
                rw [← pow_add, ← Nat.add_assoc]
              _ ≤ U ^ outExp := Nat.pow_le_pow_right (by omega) hexp_le
          exact lt_of_lt_of_le hcomp_lt htot
        -- 5. Assemble SpecAt for Tag 1
        have hspec_tf : arithSystem.specOutput ⟨1, by decide⟩ scale aux = step1.output tf := hspec
        dsimp only [SpecAt]; rw [hspec_tf]
        refine ⟨hlen_step1, W_fin, (show m + 1 ≤ W_on + 1 * (W0 - cosetBankWidth m) by omega).trans fitsFin,
          qFin, ?_, hqFin_dep, fun φ => ?_⟩
        · rw [step1, Transducer.comp_output]
          simpa only [Transducer.compute, Input.ofList_toList] using hqFin_read
        · have hOn_cat : run pOn (catalyticInputKet m 1 (m + 1) W_on hlog_on φ) =
              catalyticInputKet m 1 (m + 1) W_on hlog_on (φ ∘ zeroTestWord m) := by
            rw [catalyticInputKet_eq_weightBatchInputKet hlog_on φ,
              hpOn_act (relabel finSumFinEquiv.symm φ),
              ← weightBatchXor_zero_eq_zeroTestWord m φ,
              ← catalyticInputKet_eq_weightBatchInputKet hlog_on (φ ∘ zeroTestWord m)]
          have hRaw_ket := hpRaw_act φ (φ ∘ zeroTestWord m) hOn_cat
          rw [← cleanPrefix_trans (show m + 1 ≤ W_on + 1 * (W0 - cosetBankWidth m) by omega) fitsFin φ,
            hqFin_act, hRaw_ket, cleanPrefix_trans]
      · -- ==================== TAG 2 STEP (`Add(w)`, `scale = scaleAdd w ≥ N₀`) ====================
        dsimp [arithInv] at hinv
        let w := aux
        have hch0 : ch ⟨0, by decide⟩ = arithSystem.specOutput ⟨1, by decide⟩ (scaleZT (w + 1)) (w + 1) :=
          hch_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, addQ_eval, framedAuxQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, addQ_eval, framedAuxQuery_header, smallQuery_eval]; rfl)
        have hc0 : SpecAt ⟨1, by decide⟩ (scaleZT (w + 1)) (w + 1) :=
          hSpec_eq (by simp [arithSystem, smallQuery_eval])
            (by simp only [arithSystem, scaleZTQ_eval, addQ_eval, framedAuxQuery_header, smallQuery_eval]; rfl)
            (by simp only [arithSystem, addQ_eval, framedAuxQuery_header, smallQuery_eval]; rfl)
            (hch_spec ⟨0, by decide⟩)
        dsimp only [SpecAt] at hc0
        rw [← hch0] at hc0
        obtain ⟨hL0, W_zt, fitsZT, pZT, hpZT_read, hpZT_dep, hpZT_act⟩ := hc0
        -- 1. Evaluate `step2Raw = emitCarryLookaheadFromZT`
        have hch0_tf : (framedChildTransducer 0).output tf = ch ⟨0, by decide⟩ :=
          framedChildTransducer_output scale aux ch ⟨0, by decide⟩
        obtain ⟨pRaw, hpRaw_read, hpRaw_dep, hpRaw_len, hpRaw_act⟩ :=
          emitCarryLookaheadFromZT_read framedAuxQuery (framedChildTransducer 0) tf
            fitsZT pZT (framedAuxQuery_eval scale w _ 0)
            (by rw [hch0_tf]; exact hpZT_read) hpZT_act
        have hpRaw_read' : read (step2Raw.output tf).toList = some ⟨_, pRaw⟩ := by
          dsimp only [step2Raw]; exact hpRaw_read
        -- 2. Compile via `MainUniform.compileStep`
        have hpRaw_dep_cap : depth pRaw ≤ MainUniform.stepDepthCap := by
          unfold MainUniform.stepDepthCap H₀ at *; omega
        obtain ⟨W_fin, fitsFin, qFin, hqFin_read, hqFin_dep, _, hqFin_act⟩ :=
          MainUniform.compiler_fixed_step_accepted pRaw hpRaw_read' hpRaw_dep_cap
        -- 3. Length bound `< (scale + 2) ^ outExp`!
        have hlen_step2 : (step2.output tf).length < (scale + 2) ^ outExp := by
          have hcomp_lt : (step2.output tf).length < ((step2Raw.output tf).length + 2) ^ D_cs := by
            rw [step2, Transducer.comp_output]
            exact (MainUniform.compileStep.output_length_lt (step2Raw.output tf)).trans_le
              (Nat.pow_le_pow_right (by omega) compileStep_deg_le)
          let L_0 := (ch ⟨0, by decide⟩).length
          have hWzt_lt : W_zt < L_0 := by
            have := read_width_lt_length (framedChildTransducer 0) pZT (by rw [hch0_tf]; exact hpZT_read)
            rwa [hch0_tf] at this
          have hL' := hpRaw_len
          rw [hch0_tf] at hL'
          have hRaw_le : (step2Raw.output tf).length + 2 ≤
              512 * (w + 2) ^ (2 * carryFixedDeg + 6) * (L_0 + 2) ^ 2 :=
            step2_raw_len_le hWzt_lt hL'
          let U := scale + 2
          have hU2 : 2 ≤ U := by omega
          have hw2_le_U : w + 2 ≤ U := by dsimp only [U, w]; rw [hinv]; exact (add_two_le_scaleAdd aux).trans (Nat.le_add_right _ 2)
          have hL0_pow : (L_0 + 2) ^ (2 * D_cs) ≤ 3 ^ (2 * D_cs) * U ^ M_exp := by
            have hsc1 : 1 ≤ (scaleZT (w + 1) + 2) ^ outExp := Nat.one_le_pow _ _ (by omega)
            have hL0_3 : L_0 + 2 ≤ 3 * (scaleZT (w + 1) + 2) ^ outExp := by omega
            have h2F : 8 * D_cs ≤ 2 * F_eff := by unfold F_eff; omega
            have hsc : (scaleZT (w + 1) + 2) ^ (8 * D_cs) ≤ U := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ scaleZT (w + 1) + 2) h2F
              change (scaleZT (w + 1) + 2) ^ (8 * D_cs) ≤ scaleAdd w at this
              rw [← hinv] at this; omega
            calc
              (L_0 + 2) ^ (2 * D_cs)
                  ≤ (3 * (scaleZT (w + 1) + 2) ^ outExp) ^ (2 * D_cs) := Nat.pow_le_pow_left hL0_3 _
              _ = 3 ^ (2 * D_cs) * ((scaleZT (w + 1) + 2) ^ (8 * D_cs)) ^ M_exp := by
                rw [mul_pow, ← pow_mul, ← pow_mul, show outExp * (2 * D_cs) = (8 * D_cs) * M_exp by rw [outExp_eq]; ring]
              _ ≤ 3 ^ (2 * D_cs) * U ^ M_exp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsc M_exp)
          have htot : ((step2Raw.output tf).length + 2) ^ D_cs ≤ U ^ outExp := by
            have hC_pow : C_2_const ≤ U ^ Nat.clog 2 C_2_const :=
              (Nat.le_pow_clog (by decide) C_2_const).trans (Nat.pow_le_pow_left hU2 _)
            have hexp_le : Nat.clog 2 C_2_const + D_cs * (2 * carryFixedDeg + 6) + M_exp ≤ outExp :=
              add_M_exp_le_outExp step2_deg_le_M_exp
            calc
              ((step2Raw.output tf).length + 2) ^ D_cs
                  ≤ (512 * (w + 2) ^ (2 * carryFixedDeg + 6) * (L_0 + 2) ^ 2) ^ D_cs := Nat.pow_le_pow_left hRaw_le _
              _ = 512 ^ D_cs * (w + 2) ^ (D_cs * (2 * carryFixedDeg + 6)) * (L_0 + 2) ^ (2 * D_cs) := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * carryFixedDeg + 6) D_cs]
              _ ≤ 512 ^ D_cs * U ^ (D_cs * (2 * carryFixedDeg + 6)) * (3 ^ (2 * D_cs) * U ^ M_exp) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw2_le_U _)) hL0_pow
              _ = C_2_const * U ^ (D_cs * (2 * carryFixedDeg + 6) + M_exp) := by
                rw [C_2_const_eq, pow_add]; ring
              _ ≤ U ^ Nat.clog 2 C_2_const * U ^ (D_cs * (2 * carryFixedDeg + 6) + M_exp) :=
                Nat.mul_le_mul_right _ hC_pow
              _ = U ^ (Nat.clog 2 C_2_const + D_cs * (2 * carryFixedDeg + 6) + M_exp) := by
                rw [← pow_add, ← Nat.add_assoc]
              _ ≤ U ^ outExp := Nat.pow_le_pow_right (by omega) hexp_le
          exact lt_of_lt_of_le hcomp_lt htot
        -- 4. Assemble SpecAt for Tag 2
        have hspec_tf : arithSystem.specOutput ⟨2, by decide⟩ scale aux = step2.output tf := hspec
        dsimp only [SpecAt]; rw [hspec_tf]
        refine ⟨hlen_step2, W_fin, (carryJoinWidth_ge w W_zt).trans fitsFin, qFin, ?_, hqFin_dep, fun φ => ?_⟩
        · rw [step2, Transducer.comp_output]
          simpa only [Transducer.compute, Input.ofList_toList] using hqFin_read
        · rw [← cleanPrefix_trans (carryJoinWidth_ge w W_zt) fitsFin φ, hqFin_act, hpRaw_act φ,
            cleanPrefix_trans]

/-! ## Section 6: Compiled Stage-A Strict-Logspace Transducers -/

/-- Full validity of `arithSystem` under `arithInv` (directly from `arithSystem_specAt`). -/
theorem arithSystem_valid : arithSystem.Valid arithInv :=
  ⟨arith_aux_lt, arith_child_tag_lt, arith_child_contract, arith_child_inv,
    fun tag scale aux hinv => by
      have h := arithSystem_specAt scale tag aux hinv
      fin_cases tag
      · dsimp [arithInv] at hinv; subst hinv; exact h.1
      · exact h.1
      · exact h.1⟩

/-- Stage-A strict-logspace transducer for Tag 0 (`CosetBank(u)` on `headerInput u 0`). -/
noncomputable def cosetBankSystemTransducer : Transducer :=
  tieTransducers arithSystem ⟨0, by decide⟩

/-- Stage-A strict-logspace transducer for Tag 1 (`ZT(m)` on `headerInput (scaleZT m) m`). -/
noncomputable def zeroTestSystemTransducer : Transducer :=
  tieTransducers arithSystem ⟨1, by decide⟩

/-- Stage-A strict-logspace transducer for Tag 2 (`Add(w)` on `headerInput (scaleAdd w) w`). -/
noncomputable def adderSystemTransducer : Transducer :=
  tieTransducers arithSystem ⟨2, by decide⟩

/-- Query-parameterized Stage-A `CosetBank` emitter on arbitrary caller inputs. -/
noncomputable def emitCosetBank (uQ : Query) : Transducer :=
  tieTransducersWith arithSystem (constQ uQ) (constQuery 0) ⟨0, by decide⟩

/-- Query-parameterized Stage-A all-zero XOR test emitter on arbitrary caller inputs. -/
noncomputable def emitZeroTest (mQ : Query) : Transducer :=
  tieTransducersWith arithSystem (scaleZTQ (constQ mQ)) (constQ mQ) ⟨1, by decide⟩

/-- Query-parameterized Stage-A clean `w`-bit XOR adder emitter on arbitrary caller inputs. -/
noncomputable def emitAdder (wQ : Query) : Transducer :=
  tieTransducersWith arithSystem (scaleAddQ (constQ wQ)) (constQ wQ) ⟨2, by decide⟩

theorem emitCosetBank_exact (uQ : Query) (t : Input) {u : ℕ} (hu : uQ.eval t 0 = u) :
    ∃ (W : ℕ) (fits : cosetBankWidth u ≤ W) (p : Program (Fin W)),
      read ((emitCosetBank uQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (u + 2) ^ outExp ∧
      run p (basis fun _ => false) = cleanPrefix fits (cosetBankKet u) := by
  have hout : (emitCosetBank uQ).output t = arithSystem.specOutput ⟨0, by decide⟩ u 0 := by
    have h := tieTransducersWith_spec arithSystem arithSystem_valid (constQ uQ) (constQuery 0)
      ⟨0, by decide⟩ t (by simp [arithInv, constQuery_eval])
    simpa only [emitCosetBank, constQ_eval, hu, constQuery_eval] using h
  obtain ⟨hlen, W, fits, p, hread, hdep, hact⟩ := arithSystem_specAt u ⟨0, by decide⟩ 0 rfl
  refine ⟨W, fits, p, ?_, hdep, ?_, hact⟩
  · rw [hout]; exact hread
  · exact (read_width_lt_length (emitCosetBank uQ) p (by rw [hout]; exact hread)).trans (by rw [hout]; exact hlen)

theorem emitZeroTest_exact (mQ : Query) (t : Input) {m : ℕ} (hm : mQ.eval t 0 = m) :
    ∃ (W : ℕ) (fits : m + 1 ≤ W) (p : Program (Fin W)),
      read ((emitZeroTest mQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (scaleZT m + 2) ^ outExp ∧
      ∀ φ : Ket (Fin (m + 1)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ zeroTestWord m) := by
  have hout : (emitZeroTest mQ).output t = arithSystem.specOutput ⟨1, by decide⟩ (scaleZT m) m := by
    have h := tieTransducersWith_spec arithSystem arithSystem_valid (scaleZTQ (constQ mQ)) (constQ mQ)
      ⟨1, by decide⟩ t (by simp [arithInv, scaleZTQ_eval, constQ_eval])
    simpa only [emitZeroTest, scaleZTQ_eval, constQ_eval, hm] using h
  obtain ⟨hlen, W, fits, p, hread, hdep, hact⟩ := arithSystem_specAt (scaleZT m) ⟨1, by decide⟩ m rfl
  refine ⟨W, fits, p, ?_, hdep, ?_, hact⟩
  · rw [hout]; exact hread
  · exact (read_width_lt_length (emitZeroTest mQ) p (by rw [hout]; exact hread)).trans (by rw [hout]; exact hlen)

theorem emitAdder_exact (wQ : Query) (t : Input) {w : ℕ} (hw : wQ.eval t 0 = w) :
    ∃ (W : ℕ) (fits : 3 * w ≤ W) (p : Program (Fin W)),
      read ((emitAdder wQ).output t).toList = some ⟨W, p⟩ ∧
      depth p ≤ H₀ ∧
      W < (scaleAdd w + 2) ^ outExp ∧
      ∀ φ : Ket (Fin (3 * w)), run p (cleanPrefix fits φ) = cleanPrefix fits (φ ∘ adderWord w) := by
  have hout : (emitAdder wQ).output t = arithSystem.specOutput ⟨2, by decide⟩ (scaleAdd w) w := by
    have h := tieTransducersWith_spec arithSystem arithSystem_valid (scaleAddQ (constQ wQ)) (constQ wQ)
      ⟨2, by decide⟩ t (by simp [arithInv, scaleAddQ_eval, constQ_eval])
    simpa only [emitAdder, scaleAddQ_eval, constQ_eval, hw] using h
  obtain ⟨hlen, W, fits, p, hread, hdep, hact⟩ := arithSystem_specAt (scaleAdd w) ⟨2, by decide⟩ w rfl
  refine ⟨W, fits, p, ?_, hdep, ?_, hact⟩
  · rw [hout]; exact hread
  · exact (read_width_lt_length (emitAdder wQ) p (by rw [hout]; exact hread)).trans (by rw [hout]; exact hlen)

theorem emitCosetBank_workspace (uQ : Query) :
    ∃ C, ∀ N, (emitCosetBank uQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  tieTransducersWith_workspace arithSystem (constQ uQ) (constQuery 0) ⟨0, by decide⟩

theorem emitZeroTest_workspace (mQ : Query) :
    ∃ C, ∀ N, (emitZeroTest mQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  tieTransducersWith_workspace arithSystem (scaleZTQ (constQ mQ)) (constQ mQ) ⟨1, by decide⟩

theorem emitAdder_workspace (wQ : Query) :
    ∃ C, ∀ N, (emitAdder wQ).workspaceBits N ≤ C * Nat.clog 2 (N + 2) :=
  tieTransducersWith_workspace arithSystem (scaleAddQ (constQ wQ)) (constQ wQ) ⟨2, by decide⟩

end DepthReduction.Uniform.ArithmeticUniform
