module

public import DepthReduction.Efficient.SingleBlockAdapter
public import DepthReduction.Efficient.TerminalCollapse32Core
public import DepthReduction.Efficient.Direct99Driver
public import DepthReduction.Efficient.FactoryTSlots23

/-! # Track C2 pairing pass, 3-to-2 terminal collapse, and `Direct99.TrackC2Engine` assembly

Assembles the full Track C2 Stage-2 compiler engine parameterized over an abstract
`PairKernelProvider`:

1. **`PairKernelProvider`**: clean abstract interface for a `PairBlock` kernel implementing
   `PassCore.BlockKernel Y` together with its cardinality, switch-length, delta-length,
   `FixedOn`-weighted degree, and `bankPoly`-length bounds (matching `TrackC2BlockSpec`
   verbatim).
2. **`pairingPassOfProvider`**: general budget-23 pairing pass reducing any degree-≤-8
   `RichChain` of length `m` to length `pairCount m = (m + 1) / 2 + 1`, with explicit
   uniform polynomial `Direct99.totalSize` bound (`assemblyPassConst * (totalSize c + 1) ^ 14`).
3. **`collapse32OfProvider`**: budget-23 3-to-2 terminal collapse combining:
   - Stage 1: odd 3-to-3 pass via `PassCore.assemblePass` (`PairBlock [st0, st1]` +
     `SingleBlock [st2]`), proving the exact weighted degree bound `≤ 9` on the terminal
     step `s2` under `Collapse32Core.pairWeight`;
   - Stage 2: 3-to-2 collapse via `Collapse32Core.collapse32Core`, producing `[st''0, st''1]`
     with `deg st''0 ≤ 8`, `deg st''1 ≤ 9`, and an explicit polynomial mass bound
     (`assemblyCollapseConst * (totalSize c + 1) ^ 434`).
4. **`trackC2EngineOfProvider`**: packages `pairingPassOfProvider` and `collapse32OfProvider`
   into `Direct99.TrackC2Engine`, unlocking `Direct99.TrackC2Engine.compileSpread138`,
   `direct_99_envelopes`, `direct_99_manuscript`, and `direct_99_polyDepthCompiler`.
-/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.Assembly

open Circuit NativeBank Paper.Composition
open PolyAlg
open Pairing.RoundLayout (ParallelChoi threeLevelWidthConstant)
open Efficient.Relay.EntrancePrefill (EntranceClocks)
open Efficient.FamilyCirc (FixedOn liftProgram_pauliTable_fixedOn_inl)
open Efficient.TrackC2.PassCore (BlockKernel)
open Efficient.TrackC2.SingleAdapter (singleBlockKernel singleBlockKernel_card_catIdx
  singleBlockKernel_card_parallelChoi singleBlockKernel_card_aux singleBlockKernel_sw_length
  singleBlockKernel_bankPoly_length_of_bank singleBlockKernel_deltaA_length_of_bank
  singleBlockKernel_deltaB_length_of_bank singleKernel_deltaA_weighted_of_fixedOn
  singleKernel_deltaB_weighted_of_fixedOn)
open Efficient.TrackC2.Collapse32Core (pairWeight pairWeight_pos collapse32Core
  collapse32Core_card_wire_le collapse32Core_st''0_bank_length collapse32Core_st''1_bank_length_le)

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

/-! ## 1. Abstract Pair Block kernel provider (`PairKernelProvider`) -/

/-- Abstract provider supplying a `PassCore.BlockKernel Y` for any `TrackC2.PairBlock Y`
together with its cardinality, polynomial-size, and `FixedOn`-weighted degree guarantees. -/
structure PairKernelProvider where
  pairKernel : ∀ {Y : Type} [Fintype Y] [DecidableEq Y], TrackC2.PairBlock Y →
    BlockKernel Y
  steps_eq : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y),
    (pairKernel B).steps = [B.st0, B.st1]
  card_catIdx_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y),
    Fintype.card (pairKernel B).CatIdx ≤ B.st0.bank.length + B.st1.bank.length
  card_parallelChoi_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y),
    Fintype.card (ParallelChoi (pairKernel B).catArity) ≤
      2 ^ 17 * (B.st0.bank.length + B.st1.bank.length)
  card_aux_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y),
    Fintype.card (pairKernel B).Aux ≤
      2 ^ 16 * B.st0.bank.length + 2 ^ 33 * (B.st0.bank.length * B.st1.bank.length) +
        6 * Fintype.card Y
  sw_length_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y),
    (pairKernel B).sw.length ≤
      2 ^ 32 * (B.st0.bank.length * B.st1.bank.length) +
        2 ^ 16 * B.st1.bank.length * Fintype.card Y
  deltaA_length_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y) (y : Y),
    ((pairKernel B).deltaA y).length ≤ B.pairDeltaBound
  deltaB_length_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y) (y : Y),
    ((pairKernel B).deltaB y).length ≤ B.pairDeltaBound
  deltaA_deg_pairWeight : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y) (x : Y),
    Bank.degreeLE ((pairKernel B).deltaA x) (pairWeight B x)
  bankPoly_length_le : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y)
    {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (pairKernel B).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) {L_in : ℕ},
    (∀ y, (aIn y).length ≤ L_in) → (∀ y, (bIn y).length ≤ L_in) →
    ((pairKernel B).bankPoly rEmb yEmb aIn bIn).length ≤
      2 ^ 19 * B.p0.length * (1 + L_in) *
        (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 +
      Fintype.card Y * ((L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)) +
      2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1))

/-! ## 2. Uniform polynomial constants and arithmetic helpers -/

/-- Parameterized pairing-pass constant (abstracted over `threeLevelWidthConstant` to prevent
kernel reduction of `Fintype.card` sums during definitional-equality checks). -/
def assemblyPassConstOf (tw : ℕ) : ℕ :=
  2 * tw + 2 ^ 212

/-- Uniform multiplicative constant for one Track C2 pairing pass on `Direct99.totalSize`. -/
def assemblyPassConst : ℕ :=
  assemblyPassConstOf threeLevelWidthConstant

/-- Uniform polynomial exponent for one Track C2 pairing pass on `Direct99.totalSize`. -/
def assemblyPassExp : ℕ := 14

/-- Parameterized Stage-2 multiplicative constant for `collapse32Core`. -/
def collapseStage2ConstOf (tw : ℕ) : ℕ :=
  (2 * tw + 2 ^ 45) + 2 ^ 104 + ((2 ^ 104 + 2) ^ 5 + 2 ^ 105)

/-- Stage-2 multiplicative constant for `collapse32Core` in terms of `totalSize res1.nextChain + 1`. -/
def collapseStage2Const : ℕ :=
  collapseStage2ConstOf threeLevelWidthConstant

/-- Stage-2 polynomial exponent for `collapse32Core`. -/
def collapseStage2Exp : ℕ := 31

/-- Parameterized multiplicative constant for the full 3-to-2 terminal collapse. -/
def assemblyCollapseConstOf (tw : ℕ) : ℕ :=
  collapseStage2ConstOf tw * (assemblyPassConstOf tw + 1) ^ collapseStage2Exp

/-- Uniform multiplicative constant for the full 3-to-2 terminal collapse. -/
def assemblyCollapseConst : ℕ :=
  assemblyCollapseConstOf threeLevelWidthConstant

/-- Uniform polynomial exponent for the full 3-to-2 terminal collapse (`14 * 31 = 434`). -/
def assemblyCollapseExp : ℕ :=
  assemblyPassExp * collapseStage2Exp

private theorem assemblyPassConstOf_pos (tw : ℕ) : 1 ≤ assemblyPassConstOf tw := by
  unfold assemblyPassConstOf
  exact (Nat.one_le_pow 212 2 (by decide)).trans (Nat.le_add_left _ _)

theorem assemblyPassConst_pos : 1 ≤ assemblyPassConst :=
  assemblyPassConstOf_pos threeLevelWidthConstant

theorem assemblyPassExp_pos : 1 ≤ assemblyPassExp := by
  decide

section ArithHelpers

private theorem pow_le_pow_of_one_le {M a b : ℕ} (hM : 1 ≤ M) (hab : a ≤ b) :
    M ^ a ≤ M ^ b :=
  Nat.pow_le_pow_right hM hab

private theorem one_le_pow_of_one_le {M a : ℕ} (hM : 1 ≤ M) : 1 ≤ M ^ a :=
  Nat.one_le_pow a M hM

private theorem le_pow_of_le {M x a : ℕ} (hM : 1 ≤ M) (hx : x ≤ M) (ha : 1 ≤ a) :
    x ≤ M ^ a :=
  hx.trans (by simpa using pow_le_pow_of_one_le hM ha)

private theorem pow2_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow2_add_le {a b k : ℕ} (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k) :
    a + b ≤ 2 ^ (k + 1) := by
  rw [pow_succ, mul_two]
  exact Nat.add_le_add ha hb

private theorem pow2_add3_le {a b c k : ℕ} (ha : a ≤ 2 ^ k)
    (hb : b ≤ 2 ^ (k - 1)) (hc : c ≤ 2 ^ (k - 1)) (hk : 1 ≤ k) :
    a + b + c ≤ 2 ^ (k + 1) := by
  have hbc : b + c ≤ 2 ^ k := by
    have h1 := pow2_add_le hb hc
    rwa [Nat.sub_add_cancel hk] at h1
  rw [Nat.add_assoc]
  exact pow2_add_le ha hbc

private theorem mul_pow2_le {c k d : ℕ} (hc : c ≤ 2 ^ d) :
    c * 2 ^ k ≤ 2 ^ (d + k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right (2 ^ k) hc

private theorem mul_pow2_pow (a b c d M : ℕ) :
    (2 ^ a * M ^ b) * (2 ^ c * M ^ d) = 2 ^ (a + c) * M ^ (b + d) := by
  rw [pow_add, pow_add]
  calc 2 ^ a * M ^ b * (2 ^ c * M ^ d)
      = (2 ^ a * 2 ^ c) * (M ^ b * M ^ d) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (M ^ b), Nat.mul_comm (M ^ b) (2 ^ c),
          Nat.mul_assoc, ← Nat.mul_assoc]

private theorem mul_M_pow2_pow (a b M : ℕ) :
    M * (2 ^ a * M ^ b) = 2 ^ a * M ^ (b + 1) := by
  rw [pow_succ, Nat.mul_left_comm, Nat.mul_comm M (M ^ b)]

private theorem mul_pow2M_pow2_pow (a c d M : ℕ) :
    (2 ^ a * M) * (2 ^ c * M ^ d) = 2 ^ (a + c) * M ^ (d + 1) := by
  have h := mul_pow2_pow a 1 c d M
  simpa [pow_one, Nat.add_comm 1 d] using h

private theorem pow_pow2_pow (a b k M : ℕ) :
    (2 ^ a * M ^ b) ^ k = 2 ^ (a * k) * M ^ (b * k) := by
  rw [mul_pow, ← pow_mul, ← pow_mul]

private theorem add_two_pow2_X {a b X : ℕ} {k : ℕ} (h : a + b ≤ 2 ^ k) :
    a * X + b * X ≤ 2 ^ k * X := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right X h

private theorem add_three_pow2_X {a b c X : ℕ} {k : ℕ} (h : a + b + c ≤ 2 ^ k) :
    a * X + b * X + c * X ≤ 2 ^ k * X := by
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right X h

private theorem add_three_assemblyPassConstOf {tw M a b c : ℕ}
    (ha : a ≤ (2 * tw + 2 ^ 45) * M ^ 14)
    (hb : b ≤ 2 ^ 211 * M ^ 14)
    (hc : c ≤ 2 * M ^ 14) :
    a + b + c ≤ assemblyPassConstOf tw * M ^ assemblyPassExp := by
  have hconst : 2 ^ 45 + 2 ^ 211 + 2 ≤ 2 ^ 212 := by
    rw [Nat.add_comm (2 ^ 45)]
    exact pow2_add3_le le_rfl (pow2_mono (by decide))
      ((by decide : 2 ≤ 2 ^ 1).trans (pow2_mono (by decide))) (by decide)
  unfold assemblyPassConstOf assemblyPassExp
  calc a + b + c
      ≤ (2 * tw + 2 ^ 45) * M ^ 14 + 2 ^ 211 * M ^ 14 + 2 * M ^ 14 :=
        Nat.add_le_add (Nat.add_le_add ha hb) hc
    _ = 2 * tw * M ^ 14 + (2 ^ 45 * M ^ 14 + 2 ^ 211 * M ^ 14 + 2 * M ^ 14) := by
        rw [Nat.add_mul]; ac_rfl
    _ ≤ 2 * tw * M ^ 14 + 2 ^ 212 * M ^ 14 :=
        Nat.add_le_add_left (add_three_pow2_X hconst) _
    _ = (2 * tw + 2 ^ 212) * M ^ 14 := (Nat.add_mul ..).symm

private theorem add_three_collapseStage2ConstOf {tw M a b c : ℕ}
    (ha : a ≤ (2 * tw + 2 ^ 45) * M ^ 31)
    (hb : b ≤ 2 ^ 104 * M ^ 31)
    (hc : c ≤ ((2 ^ 104 + 2) ^ 5 + 2 ^ 105) * M ^ 31) :
    a + b + c ≤ collapseStage2ConstOf tw * M ^ collapseStage2Exp := by
  unfold collapseStage2ConstOf collapseStage2Exp
  calc a + b + c
      ≤ (2 * tw + 2 ^ 45) * M ^ 31 + 2 ^ 104 * M ^ 31 +
          ((2 ^ 104 + 2) ^ 5 + 2 ^ 105) * M ^ 31 :=
        Nat.add_le_add (Nat.add_le_add ha hb) hc
    _ = ((2 * tw + 2 ^ 45) + 2 ^ 104 + ((2 ^ 104 + 2) ^ 5 + 2 ^ 105)) * M ^ 31 := by
        rw [← Nat.add_mul, ← Nat.add_mul]

private theorem poly_comp_assembly {tw x₀ x y : ℕ}
    (h1 : x ≤ assemblyPassConstOf tw * (x₀ + 1) ^ assemblyPassExp)
    (h2 : y ≤ collapseStage2ConstOf tw * (x + 1) ^ collapseStage2Exp) :
    y ≤ assemblyCollapseConstOf tw * (x₀ + 1) ^ assemblyCollapseExp :=
  Direct99.poly_comp_step h1 h2

private theorem mem_steps_bank_length_le (c : RichChain) {st : RichStep c.reg.Wire}
    (hst : st ∈ c.steps) : st.bank.length ≤ c.totalMonomials :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨st, hst, rfl⟩)

private theorem card_wire_le_totalSize_succ (c : RichChain) :
    Fintype.card c.reg.Wire ≤ Direct99.totalSize c + 1 := by
  unfold Direct99.totalSize RichChain.mass
  omega

private theorem steps_length_le_totalSize_succ (c : RichChain) :
    c.steps.length ≤ Direct99.totalSize c + 1 := by
  unfold Direct99.totalSize RichChain.mass
  omega

private theorem mem_steps_bank_length_le_totalSize_succ (c : RichChain) {st : RichStep c.reg.Wire}
    (hst : st ∈ c.steps) : st.bank.length ≤ Direct99.totalSize c + 1 := by
  have h1 := mem_steps_bank_length_le c hst
  unfold Direct99.totalSize RichChain.mass
  omega

private theorem pairBlock_wire_bound (P : PairKernelProvider)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M)
    (h0 : B.st0.bank.length ≤ M) (h1 : B.st1.bank.length ≤ M) :
    Fintype.card (ParallelChoi (P.pairKernel B).catArity) +
      threeLevelWidthConstant * Fintype.card (P.pairKernel B).CatIdx +
      Fintype.card (P.pairKernel B).Aux +
      784 * (P.pairKernel B).sw.length ≤
      (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 := by
  have hM12 : M ≤ M ^ 2 := le_pow_of_le hM le_rfl (by decide)
  have hC : Fintype.card (ParallelChoi (P.pairKernel B).catArity) ≤ 2 ^ 18 * M ^ 2 := by
    calc Fintype.card (ParallelChoi (P.pairKernel B).catArity)
        ≤ 2 ^ 17 * (B.st0.bank.length + B.st1.bank.length) := P.card_parallelChoi_le B
      _ ≤ 2 ^ 17 * (M + M) := Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
      _ = 2 ^ 18 * M := by rw [← two_mul, ← Nat.mul_assoc, ← pow_succ]
      _ ≤ 2 ^ 18 * M ^ 2 := Nat.mul_le_mul_left _ hM12
  have hI : threeLevelWidthConstant * Fintype.card (P.pairKernel B).CatIdx ≤
      2 * threeLevelWidthConstant * M ^ 2 := by
    calc threeLevelWidthConstant * Fintype.card (P.pairKernel B).CatIdx
        ≤ threeLevelWidthConstant * (B.st0.bank.length + B.st1.bank.length) :=
          Nat.mul_le_mul_left _ (P.card_catIdx_le B)
      _ ≤ threeLevelWidthConstant * (M + M) := Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
      _ = 2 * threeLevelWidthConstant * M := by rw [← two_mul, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ 2 * threeLevelWidthConstant * M ^ 2 := Nat.mul_le_mul_left _ hM12
  have hA : Fintype.card (P.pairKernel B).Aux ≤ 2 ^ 34 * M ^ 2 := by
    have h01 : B.st0.bank.length * B.st1.bank.length ≤ M ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul h0 h1
    have h1' : 2 ^ 16 * B.st0.bank.length ≤ 2 ^ 16 * M ^ 2 :=
      Nat.mul_le_mul_left _ (h0.trans hM12)
    have h2' : 2 ^ 33 * (B.st0.bank.length * B.st1.bank.length) ≤ 2 ^ 33 * M ^ 2 :=
      Nat.mul_le_mul_left _ h01
    have h3' : 6 * Fintype.card Y ≤ 6 * M ^ 2 :=
      Nat.mul_le_mul_left _ (hY.trans hM12)
    have hc : 2 ^ 16 + 2 ^ 33 + 6 ≤ 2 ^ 34 := by
      rw [Nat.add_comm (2 ^ 16)]
      exact pow2_add3_le le_rfl (pow2_mono (by decide))
        ((by decide : 6 ≤ 2 ^ 3).trans (pow2_mono (by decide))) (by decide)
    exact (P.card_aux_le B).trans
      ((Nat.add_le_add (Nat.add_le_add h1' h2') h3').trans (add_three_pow2_X hc))
  have hS : 784 * (P.pairKernel B).sw.length ≤ 2 ^ 43 * M ^ 2 := by
    have h01 : B.st0.bank.length * B.st1.bank.length ≤ M ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul h0 h1
    have h1Y : B.st1.bank.length * Fintype.card Y ≤ M ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul h1 hY
    have hsw : (P.pairKernel B).sw.length ≤ 2 ^ 33 * M ^ 2 := by
      have ha : 2 ^ 32 * (B.st0.bank.length * B.st1.bank.length) ≤ 2 ^ 32 * M ^ 2 :=
        Nat.mul_le_mul_left _ h01
      have hb : 2 ^ 16 * B.st1.bank.length * Fintype.card Y ≤ 2 ^ 16 * M ^ 2 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ h1Y
      have hc : 2 ^ 32 + 2 ^ 16 ≤ 2 ^ 33 := pow2_add_le le_rfl (pow2_mono (by decide))
      exact (P.sw_length_le B).trans ((Nat.add_le_add ha hb).trans (add_two_pow2_X hc))
    have hc : 784 * 2 ^ 33 ≤ 2 ^ 43 := mul_pow2_le (by decide : 784 ≤ 2 ^ 10)
    calc 784 * (P.pairKernel B).sw.length
        ≤ 784 * (2 ^ 33 * M ^ 2) := Nat.mul_le_mul_left _ hsw
      _ = (784 * 2 ^ 33) * M ^ 2 := (Nat.mul_assoc ..).symm
      _ ≤ 2 ^ 43 * M ^ 2 := Nat.mul_le_mul_right _ hc
  have hconst : 2 ^ 18 + 2 ^ 34 + 2 ^ 43 ≤ 2 ^ 44 := by
    have h1 : 2 ^ 43 + 2 ^ 18 + 2 ^ 34 ≤ 2 ^ 44 :=
      pow2_add3_le le_rfl (pow2_mono (by decide)) (pow2_mono (by decide)) (by decide)
    calc 2 ^ 18 + 2 ^ 34 + 2 ^ 43 = 2 ^ 43 + 2 ^ 18 + 2 ^ 34 := by
          rw [Nat.add_comm (2 ^ 18 + 2 ^ 34), ← Nat.add_assoc]
      _ ≤ 2 ^ 44 := h1
  calc Fintype.card (ParallelChoi (P.pairKernel B).catArity) +
        threeLevelWidthConstant * Fintype.card (P.pairKernel B).CatIdx +
        Fintype.card (P.pairKernel B).Aux +
        784 * (P.pairKernel B).sw.length
      ≤ 2 ^ 18 * M ^ 2 + 2 * threeLevelWidthConstant * M ^ 2 +
          2 ^ 34 * M ^ 2 + 2 ^ 43 * M ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hC hI) hA) hS
    _ = 2 * threeLevelWidthConstant * M ^ 2 +
          (2 ^ 18 * M ^ 2 + 2 ^ 34 * M ^ 2 + 2 ^ 43 * M ^ 2) := by
        ac_rfl
    _ ≤ 2 * threeLevelWidthConstant * M ^ 2 + 2 ^ 44 * M ^ 2 :=
        Nat.add_le_add_left (add_three_pow2_X hconst) _
    _ = (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 := (Nat.add_mul ..).symm

private theorem singleBlock_wire_bound
    {Y : Type} [Fintype Y] [DecidableEq Y] (S : TrackC2.SingleBlock Y)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M) (h0 : S.st0.bank.length ≤ M) :
    Fintype.card (ParallelChoi (singleBlockKernel S).catArity) +
      threeLevelWidthConstant * Fintype.card (singleBlockKernel S).CatIdx +
      Fintype.card (singleBlockKernel S).Aux +
      784 * (singleBlockKernel S).sw.length ≤
      (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 := by
  have hM12 : M ≤ M ^ 2 := le_pow_of_le hM le_rfl (by decide)
  have hC : Fintype.card (ParallelChoi (singleBlockKernel S).catArity) ≤ 65552 * M ^ 2 := by
    calc Fintype.card (ParallelChoi (singleBlockKernel S).catArity)
        ≤ 65552 * S.st0.bank.length := singleBlockKernel_card_parallelChoi S
      _ ≤ 65552 * M := Nat.mul_le_mul_left _ h0
      _ ≤ 65552 * M ^ 2 := Nat.mul_le_mul_left _ hM12
  have hI : threeLevelWidthConstant * Fintype.card (singleBlockKernel S).CatIdx ≤
      2 * threeLevelWidthConstant * M ^ 2 := by
    calc threeLevelWidthConstant * Fintype.card (singleBlockKernel S).CatIdx
        ≤ threeLevelWidthConstant * S.st0.bank.length :=
          Nat.mul_le_mul_left _ (singleBlockKernel_card_catIdx S)
      _ ≤ threeLevelWidthConstant * M := Nat.mul_le_mul_left _ h0
      _ ≤ threeLevelWidthConstant * M ^ 2 := Nat.mul_le_mul_left _ hM12
      _ ≤ 2 * threeLevelWidthConstant * M ^ 2 := by
          calc threeLevelWidthConstant * M ^ 2
              = 1 * (threeLevelWidthConstant * M ^ 2) := (Nat.one_mul _).symm
            _ ≤ 2 * (threeLevelWidthConstant * M ^ 2) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * threeLevelWidthConstant * M ^ 2 := (Nat.mul_assoc ..).symm
  have hA : Fintype.card (singleBlockKernel S).Aux ≤ 3 * M ^ 2 := by
    rw [singleBlockKernel_card_aux S]
    exact Nat.mul_le_mul_left 3 (hY.trans hM12)
  have hS : (singleBlockKernel S).sw.length = 0 := singleBlockKernel_sw_length S
  rw [hS, Nat.mul_zero, Nat.add_zero]
  have hconst : 65552 + 3 ≤ 2 ^ 44 :=
    (by norm_num : 65552 + 3 ≤ 2 ^ 17).trans (pow2_mono (by decide))
  calc Fintype.card (ParallelChoi (singleBlockKernel S).catArity) +
        threeLevelWidthConstant * Fintype.card (singleBlockKernel S).CatIdx +
        Fintype.card (singleBlockKernel S).Aux
      ≤ 65552 * M ^ 2 + 2 * threeLevelWidthConstant * M ^ 2 + 3 * M ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hC hI) hA
    _ = 2 * threeLevelWidthConstant * M ^ 2 + (65552 * M ^ 2 + 3 * M ^ 2) := by ac_rfl
    _ ≤ 2 * threeLevelWidthConstant * M ^ 2 + 2 ^ 44 * M ^ 2 :=
        Nat.add_le_add_left (add_two_pow2_X hconst) _
    _ = (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 := (Nat.add_mul ..).symm

private theorem pairDeltaBound_le
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M)
    (h0 : B.st0.bank.length ≤ M) (h1 : B.st1.bank.length ≤ M) :
    B.pairDeltaBound ≤ 2 ^ 104 * M ^ 6 := by
  have hp0 : B.p0.length ≤ M := B.p0_length_le.trans h0
  have hp1 : B.p1.length ≤ M := B.p1_length_le.trans h1
  have hp01 : B.p0.length * B.p1.length ≤ M ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hp0 hp1
  have h1M2 : 1 ≤ M ^ 2 := one_le_pow_of_one_le hM
  have hM25 : M ^ 2 ≤ M ^ 5 := pow_le_pow_of_one_le hM (by decide)
  have h1M5 : 1 ≤ M ^ 5 := one_le_pow_of_one_le hM
  have hM15 : M ≤ M ^ 5 := le_pow_of_le hM le_rfl (by decide)
  have hMid : B.deltaAMidBound ≤ 2 ^ 19 * M ^ 2 := by
    unfold TrackC2.PairBlock.deltaAMidBound
    have hinner : 2 + 2 ^ 18 * B.p0.length ≤ 2 ^ 19 * M := by
      have ha : 2 ≤ 2 * M := by omega
      have hb : 2 ^ 18 * B.p0.length ≤ 2 ^ 18 * M := Nat.mul_le_mul_left _ hp0
      have hc : 2 + 2 ^ 18 ≤ 2 ^ 19 := pow2_add_le ((by decide : 2 ≤ 2 ^ 1).trans (pow2_mono (by decide))) le_rfl
      exact (Nat.add_le_add ha hb).trans (add_two_pow2_X hc)
    calc Fintype.card Y * (2 + 2 ^ 18 * B.p0.length)
        ≤ M * (2 ^ 19 * M) := Nat.mul_le_mul hY hinner
      _ = 2 ^ 19 * M ^ 2 := by rw [Nat.mul_left_comm, ← pow_two]
  have hBR : B.deltaBRBound ≤ 2 ^ 103 * M ^ 5 := by
    unfold TrackC2.PairBlock.deltaBRBound
    have hterm1 : Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) ≤ 2 ^ 19 * M ^ 5 :=
      hMid.trans (Nat.mul_le_mul_left _ hM25)
    have hbase : 1 + 2 ^ 41 * (B.p0.length * B.p1.length) ≤ 2 ^ 42 * M ^ 2 := by
      have hb : 2 ^ 41 * (B.p0.length * B.p1.length) ≤ 2 ^ 41 * M ^ 2 :=
        Nat.mul_le_mul_left _ hp01
      have hc : 1 + 2 ^ 41 ≤ 2 ^ 42 := pow2_add_le (Nat.one_le_pow 41 2 (by decide)) le_rfl
      exact (Nat.add_le_add (by simpa using h1M2) hb).trans (add_two_pow2_X hc)
    have hterm2 : 2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 ≤
        2 ^ 102 * M ^ 5 := by
      have hsq : (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 ≤ 2 ^ 84 * M ^ 4 := by
        calc (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2
            ≤ (2 ^ 42 * M ^ 2) ^ 2 := Nat.pow_le_pow_left hbase 2
          _ = 2 ^ 84 * M ^ 4 := pow_pow2_pow 42 2 2 M
      calc 2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2
          ≤ (2 ^ 18 * M) * (2 ^ 84 * M ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hsq
        _ = 2 ^ 102 * M ^ 5 := mul_pow2M_pow2_pow 18 84 4 M
    have hterm3 : 8 * B.p1.length + 1 ≤ 9 * M ^ 5 := by
      have ha : 8 * B.p1.length ≤ 8 * M ^ 5 := Nat.mul_le_mul_left 8 (hp1.trans hM15)
      calc 8 * B.p1.length + 1 ≤ 8 * M ^ 5 + 1 * M ^ 5 := Nat.add_le_add ha (by simpa using h1M5)
        _ = 9 * M ^ 5 := (Nat.add_mul 8 1 (M ^ 5)).symm
    have hc : 2 ^ 19 + 2 ^ 102 + 9 ≤ 2 ^ 103 := by
      rw [Nat.add_comm (2 ^ 19)]
      exact pow2_add3_le le_rfl (pow2_mono (by decide))
        ((by decide : 9 ≤ 2 ^ 4).trans (pow2_mono (by decide))) (by decide)
    calc Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) +
          2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 +
          8 * B.p1.length + 1
        = Fintype.card Y * (2 + 2 ^ 18 * B.p0.length) +
          2 ^ 18 * B.p1.length * (1 + 2 ^ 41 * (B.p0.length * B.p1.length)) ^ 2 +
          (8 * B.p1.length + 1) := by ac_rfl
      _ ≤ 2 ^ 19 * M ^ 5 + 2 ^ 102 * M ^ 5 + 9 * M ^ 5 :=
          Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
      _ ≤ 2 ^ 103 * M ^ 5 := add_three_pow2_X hc
  unfold TrackC2.PairBlock.pairDeltaBound
  have hMid5 : B.deltaAMidBound ≤ 2 ^ 19 * M ^ 5 :=
    hMid.trans (Nat.mul_le_mul_left _ hM25)
  have hsum : B.deltaAMidBound + 1 + B.deltaBRBound ≤ 2 ^ 104 * M ^ 5 := by
    have hc : 2 ^ 19 + 1 + 2 ^ 103 ≤ 2 ^ 104 := by
      have h1 : 2 ^ 103 + 2 ^ 19 + 1 ≤ 2 ^ 104 :=
        pow2_add3_le le_rfl (pow2_mono (by decide)) (Nat.one_le_pow 102 2 (by decide)) (by decide)
      calc 2 ^ 19 + 1 + 2 ^ 103 = 2 ^ 103 + 2 ^ 19 + 1 := by ac_rfl
        _ ≤ 2 ^ 104 := h1
    exact (Nat.add_le_add (Nat.add_le_add hMid5 (by simpa using h1M5)) hBR).trans
      (add_three_pow2_X hc)
  calc Fintype.card Y * (B.deltaAMidBound + 1 + B.deltaBRBound)
      ≤ M * (2 ^ 104 * M ^ 5) := Nat.mul_le_mul hY hsum
    _ = 2 ^ 104 * M ^ 6 := mul_M_pow2_pow 104 5 M

private theorem singleDelta_le
    {Y : Type} [Fintype Y] [DecidableEq Y] (S : TrackC2.SingleBlock Y)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M) (h0 : S.st0.bank.length ≤ M) :
    Fintype.card Y * (2 + 2 ^ 18 * S.st0.bank.length) ≤ 2 ^ 104 * M ^ 6 := by
  have hM26 : M ^ 2 ≤ M ^ 6 := pow_le_pow_of_one_le hM (by decide)
  have hinner : 2 + 2 ^ 18 * S.st0.bank.length ≤ 2 ^ 19 * M := by
    have ha : 2 ≤ 2 * M := by omega
    have hb : 2 ^ 18 * S.st0.bank.length ≤ 2 ^ 18 * M := Nat.mul_le_mul_left _ h0
    have hc : 2 + 2 ^ 18 ≤ 2 ^ 19 := pow2_add_le ((by decide : 2 ≤ 2 ^ 1).trans (pow2_mono (by decide))) le_rfl
    exact (Nat.add_le_add ha hb).trans (add_two_pow2_X hc)
  calc Fintype.card Y * (2 + 2 ^ 18 * S.st0.bank.length)
      ≤ M * (2 ^ 19 * M) := Nat.mul_le_mul hY hinner
    _ = 2 ^ 19 * M ^ 2 := by rw [Nat.mul_left_comm, ← pow_two]
    _ ≤ 2 ^ 104 * M ^ 6 := Nat.mul_le_mul (pow2_mono (by decide)) hM26

private theorem pairBankPoly_length_bound (P : PairKernelProvider)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y)
    {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (P.pairKernel B).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M)
    (h0 : B.st0.bank.length ≤ M) (h1 : B.st1.bank.length ≤ M)
    (hA : ∀ y, (aIn y).length ≤ 2 ^ 105 * M ^ 8)
    (hB : ∀ y, (bIn y).length ≤ 2 ^ 105 * M ^ 8) :
    ((P.pairKernel B).bankPoly rEmb yEmb aIn bIn).length ≤ 2 ^ 210 * M ^ 13 := by
  have hp0 : B.p0.length ≤ M := B.p0_length_le.trans h0
  have hp1 : B.p1.length ≤ M := B.p1_length_le.trans h1
  have hp01 : B.p0.length * B.p1.length ≤ M ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hp0 hp1
  have hraw := P.bankPoly_length_le B rEmb yEmb aIn bIn hA hB
  let L_in := 2 ^ 105 * M ^ 8
  have h1M8 : 1 ≤ M ^ 8 := one_le_pow_of_one_le hM
  have h1M2 : 1 ≤ M ^ 2 := one_le_pow_of_one_le hM
  have hLin1 : 1 + L_in ≤ 2 ^ 106 * M ^ 8 := by
    have hc : 1 + 2 ^ 105 ≤ 2 ^ 106 := pow2_add_le (Nat.one_le_pow 105 2 (by decide)) le_rfl
    exact (Nat.add_le_add (by simpa using h1M8) le_rfl).trans (add_two_pow2_X hc)
  have hsqBase : 1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length)) ≤ 2 ^ 42 * M ^ 2 := by
    have hinner : 1 + 2 ^ 32 * (B.p0.length * B.p1.length) ≤ 2 ^ 33 * M ^ 2 := by
      have ha : 2 ^ 32 * (B.p0.length * B.p1.length) ≤ 2 ^ 32 * M ^ 2 :=
        Nat.mul_le_mul_left _ hp01
      have hc : 1 + 2 ^ 32 ≤ 2 ^ 33 := pow2_add_le (Nat.one_le_pow 32 2 (by decide)) le_rfl
      exact (Nat.add_le_add (by simpa using h1M2) ha).trans (add_two_pow2_X hc)
    have h256 : 256 * (2 ^ 33 * M ^ 2) = 2 ^ 41 * M ^ 2 := by
      rw [← Nat.mul_assoc]
      have h : 256 * 2 ^ 33 = 2 ^ 41 := by
        change 2 ^ 8 * 2 ^ 33 = 2 ^ 41
        rw [← pow_add]
      rw [h]
    have hc2 : 1 + 2 ^ 41 ≤ 2 ^ 42 := pow2_add_le (Nat.one_le_pow 41 2 (by decide)) le_rfl
    calc 1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))
        ≤ 1 * M ^ 2 + 256 * (2 ^ 33 * M ^ 2) :=
          Nat.add_le_add (by simpa using h1M2) (Nat.mul_le_mul_left 256 hinner)
      _ = 1 * M ^ 2 + 2 ^ 41 * M ^ 2 := by rw [h256]
      _ ≤ 2 ^ 42 * M ^ 2 := add_two_pow2_X hc2
  have ht1 : 2 ^ 19 * B.p0.length * (1 + L_in) *
      (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 ≤ 2 ^ 209 * M ^ 13 := by
    have hfront : 2 ^ 19 * B.p0.length * (1 + L_in) ≤ 2 ^ 125 * M ^ 9 := by
      calc 2 ^ 19 * B.p0.length * (1 + L_in)
          ≤ (2 ^ 19 * M) * (2 ^ 106 * M ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp0) hLin1
        _ = 2 ^ 125 * M ^ 9 := mul_pow2M_pow2_pow 19 106 8 M
    have hsq : (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 ≤ 2 ^ 84 * M ^ 4 := by
      calc (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2
          ≤ (2 ^ 42 * M ^ 2) ^ 2 := Nat.pow_le_pow_left hsqBase 2
        _ = 2 ^ 84 * M ^ 4 := pow_pow2_pow 42 2 2 M
    calc 2 ^ 19 * B.p0.length * (1 + L_in) *
          (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2
        ≤ (2 ^ 125 * M ^ 9) * (2 ^ 84 * M ^ 4) := Nat.mul_le_mul hfront hsq
      _ = 2 ^ 209 * M ^ 13 := mul_pow2_pow 125 9 84 4 M
  have ht2 : Fintype.card Y * ((L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)) ≤
      2 ^ 123 * M ^ 13 := by
    have ha : L_in + 1 + 8 * B.p0.length ≤ 2 ^ 106 * M ^ 8 := by
      have hp08 : B.p0.length ≤ M ^ 8 := le_pow_of_le hM hp0 (by decide)
      have hc : 2 ^ 105 + 1 + 8 ≤ 2 ^ 106 :=
        pow2_add3_le le_rfl (Nat.one_le_pow 104 2 (by decide))
          ((by decide : 8 ≤ 2 ^ 3).trans (pow2_mono (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (by simpa using h1M8))
        (Nat.mul_le_mul_left 8 hp08)).trans (add_three_pow2_X hc)
    have hb : 2 + 2 ^ 16 * B.p1.length ≤ 2 ^ 17 * M := by
      have h2M : 2 ≤ 2 * M := by omega
      have h16 : 2 ^ 16 * B.p1.length ≤ 2 ^ 16 * M := Nat.mul_le_mul_left _ hp1
      have hc : 2 + 2 ^ 16 ≤ 2 ^ 17 := pow2_add_le ((by decide : 2 ≤ 2 ^ 1).trans (pow2_mono (by decide))) le_rfl
      exact (Nat.add_le_add h2M h16).trans (add_two_pow2_X hc)
    have hM10 : M ^ 10 ≤ M ^ 13 := pow_le_pow_of_one_le hM (by decide)
    have hab : (L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length) ≤ 2 ^ 123 * M ^ 9 := by
      calc (L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)
          ≤ (2 ^ 106 * M ^ 8) * (2 ^ 17 * M) := Nat.mul_le_mul ha hb
        _ = (2 ^ 17 * M) * (2 ^ 106 * M ^ 8) := Nat.mul_comm _ _
        _ = 2 ^ 123 * M ^ 9 := mul_pow2M_pow2_pow 17 106 8 M
    calc Fintype.card Y * ((L_in + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length))
        ≤ M * (2 ^ 123 * M ^ 9) := Nat.mul_le_mul hY hab
      _ = 2 ^ 123 * M ^ 10 := mul_M_pow2_pow 123 9 M
      _ ≤ 2 ^ 123 * M ^ 13 := Nat.mul_le_mul_left _ hM10
  have ht3 : 2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1)) ≤ 2 ^ 126 * M ^ 13 := by
    have h1M9 : 1 ≤ M ^ 9 := one_le_pow_of_one_le hM
    have hinner : 1 + Fintype.card Y * (L_in + 1) ≤ 2 ^ 107 * M ^ 9 := by
      have hmul : Fintype.card Y * (L_in + 1) ≤ 2 ^ 106 * M ^ 9 := by
        have hLin1' : L_in + 1 ≤ 2 ^ 106 * M ^ 8 := by rw [Nat.add_comm]; exact hLin1
        calc Fintype.card Y * (L_in + 1)
            ≤ M * (2 ^ 106 * M ^ 8) := Nat.mul_le_mul hY hLin1'
          _ = 2 ^ 106 * M ^ 9 := mul_M_pow2_pow 106 8 M
      have hc : 1 + 2 ^ 106 ≤ 2 ^ 107 := pow2_add_le (Nat.one_le_pow 106 2 (by decide)) le_rfl
      exact (Nat.add_le_add (by simpa using h1M9) hmul).trans (add_two_pow2_X hc)
    have hM10 : M ^ 10 ≤ M ^ 13 := pow_le_pow_of_one_le hM (by decide)
    calc 2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (L_in + 1))
        ≤ (2 ^ 19 * M) * (2 ^ 107 * M ^ 9) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hinner
      _ = 2 ^ 126 * M ^ 10 := mul_pow2M_pow2_pow 19 107 9 M
      _ ≤ 2 ^ 126 * M ^ 13 := Nat.mul_le_mul_left _ hM10
  have hsumC : 2 ^ 209 + 2 ^ 123 + 2 ^ 126 ≤ 2 ^ 210 :=
    pow2_add3_le le_rfl (pow2_mono (by decide)) (pow2_mono (by decide)) (by decide)
  exact hraw.trans ((Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3).trans (add_three_pow2_X hsumC))

private theorem pairBankPoly_length_bound_zero (P : PairKernelProvider)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : TrackC2.PairBlock Y)
    {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (P.pairKernel B).Rest → W_amb) (yEmb : Y → W_amb)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M)
    (h0 : B.st0.bank.length ≤ M) (h1 : B.st1.bank.length ≤ M) :
    ((P.pairKernel B).bankPoly rEmb yEmb (fun _ => []) (fun _ => [])).length ≤ 2 ^ 104 * M ^ 5 := by
  have hp0 : B.p0.length ≤ M := B.p0_length_le.trans h0
  have hp1 : B.p1.length ≤ M := B.p1_length_le.trans h1
  have hp01 : B.p0.length * B.p1.length ≤ M ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hp0 hp1
  have hraw := P.bankPoly_length_le B rEmb yEmb (fun _ => []) (fun _ => []) (L_in := 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
  have h1M2 : 1 ≤ M ^ 2 := one_le_pow_of_one_le hM
  have hsqBase : 1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length)) ≤ 2 ^ 42 * M ^ 2 := by
    have hinner : 1 + 2 ^ 32 * (B.p0.length * B.p1.length) ≤ 2 ^ 33 * M ^ 2 := by
      have ha : 2 ^ 32 * (B.p0.length * B.p1.length) ≤ 2 ^ 32 * M ^ 2 :=
        Nat.mul_le_mul_left _ hp01
      have hc : 1 + 2 ^ 32 ≤ 2 ^ 33 := pow2_add_le (Nat.one_le_pow 32 2 (by decide)) le_rfl
      exact (Nat.add_le_add (by simpa using h1M2) ha).trans (add_two_pow2_X hc)
    have h256 : 256 * (2 ^ 33 * M ^ 2) = 2 ^ 41 * M ^ 2 := by
      rw [← Nat.mul_assoc]
      have h : 256 * 2 ^ 33 = 2 ^ 41 := by
        change 2 ^ 8 * 2 ^ 33 = 2 ^ 41
        rw [← pow_add]
      rw [h]
    have hc2 : 1 + 2 ^ 41 ≤ 2 ^ 42 := pow2_add_le (Nat.one_le_pow 41 2 (by decide)) le_rfl
    calc 1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))
        ≤ 1 * M ^ 2 + 256 * (2 ^ 33 * M ^ 2) :=
          Nat.add_le_add (by simpa using h1M2) (Nat.mul_le_mul_left 256 hinner)
      _ = 1 * M ^ 2 + 2 ^ 41 * M ^ 2 := by rw [h256]
      _ ≤ 2 ^ 42 * M ^ 2 := add_two_pow2_X hc2
  have ht1 : 2 ^ 19 * B.p0.length * (1 + 0) *
      (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 ≤ 2 ^ 103 * M ^ 5 := by
    have hsq : (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2 ≤ 2 ^ 84 * M ^ 4 := by
      calc (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2
          ≤ (2 ^ 42 * M ^ 2) ^ 2 := Nat.pow_le_pow_left hsqBase 2
        _ = 2 ^ 84 * M ^ 4 := pow_pow2_pow 42 2 2 M
    calc 2 ^ 19 * B.p0.length * (1 + 0) *
          (1 + 256 * (1 + 2 ^ 32 * (B.p0.length * B.p1.length))) ^ 2
        ≤ (2 ^ 19 * M) * (2 ^ 84 * M ^ 4) := by
          simpa using Nat.mul_le_mul (Nat.mul_le_mul_left _ hp0) hsq
      _ = 2 ^ 103 * M ^ 5 := mul_pow2M_pow2_pow 19 84 4 M
  have ht2 : Fintype.card Y * ((0 + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length)) ≤
      2 ^ 21 * M ^ 5 := by
    have ha : 0 + 1 + 8 * B.p0.length ≤ 9 * M := by omega
    have hb : 2 + 2 ^ 16 * B.p1.length ≤ 2 ^ 17 * M := by
      have h2M : 2 ≤ 2 * M := by omega
      have h16 : 2 ^ 16 * B.p1.length ≤ 2 ^ 16 * M := Nat.mul_le_mul_left _ hp1
      have hc : 2 + 2 ^ 16 ≤ 2 ^ 17 := pow2_add_le ((by decide : 2 ≤ 2 ^ 1).trans (pow2_mono (by decide))) le_rfl
      exact (Nat.add_le_add h2M h16).trans (add_two_pow2_X hc)
    have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_of_one_le hM (by decide)
    have hc : 9 * 2 ^ 17 ≤ 2 ^ 21 := mul_pow2_le (by decide : 9 ≤ 2 ^ 4)
    calc Fintype.card Y * ((0 + 1 + 8 * B.p0.length) * (2 + 2 ^ 16 * B.p1.length))
        ≤ M * ((9 * M) * (2 ^ 17 * M)) := Nat.mul_le_mul hY (Nat.mul_le_mul ha hb)
      _ = (9 * 2 ^ 17) * M ^ 3 := by
          rw [show M ^ 3 = M * M * M from by rw [pow_succ, pow_two]]
          ac_rfl
      _ ≤ 2 ^ 21 * M ^ 5 := Nat.mul_le_mul hc hM35
  have ht3 : 2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (0 + 1)) ≤ 2 ^ 20 * M ^ 5 := by
    have hinner : 1 + Fintype.card Y * (0 + 1) ≤ 2 * M := by omega
    have hM25 : M ^ 2 ≤ M ^ 5 := pow_le_pow_of_one_le hM (by decide)
    calc 2 ^ 19 * B.p1.length * (1 + Fintype.card Y * (0 + 1))
        ≤ (2 ^ 19 * M) * (2 * M) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hinner
      _ = (2 ^ 19 * 2) * (M * M) := by ac_rfl
      _ = 2 ^ 20 * M ^ 2 := by rw [← pow_succ, ← pow_two]
      _ ≤ 2 ^ 20 * M ^ 5 := Nat.mul_le_mul_left _ hM25
  have hsumC : 2 ^ 103 + 2 ^ 21 + 2 ^ 20 ≤ 2 ^ 104 :=
    pow2_add3_le le_rfl (pow2_mono (by decide)) (pow2_mono (by decide)) (by decide)
  exact hraw.trans ((Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3).trans (add_three_pow2_X hsumC))

private theorem singleBankPoly_length_bound
    {Y : Type} [Fintype Y] [DecidableEq Y] (S : TrackC2.SingleBlock Y)
    {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (singleBlockKernel S).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M) (h0 : S.st0.bank.length ≤ M)
    (hA : ∀ y, (aIn y).length ≤ 2 ^ 105 * M ^ 8)
    (hB : ∀ y, (bIn y).length ≤ 2 ^ 105 * M ^ 8) :
    ((singleBlockKernel S).bankPoly rEmb yEmb aIn bIn).length ≤ 2 ^ 210 * M ^ 13 := by
  have hraw := singleBlockKernel_bankPoly_length_of_bank S rEmb yEmb aIn bIn hA hB
  let L_in := 2 ^ 105 * M ^ 8
  have h1M8 : 1 ≤ M ^ 8 := one_le_pow_of_one_le hM
  have hLin1 : 1 + L_in ≤ 2 ^ 106 * M ^ 8 := by
    have hc : 1 + 2 ^ 105 ≤ 2 ^ 106 := pow2_add_le (Nat.one_le_pow 105 2 (by decide)) le_rfl
    exact (Nat.add_le_add (by simpa using h1M8) le_rfl).trans (add_two_pow2_X hc)
  have ht1 : 2 ^ 19 * S.st0.bank.length * (1 + L_in) ≤ 2 ^ 125 * M ^ 9 := by
    calc 2 ^ 19 * S.st0.bank.length * (1 + L_in)
        ≤ (2 ^ 19 * M) * (2 ^ 106 * M ^ 8) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h0) hLin1
      _ = 2 ^ 125 * M ^ 9 := mul_pow2M_pow2_pow 19 106 8 M
  have ht2 : Fintype.card Y * (L_in + 1 + 8 * S.st0.bank.length) ≤ 2 ^ 106 * M ^ 9 := by
    have ha : L_in + 1 + 8 * S.st0.bank.length ≤ 2 ^ 106 * M ^ 8 := by
      have h08 : S.st0.bank.length ≤ M ^ 8 := le_pow_of_le hM h0 (by decide)
      have hc : 2 ^ 105 + 1 + 8 ≤ 2 ^ 106 :=
        pow2_add3_le le_rfl (Nat.one_le_pow 104 2 (by decide))
          ((by decide : 8 ≤ 2 ^ 3).trans (pow2_mono (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.add_le_add le_rfl (by simpa using h1M8))
        (Nat.mul_le_mul_left 8 h08)).trans (add_three_pow2_X hc)
    calc Fintype.card Y * (L_in + 1 + 8 * S.st0.bank.length)
        ≤ M * (2 ^ 106 * M ^ 8) := Nat.mul_le_mul hY ha
      _ = 2 ^ 106 * M ^ 9 := mul_M_pow2_pow 106 8 M
  have hM9 : M ^ 9 ≤ M ^ 13 := pow_le_pow_of_one_le hM (by decide)
  have hc : 2 ^ 125 + 2 ^ 106 ≤ 2 ^ 210 :=
    (pow2_add_le le_rfl (pow2_mono (by decide))).trans (pow2_mono (by decide))
  exact hraw.trans ((Nat.add_le_add ht1 ht2).trans
    ((add_two_pow2_X hc).trans (Nat.mul_le_mul_left _ hM9)))

/-- Uniform `Direct99.totalSize` bound for any `PassCore.assemblePass` whose blocks satisfy
the per-block wire, delta, and bank bounds in parameter `M ≥ 1`. -/
private theorem assemblePass_totalSize_le
    {Y : Type} [Fintype Y] [DecidableEq Y]
    {B : ℕ} (hB : 0 < B) (blocks : Fin B → BlockKernel Y)
    {M : ℕ} (hM : 1 ≤ M) (hY : Fintype.card Y ≤ M) (hB_le : B ≤ M)
    (hWire : ∀ j : Fin B,
      Fintype.card (ParallelChoi (blocks j).catArity) +
        threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
        Fintype.card (blocks j).Aux +
        784 * (blocks j).sw.length ≤
        (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2)
    (hDelta : ∀ j : Fin B, ∀ y : Y,
      ((blocks j).deltaA y).length ≤ 2 ^ 104 * M ^ 6 ∧
        ((blocks j).deltaB y).length ≤ 2 ^ 104 * M ^ 6)
    (hBank : ∀ j : Fin B, (PassCore.blockStep hB blocks j).bank.length ≤ 2 ^ 210 * M ^ 13) :
    Direct99.totalSize (PassCore.assemblePass hB blocks).nextChain ≤
      assemblyPassConst * M ^ assemblyPassExp := by
  have hM13 : M ≤ M ^ 3 := le_pow_of_le hM le_rfl (by decide)
  have hM314 : M ^ 3 ≤ M ^ 14 := pow_le_pow_of_one_le hM (by decide)
  have hM914 : M ^ 9 ≤ M ^ 14 := pow_le_pow_of_one_le hM (by decide)
  have hM114 : M ≤ M ^ 14 := le_pow_of_le hM le_rfl (by decide)
  have h1M2 : 1 ≤ M ^ 2 := one_le_pow_of_one_le hM
  have h1M14 : 1 ≤ M ^ 14 := one_le_pow_of_one_le hM
  have hW : Fintype.card (PassCore.assemblePass hB blocks).nextChain.reg.Wire ≤
      (2 * threeLevelWidthConstant + 2 ^ 45) * M ^ 3 := by
    have hcard := PassCore.assemblePass_card_wire_le hB blocks
    have hsum :
        (∑ j : Fin B,
          (Fintype.card (ParallelChoi (blocks j).catArity) +
            threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
            Fintype.card (blocks j).Aux +
            784 * (blocks j).sw.length)) ≤
        (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 3 := by
      calc _ ≤ ∑ _j : Fin B, (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 :=
            Finset.sum_le_sum fun j _ => hWire j
        _ = B * ((2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2) := by simp
        _ ≤ M * ((2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2) :=
            Nat.mul_le_mul_right _ hB_le
        _ = (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 3 := by
            rw [Nat.mul_left_comm, ← pow_succ']
    have h3Y : 3 * Fintype.card Y ≤ 3 * M ^ 3 := Nat.mul_le_mul_left 3 (hY.trans hM13)
    have hc : 3 + 2 ^ 44 ≤ 2 ^ 45 :=
      pow2_add_le ((by decide : 3 ≤ 2 ^ 2).trans (pow2_mono (by decide))) le_rfl
    calc Fintype.card (PassCore.assemblePass hB blocks).nextChain.reg.Wire
        ≤ 3 * M ^ 3 + (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 3 :=
          hcard.trans (Nat.add_le_add h3Y hsum)
      _ = 2 * threeLevelWidthConstant * M ^ 3 + (3 * M ^ 3 + 2 ^ 44 * M ^ 3) := by
          rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * threeLevelWidthConstant * M ^ 3 + 2 ^ 45 * M ^ 3 :=
          Nat.add_le_add_left (add_two_pow2_X hc) _
      _ = (2 * threeLevelWidthConstant + 2 ^ 45) * M ^ 3 := (Nat.add_mul ..).symm
  have hMono : (PassCore.assemblePass hB blocks).nextChain.totalMonomials ≤ 2 ^ 211 * M ^ 14 := by
    have hm := PassCore.assemblePass_totalMonomials_le hB blocks
      (L_bank := 2 ^ 210 * M ^ 13) (L_delta := 2 ^ 104 * M ^ 6)
      hBank (fun j y => (hDelta j y).1) (fun j y => (hDelta j y).2)
    have h1 : B * (2 ^ 210 * M ^ 13) ≤ 2 ^ 210 * M ^ 14 := by
      calc B * (2 ^ 210 * M ^ 13)
          ≤ M * (2 ^ 210 * M ^ 13) := Nat.mul_le_mul_right _ hB_le
        _ = 2 ^ 210 * M ^ 14 := mul_M_pow2_pow 210 13 M
    have h2 : Fintype.card Y * ((2 * B * Fintype.card Y + 1) * (2 ^ 104 * M ^ 6)) ≤
        2 ^ 106 * M ^ 14 := by
      have hBY : 2 * B * Fintype.card Y + 1 ≤ 2 ^ 2 * M ^ 2 := by
        have hbm : B * Fintype.card Y ≤ M ^ 2 := by
          simpa [pow_two] using Nat.mul_le_mul hB_le hY
        have h2bm : 2 * B * Fintype.card Y ≤ 2 * M ^ 2 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hbm
        calc 2 * B * Fintype.card Y + 1
            ≤ 2 * M ^ 2 + 1 * M ^ 2 := Nat.add_le_add h2bm (by simpa using h1M2)
          _ = 3 * M ^ 2 := (Nat.add_mul 2 1 (M ^ 2)).symm
          _ ≤ 2 ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (by decide)
      have hprod : (2 * B * Fintype.card Y + 1) * (2 ^ 104 * M ^ 6) ≤ 2 ^ 106 * M ^ 8 := by
        calc (2 * B * Fintype.card Y + 1) * (2 ^ 104 * M ^ 6)
            ≤ (2 ^ 2 * M ^ 2) * (2 ^ 104 * M ^ 6) := Nat.mul_le_mul_right _ hBY
          _ = 2 ^ 106 * M ^ 8 := mul_pow2_pow 2 2 104 6 M
      calc Fintype.card Y * ((2 * B * Fintype.card Y + 1) * (2 ^ 104 * M ^ 6))
          ≤ M * (2 ^ 106 * M ^ 8) := Nat.mul_le_mul hY hprod
        _ = 2 ^ 106 * M ^ 9 := mul_M_pow2_pow 106 8 M
        _ ≤ 2 ^ 106 * M ^ 14 := Nat.mul_le_mul_left _ hM914
    have hc : 2 ^ 210 + 2 ^ 106 ≤ 2 ^ 211 := pow2_add_le le_rfl (pow2_mono (by decide))
    exact hm.trans ((Nat.add_le_add h1 h2).trans (add_two_pow2_X hc))
  have hLen : (PassCore.assemblePass hB blocks).nextChain.steps.length ≤ 2 * M ^ 14 := by
    rw [PassCore.assemblePass_steps_length]
    calc B + 1 ≤ 1 * M ^ 14 + 1 * M ^ 14 :=
          Nat.add_le_add (by simpa using hB_le.trans hM114) (by simpa using h1M14)
      _ = 2 * M ^ 14 := (Nat.add_mul 1 1 (M ^ 14)).symm
  have hW14 : Fintype.card (PassCore.assemblePass hB blocks).nextChain.reg.Wire ≤
      (2 * threeLevelWidthConstant + 2 ^ 45) * M ^ 14 :=
    hW.trans (Nat.mul_le_mul_left _ hM314)
  exact add_three_assemblyPassConstOf hW14 hMono hLen

set_option backward.isDefEq.respectTransparency false in
private theorem factory_eq_mpr_cleanup {W : Type} [Fintype W] [DecidableEq W]
    {s₁ s₂ : Ket W} {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (congrArg (fun s => FactorySplit s b i) h) f).cleanup = f.cleanup := by
  subst h; rfl

theorem emptyPass_factory_tslots (Y : Type) [Fintype Y] [DecidableEq Y] :
    FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 (PassCore.emptyPass Y).factory.prepare ∧
    FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 (PassCore.emptyPass Y).factory.cleanup :=
  ⟨FactoryTSlots23.TSlots.nil, FactoryTSlots23.TSlots.nil⟩

set_option backward.isDefEq.respectTransparency false in
theorem assemblePass_factory_tslots {Y : Type} [Fintype Y] [DecidableEq Y]
    {B : ℕ} (hB : 0 < B) (blocks : Fin B → BlockKernel Y) :
    FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 (PassCore.assemblePass hB blocks).factory.prepare ∧
    FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 (PassCore.assemblePass hB blocks).factory.cleanup := by
  have hprep :
      run ((PassCore.resSplit blocks).prepare ++ (PassCore.resSplit blocks).finish.program)
        (Relay.vacuum (PassCore.ResWire blocks)) =
      UnswitchedBridge.factory23CubicKet (PassCore.allCatArity blocks)
        (PassCore.allCPre blocks) (PassCore.allSw blocks) := by
    rw [run_append]
    exact (PassCore.resSplit blocks).prepared
  unfold PassCore.assemblePass
  dsimp only
  rw [PassCore.factory_eq_mpr_prepare hprep, factory_eq_mpr_cleanup hprep]
  have hpar := FactoryTSlots23.parallelSiteFactory23_tslots
    (PassCore.allCatArity blocks) (PassCore.allCatArity_le blocks)
  exact FactoryTSlots23.factorySplit23_with_cubic_tslots (PassCore.fac23 blocks)
    (PassCore.allCPre blocks) (PassCore.allCPre_clifford blocks)
    (PassCore.allSw blocks) (PassCore.allSw_deg blocks) hpar.1 hpar.2

set_option backward.isDefEq.respectTransparency false in
theorem collapse32Core_factory_tslots {W : Type} [Fintype W] [DecidableEq W]
    (K0 : BlockKernel W) (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1])
    (wt : W → ℕ) (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x) (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7
      (collapse32Core K0 st0 st1 st2 hst2_bdy hK0_steps wt hwt_deltaA hwt_pos hwt_st2).factory.prepare ∧
    FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7
      (collapse32Core K0 st0 st1 st2 hst2_bdy hK0_steps wt hwt_deltaA hwt_pos hwt_st2).factory.cleanup := by
  have hprep :
      run ((Collapse32Core.resSplit K0).prepare ++ (Collapse32Core.resSplit K0).finish.program)
        (Relay.vacuum (Collapse32Core.ResWire K0)) =
      UnswitchedBridge.factory23CubicKet K0.catArity
        (Collapse32Core.cPreTot K0) (Collapse32Core.swLifted K0) := by
    rw [run_append]
    exact (Collapse32Core.resSplit K0).prepared
  unfold collapse32Core
  dsimp only
  rw [PassCore.factory_eq_mpr_prepare hprep, factory_eq_mpr_cleanup hprep]
  have hpar := FactoryTSlots23.parallelSiteFactory23_tslots K0.catArity K0.catArity_le
  exact FactoryTSlots23.factorySplit23_with_cubic_tslots (Collapse32Core.fac23 K0)
    (Collapse32Core.cPreTot K0) (Collapse32Core.cPreTot_clifford K0)
    (Collapse32Core.swLifted K0) (Collapse32Core.swLifted_deg K0) hpar.1 hpar.2

private theorem pass_cast_left_right_tslots {r₁ r₂ : Register}
    {ss₁ ss₁' : List (CliffordStep r₁.Wire)} {ss₂ ss₂' : List (CliffordStep r₂.Wire)}
    (h₁ : ss₁ = ss₁') (h₂ : ss₂ = ss₂')
    (u : Paper.Composition.Pass (CliffordChain.banks r₁ ss₁) (CliffordChain.banks r₂ ss₂))
    (hc : u.cliffords)
    (f : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) 23 true)
    (he : EntranceClocks 23 f.prepare)
    (ht : FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
      FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup) :
    ∃ (v : Paper.Composition.Pass (CliffordChain.banks r₁ ss₁') (CliffordChain.banks r₂ ss₂')),
      v.cliffords ∧
      ∃ (f' : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) 23 true),
        EntranceClocks 23 f'.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f'.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f'.cleanup := by
  subst h₁; subst h₂
  exact ⟨u, hc, f, he, ht.1, ht.2⟩

private theorem pass_append_bundle_tslots {x y z : Active}
    (u : Paper.Composition.Pass x y) (hu : u.cliffords)
    (fu : FactorySplit (Circuit.run u.prep (Relay.vacuum u.resource.Wire)) 23 true)
    (eu : EntranceClocks 23 fu.prepare)
    (tu : FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 fu.prepare ∧
      FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 fu.cleanup)
    (v : Paper.Composition.Pass y z) (hv : v.cliffords)
    (fv : FactorySplit (Circuit.run v.prep (Relay.vacuum v.resource.Wire)) 23 true)
    (ev : EntranceClocks 23 fv.prepare)
    (tv : FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 fv.prepare ∧
      FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 fv.cleanup) :
    (u.append v).cliffords ∧
    ∃ (f : FactorySplit (Circuit.run (u.append v).prep (Relay.vacuum (u.append v).resource.Wire)) 23 true),
      EntranceClocks 23 f.prepare ∧
      FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
      FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup :=
  have hts := FactoryTSlots23.FactorySplit.appendPass_tslots u v fu fv tu tv
  ⟨(Chain.snoc (Chain.first u) v).fold_cliffords ⟨hu, hv⟩,
    FactorySplit.appendPass u v fu fv,
    CliffordTurn.appendPass_entrance_clocks_any u v fu fv eu ev,
    hts.1, hts.2⟩

end ArithHelpers

/-! ## 3. General Pairing Pass (`pairingPassOfProvider`) -/

section PairingPass

private theorem blockKernel_wire_le_of_eq {Y : Type} [Fintype Y] [DecidableEq Y]
    {k₁ k₂ : BlockKernel Y} {C : ℕ} (h : k₁ = k₂)
    (hle : Fintype.card (ParallelChoi k₂.catArity) +
      threeLevelWidthConstant * Fintype.card k₂.CatIdx +
      Fintype.card k₂.Aux + 784 * k₂.sw.length ≤ C) :
    Fintype.card (ParallelChoi k₁.catArity) +
      threeLevelWidthConstant * Fintype.card k₁.CatIdx +
      Fintype.card k₁.Aux + 784 * k₁.sw.length ≤ C := by
  subst h; exact hle

private theorem blockKernel_delta_le_of_eq {Y : Type} [Fintype Y] [DecidableEq Y]
    {k₁ k₂ : BlockKernel Y} {y : Y} {C : ℕ} (h : k₁ = k₂)
    (hle : (k₂.deltaA y).length ≤ C ∧ (k₂.deltaB y).length ≤ C) :
    (k₁.deltaA y).length ≤ C ∧ (k₁.deltaB y).length ≤ C := by
  subst h; exact hle

private theorem blockKernel_bankPoly_le_of_eq {Y W_amb : Type}
    [Fintype Y] [DecidableEq Y] [DecidableEq W_amb]
    {k₁ k₂ : BlockKernel Y} {C : ℕ} (h : k₁ = k₂)
    (rEmb : k₁.Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hle : ∀ rEmb' : k₂.Rest → W_amb, (k₂.bankPoly rEmb' yEmb aIn bIn).length ≤ C) :
    (k₁.bankPoly rEmb yEmb aIn bIn).length ≤ C := by
  subst h; exact hle rEmb

private theorem finRange_take_succ {B k : ℕ} (hk : k < B) :
    (List.finRange B).take (k + 1) = (List.finRange B).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one]
  have hget : (List.finRange B)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]
    simp
  rw [hget]
  rfl

private theorem list_take_succ_of_lt {α : Type*} (ls : List α) {k : ℕ} (hk : k < ls.length) :
    ls.take (k + 1) = ls.take k ++ [ls[k]'hk] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- General budget-23 pairing pass reducing any degree-≤-8 `RichChain` of length `m`
to length `pairCount m = (m + 1) / 2 + 1` with uniform polynomial `totalSize` bound
and certified `prepSlots7` / `cleanSlots7` factory T-clock slots. -/
theorem pairingPassOfProvider_tslots (P : PairKernelProvider) (c : RichChain)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (c' : RichChain)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks c'.reg c'.toCliffordSteps)),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup ∧
        c'.steps.length = pairCount c.steps.length ∧
        (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
        Direct99.totalSize c' ≤ assemblyPassConst * (Direct99.totalSize c + 1) ^ assemblyPassExp := by
  let Y := c.reg.Wire
  let M := Direct99.totalSize c + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  have hY : Fintype.card Y ≤ M := card_wire_le_totalSize_succ c
  by_cases hlen : c.steps.length = 0
  · have hnil : c.steps = [] := List.eq_nil_of_length_eq_zero hlen
    let res := PassCore.emptyPass Y
    have hsteps_eq : ([] : List (RichStep Y)).map RichStep.toCliffordStep = c.toCliffordSteps := by
      simp [RichChain.toCliffordSteps, hnil]
    obtain ⟨step, hcliff, f, hent, htp, htc⟩ :=
      pass_cast_left_right_tslots (r₁ := c.reg) (r₂ := res.nextChain.reg)
        hsteps_eq rfl res.pass res.cliff res.factory res.ent (emptyPass_factory_tslots Y)
    refine ⟨res.nextChain, step, hcliff, f, hent, htp, htc, ?_, res.all_deg_le_eight, ?_⟩
    · rw [res.steps_length, hlen]
      rfl
    · have hsz : Direct99.totalSize res.nextChain = Fintype.card Y + 1 := by
        unfold Direct99.totalSize RichChain.mass
        rw [PassCore.emptyPass_wire_card, PassCore.emptyPass_totalMonomials, res.steps_length]
      have hcard_le : Fintype.card Y + 1 ≤ M := by
        dsimp only [Y, M]
        unfold Direct99.totalSize RichChain.mass
        omega
      rw [hsz]
      calc Fintype.card Y + 1
          ≤ M := hcard_le
        _ ≤ M ^ assemblyPassExp := le_pow_of_le hM le_rfl assemblyPassExp_pos
        _ = 1 * M ^ assemblyPassExp := (Nat.one_mul _).symm
        _ ≤ assemblyPassConst * M ^ assemblyPassExp :=
            Nat.mul_le_mul_right _ assemblyPassConst_pos
  · have hpos : 0 < c.steps.length := Nat.pos_of_ne_zero hlen
    let B : ℕ := (c.steps.length + 1) / 2
    have hB : 0 < B := by dsimp [B]; omega
    have hB_le : B ≤ M := by
      have h1 : B ≤ c.steps.length := by dsimp [B]; omega
      exact h1.trans (steps_length_le_totalSize_succ c)
    let blocks : Fin B → BlockKernel Y := fun j =>
      if h : 2 * j.val + 1 < c.steps.length then
        P.pairKernel
          { st0 := c.steps[2 * j.val]'(by omega)
            st1 := c.steps[2 * j.val + 1]'h
            h0 := hdeg _ (List.getElem_mem _)
            h1 := hdeg _ (List.getElem_mem _) }
      else
        singleBlockKernel
          { st0 := c.steps[2 * j.val]'(by dsimp [B] at j; omega)
            h0 := hdeg _ (List.getElem_mem _) }
    have hOld : PassCore.OldSteps blocks = c.steps := by
      have htake : ∀ k ≤ B,
          ((List.finRange B).take k).flatMap (fun j => (blocks j).steps) = c.steps.take (2 * k) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hklt : k < B := by omega
          rw [finRange_take_succ hklt, List.flatMap_append, ih (by omega),
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          dsimp only [blocks]
          by_cases h2 : 2 * k + 1 < c.steps.length
          · simp only [h2, ↓reduceDIte]
            rw [P.steps_eq]
            have h2k : 2 * k < c.steps.length := by omega
            have h1 := list_take_succ_of_lt c.steps h2k
            have h2' := list_take_succ_of_lt c.steps h2
            change c.steps.take (2 * k) ++ [c.steps[2 * k]'h2k, c.steps[2 * k + 1]'h2] =
              c.steps.take (2 * (k + 1))
            have hsplit : [c.steps[2 * k]'h2k, c.steps[2 * k + 1]'h2] =
                [c.steps[2 * k]'h2k] ++ [c.steps[2 * k + 1]'h2] := rfl
            rw [hsplit, ← List.append_assoc, ← h1, ← h2']
            congr 1
          · simp only [h2, ↓reduceDIte]
            have h2k : 2 * k < c.steps.length := by dsimp [B] at hklt; omega
            have h1 := list_take_succ_of_lt c.steps h2k
            have heq1 : c.steps.length ≤ 2 * k + 1 := by omega
            have heq2 : c.steps.length ≤ 2 * (k + 1) := by omega
            change c.steps.take (2 * k) ++ [c.steps[2 * k]'h2k] = c.steps.take (2 * (k + 1))
            rw [← h1, List.take_of_length_le heq1, List.take_of_length_le heq2]
      have hfull := htake B le_rfl
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by dsimp [B]; omega)] at hfull
      exact hfull
    let res := PassCore.assemblePass hB blocks
    have hsteps_eq :
        (PassCore.OldSteps blocks).map RichStep.toCliffordStep = c.toCliffordSteps := by
      rw [hOld]
      rfl
    obtain ⟨step, hcliff, f, hent, htp, htc⟩ :=
      pass_cast_left_right_tslots (r₁ := c.reg) (r₂ := res.nextChain.reg)
        hsteps_eq rfl res.pass res.cliff res.factory res.ent
        (assemblePass_factory_tslots hB blocks)
    have hWire : ∀ j : Fin B,
        Fintype.card (ParallelChoi (blocks j).catArity) +
          threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
          Fintype.card (blocks j).Aux +
          784 * (blocks j).sw.length ≤
          (2 * threeLevelWidthConstant + 2 ^ 44) * M ^ 2 := by
      intro j
      by_cases h2 : 2 * j.val + 1 < c.steps.length
      · let Bp : TrackC2.PairBlock Y :=
          { st0 := c.steps[2 * j.val]'(by omega)
            st1 := c.steps[2 * j.val + 1]'h2
            h0 := hdeg _ (List.getElem_mem _)
            h1 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = P.pairKernel Bp := by
          simp only [blocks, h2, ↓reduceDIte, Bp]
        exact blockKernel_wire_le_of_eq hbj <|
          pairBlock_wire_bound P Bp hM hY
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
      · let Sb : TrackC2.SingleBlock Y :=
          { st0 := c.steps[2 * j.val]'(by dsimp [B] at j; omega)
            h0 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = singleBlockKernel Sb := by
          simp only [blocks, h2, ↓reduceDIte, Sb]
        exact blockKernel_wire_le_of_eq hbj <|
          singleBlock_wire_bound Sb hM hY
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
    have hDelta : ∀ j : Fin B, ∀ y : Y,
        ((blocks j).deltaA y).length ≤ 2 ^ 104 * M ^ 6 ∧
          ((blocks j).deltaB y).length ≤ 2 ^ 104 * M ^ 6 := by
      intro j y
      by_cases h2 : 2 * j.val + 1 < c.steps.length
      · let Bp : TrackC2.PairBlock Y :=
          { st0 := c.steps[2 * j.val]'(by omega)
            st1 := c.steps[2 * j.val + 1]'h2
            h0 := hdeg _ (List.getElem_mem _)
            h1 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = P.pairKernel Bp := by
          simp only [blocks, h2, ↓reduceDIte, Bp]
        have hbd := pairDeltaBound_le Bp hM hY
          (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
          (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
        exact blockKernel_delta_le_of_eq hbj
          ⟨(P.deltaA_length_le Bp y).trans hbd, (P.deltaB_length_le Bp y).trans hbd⟩
      · let Sb : TrackC2.SingleBlock Y :=
          { st0 := c.steps[2 * j.val]'(by dsimp [B] at j; omega)
            h0 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = singleBlockKernel Sb := by
          simp only [blocks, h2, ↓reduceDIte, Sb]
        have hbd := singleDelta_le Sb hM hY
          (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
        exact blockKernel_delta_le_of_eq hbj
          ⟨(singleBlockKernel_deltaA_length_of_bank Sb y).trans hbd,
           (singleBlockKernel_deltaB_length_of_bank Sb y).trans hbd⟩
    have hFrame : ∀ (j : Fin B) (y : Y),
        (polyMap (PassCore.transcriptEmb hB blocks) (PassCore.frameA blocks j.val y)).length ≤
          2 ^ 105 * M ^ 8 ∧
        (polyMap (PassCore.transcriptEmb hB blocks) (PassCore.frameB blocks j.val y)).length ≤
          2 ^ 105 * M ^ 8 := by
      intro j y
      have h1M2 : 1 ≤ M ^ 2 := one_le_pow_of_one_le hM
      have hjm : j.val * Fintype.card Y + 1 ≤ 2 * M ^ 2 := by
        have h1 : j.val * Fintype.card Y ≤ M ^ 2 := by
          simpa [pow_two] using Nat.mul_le_mul ((Nat.le_of_lt j.isLt).trans hB_le) hY
        omega
      have hA := PassCore.frameA_length_le blocks (L_delta := 2 ^ 104 * M ^ 6)
        (fun i z => (hDelta i z).1) j.val y
      have hB' := PassCore.frameB_length_le blocks (L_delta := 2 ^ 104 * M ^ 6)
        (fun i z => (hDelta i z).1) (fun i z => (hDelta i z).2) j.val y
      rw [length_polyMap, length_polyMap]
      constructor
      · calc (PassCore.frameA blocks j.val y).length
            ≤ j.val * Fintype.card Y * (2 ^ 104 * M ^ 6) := hA
          _ ≤ (2 ^ 1 * M ^ 2) * (2 ^ 104 * M ^ 6) :=
              Nat.mul_le_mul_right _ (by simp only [pow_one]; omega)
          _ = 2 ^ 105 * M ^ 8 := mul_pow2_pow 1 2 104 6 M
      · calc (PassCore.frameB blocks j.val y).length
            ≤ (j.val * Fintype.card Y + 1) * (2 ^ 104 * M ^ 6) := hB'
          _ ≤ (2 ^ 1 * M ^ 2) * (2 ^ 104 * M ^ 6) :=
              Nat.mul_le_mul_right _ (by simpa [pow_one] using hjm)
          _ = 2 ^ 105 * M ^ 8 := mul_pow2_pow 1 2 104 6 M
    have hBank : ∀ j : Fin B, (PassCore.blockStep hB blocks j).bank.length ≤ 2 ^ 210 * M ^ 13 := by
      intro j
      change ((blocks j).bankPoly (PassCore.restEmb hB blocks j) (PassCore.yInEmb hB blocks j)
        (fun y => polyMap (PassCore.transcriptEmb hB blocks) (PassCore.frameA blocks j.val y))
        (fun y => polyMap (PassCore.transcriptEmb hB blocks) (PassCore.frameB blocks j.val y))).length ≤ _
      by_cases h2 : 2 * j.val + 1 < c.steps.length
      · let Bp : TrackC2.PairBlock Y :=
          { st0 := c.steps[2 * j.val]'(by omega)
            st1 := c.steps[2 * j.val + 1]'h2
            h0 := hdeg _ (List.getElem_mem _)
            h1 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = P.pairKernel Bp := by
          simp only [blocks, h2, ↓reduceDIte, Bp]
        exact blockKernel_bankPoly_le_of_eq hbj _ _ _ _ fun rEmb' =>
          pairBankPoly_length_bound P Bp rEmb' _ _ _ hM hY
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
            (fun y => (hFrame j y).1) (fun y => (hFrame j y).2)
      · let Sb : TrackC2.SingleBlock Y :=
          { st0 := c.steps[2 * j.val]'(by dsimp [B] at j; omega)
            h0 := hdeg _ (List.getElem_mem _) }
        have hbj : blocks j = singleBlockKernel Sb := by
          simp only [blocks, h2, ↓reduceDIte, Sb]
        exact blockKernel_bankPoly_le_of_eq hbj _ _ _ _ fun rEmb' =>
          singleBankPoly_length_bound Sb rEmb' _ _ _ hM hY
            (mem_steps_bank_length_le_totalSize_succ c (List.getElem_mem _))
            (fun y => (hFrame j y).1) (fun y => (hFrame j y).2)
    refine ⟨res.nextChain, step, hcliff, f, hent, htp, htc, ?_, res.all_deg_le_eight, ?_⟩
    · rw [res.steps_length]
      rfl
    · exact assemblePass_totalSize_le hB blocks hM hY hB_le hWire hDelta hBank

/-- General budget-23 pairing pass reducing any degree-≤-8 `RichChain` of length `m`
to length `pairCount m = (m + 1) / 2 + 1` with uniform polynomial `totalSize` bound. -/
theorem pairingPassOfProvider (P : PairKernelProvider) (c : RichChain)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (c' : RichChain)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks c'.reg c'.toCliffordSteps)),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        c'.steps.length = pairCount c.steps.length ∧
        (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
        Direct99.totalSize c' ≤ assemblyPassConst * (Direct99.totalSize c + 1) ^ assemblyPassExp := by
  obtain ⟨c', step, hcliff, f, hent, _, _, hlen, hdeg', hsz⟩ :=
    pairingPassOfProvider_tslots P c hdeg
  exact ⟨c', step, hcliff, f, hent, hlen, hdeg', hsz⟩

end PairingPass

/-! ## 4. 3-to-2 Terminal Collapse (`collapse32OfProvider`) -/

section Collapse32

private theorem sum_map_le_mul_c {α : Type*} (m : List α) (wt : α → ℕ) {c : ℕ}
    (h : ∀ w ∈ m, wt w ≤ c) : (m.map wt).sum ≤ m.length * c := by
  induction m with
  | nil => simp
  | cons a ms ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : wt a ≤ c := h a List.mem_cons_self
    have hms := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    omega

private theorem polyLin_weighted {Y W : Type} [Fintype Y] [DecidableEq Y]
    {M : Y → Y → Bool} {p : Y → Bank.Poly W} {wt : W → ℕ} {C : ℕ}
    (hp : ∀ z, ∀ m ∈ p z, (m.map wt).sum ≤ C) (y : Y)
    {m : List W} (hm : m ∈ polyLin M p y) :
    (m.map wt).sum ≤ C := by
  obtain ⟨q, hq, hm'⟩ := List.mem_flatten.mp hm
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  split_ifs at hm'
  · exact hp z m hm'
  · cases hm'

private theorem polyTermWrite_weighted {Y T W : Type} [Fintype Y]
    (emb : T ⊕ (Y ⊕ Y) → W) (wt : W → ℕ)
    (a b : Y → Bank.Poly T) {C : ℕ}
    (ha : ∀ y, ∀ m ∈ a y, (m.map (wt ∘ emb ∘ Sum.inl)).sum ≤ C)
    (hb : ∀ y, ∀ m ∈ b y, (m.map (wt ∘ emb ∘ Sum.inl)).sum ≤ C)
    (hta : ∀ y, wt (emb (.inr (.inl y))) ≤ 1)
    (htb : ∀ y, wt (emb (.inr (.inr y))) ≤ 1)
    {m : List W} (hm : m ∈ polyMap emb (polyTermWrite a b)) :
    (m.map wt).sum ≤ C + 1 := by
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  rw [List.map_map]
  rcases List.mem_append.mp hm₀ with h1 | h2
  · obtain ⟨q, hq, hm1⟩ := List.mem_flatten.mp h1
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm2
    obtain rfl := List.mem_singleton.mp hv
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    simp only [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hA := ha y u₀ hu₀
    have hT := hta y
    exact Nat.add_le_add hA hT
  · obtain ⟨q, hq, hm1⟩ := List.mem_flatten.mp h2
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm2
    obtain rfl := List.mem_singleton.mp hv
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    simp only [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hB := hb y u₀ hu₀
    have hT := htb y
    exact Nat.add_le_add hB hT

private theorem pairWeight_le_four {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) (x : W) : pairWeight B x ≤ 4 := by
  classical
  unfold pairWeight
  split_ifs <;> decide

private theorem pairWeight_le_two_of_fixedOn_st1 {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) {x : W} (h1 : FixedOn B.st1.table x) : pairWeight B x ≤ 2 := by
  classical
  unfold pairWeight
  rw [ite_eq_left h1]
  split_ifs <;> decide

private theorem pairWeight_eq_one_of_fixedOn_both {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) {x : W}
    (h0 : FixedOn B.st0.table x) (h1 : FixedOn B.st1.table x) : pairWeight B x = 1 := by
  classical
  unfold pairWeight
  rw [ite_eq_left h1, ite_eq_left h0]

private theorem finRange_two :
    List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl

private theorem collapse32_stage2 (P : PairKernelProvider)
    (r₁ : Register)
    (s0 s1 s2 : RichStep r₁.Wire)
    (hs0_deg : Bank.degreeLE s0.bank 8)
    (hs1_deg : Bank.degreeLE s1.bank 8)
    (hs2_deg5 : Bank.degreeLE s2.bank 5)
    (hs2_bdy : s2.boundary = [])
    (hwt_s2 : ∀ m ∈ s2.bank, (m.map (pairWeight ⟨s0, s1, hs0_deg, hs1_deg⟩)).sum ≤ 9)
    {M₁ : ℕ} (hM₁ : 1 ≤ M₁)
    (hW1_le : Fintype.card r₁.Wire ≤ M₁)
    (hs0_le : s0.bank.length ≤ M₁)
    (hs1_le : s1.bank.length ≤ M₁)
    (hs2_le : s2.bank.length ≤ M₁) :
    ∃ (r' : Register) (st''0 st''1 : CliffordStep r'.Wire)
      (pass2 : Paper.Composition.Pass
        (CliffordChain.banks r₁ [s0.toCliffordStep, s1.toCliffordStep, s2.toCliffordStep])
        (CliffordChain.banks r' [st''0, st''1])),
      pass2.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run pass2.prep (Relay.vacuum pass2.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup ∧
        Bank.degreeLE st''0.bank 8 ∧
        Bank.degreeLE st''1.bank 9 ∧
        Fintype.card r'.Wire + st''0.bank.length + st''1.bank.length ≤
          collapseStage2Const * M₁ ^ collapseStage2Exp := by
  rcases r₁ with ⟨W1, hFin, hDec⟩
  let _ : Fintype W1 := hFin
  let _ : DecidableEq W1 := hDec
  let B12 : TrackC2.PairBlock W1 := ⟨s0, s1, hs0_deg, hs1_deg⟩
  let wt : W1 → ℕ := pairWeight B12
  let K12 := P.pairKernel B12
  let res2 := collapse32Core K12 s0 s1 s2 hs2_bdy (P.steps_eq B12) wt
    (P.deltaA_deg_pairWeight B12) (pairWeight_pos B12) hwt_s2
  have hts2 := collapse32Core_factory_tslots K12 s0 s1 s2 hs2_bdy (P.steps_eq B12) wt
    (P.deltaA_deg_pairWeight B12) (pairWeight_pos B12) hwt_s2
  have hWire2 : Fintype.card res2.nextReg.Wire ≤
      (2 * threeLevelWidthConstant + 2 ^ 45) * M₁ ^ 2 := by
    have hc2 := collapse32Core_card_wire_le K12 s0 s1 s2 hs2_bdy (P.steps_eq B12) wt
      (P.deltaA_deg_pairWeight B12) (pairWeight_pos B12) hwt_s2
    have hpb := pairBlock_wire_bound P B12 hM₁ hW1_le hs0_le hs1_le
    have hW1_sq : Fintype.card W1 ≤ M₁ ^ 2 := le_pow_of_le hM₁ hW1_le (by decide)
    have hc : 3 + 2 ^ 44 ≤ 2 ^ 45 :=
      pow2_add_le ((by decide : 3 ≤ 2 ^ 2).trans (pow2_mono (by decide))) le_rfl
    calc Fintype.card res2.nextReg.Wire
        ≤ Fintype.card W1 + Fintype.card (ParallelChoi K12.catArity) +
            threeLevelWidthConstant * Fintype.card K12.CatIdx +
            Fintype.card K12.Aux + 2 * Fintype.card W1 + 784 * K12.sw.length := hc2
      _ = 3 * Fintype.card W1 +
            (Fintype.card (ParallelChoi K12.catArity) +
              threeLevelWidthConstant * Fintype.card K12.CatIdx +
              Fintype.card K12.Aux + 784 * K12.sw.length) := by
          have h3 : 3 * Fintype.card W1 = Fintype.card W1 + 2 * Fintype.card W1 := by
            rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]
          rw [h3]; ac_rfl
      _ ≤ 3 * M₁ ^ 2 + (2 * threeLevelWidthConstant + 2 ^ 44) * M₁ ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 hW1_sq) hpb
      _ = 2 * threeLevelWidthConstant * M₁ ^ 2 + (3 * M₁ ^ 2 + 2 ^ 44 * M₁ ^ 2) := by
          rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * threeLevelWidthConstant * M₁ ^ 2 + 2 ^ 45 * M₁ ^ 2 :=
          Nat.add_le_add_left (add_two_pow2_X hc) _
      _ = (2 * threeLevelWidthConstant + 2 ^ 45) * M₁ ^ 2 := (Nat.add_mul ..).symm
  have hBank2_0 : res2.st''0.bank.length ≤ 2 ^ 104 * M₁ ^ 5 := by
    rw [collapse32Core_st''0_bank_length]
    exact pairBankPoly_length_bound_zero P B12 _ _ hM₁ hW1_le hs0_le hs1_le
  have hBank2_1 : res2.st''1.bank.length ≤ ((2 ^ 104 + 2) ^ 5 + 2 ^ 105) * M₁ ^ 31 := by
    have hbd := pairDeltaBound_le B12 hM₁ hW1_le hs0_le hs1_le
    have hL : ∀ y : W1, (K12.deltaA y).length ≤ 2 ^ 104 * M₁ ^ 6 ∧
        (K12.deltaB y).length ≤ 2 ^ 104 * M₁ ^ 6 := fun y =>
      ⟨(P.deltaA_length_le B12 y).trans hbd, (P.deltaB_length_le B12 y).trans hbd⟩
    have h1 := collapse32Core_st''1_bank_length_le K12 s0 s1 s2 hs2_bdy (P.steps_eq B12) wt
      (P.deltaA_deg_pairWeight B12) (pairWeight_pos B12) hwt_s2 hs2_deg5 hL
    have h1M6 : 1 ≤ M₁ ^ 6 := one_le_pow_of_one_le hM₁
    have hLd2 : 2 ^ 104 * M₁ ^ 6 + 2 ≤ (2 ^ 104 + 2) * M₁ ^ 6 := by
      have h2le : 2 ≤ 2 * M₁ ^ 6 := by simpa using Nat.mul_le_mul_left 2 h1M6
      calc 2 ^ 104 * M₁ ^ 6 + 2
          ≤ 2 ^ 104 * M₁ ^ 6 + 2 * M₁ ^ 6 := Nat.add_le_add_left h2le _
        _ = (2 ^ 104 + 2) * M₁ ^ 6 := (Nat.add_mul ..).symm
    have hpow5 : (2 ^ 104 * M₁ ^ 6 + 2) ^ 5 ≤ (2 ^ 104 + 2) ^ 5 * M₁ ^ 30 := by
      calc (2 ^ 104 * M₁ ^ 6 + 2) ^ 5
          ≤ ((2 ^ 104 + 2) * M₁ ^ 6) ^ 5 := Nat.pow_le_pow_left hLd2 5
        _ = (2 ^ 104 + 2) ^ 5 * (M₁ ^ 6) ^ 5 := mul_pow _ _ 5
        _ = (2 ^ 104 + 2) ^ 5 * M₁ ^ 30 := by rw [← pow_mul]
    have ha : s2.bank.length * (2 ^ 104 * M₁ ^ 6 + 2) ^ 5 ≤ (2 ^ 104 + 2) ^ 5 * M₁ ^ 31 := by
      calc s2.bank.length * (2 ^ 104 * M₁ ^ 6 + 2) ^ 5
          ≤ M₁ * ((2 ^ 104 + 2) ^ 5 * M₁ ^ 30) := Nat.mul_le_mul hs2_le hpow5
        _ = (2 ^ 104 + 2) ^ 5 * M₁ ^ 31 := by
            rw [Nat.mul_left_comm, Nat.mul_comm M₁ (M₁ ^ 30), ← pow_succ]
    have hb : 2 * Fintype.card W1 * (2 ^ 104 * M₁ ^ 6) ≤ 2 ^ 105 * M₁ ^ 31 := by
      have hM7 : M₁ ^ 7 ≤ M₁ ^ 31 := pow_le_pow_of_one_le hM₁ (by decide)
      calc 2 * Fintype.card W1 * (2 ^ 104 * M₁ ^ 6)
          ≤ (2 ^ 1 * M₁) * (2 ^ 104 * M₁ ^ 6) :=
            Nat.mul_le_mul_right _ (by simpa [pow_one] using Nat.mul_le_mul_left 2 hW1_le)
        _ = 2 ^ 105 * M₁ ^ 7 := mul_pow2M_pow2_pow 1 104 6 M₁
        _ ≤ 2 ^ 105 * M₁ ^ 31 := Nat.mul_le_mul_left _ hM7
    calc res2.st''1.bank.length
        ≤ s2.bank.length * (2 ^ 104 * M₁ ^ 6 + 2) ^ 5 +
            2 * Fintype.card W1 * (2 ^ 104 * M₁ ^ 6) := h1
      _ ≤ (2 ^ 104 + 2) ^ 5 * M₁ ^ 31 + 2 ^ 105 * M₁ ^ 31 := Nat.add_le_add ha hb
      _ = ((2 ^ 104 + 2) ^ 5 + 2 ^ 105) * M₁ ^ 31 := (Nat.add_mul ..).symm
  have hStage2_mass :
      Fintype.card res2.nextReg.Wire + res2.st''0.bank.length + res2.st''1.bank.length ≤
        collapseStage2Const * M₁ ^ collapseStage2Exp := by
    have hM2 : M₁ ^ 2 ≤ M₁ ^ 31 := pow_le_pow_of_one_le hM₁ (by decide)
    have hM5 : M₁ ^ 5 ≤ M₁ ^ 31 := pow_le_pow_of_one_le hM₁ (by decide)
    have hW2' : Fintype.card res2.nextReg.Wire ≤ (2 * threeLevelWidthConstant + 2 ^ 45) * M₁ ^ 31 :=
      hWire2.trans (Nat.mul_le_mul_left _ hM2)
    have hB0' : res2.st''0.bank.length ≤ 2 ^ 104 * M₁ ^ 31 :=
      hBank2_0.trans (Nat.mul_le_mul_left _ hM5)
    exact add_three_collapseStage2ConstOf hW2' hB0' hBank2_1
  exact ⟨res2.nextReg, res2.st''0, res2.st''1, res2.pass,
    res2.cliff, res2.factory, res2.ent, hts2.1, hts2.2, res2.deg0, res2.deg1, hStage2_mass⟩

/-- Core 3-to-2 collapse on an explicit triple `[st0, st1, st2]` of degree-≤-8 `RichStep Y`s
with certified `prepSlots7` / `cleanSlots7` factory T-clock slots. -/
theorem collapse32Steps_tslots (P : PairKernelProvider)
    {Y : Type} [Fintype Y] [DecidableEq Y]
    (st0 st1 st2 : RichStep Y)
    (h0 : Bank.degreeLE st0.bank 8)
    (h1 : Bank.degreeLE st1.bank 8)
    (h2 : Bank.degreeLE st2.bank 8) :
    let c : RichChain := ⟨⟨Y, inferInstance, inferInstance⟩, [st0, st1, st2]⟩
    ∃ (r' : Register) (st''0 st''1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass
        (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st''0, st''1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup ∧
        Bank.degreeLE st''0.bank 8 ∧
        Bank.degreeLE st''1.bank 9 ∧
        Fintype.card r'.Wire + st''0.bank.length + st''1.bank.length ≤
          assemblyCollapseConst * (Direct99.totalSize c + 1) ^ assemblyCollapseExp := by
  intro c
  let M₀ := Direct99.totalSize c + 1
  have hM₀ : 1 ≤ M₀ := Nat.succ_pos _
  have hY : Fintype.card Y ≤ M₀ := card_wire_le_totalSize_succ c
  have hst0_le : st0.bank.length ≤ M₀ :=
    mem_steps_bank_length_le_totalSize_succ c (by simp [c])
  have hst1_le : st1.bank.length ≤ M₀ :=
    mem_steps_bank_length_le_totalSize_succ c (by simp [c])
  have hst2_le : st2.bank.length ≤ M₀ :=
    mem_steps_bank_length_le_totalSize_succ c (by simp [c])
  -- Stage 1: odd 3-to-3 pass via `PassCore.assemblePass` on `B = 2`
  let B01 : TrackC2.PairBlock Y := ⟨st0, st1, h0, h1⟩
  let S2 : TrackC2.SingleBlock Y := ⟨st2, h2⟩
  let hB2 : 0 < 2 := by decide
  let blocks : Fin 2 → BlockKernel Y
    | ⟨0, _⟩ => P.pairKernel B01
    | ⟨1, _⟩ => singleBlockKernel S2
  have hOld : PassCore.OldSteps blocks = [st0, st1, st2] := by
    unfold PassCore.OldSteps
    rw [finRange_two]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (P.pairKernel B01).steps ++ (singleBlockKernel S2).steps = [st0, st1, st2]
    rw [P.steps_eq B01]
    rfl
  let res1 := PassCore.assemblePass hB2 blocks
  let r₁ : Register := res1.nextChain.reg
  let s0 : RichStep r₁.Wire := PassCore.blockStep hB2 blocks ⟨0, by decide⟩
  let s1 : RichStep r₁.Wire := PassCore.blockStep hB2 blocks ⟨1, by decide⟩
  let s2 : RichStep r₁.Wire := PassCore.lastStep hB2 blocks
  have hnext_steps : res1.nextChain.steps = [s0, s1, s2] := by
    change (List.finRange 2).map (PassCore.blockStep hB2 blocks) ++ [PassCore.lastStep hB2 blocks] =
      [s0, s1, s2]
    rw [finRange_two]
    rfl
  have hs0_deg : Bank.degreeLE s0.bank 8 := PassCore.blockStep_deg hB2 blocks ⟨0, by decide⟩
  have hs1_deg : Bank.degreeLE s1.bank 8 := PassCore.blockStep_deg hB2 blocks ⟨1, by decide⟩
  have hs2_deg5 : Bank.degreeLE s2.bank 5 := PassCore.lastStep_deg hB2 blocks
  have hs2_bdy : s2.boundary = [] := rfl
  -- Stage-1 totalSize polynomial bound in `M₀`
  have hB2_le : 2 ≤ M₀ := by
    have hlen3 : c.steps.length = 3 := rfl
    have hle := steps_length_le_totalSize_succ c
    omega
  have hWire1 : ∀ j : Fin 2,
      Fintype.card (ParallelChoi (blocks j).catArity) +
        threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
        Fintype.card (blocks j).Aux +
        784 * (blocks j).sw.length ≤
        (2 * threeLevelWidthConstant + 2 ^ 44) * M₀ ^ 2 := by
    rintro ⟨j, hj⟩
    match j with
    | 0 => exact pairBlock_wire_bound P B01 hM₀ hY hst0_le hst1_le
    | 1 => exact singleBlock_wire_bound S2 hM₀ hY hst2_le
  have hDelta1 : ∀ j : Fin 2, ∀ y : Y,
      ((blocks j).deltaA y).length ≤ 2 ^ 104 * M₀ ^ 6 ∧
        ((blocks j).deltaB y).length ≤ 2 ^ 104 * M₀ ^ 6 := by
    rintro ⟨j, hj⟩ y
    match j with
    | 0 =>
      have hbd := pairDeltaBound_le B01 hM₀ hY hst0_le hst1_le
      exact ⟨(P.deltaA_length_le B01 y).trans hbd, (P.deltaB_length_le B01 y).trans hbd⟩
    | 1 =>
      have hbd := singleDelta_le S2 hM₀ hY hst2_le
      exact ⟨(singleBlockKernel_deltaA_length_of_bank S2 y).trans hbd,
        (singleBlockKernel_deltaB_length_of_bank S2 y).trans hbd⟩
  have hFrame1 : ∀ (j : Fin 2) (y : Y),
      (polyMap (PassCore.transcriptEmb hB2 blocks) (PassCore.frameA blocks j.val y)).length ≤
        2 ^ 105 * M₀ ^ 8 ∧
      (polyMap (PassCore.transcriptEmb hB2 blocks) (PassCore.frameB blocks j.val y)).length ≤
        2 ^ 105 * M₀ ^ 8 := by
    intro j y
    have h1M2 : 1 ≤ M₀ ^ 2 := one_le_pow_of_one_le hM₀
    have hjm : j.val * Fintype.card Y + 1 ≤ 2 * M₀ ^ 2 := by
      have h1 : j.val * Fintype.card Y ≤ M₀ ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul ((Nat.le_of_lt j.isLt).trans hB2_le) hY
      omega
    have hA := PassCore.frameA_length_le blocks (L_delta := 2 ^ 104 * M₀ ^ 6)
      (fun i z => (hDelta1 i z).1) j.val y
    have hB' := PassCore.frameB_length_le blocks (L_delta := 2 ^ 104 * M₀ ^ 6)
      (fun i z => (hDelta1 i z).1) (fun i z => (hDelta1 i z).2) j.val y
    rw [length_polyMap, length_polyMap]
    constructor
    · calc (PassCore.frameA blocks j.val y).length
          ≤ j.val * Fintype.card Y * (2 ^ 104 * M₀ ^ 6) := hA
        _ ≤ (2 ^ 1 * M₀ ^ 2) * (2 ^ 104 * M₀ ^ 6) :=
            Nat.mul_le_mul_right _ (by simp only [pow_one]; omega)
        _ = 2 ^ 105 * M₀ ^ 8 := mul_pow2_pow 1 2 104 6 M₀
    · calc (PassCore.frameB blocks j.val y).length
          ≤ (j.val * Fintype.card Y + 1) * (2 ^ 104 * M₀ ^ 6) := hB'
        _ ≤ (2 ^ 1 * M₀ ^ 2) * (2 ^ 104 * M₀ ^ 6) :=
            Nat.mul_le_mul_right _ (by simpa [pow_one] using hjm)
        _ = 2 ^ 105 * M₀ ^ 8 := mul_pow2_pow 1 2 104 6 M₀
  have hBank1 : ∀ j : Fin 2, (PassCore.blockStep hB2 blocks j).bank.length ≤ 2 ^ 210 * M₀ ^ 13 := by
    rintro ⟨j, hj⟩
    match j with
    | 0 =>
      exact pairBankPoly_length_bound P B01 _ _ _ _ hM₀ hY hst0_le hst1_le
        (fun y => (hFrame1 ⟨0, by decide⟩ y).1) (fun y => (hFrame1 ⟨0, by decide⟩ y).2)
    | 1 =>
      exact singleBankPoly_length_bound S2 _ _ _ _ hM₀ hY hst2_le
        (fun y => (hFrame1 ⟨1, by decide⟩ y).1) (fun y => (hFrame1 ⟨1, by decide⟩ y).2)
  have hStage1_size :
      Direct99.totalSize res1.nextChain ≤ assemblyPassConst * M₀ ^ assemblyPassExp :=
    assemblePass_totalSize_le hB2 blocks hM₀ hY hB2_le hWire1 hDelta1 hBank1
  -- Weighted-degree certificate `hwt_s2 : ∀ m ∈ s2.bank, (m.map wt).sum ≤ 9`
  let B12 : TrackC2.PairBlock r₁.Wire := ⟨s0, s1, hs0_deg, hs1_deg⟩
  let wt : r₁.Wire → ℕ := pairWeight B12
  let wtT : PassCore.AllTranscript blocks → ℕ :=
    fun t => wt (PassCore.transcriptEmb hB2 blocks t)
  have hwt_delta0 : ∀ (y : Y), ∀ m ∈ PassCore.blockDeltaA blocks ⟨0, by decide⟩ y,
      (m.map wtT).sum ≤ 8 := by
    intro y m hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    rw [List.map_map]
    have hdeg4 : m₀.length ≤ 4 := (blocks ⟨0, by decide⟩).deltaA_deg y m₀ hm₀
    have hle2 : ∀ r ∈ m₀, (wtT ∘ fun r => (⟨⟨0, by decide⟩, .inr r⟩ : PassCore.AllTranscript blocks)) r ≤ 2 := by
      intro r _
      have hfix : FixedOn s1.table (PassCore.restEmb hB2 blocks ⟨0, by decide⟩ r) :=
        PassCore.assemblePass_step_table_fixedOn_rest_ne hB2 blocks
          (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩) r
      exact pairWeight_le_two_of_fixedOn_st1 B12 hfix
    exact (sum_map_le_mul_c m₀ _ hle2).trans (by omega)
  have hwt_delta1_fix : ∀ r : (singleBlockKernel S2).Rest,
      FixedOn (singleBlockKernel S2).boundaryRestTable r →
        wt (PassCore.restEmb hB2 blocks ⟨1, by decide⟩ r) ≤ 2 := by
    intro r hr
    have hfix : FixedOn s1.table (PassCore.restLift hB2 blocks ⟨1, by decide⟩ (.inl r)) :=
      liftProgram_pauliTable_fixedOn_inl (PassCore.restLift hB2 blocks ⟨1, by decide⟩) hr
    rw [PassCore.restLift_inl hB2 blocks ⟨1, by decide⟩ r] at hfix
    exact pairWeight_le_two_of_fixedOn_st1 B12 hfix
  have hwt_delta1A : ∀ (y : Y), ∀ m ∈ PassCore.blockDeltaA blocks ⟨1, by decide⟩ y,
      (m.map wtT).sum ≤ 8 := by
    intro y m hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    rw [List.map_map]
    exact singleKernel_deltaA_weighted_of_fixedOn S2
      (fun r => wt (PassCore.restEmb hB2 blocks ⟨1, by decide⟩ r))
      (wFix := 2) (wAct := 4)
      hwt_delta1_fix (fun r => pairWeight_le_four B12 _) y hm₀
  have hwt_delta1B : ∀ (y : Y), ∀ m ∈ PassCore.blockDeltaB blocks ⟨1, by decide⟩ y,
      (m.map wtT).sum ≤ 8 := by
    intro y m hm
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    rw [List.map_map]
    exact singleKernel_deltaB_weighted_of_fixedOn S2
      (fun r => wt (PassCore.restEmb hB2 blocks ⟨1, by decide⟩ r))
      (wFix := 2) (wAct := 4)
      hwt_delta1_fix (fun r => pairWeight_le_four B12 _) y hm₀
  have hwt_frameA : ∀ y : Y, ∀ m ∈ PassCore.frameA blocks 2 y, (m.map wtT).sum ≤ 8 := by
    intro y m hm
    obtain ⟨q, hq, hm'⟩ := List.mem_flatten.mp hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    refine polyLin_weighted (wt := wtT) (C := 8) (fun z m' hm'' => ?_) y hm'
    rcases i with ⟨i, hi⟩
    have hi2 : i < 2 := hi
    simp only [hi2, ↓reduceDIte] at hm''
    match i with
    | 0 => exact hwt_delta0 z m' hm''
    | 1 => exact hwt_delta1A z m' hm''
  have hwt_frameB : ∀ y : Y, ∀ m ∈ PassCore.frameB blocks 2 y, (m.map wtT).sum ≤ 8 := by
    intro y m hm
    rcases List.mem_append.mp hm with hhead | htail
    · have hlt : 1 < 2 := by decide
      simp only [hlt, ↓reduceDIte] at hhead
      exact hwt_delta1B y m hhead
    · obtain ⟨q, hq, hm'⟩ := List.mem_flatten.mp htail
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      refine polyLin_weighted (wt := wtT) (C := 8) (fun z m' hm'' => ?_) y hm'
      rcases i with ⟨i, hi⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      have h0lt : 0 < 2 := by decide
      simp only [h0lt, ↓reduceDIte] at hm''
      exact hwt_delta0 z m' hm''
  have hwt_s2 : ∀ m ∈ s2.bank, (m.map wt).sum ≤ 9 := by
    intro m hm
    exact polyTermWrite_weighted (PassCore.termEmb hB2 blocks) wt
      (PassCore.frameA blocks 2) (PassCore.frameB blocks 2) (C := 8)
      hwt_frameA hwt_frameB
      (fun y => le_of_eq (pairWeight_eq_one_of_fixedOn_both B12
        (PassCore.assemblePass_step_table_fixedOn_targetA hB2 blocks ⟨0, by decide⟩ y)
        (PassCore.assemblePass_step_table_fixedOn_targetA hB2 blocks ⟨1, by decide⟩ y)))
      (fun y => le_of_eq (pairWeight_eq_one_of_fixedOn_both B12
        (PassCore.assemblePass_step_table_fixedOn_targetB hB2 blocks ⟨0, by decide⟩ y)
        (PassCore.assemblePass_step_table_fixedOn_targetB hB2 blocks ⟨1, by decide⟩ y)))
      hm
  -- Cast Stage-1 pass endpoints
  have h1_left :
      (PassCore.OldSteps blocks).map RichStep.toCliffordStep = c.toCliffordSteps := by
    rw [hOld]
    rfl
  have h1_right :
      res1.nextChain.toCliffordSteps = [s0.toCliffordStep, s1.toCliffordStep, s2.toCliffordStep] := by
    unfold RichChain.toCliffordSteps
    rw [hnext_steps]
    rfl
  obtain ⟨pass1, hcliff1, fac1, hent1, htp1, htc1⟩ :=
    pass_cast_left_right_tslots (r₁ := c.reg) (r₂ := r₁)
      h1_left h1_right res1.pass res1.cliff res1.factory res1.ent
      (assemblePass_factory_tslots hB2 blocks)
  -- Stage 2: 3-to-2 collapse via abstract-register helper `collapse32_stage2`
  let M₁ := Direct99.totalSize res1.nextChain + 1
  have hM₁ : 1 ≤ M₁ := Nat.succ_pos _
  have hW1_le : Fintype.card r₁.Wire ≤ M₁ := card_wire_le_totalSize_succ res1.nextChain
  have hs0_le : s0.bank.length ≤ M₁ :=
    mem_steps_bank_length_le_totalSize_succ res1.nextChain
      (by rw [hnext_steps]; exact List.mem_cons_self)
  have hs1_le : s1.bank.length ≤ M₁ :=
    mem_steps_bank_length_le_totalSize_succ res1.nextChain
      (by rw [hnext_steps]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hs2_le : s2.bank.length ≤ M₁ :=
    mem_steps_bank_length_le_totalSize_succ res1.nextChain
      (by rw [hnext_steps]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨r', st''0, st''1, pass2, hcliff2, fac2, hent2, htp2, htc2, hdeg0, hdeg1, hStage2_mass⟩ :=
    collapse32_stage2 P r₁ s0 s1 s2 hs0_deg hs1_deg hs2_deg5 hs2_bdy hwt_s2
      hM₁ hW1_le hs0_le hs1_le hs2_le
  have ⟨hcliff12, fac12, hent12, htp12, htc12⟩ :=
    pass_append_bundle_tslots pass1 hcliff1 fac1 hent1 ⟨htp1, htc1⟩
      pass2 hcliff2 fac2 hent2 ⟨htp2, htc2⟩
  have hTotalMass :
      Fintype.card r'.Wire + st''0.bank.length + st''1.bank.length ≤
        assemblyCollapseConst * M₀ ^ assemblyCollapseExp :=
    poly_comp_assembly hStage1_size hStage2_mass
  exact ⟨r', st''0, st''1, pass1.append pass2,
    hcliff12, fac12, hent12, htp12, htc12, hdeg0, hdeg1, hTotalMass⟩

/-- Core 3-to-2 collapse on an explicit triple `[st0, st1, st2]` of degree-≤-8 `RichStep Y`s. -/
theorem collapse32Steps (P : PairKernelProvider)
    {Y : Type} [Fintype Y] [DecidableEq Y]
    (st0 st1 st2 : RichStep Y)
    (h0 : Bank.degreeLE st0.bank 8)
    (h1 : Bank.degreeLE st1.bank 8)
    (h2 : Bank.degreeLE st2.bank 8) :
    let c : RichChain := ⟨⟨Y, inferInstance, inferInstance⟩, [st0, st1, st2]⟩
    ∃ (r' : Register) (st''0 st''1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass
        (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st''0, st''1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        Bank.degreeLE st''0.bank 8 ∧
        Bank.degreeLE st''1.bank 9 ∧
        Fintype.card r'.Wire + st''0.bank.length + st''1.bank.length ≤
          assemblyCollapseConst * (Direct99.totalSize c + 1) ^ assemblyCollapseExp := by
  obtain ⟨r', st''0, st''1, step, hcliff, f, hent, _, _, hdeg0, hdeg1, hmass⟩ :=
    collapse32Steps_tslots P st0 st1 st2 h0 h1 h2
  exact ⟨r', st''0, st''1, step, hcliff, f, hent, hdeg0, hdeg1, hmass⟩

/-- General 3-to-2 terminal collapse for any `c : RichChain` with `c.steps.length = 3`
and all banks of degree `≤ 8`, with certified `prepSlots7` / `cleanSlots7` factory T-clock slots. -/
theorem collapse32OfProvider_tslots (P : PairKernelProvider) (c : RichChain)
    (hlen : c.steps.length = 3)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (r' : Register) (st0 st1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st0, st1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.prepSlots7 f.prepare ∧
        FactoryTSlots23.TSlots FactoryTSlots23.cleanSlots7 f.cleanup ∧
        Bank.degreeLE st0.bank 8 ∧
        Bank.degreeLE st1.bank 9 ∧
        Fintype.card r'.Wire + st0.bank.length + st1.bank.length ≤
          assemblyCollapseConst * (Direct99.totalSize c + 1) ^ assemblyCollapseExp := by
  rcases c with ⟨reg, steps⟩
  rcases steps with _ | ⟨st0, _ | ⟨st1, _ | ⟨st2, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact collapse32Steps_tslots P st0 st1 st2
      (hdeg st0 (by simp)) (hdeg st1 (by simp)) (hdeg st2 (by simp))
  · simp at hlen

/-- General 3-to-2 terminal collapse for any `c : RichChain` with `c.steps.length = 3`
and all banks of degree `≤ 8`. -/
theorem collapse32OfProvider (P : PairKernelProvider) (c : RichChain)
    (hlen : c.steps.length = 3)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (r' : Register) (st0 st1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st0, st1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        Bank.degreeLE st0.bank 8 ∧
        Bank.degreeLE st1.bank 9 ∧
        Fintype.card r'.Wire + st0.bank.length + st1.bank.length ≤
          assemblyCollapseConst * (Direct99.totalSize c + 1) ^ assemblyCollapseExp := by
  obtain ⟨r', st0, st1, step, hcliff, f, hent, _, _, hdeg0, hdeg1, hmass⟩ :=
    collapse32OfProvider_tslots P c hlen hdeg
  exact ⟨r', st0, st1, step, hcliff, f, hent, hdeg0, hdeg1, hmass⟩

end Collapse32

/-! ## 5. Full `Direct99.TrackC2Engine` construction -/

/-- Package any `PairKernelProvider` into a complete `Direct99.TrackC2Engine`. -/
def trackC2EngineOfProvider (P : PairKernelProvider) : Direct99.TrackC2Engine where
  passConst := assemblyPassConst
  passExp := assemblyPassExp
  passConst_pos := assemblyPassConst_pos
  passExp_pos := assemblyPassExp_pos
  pairingPass := pairingPassOfProvider P
  collapseConst := assemblyCollapseConst
  collapseExp := assemblyCollapseExp
  collapse32 := collapse32OfProvider P

end
end DepthReduction.Efficient.TrackC2.Assembly
