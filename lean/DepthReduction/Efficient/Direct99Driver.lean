module

public import DepthReduction.Efficient.RichCliffordChain
public import DepthReduction.Efficient.Certified99Turn
public import DepthReduction.Efficient.SpreadToCliffordSeed
public import DepthReduction.Efficient.TwoStageBridge
public import DepthReduction.Bounds

/-! # Top-level Stage-2 iteration driver and two-stage depth-99 master theorems

Parameterizes the Stage-2 budget-23 pairing and 3→2 collapse passes through
`TrackC2Engine`, iterates pairing 14 times (`13900 → ≤ 3` banks for any
`s.tDepth ≤ 138` full-spread source), finishes via `Certified99Turn`
(`≤ 2` banks directly, `3` banks after `collapse32`), packages the result as a
`TwoStage.Stage2Compiler 138 99`, and derives the two-stage depth-99 ordinary,
bounded-spread, manuscript, and `PolyDepthCompiler` master theorems. -/

@[expose] public section

namespace DepthReduction.Efficient.Direct99

open Bank Circuit NativeBank Paper Paper.Composition Paper.Restoration
open Relay.EntrancePrefill (EntranceClocks)
open TerminalBellBank (terminal23WidthFactor)
open Turn (twelveClockWidth)
open CliffordTurn
open TwoStage

noncomputable section

/-! ## 1. Track C2 engine interface -/

/-- Combined size metric including step count: `c.mass + c.steps.length`. -/
def totalSize (c : RichChain) : ℕ := c.mass + c.steps.length

/-- Abstract interface for the budget-23 pairing pass and 3→2 terminal collapse
needed to drive the Stage-2 depth-99 compiler. -/
structure TrackC2Engine where
  passConst : ℕ
  passExp : ℕ
  passConst_pos : 1 ≤ passConst
  passExp_pos : 1 ≤ passExp
  pairingPass : ∀ (c : RichChain),
    (∀ st ∈ c.steps, Bank.degreeLE st.bank 8) →
    ∃ (c' : RichChain)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks c'.reg c'.toCliffordSteps)),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        c'.steps.length = pairCount c.steps.length ∧
        (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
        totalSize c' ≤ passConst * (totalSize c + 1) ^ passExp
  collapseConst : ℕ
  collapseExp : ℕ
  collapse32 : ∀ (c : RichChain),
    c.steps.length = 3 →
    (∀ st ∈ c.steps, Bank.degreeLE st.bank 8) →
    ∃ (r' : Register) (st0 st1 : CliffordStep r'.Wire)
      (step : Paper.Composition.Pass (CliffordChain.banks c.reg c.toCliffordSteps)
        (CliffordChain.banks r' [st0, st1])),
      step.cliffords ∧
      ∃ (f : FactorySplit (Circuit.run step.prep (Relay.vacuum step.resource.Wire)) 23 true),
        EntranceClocks 23 f.prepare ∧
        Bank.degreeLE st0.bank 8 ∧
        Bank.degreeLE st1.bank 9 ∧
        Fintype.card r'.Wire + st0.bank.length + st1.bank.length ≤
          collapseConst * (totalSize c + 1) ^ collapseExp

/-! ## 2. `pairCount` convergence in 14 rounds -/

theorem pairCount_mono {m n : ℕ} (h : m ≤ n) : pairCount m ≤ pairCount n := by
  unfold pairCount
  omega

theorem pairCount_iter_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    pairCount^[k] m ≤ pairCount^[k] n := by
  induction k generalizing m n with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (pairCount_mono h)

/-- Fourteen pairing rounds reduce any bank count `≤ 13900` (sufficient for any
spread source with `tDepth ≤ 138`, where `ss.length ≤ 100 * 139 = 13900`) to `≤ 3`. -/
theorem pairCount_iter_14_le_three {m : ℕ} (hm : m ≤ 13900) :
    pairCount^[14] m ≤ 3 :=
  (pairCount_iter_mono 14 hm).trans (by decide)

/-! ## 3. Polynomial growth iteration and `twelveClockWidth` envelope -/

/-- Constant prefactor after `k` iterations of `x' ≤ C * (x + 1) ^ e`. -/
def iterConst (C e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => C * (iterConst C e k + 1) ^ e

/-- Exponent after `k` iterations of `x' ≤ C * (x + 1) ^ e`. -/
def iterExp (e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => iterExp e k * e

theorem iterConst_pos {C e : ℕ} (hC : 1 ≤ C) (k : ℕ) : 1 ≤ iterConst C e k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    unfold iterConst
    exact Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos _))

theorem iterExp_pos {e : ℕ} (he : 1 ≤ e) (k : ℕ) : 1 ≤ iterExp e k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold iterExp
    exact Nat.mul_pos ih he

/-- Single-step composition of polynomial envelopes: if `x ≤ A * (x₀ + 1) ^ d`
and `y ≤ C * (x + 1) ^ e`, then `y ≤ (C * (A + 1) ^ e) * (x₀ + 1) ^ (d * e)`. -/
theorem poly_comp_step {x₀ x y A d C e : ℕ}
    (hx : x ≤ A * (x₀ + 1) ^ d) (hy : y ≤ C * (x + 1) ^ e) :
    y ≤ (C * (A + 1) ^ e) * (x₀ + 1) ^ (d * e) := by
  have hbase : 1 ≤ (x₀ + 1) ^ d := Nat.one_le_pow d (x₀ + 1) (Nat.succ_pos x₀)
  have hx1 : x + 1 ≤ (A + 1) * (x₀ + 1) ^ d := by
    calc
      x + 1 ≤ A * (x₀ + 1) ^ d + 1 := Nat.add_le_add_right hx 1
      _ ≤ A * (x₀ + 1) ^ d + (x₀ + 1) ^ d := Nat.add_le_add_left hbase _
      _ = (A + 1) * (x₀ + 1) ^ d := by ring
  calc
    y ≤ C * (x + 1) ^ e := hy
    _ ≤ C * ((A + 1) * (x₀ + 1) ^ d) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx1 e)
    _ = C * ((A + 1) ^ e * ((x₀ + 1) ^ d) ^ e) := by rw [mul_pow]
    _ = (C * (A + 1) ^ e) * (x₀ + 1) ^ (d * e) := by rw [← Nat.mul_assoc, ← pow_mul]

/-- Closed-form bound after `k` iterations of `x (j + 1) ≤ C * (x j + 1) ^ e`. -/
theorem iter_poly_bound {C e : ℕ} (x : ℕ → ℕ)
    (hstep : ∀ j, x (j + 1) ≤ C * (x j + 1) ^ e) (k : ℕ) :
    x k ≤ iterConst C e k * (x 0 + 1) ^ iterExp e k := by
  induction k with
  | zero =>
    simp only [iterConst, iterExp, pow_one, Nat.one_mul]
    exact Nat.le_succ _
  | succ k ih =>
    exact poly_comp_step ih (hstep k)

theorem twelveClockWidth_mono {x y : ℕ} (h : x ≤ y) :
    twelveClockWidth x ≤ twelveClockWidth y := by
  unfold twelveClockWidth
  dsimp only
  gcongr

theorem twelveClockWidth_le (x : ℕ) : twelveClockWidth x ≤ 5000000 * x ^ 4 := by
  let live := x + 12 * x + (12 * x) ^ 2
  have hx : x ≤ x ^ 2 := by
    cases x <;> simp
    nlinarith
  have hLive : live ≤ 157 * x ^ 2 := by
    dsimp [live]
    nlinarith
  have hSquare := Nat.pow_le_pow_left hLive 2
  have hx2 : x ^ 2 ≤ x ^ 4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hx 2
  change 200 * live ^ 2 + 47 * live ≤ _
  nlinarith only [hLive, hSquare, hx2]

/-- Quartic polynomial bound on `twelveClockWidth (A + K * B)` whenever
`A + B ≤ C * (W + 1) ^ e`. -/
theorem twelveClockWidth_poly_bound {A B K C e W : ℕ}
    (h : A + B ≤ C * (W + 1) ^ e) :
    twelveClockWidth (A + K * B) ≤
      (5000000 * ((K + 1) * C) ^ 4) * (W + 1) ^ (4 * e) := by
  have harg : A + K * B ≤ ((K + 1) * C) * (W + 1) ^ e := by
    calc
      A + K * B ≤ (K + 1) * (A + B) := by nlinarith
      _ ≤ (K + 1) * (C * (W + 1) ^ e) := Nat.mul_le_mul_left _ h
      _ = ((K + 1) * C) * (W + 1) ^ e := (Nat.mul_assoc ..).symm
  calc
    twelveClockWidth (A + K * B)
        ≤ 5000000 * (A + K * B) ^ 4 := twelveClockWidth_le _
    _ ≤ 5000000 * (((K + 1) * C) * (W + 1) ^ e) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 4)
    _ = (5000000 * ((K + 1) * C) ^ 4) * ((W + 1) ^ e) ^ 4 := by
          rw [mul_pow, ← Nat.mul_assoc]
    _ = (5000000 * ((K + 1) * C) ^ 4) * (W + 1) ^ (4 * e) := by
          rw [← pow_mul, Nat.mul_comm e 4]

/-! ## 4. Stage-2 polynomial constants -/

/-- Seed totalSize (`mass + steps.length`) prefactor at `tDepth ≤ 138`: `40000001 * 139 ^ 2`. -/
def seed138MassConst : ℕ := 40000001 * 139 ^ 2

/-- Size prefactor after 14 pairing rounds starting from a `tDepth ≤ 138` spread seed. -/
def afterPairingConst (E : TrackC2Engine) : ℕ :=
  iterConst E.passConst E.passExp 14 * (seed138MassConst + 1) ^ iterExp E.passExp 14

/-- Size exponent after 14 pairing rounds starting from a `tDepth ≤ 138` spread seed. -/
def afterPairingExp (E : TrackC2Engine) : ℕ :=
  3 * iterExp E.passExp 14

/-- Width-expansion factor inside `certified_terminal_99`. -/
def terminalFactor99 : ℕ := terminal23WidthFactor * (2 + 2 ^ 9) + 1

/-- Pre-turn mass prefactor unifying the `≤ 2` and `3 → 2` collapse branches. -/
def preTurnMassConst (E : TrackC2Engine) : ℕ :=
  (E.collapseConst + 1) * (afterPairingConst E + 1) ^ max E.collapseExp 1

/-- Pre-turn mass exponent unifying the `≤ 2` and `3 → 2` collapse branches. -/
def preTurnMassExp (E : TrackC2Engine) : ℕ :=
  afterPairingExp E * max E.collapseExp 1

/-- Final Stage-2 polynomial constant for `E.compileSpread138`. -/
def TrackC2Engine.stage2Const (E : TrackC2Engine) : ℕ :=
  5000000 * (terminalFactor99 * preTurnMassConst E) ^ 4

/-- Final Stage-2 polynomial exponent for `E.compileSpread138`. -/
def TrackC2Engine.stage2Exp (E : TrackC2Engine) : ℕ :=
  4 * preTurnMassExp E

/-! ## 5. Iterating `TrackC2Engine.pairingPass` -/

/-- Iterate `E.pairingPass` `k` times on a `RichChain` `c` with degree `≤ 8`,
threading `PreparedCliffordChain23` via `appendPass` and tracking both bank count
and polynomial `totalSize` growth. -/
theorem TrackC2Engine.iteratePairing (E : TrackC2Engine)
    {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {label : L → Flags F} {p : Program L}
    (k : ℕ) (c : RichChain)
    (bundle : PreparedCliffordChain23 label p c.reg c.toCliffordSteps)
    (hdeg : ∀ st ∈ c.steps, Bank.degreeLE st.bank 8) :
    ∃ (c' : RichChain),
      Nonempty (PreparedCliffordChain23 label p c'.reg c'.toCliffordSteps) ∧
      c'.steps.length = pairCount^[k] c.steps.length ∧
      (∀ st ∈ c'.steps, Bank.degreeLE st.bank 8) ∧
      totalSize c' ≤ iterConst E.passConst E.passExp k * (totalSize c + 1) ^ iterExp E.passExp k := by
  induction k with
  | zero =>
    refine ⟨c, ⟨bundle⟩, rfl, hdeg, ?_⟩
    simp only [iterConst, iterExp, pow_one, Nat.one_mul]
    exact Nat.le_succ _
  | succ k ih =>
    obtain ⟨c₁, ⟨bundle₁⟩, hlen₁, hdeg₁, hsize₁⟩ := ih
    obtain ⟨c₂, step, stepCliff, f, fEnt, hlen₂, hdeg₂, hsize₂⟩ := E.pairingPass c₁ hdeg₁
    refine ⟨c₂, ⟨bundle₁.appendPass step stepCliff f fEnt⟩, ?_, hdeg₂, ?_⟩
    · rw [hlen₂, hlen₁, Function.iterate_succ_apply']
    · exact poly_comp_step hsize₁ hsize₂

/-! ## 6. Stage-2 `depth ≤ 99` compiler and two-stage master theorems -/

/-- Compile any full-spread source `s : Seed.Native.Spread.Source W (2 * W)` of
T-depth `≤ 138` to depth `≤ 99` with polynomial wire count
`E.stage2Const * (W + 1) ^ E.stage2Exp`. -/
theorem TrackC2Engine.compileSpread138 (E : TrackC2Engine)
    (W : ℕ) (s : Seed.Native.Spread.Source W (2 * W)) (ht : s.tDepth ≤ 138) :
    Paper.implementsWithin s.flatten 99 (E.stage2Const * (W + 1) ^ E.stage2Exp) := by
  obtain ⟨r₀, ss₀, ⟨bundle₀⟩, hdeg4, hhad, hlen₀, hmass₀⟩ := spread_full_to_clifford_seed s
  let c₀ : RichChain := ⟨r₀, liftPureHadamardSteps ss₀ hhad⟩
  have hc₀_steps : c₀.toCliffordSteps = ss₀ :=
    liftPureHadamardSteps_toCliffordSteps ss₀ hhad
  let bundleRich₀ : PreparedCliffordChain23 OrdinaryFlag.label s.flatten c₀.reg c₀.toCliffordSteps :=
    hc₀_steps.symm ▸ bundle₀
  have hdeg8₀ : ∀ st ∈ c₀.steps, Bank.degreeLE st.bank 8 := by
    intro st hst
    have hmem : st.toCliffordStep ∈ ss₀ := by
      rw [← hc₀_steps]
      exact List.mem_map.mpr ⟨st, hst, rfl⟩
    exact Bank.degree_mono (hdeg4 st.toCliffordStep hmem) (by decide)
  have hc₀_len : c₀.steps.length ≤ 13900 := by
    have h1 : c₀.steps.length = ss₀.length := by
      rw [← RichChain.toCliffordSteps_length, hc₀_steps]
    rw [h1]
    exact hlen₀.trans (by omega)
  have hc₀_size : totalSize c₀ ≤ seed138MassConst * (W + 1) ^ 3 := by
    have hEq : c₀.mass = Fintype.card r₀.Wire + (ss₀.map fun st => st.bank.length).sum := by
      unfold RichChain.mass
      rw [← RichChain.toCliffordSteps_bank_sum, hc₀_steps]
    have hmass_le : c₀.mass ≤ 40000000 * (W + 1) ^ 3 * 139 ^ 2 := by
      rw [hEq]
      exact hmass₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    have hlen_le : c₀.steps.length ≤ (W + 1) ^ 3 * 139 ^ 2 := by
      have h1 : 1 ≤ (W + 1) ^ 3 := Nat.one_le_pow 3 (W + 1) (Nat.succ_pos W)
      have h2 : 13900 ≤ 139 ^ 2 := by decide
      calc
        c₀.steps.length ≤ 13900 := hc₀_len
        _ ≤ 139 ^ 2 := h2
        _ = 1 * 139 ^ 2 := (Nat.one_mul _).symm
        _ ≤ (W + 1) ^ 3 * 139 ^ 2 := Nat.mul_le_mul_right _ h1
    calc
      totalSize c₀ = c₀.mass + c₀.steps.length := rfl
      _ ≤ 40000000 * (W + 1) ^ 3 * 139 ^ 2 + (W + 1) ^ 3 * 139 ^ 2 :=
            Nat.add_le_add hmass_le hlen_le
      _ = seed138MassConst * (W + 1) ^ 3 := by unfold seed138MassConst; ring
  obtain ⟨c₁₄, ⟨bundle₁₄⟩, hlen₁₄, hdeg₁₄, hsize₁₄⟩ :=
    E.iteratePairing 14 c₀ bundleRich₀ hdeg8₀
  have hc₁₄_len : c₁₄.steps.length ≤ 3 :=
    hlen₁₄.le.trans (pairCount_iter_14_le_three hc₀_len)
  have hc₁₄_size : totalSize c₁₄ ≤ afterPairingConst E * (W + 1) ^ afterPairingExp E :=
    poly_comp_step hc₀_size hsize₁₄
  by_cases hle2 : c₁₄.steps.length ≤ 2
  · have hsmall : c₁₄.toCliffordSteps.length ≤ 2 := by
      rw [RichChain.toCliffordSteps_length]
      exact hle2
    have hdeg8_cliff : ∀ st ∈ c₁₄.toCliffordSteps, Bank.degreeLE st.bank 8 := by
      intro st hst
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hst
      exact hdeg₁₄ r hr
    have hallDeg : ∀ st ∈ c₁₄.toCliffordSteps, Bank.degreeLE st.bank 9 := fun st hst =>
      Bank.degree_mono (hdeg8_cliff st hst) (by decide)
    have houterDeg : ∀ st ∈ c₁₄.toCliffordSteps.dropLast, Bank.degreeLE st.bank 8 := fun st hst =>
      hdeg8_cliff st ((List.dropLast_sublist _).subset hst)
    obtain ⟨a, out, hclean, hdep, hwid⟩ :=
      certified_terminal_99_of_bundle bundle₁₄ hsmall hallDeg houterDeg
    rw [RichChain.toCliffordSteps_bank_sum] at hwid
    have hstep : Fintype.card c₁₄.reg.Wire + c₁₄.totalMonomials ≤
        (E.collapseConst + 1) * (totalSize c₁₄ + 1) ^ max E.collapseExp 1 := by
      change c₁₄.mass ≤ _
      calc
        c₁₄.mass ≤ totalSize c₁₄ := Nat.le_add_right _ _
        _ ≤ totalSize c₁₄ + 1 := Nat.le_succ _
        _ = 1 * (totalSize c₁₄ + 1) ^ 1 := by simp
        _ ≤ (E.collapseConst + 1) * (totalSize c₁₄ + 1) ^ max E.collapseExp 1 :=
            Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _))
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hmassFin : Fintype.card c₁₄.reg.Wire + c₁₄.totalMonomials ≤
        preTurnMassConst E * (W + 1) ^ preTurnMassExp E :=
      poly_comp_step hc₁₄_size hstep
    exact ⟨a, out, hclean, hdep, hwid.trans (twelveClockWidth_poly_bound hmassFin)⟩
  · have heq3 : c₁₄.steps.length = 3 := by omega
    obtain ⟨r', st0, st1, step, stepCliff, f, fEnt, hdeg0, hdeg1, hcolMass⟩ :=
      E.collapse32 c₁₄ heq3 hdeg₁₄
    let bundleFin := bundle₁₄.appendPass step stepCliff f fEnt
    obtain ⟨a, out, hclean, hdep, hwid⟩ :=
      certified_terminal_99_pair bundleFin hdeg0 hdeg1
    have hstep : Fintype.card r'.Wire + (st0.bank.length + st1.bank.length) ≤
        (E.collapseConst + 1) * (totalSize c₁₄ + 1) ^ max E.collapseExp 1 := by
      calc
        Fintype.card r'.Wire + (st0.bank.length + st1.bank.length)
            = Fintype.card r'.Wire + st0.bank.length + st1.bank.length := (Nat.add_assoc ..).symm
        _ ≤ E.collapseConst * (totalSize c₁₄ + 1) ^ E.collapseExp := hcolMass
        _ ≤ (E.collapseConst + 1) * (totalSize c₁₄ + 1) ^ max E.collapseExp 1 :=
            Nat.mul_le_mul (Nat.le_succ _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hmassFin : Fintype.card r'.Wire + (st0.bank.length + st1.bank.length) ≤
        preTurnMassConst E * (W + 1) ^ preTurnMassExp E :=
      poly_comp_step hc₁₄_size hstep
    exact ⟨a, out, hclean, hdep, hwid.trans (twelveClockWidth_poly_bound hmassFin)⟩

/-- Package any `TrackC2Engine` as a `TwoStage.Stage2Compiler 138 99`. -/
def TrackC2Engine.toStage2Compiler (E : TrackC2Engine) : Stage2Compiler 138 99 :=
  Stage2Compiler.ofSpread E.stage2Const E.stage2Exp E.compileSpread138

/-- Two-stage depth-99 ordinary and bounded-spread envelopes from any `TrackC2Engine`. -/
theorem TrackC2Engine.direct_99_envelopes (E : TrackC2Engine) :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p (min p.length 99)
        (twoStagePolyConst E.toStage2Compiler *
          ((n + 1) * (p.length + 1)) ^ (8 * E.toStage2Compiler.polyExp) *
          2 ^ (twoStageOrdExp E.toStage2Compiler * (p.length + 1) ^ 2))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 99)
        (twoStagePolyConst E.toStage2Compiler *
          ((n + 1) * (s.tDepth + 1)) ^ (8 * E.toStage2Compiler.polyExp) *
          (b + 2) ^ (twoStageSpreadExp E.toStage2Compiler * (s.tDepth + 1) ^ 2))) :=
  two_stage_envelopes E.toStage2Compiler

/-- Two-stage depth-99 manuscript envelope (including inverse T rotations)
from any `TrackC2Engine`. -/
theorem TrackC2Engine.direct_99_manuscript (E : TrackC2Engine)
    {n b : ℕ} (s : Manuscript.Source n) (sparse : s.Sparse b) :
    Paper.implementsWithin s.program (min s.program.length 99)
      (twoStageManuscriptPolyConst E.toStage2Compiler *
        ((n + 1) * (s.tDepth + 1)) ^ (8 * E.toStage2Compiler.polyExp) *
        (b + 2) ^ (twoStageManuscriptExp E.toStage2Compiler * (s.tDepth + 1) ^ 2)) :=
  two_stage_manuscript E.toStage2Compiler s sparse

/-- Depth-99 `TwoStage.PolyDepthCompiler` packaged from any `TrackC2Engine`. -/
def TrackC2Engine.direct_99_polyDepthCompiler (E : TrackC2Engine) : PolyDepthCompiler :=
  two_stage_polyDepthCompiler E.toStage2Compiler

theorem TrackC2Engine.direct_99_polyDepthCompiler_hStar (E : TrackC2Engine) :
    E.direct_99_polyDepthCompiler.hStar = 99 :=
  rfl

end
end DepthReduction.Efficient.Direct99
