module

public import DepthReduction.Efficient.TrackC2BlockSpec
public import DepthReduction.Efficient.UnswitchedBridge
public import DepthReduction.Efficient.FamilyCircuitUtils
public import DepthReduction.Efficient.PolyAlgebra
public import DepthReduction.Efficient.RichCliffordChain

/-! # Generic multi-block Track C2 pass assembler (`UnswitchedPassCore`)

Assembles any finite sequence of `B` abstract single-block kernels (`BlockKernel Y`,
instantiated by either `PairBlock` or `SingleBlock`) into a complete budget-23
`Paper.Composition.Pass` from `CliffordChain.banks ⟨Y⟩ oldSteps` to a new `RichChain`
of length `B + 1` (and handles `B = 0` via `emptyPass`):

1. **`BlockKernel Y`**: abstract single-block contract encapsulating `CatIdx`, `Aux`,
   `Rest`, `coreSplit`, Clifford `cPre`, degree-≤-3 switch `sw`, Clifford `beforeRest` on
   `Y ⊕ Rest`, Clifford `boundaryRest` on `Rest` with `PauliTable`, `bankPoly`, linear
   propagation matrices `N, P`, degree-≤-4 local deltas `deltaA, deltaB`, and exact
   contraction `contract` (plus its 2-register slice corollary `contract_slice`).
2. **Pure-Clifford register SWAP (`swapProgram`)**: 3-layer CNOT swap on `Y ⊕ Y` used at
   the end of `after` so `Pass.layout = Equiv.refl (Y ⊕ ResWire)`.
3. **Multi-block assembly (`assemblePass`)**:
   - Combines all blocks' catalyst factories via `parallelSiteFactory23`, post-exterior
     Clifford `allCPre` (including `prepTargets Y`), and cubic switch `allSw` into a
     single `FactorySplit ... 23 true` with `EntranceClocks 23`.
   - Builds `B + 1` output `RichStep`s with matrix-unrolled Pauli frames (`TrackC2.aIn`,
     `TrackC2.bIn`) so bank degrees stay `≤ 8` (and `≤ 5` on the final terminal-write step).
   - Proves exact `Pass.correct` by downward induction on `k ≤ B` commuting `beforeFrom (k+1)`
     past step `k`, applying `(blocks k).contract_slice`, finishing with
     `UnswitchedBridge.terminalWrite_cancel_exact`, and swapping `Y_0 ↔ Y_final`.
   - Exports `emptyPass` (`B = 0`), `FixedOn` wire-invariance lemmas, and explicit width and
     monomial-count bounds for `TerminalCollapse32`.
-/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.PassCore

open Circuit NativeBank Paper.Composition
open GeneralClifford (IsClifford)
open PolyAlg
open CliffordLink (PauliTable pauliXZ bitDot charY charY_zero_left lin lin_xor lin_zero lin_id lin_matMul)
open Pairing.RoundLayout (ChoiBits ParallelChoi ParallelWork23 parallelChoiState
  parallelSiteFactory23 threeLevelWidthConstant)
open Efficient.Factory.Schedule.TreeClock (ExitClocks)
open Efficient.Relay.EntrancePrefill (EntranceClocks)
open Efficient.Pivots (NamedClocks)
open Efficient.UnswitchedBridge (Factory23CubicWire factory23CubicReassoc factory23CubicKet
  factorySplit23_with_cubic factorySplit23_with_cubic_entrance factorySplit23_with_cubic_width
  prepTargets prepTargets_clifford afterCancel afterCancel_clifford terminalWritePhase
  terminalWrite_cancel_exact)
open Efficient.FamilyCirc (familyProgram familyKet familyKet_basis familyKet_smul
  familyProgram_clifford familyProgram_run_ket familyProgram_run_append familyProgram_run_nil
  liftProgram liftProgram_clifford liftProgram_append liftProgram_nil liftProgram_run_tensor
  liftProgram_run_slice liftProgram_diag_comm liftProgram_pauliTable
  FixedOn nil_fixedOn liftProgram_pauliTable_fixedOn
  execute_nil execute_cons execute_append execute_snoc)

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

/-! ## 0. Small Clifford, phase, and SWAP circuit helpers -/

section Helpers

/-- Convert `GeneralClifford.IsClifford` into `Paper.Composition.CliffordProgram`. -/
theorem isClifford_to_cliffordProgram {I : Type} [DecidableEq I] {p : Program I}
    (h : IsClifford p) : CliffordProgram p := by
  intro l hl g hg
  cases g with
  | T i => exact (h l hl (.T i) hg i rfl).elim
  | _ => rfl

private theorem phase_xor_p (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem ket_eq_sum_basis_p {X : Type} [Fintype X] [DecidableEq X] (ψ : Ket X) :
    ψ = ∑ x : X → Bool, ψ x • basis x := by
  funext z
  simp [basis, Finset.sum_apply, mul_ite]

private theorem basis_zero_sum {A B : Type} [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1; funext j; cases j <;> rfl

/-- Parallel `CNOT(.inl y → .inr y)` on `Y ⊕ Y`. -/
def swapCnotLR (Y : Type) [Fintype Y] [DecidableEq Y] : Layer (Y ⊕ Y) where
  gates := (Finset.univ : Finset Y).toList.map fun y =>
    Gate.cnot (.inl y) (.inr y) (by simp)
  disjoint := by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]

/-- Parallel `CNOT(.inr y → .inl y)` on `Y ⊕ Y`. -/
def swapCnotRL (Y : Type) [Fintype Y] [DecidableEq Y] : Layer (Y ⊕ Y) where
  gates := (Finset.univ : Finset Y).toList.map fun y =>
    Gate.cnot (.inr y) (.inl y) (by simp)
  disjoint := by
    apply List.Pairwise.map _ _ (Finset.nodup_toList _)
    intro a b h
    simp [Gate.support, h.symm]

/-- 3-layer pure-Clifford SWAP circuit on `Y ⊕ Y`. -/
def swapProgram (Y : Type) [Fintype Y] [DecidableEq Y] : Program (Y ⊕ Y) :=
  [swapCnotLR Y, swapCnotRL Y, swapCnotLR Y]

theorem swapCnotLR_clifford (Y : Type) [Fintype Y] [DecidableEq Y] :
    IsClifford [swapCnotLR Y] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  cases bad

theorem swapCnotRL_clifford (Y : Type) [Fintype Y] [DecidableEq Y] :
    IsClifford [swapCnotRL Y] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
  cases bad

theorem swapProgram_clifford (Y : Type) [Fintype Y] [DecidableEq Y] :
    IsClifford (swapProgram Y) := by
  intro l hl g hg i bad
  simp only [swapProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact swapCnotLR_clifford Y _ List.mem_cons_self g hg i bad
  · exact swapCnotRL_clifford Y _ List.mem_cons_self g hg i bad
  · exact swapCnotLR_clifford Y _ List.mem_cons_self g hg i bad

private theorem swapCnotLR_action {Y : Type} [Fintype Y] [DecidableEq Y]
    (φ : Ket (Y ⊕ Y)) (a b : Y → Bool) :
    run [swapCnotLR Y] φ (Sum.elim a b) = φ (Sum.elim a (fun y => xor (b y) (a y))) := by
  have go (ls : List Y) (nd : ls.Nodup) (χ : Ket (Y ⊕ Y)) (a' b' : Y → Bool) :
      sweep (ls.map fun y => Gate.cnot (.inl y) (.inr y) (by simp)) χ (Sum.elim a' b') =
        χ (Sum.elim a' (fun y => if y ∈ ls then xor (b' y) (a' y) else b' y)) := by
    induction ls generalizing χ a' b' with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
    | cons w ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change χ (flipTargets (.inl w) {.inr w} _) = _
      apply congrArg χ
      funext j
      cases j with
      | inl y => simp [flipTargets]
      | inr y =>
        by_cases hy : y = w
        · subst hy; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hy]
  rw [run_singleton]
  simpa [swapCnotLR] using go Finset.univ.toList (Finset.nodup_toList _) φ a b

private theorem swapCnotRL_action {Y : Type} [Fintype Y] [DecidableEq Y]
    (φ : Ket (Y ⊕ Y)) (a b : Y → Bool) :
    run [swapCnotRL Y] φ (Sum.elim a b) = φ (Sum.elim (fun y => xor (a y) (b y)) b) := by
  have go (ls : List Y) (nd : ls.Nodup) (χ : Ket (Y ⊕ Y)) (a' b' : Y → Bool) :
      sweep (ls.map fun y => Gate.cnot (.inr y) (.inl y) (by simp)) χ (Sum.elim a' b') =
        χ (Sum.elim (fun y => if y ∈ ls then xor (a' y) (b' y) else a' y) b') := by
    induction ls generalizing χ a' b' with
    | nil =>
      simp only [List.map_nil, sweep_nil, List.not_mem_nil, ite_false]
    | cons w ls ih =>
      rw [List.map_cons, sweep_cons, ih nd.of_cons]
      change χ (flipTargets (.inr w) {.inl w} _) = _
      apply congrArg χ
      funext j
      cases j with
      | inl y =>
        by_cases hy : y = w
        · subst hy; simp [flipTargets, (List.nodup_cons.mp nd).1]
        · simp [flipTargets, hy]
      | inr y => simp [flipTargets]
  rw [run_singleton]
  simpa [swapCnotRL] using go Finset.univ.toList (Finset.nodup_toList _) φ a b

theorem swapProgram_action {Y : Type} [Fintype Y] [DecidableEq Y]
    (φ : Ket (Y ⊕ Y)) (a b : Y → Bool) :
    run (swapProgram Y) φ (Sum.elim a b) = φ (Sum.elim b a) := by
  have h1 : swapProgram Y = [swapCnotLR Y] ++ [swapCnotRL Y] ++ [swapCnotLR Y] := rfl
  rw [h1, run_append, run_append, swapCnotLR_action, swapCnotRL_action, swapCnotLR_action]
  apply congrArg φ
  funext j
  cases j with
  | inl y =>
    simp only [Sum.elim_inl]
    cases a y <;> cases b y <;> rfl
  | inr y =>
    simp only [Sum.elim_inr]
    cases a y <;> cases b y <;> rfl

private theorem sigma_sum_inr_eq {ι : Type*} {R : ι → Type*} {A : Type*}
    {i j : ι} (h : i = j) (a : A) :
    (⟨i, Sum.inr a⟩ : (k : ι) × (R k ⊕ A)) = ⟨j, Sum.inr a⟩ := by
  subst h; rfl

private theorem sigma_sum_inl_eq {ι : Type*} {R : ι → Type*} {A : Type*}
    {i j : ι} (h : i = j) (a : A) :
    (⟨i, Sum.inl a⟩ : (k : ι) × (A ⊕ R k)) = ⟨j, Sum.inl a⟩ := by
  subst h; rfl

/-- Pure index-shift equivalence pairing `Y_0` with `Rest_0`, `Y_{j+1}` with `Rest_{j+1}`,
and exposing `Y_B` (`OutPost_{B-1}`) as the standalone output wire. -/
def shiftChainEquiv {n : ℕ} (hn : 0 < n) (A : Type) (R : Fin n → Type) :
    A ⊕ ((j : Fin n) × (R j ⊕ A)) ≃ ((j : Fin n) × (A ⊕ R j)) ⊕ A where
  toFun
    | .inl a => .inl ⟨⟨0, hn⟩, .inl a⟩
    | .inr ⟨j, .inl r⟩ => .inl ⟨j, .inr r⟩
    | .inr ⟨j, .inr a⟩ =>
      if h : j.val + 1 < n then .inl ⟨⟨j.val + 1, h⟩, .inl a⟩ else .inr a
  invFun
    | .inl ⟨j, .inl a⟩ =>
      if h : j.val = 0 then .inl a else .inr ⟨⟨j.val - 1, by omega⟩, .inr a⟩
    | .inl ⟨j, .inr r⟩ => .inr ⟨j, .inl r⟩
    | .inr a => .inr ⟨⟨n - 1, by omega⟩, .inr a⟩
  left_inv := by
    rintro (a | ⟨j, r | a⟩)
    · simp
    · rfl
    · by_cases h : j.val + 1 < n
      · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact congrArg Sum.inr (sigma_sum_inr_eq (Fin.ext (by dsimp)) a)
      · simp only [h, ↓reduceDIte]
        exact congrArg Sum.inr (sigma_sum_inr_eq (Fin.ext (by dsimp; omega)) a)
  right_inv := by
    rintro (⟨j, a | r⟩ | a)
    · by_cases h : j.val = 0
      · simp only [h, ↓reduceDIte]
        exact congrArg Sum.inl (sigma_sum_inl_eq (Fin.ext (by dsimp; omega)) a)
      · have hlt : j.val - 1 + 1 < n := by omega
        simp only [h, ↓reduceDIte, hlt]
        exact congrArg Sum.inl (sigma_sum_inl_eq (Fin.ext (by dsimp; omega)) a)
    · rfl
    · have hnot : ¬(n - 1 + 1 < n) := by omega
      simp [hnot]

end Helpers

/-! ## 1. Abstract single-block kernel `BlockKernel Y` -/

/-- Abstract single-block kernel encapsulating either a `PairBlock` or a `SingleBlock`
in a Track C2 unswitched pass. -/
structure BlockKernel (Y : Type) [Fintype Y] [DecidableEq Y] where
  steps : List (RichStep Y)
  CatIdx : Type
  [catFin : Fintype CatIdx]
  [catEq : DecidableEq CatIdx]
  catArity : CatIdx → ℕ
  catArity_le : ∀ i, catArity i ≤ 8
  Aux : Type
  [auxFin : Fintype Aux]
  [auxEq : DecidableEq Aux]
  Rest : Type
  [restFin : Fintype Rest]
  [restEq : DecidableEq Rest]
  coreSplit : Rest ⊕ Y ≃ ParallelChoi catArity ⊕ Aux
  cPre : Program (ParallelChoi catArity ⊕ Aux)
  cPre_clifford : IsClifford cPre
  sw : Bank.Poly (ParallelChoi catArity ⊕ Aux)
  sw_deg : Bank.degreeLE sw 3
  /-- Pure-Clifford connection on `(Y_in ⊕ Rest)`, leaving the output wire `Y_out` untouched. -/
  beforeRest : Program (Y ⊕ Rest)
  beforeRest_clifford : IsClifford beforeRest
  /-- Pure-Clifford boundary readout on `Rest`, leaving `Y_in` and `Y_out` untouched. -/
  boundaryRest : Program Rest
  boundaryRest_clifford : IsClifford boundaryRest
  boundaryRestTable : PauliTable Rest boundaryRest
  /-- Block sign polynomial given ambient embeddings of `Rest`, `Y_in`, and incoming frame polynomials. -/
  bankPoly : ∀ {W_amb : Type} [DecidableEq W_amb],
    (Rest → W_amb) → (Y → W_amb) →
    (Y → Bank.Poly W_amb) → (Y → Bank.Poly W_amb) → Bank.Poly W_amb
  bankPoly_eval_eq : ∀ {W_amb : Type} [DecidableEq W_amb]
    (rEmb : Rest → W_amb) (yEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb) (aIn bIn : Y → Bool) (u : W_amb → Bool),
    (∀ y, Bank.eval (aInPoly y) u = aIn y) →
    (∀ y, Bank.eval (bInPoly y) u = bIn y) →
    Bank.eval (bankPoly rEmb yEmb aInPoly bInPoly) u =
      Bank.eval (bankPoly Sum.inr Sum.inl (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (Sum.elim (u ∘ yEmb) (u ∘ rEmb))
  bankPoly_deg : ∀ {W_amb : Type} [DecidableEq W_amb]
    (rEmb : Rest → W_amb) (yEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb),
    (∀ y, Bank.degreeLE (aInPoly y) 4) →
    (∀ y, Bank.degreeLE (bInPoly y) 4) →
    Bank.degreeLE (bankPoly rEmb yEmb aInPoly bInPoly) 8
  /-- Linear frame propagation matrices and local degree-≤-4 outgoing frame polynomials on `Rest`. -/
  N : Y → Y → Bool
  P : Y → Y → Bool
  deltaA : Y → Bank.Poly Rest
  deltaB : Y → Bank.Poly Rest
  deltaA_deg : ∀ y, Bank.degreeLE (deltaA y) 4
  deltaB_deg : ∀ y, Bank.degreeLE (deltaB y) 4
  /-- Exact single-block quantum contraction on `Y ⊕ (Rest ⊕ Y)`. -/
  scalar : (Y → Bool) → (Y → Bool) → (Y → Bool) → (Rest → Bool) → ℂ
  contract : ∀ (ψ : Ket Y) (aIn bIn β₀ : Y → Bool) (r : Rest → Bool) (y_out : Y → Bool),
    let prepCore : Ket (ParallelChoi catArity ⊕ Aux) :=
      NativeBank.action sw (run cPre (tensor (parallelChoiState catArity) (Relay.vacuum Aux)))
    let prepSplit : Ket (Rest ⊕ Y) := relabel coreSplit.symm prepCore
    let init : Ket ((Y ⊕ Rest) ⊕ Y) :=
      relabel (Equiv.sumAssoc Y Rest Y).symm (tensor (CliffordLink.pauliXZ aIn bIn ψ) prepSplit)
    let afterBefore := run (parallel beforeRest ([] : Program Y)) init
    let bank := bankPoly Sum.inr Sum.inl (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    let afterBank : Ket ((Y ⊕ Rest) ⊕ Y) := fun u =>
      Slots.phase (Bank.eval bank (u ∘ Sum.inl)) * afterBefore u
    let afterBdy := run (parallel (parallel ([] : Program Y) boundaryRest) ([] : Program Y)) afterBank
    afterBdy (Sum.elim (Sum.elim β₀ r) y_out) =
      scalar aIn bIn β₀ r *
        CliffordLink.pauliXZ
          (fun y => xor (lin N aIn y) (Bank.eval (deltaA y) r))
          (fun y => xor (lin P aIn y) (Bank.eval (deltaB y) r))
          (CliffordChain.execute (steps.map RichStep.toCliffordStep) ψ)
          y_out

attribute [instance] BlockKernel.catFin BlockKernel.catEq BlockKernel.auxFin BlockKernel.auxEq
  BlockKernel.restFin BlockKernel.restEq

namespace BlockKernel

variable {Y : Type} [Fintype Y] [DecidableEq Y] (bk : BlockKernel Y)

/-- Prepared core ket on `ParallelChoi bk.catArity ⊕ bk.Aux`. -/
def prepCore : Ket (ParallelChoi bk.catArity ⊕ bk.Aux) :=
  NativeBank.action bk.sw (run bk.cPre (tensor (parallelChoiState bk.catArity) (Relay.vacuum bk.Aux)))

/-- Prepared core ket split into `bk.Rest ⊕ Y`. -/
def prepSplit : Ket (bk.Rest ⊕ Y) :=
  relabel bk.coreSplit.symm bk.prepCore

/-- 2-register (`Y ⊕ bk.Rest`) slice form of `bk.contract` with `y_out : Y → Bool` held as
a fixed spectator parameter. -/
theorem contract_slice (ψ : Ket Y) (aIn bIn β₀ : Y → Bool) (r : bk.Rest → Bool) (y_out : Y → Bool) :
    let initS : Ket (Y ⊕ bk.Rest) := fun z =>
      pauliXZ aIn bIn ψ (z ∘ Sum.inl) * bk.prepSplit (Sum.elim (z ∘ Sum.inr) y_out)
    let afterBeforeS := run bk.beforeRest initS
    let bank := bk.bankPoly Sum.inr Sum.inl (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    let afterBankS : Ket (Y ⊕ bk.Rest) := fun z => Slots.phase (Bank.eval bank z) * afterBeforeS z
    let afterBdyS := run (parallel ([] : Program Y) bk.boundaryRest) afterBankS
    afterBdyS (Sum.elim β₀ r) =
      bk.scalar aIn bIn β₀ r *
        pauliXZ
          (fun y => xor (lin bk.N aIn y) (Bank.eval (bk.deltaA y) r))
          (fun y => xor (lin bk.P aIn y) (Bank.eval (bk.deltaB y) r))
          (CliffordChain.execute (bk.steps.map RichStep.toCliffordStep) ψ)
          y_out := by
  intro initS afterBeforeS bank afterBankS afterBdyS
  let init : Ket ((Y ⊕ bk.Rest) ⊕ Y) :=
    relabel (Equiv.sumAssoc Y bk.Rest Y).symm (tensor (pauliXZ aIn bIn ψ) bk.prepSplit)
  let afterBefore := run (parallel bk.beforeRest ([] : Program Y)) init
  let afterBank : Ket ((Y ⊕ bk.Rest) ⊕ Y) := fun u =>
    Slots.phase (Bank.eval bank (u ∘ Sum.inl)) * afterBefore u
  let afterBdy := run (parallel (parallel ([] : Program Y) bk.boundaryRest) ([] : Program Y)) afterBank
  have h1 : Spectator.slice init y_out = initS := by
    funext z
    dsimp only [Spectator.slice, init, initS, relabel, tensor]
    congr 1
    apply congrArg bk.prepSplit
    funext u
    cases u <;> rfl
  have h2 : Spectator.slice afterBefore y_out = afterBeforeS := by
    dsimp only [afterBefore, afterBeforeS]
    rw [Spectator.parallel_slice, h1]
  have h3 : Spectator.slice afterBank y_out = afterBankS := by
    funext z
    simp only [Spectator.slice, afterBank, afterBankS, ← h2]
    rfl
  have h4 : Spectator.slice afterBdy y_out = afterBdyS := by
    dsimp only [afterBdy, afterBdyS]
    rw [Spectator.parallel_slice, h3]
  have hEval : afterBdy (Sum.elim (Sum.elim β₀ r) y_out) = afterBdyS (Sum.elim β₀ r) := by
    change Spectator.slice afterBdy y_out (Sum.elim β₀ r) = _
    rw [h4]
  rw [← hEval]
  exact bk.contract ψ aIn bIn β₀ r y_out

end BlockKernel

/-! ## 2. Output bundle `PassResult` and `B = 0` (`emptyPass`) -/

/-- Bundled result of a budget-23 Track C2 unswitched pass. -/
structure PassResult (Y : Type) [Fintype Y] [DecidableEq Y]
    (oldSteps : List (RichStep Y)) (nextLen : ℕ) where
  nextChain : RichChain
  pass : Paper.Composition.Pass
    (CliffordChain.banks ⟨Y, inferInstance, inferInstance⟩ (oldSteps.map RichStep.toCliffordStep))
    (CliffordChain.banks nextChain.reg nextChain.toCliffordSteps)
  cliff : pass.cliffords
  factory : FactorySplit (run pass.prep (Relay.vacuum pass.resource.Wire)) 23 true
  ent : EntranceClocks 23 factory.prepare
  steps_length : nextChain.steps.length = nextLen
  all_deg_le_eight : ∀ st ∈ nextChain.steps, Bank.degreeLE st.bank 8
  last_boundary_nil : ∀ (h : 0 < nextChain.steps.length),
    (nextChain.steps[nextChain.steps.length - 1]'(by omega)).boundary = []

/-- Degenerate `B = 0` pass (`oldSteps = []` → 1 empty `RichStep` on `Y` with 0 resource wires). -/
def emptyPass (Y : Type) [Fintype Y] [DecidableEq Y] : PassResult Y [] 1 :=
  let emptyStep : RichStep Y :=
    { bank := []
      boundary := []
      boundary_clifford := by simp [IsClifford]
      table := PauliTable.nil Y }
  let nextChain : RichChain :=
    { reg := ⟨Y, inferInstance, inferInstance⟩
      steps := [emptyStep] }
  let p : Paper.Composition.Pass
      (CliffordChain.banks ⟨Y, inferInstance, inferInstance⟩ [])
      (CliffordChain.banks nextChain.reg nextChain.toCliffordSteps) :=
    { resource := ⟨Empty, inferInstance, inferInstance⟩
      layout := Equiv.sumEmpty Y Empty
      prep := []
      before := []
      after := []
      transcript := Relay.vacuum Empty
      correct := fun ψ => by
        have hact : CliffordChain.execute nextChain.toCliffordSteps
            (relabel (Equiv.sumEmpty Y Empty) (tensor ψ (Relay.vacuum Empty))) =
            relabel (Equiv.sumEmpty Y Empty) (tensor ψ (Relay.vacuum Empty)) := by
          simp only [nextChain, RichChain.toCliffordSteps, List.map_cons, List.map_nil,
            execute_cons, execute_nil, CliffordChain.action, emptyStep, run_nil]
          funext x
          simp [NativeBank.action, Bank.eval, Slots.phase]
        simpa [CliffordChain.banks, execute_nil, run_nil, Relay.vacuum] using hact }
  let fac : FactorySplit (run p.prep (Relay.vacuum p.resource.Wire)) 23 true :=
    { prepare := []
      finish := NamedClocks.idleClocks Empty 1
      startCleanup := NamedClocks.idleClocks Empty 1
      cleanup := []
      prep_depth := Nat.zero_le 23
      cleanup_depth := Nat.zero_le 23
      cleanup_clocks _ := ExitClocks.nil
      prepared := by
        simp [p, run_nil, NamedClocks.idleClocks_exact]
      restored := by
        simp [p, run_nil, NamedClocks.idleClocks_exact] }
  { nextChain := nextChain
    pass := p
    cliff := ⟨by simp [p, CliffordProgram], by simp [p, CliffordProgram]⟩
    factory := fac
    ent := EntranceClocks.nil (by decide)
    steps_length := rfl
    all_deg_le_eight := by
      intro st hst
      obtain rfl := List.mem_singleton.mp hst
      simp [emptyStep, Bank.degreeLE]
    last_boundary_nil := fun _ => rfl }

theorem emptyPass_wire_card (Y : Type) [Fintype Y] [DecidableEq Y] :
    Fintype.card (emptyPass Y).nextChain.reg.Wire = Fintype.card Y := rfl

theorem emptyPass_totalMonomials (Y : Type) [Fintype Y] [DecidableEq Y] :
    (emptyPass Y).nextChain.totalMonomials = 0 := rfl

theorem emptyPass_fixedOn (Y : Type) [Fintype Y] [DecidableEq Y] (w : Y) :
    FixedOn ((emptyPass Y).nextChain.steps[0]'(Nat.zero_lt_one)).table w :=
  nil_fixedOn Y w

/-! ## 3. Multi-block assembly (`assemblePass` for `B > 0`) -/

section MultiBlock

variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {B : ℕ} (hB : 0 < B) (blocks : Fin B → BlockKernel Y)

/-! ### 3.1 Combined catalyst factory, post-exterior Clifford `allCPre`, and cubic switch `allSw` -/

abbrev OldSteps : List (RichStep Y) :=
  (List.finRange B).flatMap fun j => (blocks j).steps

abbrev AllCatIdx : Type := (j : Fin B) × (blocks j).CatIdx

def allCatArity : AllCatIdx blocks → ℕ :=
  fun ⟨j, c⟩ => (blocks j).catArity c

theorem allCatArity_le (ic : AllCatIdx blocks) : allCatArity blocks ic ≤ 8 :=
  (blocks ic.1).catArity_le ic.2

abbrev AllAux : Type := ((j : Fin B) × (blocks j).Aux) ⊕ (Y ⊕ Y)

abbrev BlockCore (j : Fin B) : Type :=
  ParallelChoi (blocks j).catArity ⊕ (blocks j).Aux

/-- Regroup `ParallelChoi allCatArity ⊕ AllAux` into `((j : Fin B) × BlockCore j) ⊕ (Y ⊕ Y)`. -/
def regroupCores :
    ParallelChoi (allCatArity blocks) ⊕ AllAux blocks ≃
      ((j : Fin B) × BlockCore blocks j) ⊕ (Y ⊕ Y) where
  toFun
    | .inl ⟨⟨j, c⟩, q⟩ => .inl ⟨j, .inl ⟨c, q⟩⟩
    | .inr (.inl ⟨j, a⟩) => .inl ⟨j, .inr a⟩
    | .inr (.inr t) => .inr t
  invFun
    | .inl ⟨j, .inl ⟨c, q⟩⟩ => .inl ⟨⟨j, c⟩, q⟩
    | .inl ⟨j, .inr a⟩ => .inr (.inl ⟨j, a⟩)
    | .inr t => .inr (.inr t)
  left_inv := by rintro (⟨⟨j, c⟩, q⟩ | (⟨j, a⟩ | t)) <;> rfl
  right_inv := by rintro (⟨j, ⟨c, q⟩ | a⟩ | t) <;> rfl

/-- Combined post-exterior Clifford running all `(blocks j).cPre` in parallel alongside `prepTargets Y`. -/
def allCPre : Program (ParallelChoi (allCatArity blocks) ⊕ AllAux blocks) :=
  (parallel (familyProgram (BlockCore blocks) fun j => (blocks j).cPre) (prepTargets Y)).map
    (Layer.rename (regroupCores blocks).symm.toEmbedding)

theorem allCPre_clifford : IsClifford (allCPre blocks) :=
  CubicStage.map_clifford _
    (CubicStage.clifford_parallel _ _
      (familyProgram_clifford _ _ fun j => (blocks j).cPre_clifford)
      (prepTargets_clifford Y))

/-- Combined degree-≤-3 cubic switch bank summing every block's `(blocks j).sw`. -/
def allSw : Bank.Poly (ParallelChoi (allCatArity blocks) ⊕ AllAux blocks) :=
  polySum ((List.finRange B).map fun j =>
    polyMap (fun w => (regroupCores blocks).symm (.inl ⟨j, w⟩)) (blocks j).sw)

theorem allSw_deg : Bank.degreeLE (allSw blocks) 3 := by
  apply degree_polySum
  intro q hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact degree_polyMap _ (blocks j).sw_deg

theorem allSw_length : (allSw blocks).length = ∑ j : Fin B, (blocks j).sw.length := by
  unfold allSw
  rw [length_sum_eq, List.map_map]
  have hcomp : (List.length ∘ fun j : Fin B =>
      polyMap (fun w => (regroupCores blocks).symm (.inl ⟨j, w⟩)) (blocks j).sw) =
      fun j : Fin B => (blocks j).sw.length := by
    funext j; simp [length_polyMap]
  rw [hcomp, ← Fin.sum_univ_def]

private theorem relabel_regroupCores_prepCore :
    relabel (regroupCores blocks)
      (NativeBank.action (allSw blocks)
        (run (allCPre blocks)
          (tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks))))) =
      tensor (familyKet (BlockCore blocks) fun j => (blocks j).prepCore)
        (run (prepTargets Y) (Relay.vacuum (Y ⊕ Y))) := by
  have hinit :
      relabel (regroupCores blocks)
        (tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks))) =
      tensor
        (familyKet (BlockCore blocks) fun j =>
          tensor (parallelChoiState (blocks j).catArity) (Relay.vacuum (blocks j).Aux))
        (Relay.vacuum (Y ⊕ Y)) := by
    funext x
    simp only [relabel, tensor, familyKet, Relay.vacuum]
    have hchoi :
        parallelChoiState (allCatArity blocks) (fun c => x (regroupCores blocks (.inl c))) =
        ∏ j : Fin B, parallelChoiState (blocks j).catArity (fun c => x (.inl ⟨j, .inl c⟩)) := by
      unfold parallelChoiState
      rw [Fintype.prod_sigma]
      rfl
    have haux :
        basis (fun _ : AllAux blocks => false) (fun a => x (regroupCores blocks (.inr a))) =
        (∏ j : Fin B, basis (fun _ : (blocks j).Aux => false) (fun a => x (.inl ⟨j, .inr a⟩))) *
          basis (fun _ : Y ⊕ Y => false) (fun t => x (.inr t)) := by
      by_cases hall : (∀ j : Fin B, ∀ a : (blocks j).Aux, x (.inl ⟨j, .inr a⟩) = false) ∧
          (∀ t : Y ⊕ Y, x (.inr t) = false)
      · have h1 : (fun a => x (regroupCores blocks (.inr a))) = fun _ => false := by
          funext a
          rcases a with ⟨j, a⟩ | t
          · exact hall.1 j a
          · exact hall.2 t
        have h2 : ∀ j : Fin B, (fun a => x (.inl ⟨j, .inr a⟩)) = fun _ => false :=
          fun j => funext (hall.1 j)
        have h3 : (fun t => x (.inr t)) = fun _ => false := funext hall.2
        simp [basis, h1, h2, h3]
      · have hne1 : (fun a => x (regroupCores blocks (.inr a))) ≠ fun _ => false := by
          intro heq
          apply hall
          exact ⟨fun j a => congrFun heq (.inl ⟨j, a⟩), fun t => congrFun heq (.inr t)⟩
        rw [basis, ite_eq_right hne1]
        by_cases hA : ∀ j : Fin B, ∀ a : (blocks j).Aux, x (.inl ⟨j, .inr a⟩) = false
        · have hneT : (fun t => x (.inr t)) ≠ fun _ => false := by
            intro hT; exact hall ⟨hA, fun t => congrFun hT t⟩
          simp [basis, hneT]
        · push Not at hA
          obtain ⟨j₀, a₀, ha₀⟩ := hA
          have hneJ : (fun a => x (.inl ⟨j₀, .inr a⟩)) ≠ fun _ => false :=
            fun hJ => ha₀ (congrFun hJ a₀)
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [basis, hneJ]), zero_mul]
    change parallelChoiState (allCatArity blocks) (fun c => x (regroupCores blocks (.inl c))) *
        basis (fun _ : AllAux blocks => false) (fun a => x (regroupCores blocks (.inr a))) =
      (∏ j : Fin B, parallelChoiState (blocks j).catArity (fun c => x (.inl ⟨j, .inl c⟩)) *
        basis (fun _ : (blocks j).Aux => false) (fun a => x (.inl ⟨j, .inr a⟩))) *
        basis (fun _ : Y ⊕ Y => false) (fun t => x (.inr t))
    rw [hchoi, haux, Finset.prod_mul_distrib]
    ring
  have hcpre :
      relabel (regroupCores blocks)
        (run (allCPre blocks)
          (tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks)))) =
      tensor
        (familyKet (BlockCore blocks) fun j =>
          run (blocks j).cPre (tensor (parallelChoiState (blocks j).catArity) (Relay.vacuum (blocks j).Aux)))
        (run (prepTargets Y) (Relay.vacuum (Y ⊕ Y))) := by
    have hback :
        tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks)) =
        relabel (regroupCores blocks).symm
          (relabel (regroupCores blocks)
            (tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks)))) := by
      funext w
      change _ = tensor _ _ (fun u => w ((regroupCores blocks).symm (regroupCores blocks u)))
      simp
    conv_lhs => rw [hback, allCPre, rename_run]
    have hcancel : ∀ φ, relabel (regroupCores blocks) (relabel (regroupCores blocks).symm φ) = φ := by
      intro φ; funext w
      change φ (fun u => w (regroupCores blocks ((regroupCores blocks).symm u))) = φ w
      simp
    rw [hcancel, hinit, parallel_run, familyProgram_run_ket]
  funext x
  simp only [relabel, NativeBank.action]
  have hphase :
      Slots.phase (Bank.eval (allSw blocks) (x ∘ regroupCores blocks)) =
      ∏ j : Fin B, Slots.phase (Bank.eval (blocks j).sw (fun w => x (.inl ⟨j, w⟩))) := by
    unfold allSw
    rw [eval_sum_map]
    have hfold (ls : List (Fin B)) :
        Slots.phase (ls.foldr (fun j acc =>
          xor (Bank.eval (polyMap (fun w => (regroupCores blocks).symm (.inl ⟨j, w⟩)) (blocks j).sw)
            (x ∘ regroupCores blocks)) acc) false) =
        (ls.map fun j => Slots.phase (Bank.eval (blocks j).sw (fun w => x (.inl ⟨j, w⟩)))).prod := by
      induction ls with
      | nil => simp [Slots.phase]
      | cons j ls ih =>
        rw [List.foldr_cons, List.map_cons, List.prod_cons, phase_xor_p, ih, eval_polyMap]
        congr 2
        apply congrArg (Bank.eval (blocks j).sw)
        funext w
        simp [Function.comp_apply]
    rw [hfold]
    have hprod :
        ((List.finRange B).map fun j =>
          Slots.phase (Bank.eval (blocks j).sw (fun w => x (.inl ⟨j, w⟩)))).prod =
        ∏ j : Fin B, Slots.phase (Bank.eval (blocks j).sw (fun w => x (.inl ⟨j, w⟩))) := by
      have hnd := List.nodup_finRange B
      have go (ls : List (Fin B)) (nd : ls.Nodup) (g : Fin B → ℂ) :
          (ls.map g).prod = ∏ j ∈ ls.toFinset, g j := by
        induction ls with
        | nil => simp
        | cons a ls ih =>
          obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp nd
          have hmem : a ∉ ls.toFinset := by simpa using hnot
          rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hmem, ih hnd']
      rw [go _ hnd]
      congr 1; ext j; simp
    exact hprod
  have hval := congrFun hcpre x
  simp only [relabel, tensor, familyKet] at hval
  change Slots.phase (Bank.eval (allSw blocks) (x ∘ regroupCores blocks)) *
      run (allCPre blocks) _ (x ∘ regroupCores blocks) = _
  rw [hphase, hval]
  simp only [tensor, familyKet, BlockKernel.prepCore, NativeBank.action, Finset.prod_mul_distrib,
    Function.comp_apply]
  ring

/-- Combined resource register of the multi-block pass (`Factory23CubicWire`). -/
abbrev ResWire : Type :=
  Factory23CubicWire (allCatArity blocks) (AllAux blocks) (allSw blocks)

/-- Clean scratch wires (`ParallelWork23 ⊕ CubicStage.Work`). -/
abbrev Scratch : Type :=
  ParallelWork23 (allCatArity blocks) ⊕ CubicStage.Work (allSw blocks)

/-- Output wire register of the multi-block pass (`Y ⊕ ResWire`). -/
abbrev NewWire : Type := Y ⊕ ResWire blocks

/-- 23-layer parallel site factory for all blocks' catalysts. -/
def fac23 :=
  parallelSiteFactory23 (allCatArity blocks) (allCatArity_le blocks)

/-- Budget-23 `FactorySplit` preparing `factory23CubicKet` with `EntranceClocks 23`. -/
def resSplit :
    FactorySplit (factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks)) 23 true :=
  factorySplit23_with_cubic (fac23 blocks) (allCPre blocks) (allCPre_clifford blocks)
    (allSw blocks) (allSw_deg blocks)

/-! ### 3.2 Chain regrouping equivalences (`shiftChainEquiv`, `chainEquiv`, `fibLift`, `restLift`) -/

/-- Fiber `Y ⊕ Rest` associated with block `j : Fin B`. -/
abbrev Fiber (j : Fin B) : Type := Y ⊕ (blocks j).Rest

/-- Transcript register holding all `B` fibers `(Y_j, Rest_j)`. -/
abbrev AllTranscript : Type := (j : Fin B) × Fiber blocks j

/-- Regroup `ResWire` into `((((j : Fin B) × (Rest_j ⊕ Y)) ⊕ (Y ⊕ Y)) ⊕ Scratch)`. -/
def resToSplitScratch :
    ResWire blocks ≃
      (((j : Fin B) × ((blocks j).Rest ⊕ Y)) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks :=
  let e1 : ResWire blocks ≃
      (ParallelChoi (allCatArity blocks) ⊕ AllAux blocks) ⊕ Scratch blocks :=
    (factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks)).symm.trans
      (Equiv.sumAssoc _ _ _) |>.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))
  let e2 : (ParallelChoi (allCatArity blocks) ⊕ AllAux blocks) ≃
      ((j : Fin B) × ((blocks j).Rest ⊕ Y)) ⊕ (Y ⊕ Y) :=
    (regroupCores blocks).trans
      (Equiv.sumCongr (Equiv.sigmaCongrRight fun j => (blocks j).coreSplit.symm) (Equiv.refl _))
  e1.trans (Equiv.sumCongr e2 (Equiv.refl _))

/-- Master equivalence decomposing `NewWire := Y ⊕ ResWire` into
`((AllTranscript ⊕ Y_final) ⊕ (Y ⊕ Y)) ⊕ Scratch`. -/
def chainEquiv :
    NewWire blocks ≃
      ((AllTranscript blocks ⊕ Y) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks :=
  let e1 : NewWire blocks ≃
      Y ⊕ ((((j : Fin B) × ((blocks j).Rest ⊕ Y)) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) :=
    Equiv.sumCongr (Equiv.refl Y) (resToSplitScratch blocks)
  let e2 : Y ⊕ ((((j : Fin B) × ((blocks j).Rest ⊕ Y)) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) ≃
      (((Y ⊕ ((j : Fin B) × ((blocks j).Rest ⊕ Y))) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) :=
    (Equiv.sumAssoc Y _ _).symm.trans
      (Equiv.sumCongr (Equiv.sumAssoc Y _ _).symm (Equiv.refl _))
  let e3 : (((Y ⊕ ((j : Fin B) × ((blocks j).Rest ⊕ Y))) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) ≃
      ((AllTranscript blocks ⊕ Y) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks :=
    Equiv.sumCongr
      (Equiv.sumCongr (shiftChainEquiv hB Y fun j => (blocks j).Rest) (Equiv.refl _))
      (Equiv.refl _)
  (e1.trans e2).trans e3

/-- Wire embeddings into `NewWire`. -/
def transcriptEmb (t : AllTranscript blocks) : NewWire blocks :=
  (chainEquiv hB blocks).symm (.inl (.inl (.inl t)))

def yInEmb (j : Fin B) (y : Y) : NewWire blocks :=
  transcriptEmb hB blocks ⟨j, .inl y⟩

def restEmb (j : Fin B) (r : (blocks j).Rest) : NewWire blocks :=
  transcriptEmb hB blocks ⟨j, .inr r⟩

def yFinalEmb (y : Y) : NewWire blocks :=
  (chainEquiv hB blocks).symm (.inl (.inl (.inr y)))

def targetAEmb (y : Y) : NewWire blocks :=
  (chainEquiv hB blocks).symm (.inl (.inr (.inl y)))

def targetBEmb (y : Y) : NewWire blocks :=
  (chainEquiv hB blocks).symm (.inl (.inr (.inr y)))

def scratchEmb (s : Scratch blocks) : NewWire blocks :=
  (chainEquiv hB blocks).symm (.inr s)

def termEmb : AllTranscript blocks ⊕ (Y ⊕ Y) → NewWire blocks
  | .inl t => transcriptEmb hB blocks t
  | .inr (.inl y) => targetAEmb hB blocks y
  | .inr (.inr y) => targetBEmb hB blocks y

theorem yInEmb_zero (y : Y) : yInEmb hB blocks ⟨0, hB⟩ y = Sum.inl y := rfl

/-- Equivalence lifting programs on `AllTranscript` into `NewWire`. -/
def fibLift :
    AllTranscript blocks ⊕ ((Y ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) ≃ NewWire blocks :=
  let reassoc :
      AllTranscript blocks ⊕ ((Y ⊕ (Y ⊕ Y)) ⊕ Scratch blocks) ≃
        ((AllTranscript blocks ⊕ Y) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks :=
    { toFun
        | .inl t => .inl (.inl (.inl t))
        | .inr (.inl (.inl y)) => .inl (.inl (.inr y))
        | .inr (.inl (.inr ab)) => .inl (.inr ab)
        | .inr (.inr s) => .inr s
      invFun
        | .inl (.inl (.inl t)) => .inl t
        | .inl (.inl (.inr y)) => .inr (.inl (.inl y))
        | .inl (.inr ab) => .inr (.inl (.inr ab))
        | .inr s => .inr (.inr s)
      left_inv := by rintro (t | ((y | ab) | s)) <;> rfl
      right_inv := by rintro (((t | y) | ab) | s) <;> rfl }
  reassoc.trans (chainEquiv hB blocks).symm

/-- Split `AllTranscript` into fiber `k` (`Y ⊕ Rest_k`) and all other fibers `i ≠ k`. -/
def splitFiber (k : Fin B) :
    AllTranscript blocks ≃
      Fiber blocks k ⊕ ((j : {i : Fin B // i ≠ k}) × Fiber blocks j.val) where
  toFun
    | ⟨i, v⟩ => if h : i = k then .inl (h ▸ v) else .inr ⟨⟨i, h⟩, v⟩
  invFun
    | .inl v => ⟨k, v⟩
    | .inr ⟨⟨i, _⟩, v⟩ => ⟨i, v⟩
  left_inv := by
    rintro ⟨i, v⟩
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro (v | ⟨⟨i, hi⟩, v⟩)
    · simp
    · simp [hi]

/-- Complement of fiber `k` inside `NewWire`. -/
abbrev FiberCompl (k : Fin B) : Type :=
  ((j : {i : Fin B // i ≠ k}) × Fiber blocks j.val) ⊕ ((Y ⊕ (Y ⊕ Y)) ⊕ Scratch blocks)

/-- Equivalence lifting programs on fiber `k` (`Y ⊕ Rest_k`) into `NewWire`. -/
def fiberLift (k : Fin B) : Fiber blocks k ⊕ FiberCompl blocks k ≃ NewWire blocks :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (splitFiber blocks k).symm (Equiv.refl _))).trans (fibLift hB blocks)

/-- Complement of `Rest_k` inside `NewWire`. -/
abbrev RestCompl (k : Fin B) : Type :=
  Y ⊕ FiberCompl blocks k

/-- Equivalence lifting programs on `Rest_k` into `NewWire`. -/
def restLift (k : Fin B) : (blocks k).Rest ⊕ RestCompl blocks k ≃ NewWire blocks :=
  let sw : (blocks k).Rest ⊕ (Y ⊕ FiberCompl blocks k) ≃ Fiber blocks k ⊕ FiberCompl blocks k :=
    ((Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (Equiv.sumComm (blocks k).Rest Y) (Equiv.refl _)))
  sw.trans (fiberLift hB blocks k)

theorem restLift_inl (k : Fin B) (r : (blocks k).Rest) :
    restLift hB blocks k (.inl r) = restEmb hB blocks k r := rfl

theorem restLift_mem_range_iff (k : Fin B) (w : NewWire blocks) :
    (∃ r : (blocks k).Rest, w = restEmb hB blocks k r) ↔
      ((restLift hB blocks k).symm w).isLeft = true := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [← restLift_inl, Equiv.symm_apply_apply]
    rfl
  · intro h
    cases hEq : (restLift hB blocks k).symm w with
    | inl r =>
      refine ⟨r, ?_⟩
      rw [← restLift_inl, ← hEq, Equiv.apply_symm_apply]
    | inr _ => simp [hEq] at h

/-- Equivalence lifting `afterCancel Y AllTranscript` into `NewWire`. -/
def afterCancelEquiv :
    ((Y ⊕ AllTranscript blocks) ⊕ (Y ⊕ Y)) ⊕ Scratch blocks ≃ NewWire blocks :=
  (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.sumComm Y (AllTranscript blocks)) (Equiv.refl (Y ⊕ Y)))
    (Equiv.refl (Scratch blocks))).trans (chainEquiv hB blocks).symm

/-- Complement of `(Y_0, Y_final)` inside `NewWire` for the final Clifford SWAP. -/
abbrev SwapRest : Type :=
  ((blocks ⟨0, hB⟩).Rest ⊕ ((j : {i : Fin B // i ≠ ⟨0, hB⟩}) × Fiber blocks j.val)) ⊕
    ((Y ⊕ Y) ⊕ Scratch blocks)

/-- Equivalence isolating `(Y_0, Y_final)` as `Y ⊕ Y` inside `NewWire`. -/
def swapY0YFinalEquiv : (Y ⊕ Y) ⊕ SwapRest hB blocks ≃ NewWire blocks :=
  let e1 : (Y ⊕ Y) ⊕ SwapRest hB blocks ≃
      (Y ⊕ (blocks ⟨0, hB⟩).Rest) ⊕
        (((j : {i : Fin B // i ≠ ⟨0, hB⟩}) × Fiber blocks j.val) ⊕
          ((Y ⊕ (Y ⊕ Y)) ⊕ Scratch blocks)) :=
    { toFun
        | .inl (.inl y0) => .inl (.inl y0)
        | .inl (.inr yf) => .inr (.inr (.inl (.inl yf)))
        | .inr (.inl (.inl r0)) => .inl (.inr r0)
        | .inr (.inl (.inr rest)) => .inr (.inl rest)
        | .inr (.inr (.inl ab)) => .inr (.inr (.inl (.inr ab)))
        | .inr (.inr (.inr s)) => .inr (.inr (.inr s))
      invFun
        | .inl (.inl y0) => .inl (.inl y0)
        | .inl (.inr r0) => .inr (.inl (.inl r0))
        | .inr (.inl rest) => .inr (.inl (.inr rest))
        | .inr (.inr (.inl (.inl yf))) => .inl (.inr yf)
        | .inr (.inr (.inl (.inr ab))) => .inr (.inr (.inl ab))
        | .inr (.inr (.inr s)) => .inr (.inr (.inr s))
      left_inv := by rintro ((y0 | yf) | ((r0 | rest) | (ab | s))) <;> rfl
      right_inv := by rintro ((y0 | r0) | (rest | ((yf | ab) | s))) <;> rfl }
  e1.trans (fiberLift hB blocks ⟨0, hB⟩)

/-! ### 3.3 Unrolled Pauli frames, `B + 1` output `RichStep`s, `before`, and `after` -/

def blockN : Fin B → Y → Y → Bool := fun j => (blocks j).N
def blockP : Fin B → Y → Y → Bool := fun j => (blocks j).P

def blockDeltaA : Fin B → Y → Bank.Poly (AllTranscript blocks) :=
  fun j y => polyMap (fun r => ⟨j, .inr r⟩) ((blocks j).deltaA y)

def blockDeltaB : Fin B → Y → Bank.Poly (AllTranscript blocks) :=
  fun j y => polyMap (fun r => ⟨j, .inr r⟩) ((blocks j).deltaB y)

theorem blockDeltaA_deg (j : Fin B) (y : Y) :
    Bank.degreeLE (blockDeltaA blocks j y) 4 :=
  degree_polyMap _ ((blocks j).deltaA_deg y)

theorem blockDeltaB_deg (j : Fin B) (y : Y) :
    Bank.degreeLE (blockDeltaB blocks j y) 4 :=
  degree_polyMap _ ((blocks j).deltaB_deg y)

/-- Unrolled incoming `X`-frame polynomial at step `k ≤ B` over `AllTranscript`. -/
def frameA (k : ℕ) (y : Y) : Bank.Poly (AllTranscript blocks) :=
  TrackC2.aIn (blockN blocks) (blockDeltaA blocks) k y

/-- Unrolled incoming `Z`-frame polynomial at step `k ≤ B` over `AllTranscript`. -/
def frameB (k : ℕ) (y : Y) : Bank.Poly (AllTranscript blocks) :=
  TrackC2.bIn (blockN blocks) (blockP blocks) (blockDeltaA blocks) (blockDeltaB blocks) k y

theorem frameA_deg (k : ℕ) (y : Y) : Bank.degreeLE (frameA blocks k y) 4 :=
  TrackC2.degree_aIn _ _ (blockDeltaA_deg blocks) k y

theorem frameB_deg (k : ℕ) (y : Y) : Bank.degreeLE (frameB blocks k y) 4 :=
  TrackC2.degree_bIn _ _ _ _ (blockDeltaA_deg blocks) (blockDeltaB_deg blocks) k y

theorem frameA_length_le {L_delta : ℕ}
    (hLA : ∀ j y, ((blocks j).deltaA y).length ≤ L_delta) (k : ℕ) (y : Y) :
    (frameA blocks k y).length ≤ k * Fintype.card Y * L_delta :=
  TrackC2.length_aIn _ _ (fun j z => by simpa [blockDeltaA, length_polyMap] using hLA j z) k y

theorem frameB_length_le {L_delta : ℕ}
    (hLA : ∀ j y, ((blocks j).deltaA y).length ≤ L_delta)
    (hLB : ∀ j y, ((blocks j).deltaB y).length ≤ L_delta) (k : ℕ) (y : Y) :
    (frameB blocks k y).length ≤ (k * Fintype.card Y + 1) * L_delta :=
  TrackC2.length_bIn _ _ _ _
    (fun j z => by simpa [blockDeltaA, length_polyMap] using hLA j z)
    (fun j z => by simpa [blockDeltaB, length_polyMap] using hLB j z) k y

/-- Support lemma: `frameA k` and `frameB k` only read `⟨i, .inr _⟩` for `i.val < k`. -/
private theorem eval_polyLin_congr {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type*}
    (M : ι → ι → Bool) (p : ι → Bank.Poly W) (u₁ u₂ : W → Bool)
    (h : ∀ z, Bank.eval (p z) u₁ = Bank.eval (p z) u₂) (y : ι) :
    Bank.eval (polyLin M p y) u₁ = Bank.eval (polyLin M p y) u₂ := by
  simp only [eval_polyLin, h]

private theorem eval_polySum_map_congr {ι W : Type*} (ls : List ι) (f : ι → Bank.Poly W)
    (u₁ u₂ : W → Bool) (h : ∀ i ∈ ls, Bank.eval (f i) u₁ = Bank.eval (f i) u₂) :
    Bank.eval (polySum (ls.map f)) u₁ = Bank.eval (polySum (ls.map f)) u₂ := by
  rw [eval_sum_map, eval_sum_map]
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.foldr_cons, h a List.mem_cons_self,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)]

theorem eval_frameA_congr (k : ℕ) (y : Y) (t₁ t₂ : AllTranscript blocks → Bool)
    (h : ∀ i : Fin B, i.val < k → ∀ r : (blocks i).Rest, t₁ ⟨i, .inr r⟩ = t₂ ⟨i, .inr r⟩) :
    Bank.eval (frameA blocks k y) t₁ = Bank.eval (frameA blocks k y) t₂ := by
  unfold frameA TrackC2.aIn
  apply eval_polySum_map_congr
  intro i _
  apply eval_polyLin_congr
  intro z
  split_ifs with hi
  · simp only [blockDeltaA, eval_polyMap]
    have hcomp : t₁ ∘ (fun r => (⟨⟨i.val, hi⟩, .inr r⟩ : AllTranscript blocks)) =
        t₂ ∘ (fun r => (⟨⟨i.val, hi⟩, .inr r⟩ : AllTranscript blocks)) := by
      funext r; exact h ⟨i.val, hi⟩ i.isLt r
    rw [hcomp]
  · rfl

theorem eval_frameB_congr (k : ℕ) (y : Y) (t₁ t₂ : AllTranscript blocks → Bool)
    (h : ∀ i : Fin B, i.val < k → ∀ r : (blocks i).Rest, t₁ ⟨i, .inr r⟩ = t₂ ⟨i, .inr r⟩) :
    Bank.eval (frameB blocks k y) t₁ = Bank.eval (frameB blocks k y) t₂ := by
  cases k with
  | zero => rfl
  | succ j =>
    unfold frameB TrackC2.bIn
    rw [eval_polyXor, eval_polyXor]
    congr 1
    · split_ifs with hj
      · simp only [blockDeltaB, eval_polyMap]
        have hcomp : t₁ ∘ (fun r => (⟨⟨j, hj⟩, .inr r⟩ : AllTranscript blocks)) =
            t₂ ∘ (fun r => (⟨⟨j, hj⟩, .inr r⟩ : AllTranscript blocks)) := by
          funext r; exact h ⟨j, hj⟩ (Nat.lt_succ_self j) r
        rw [hcomp]
      · rfl
    · apply eval_polySum_map_congr
      intro i _
      apply eval_polyLin_congr
      intro z
      split_ifs with hi
      · simp only [blockDeltaA, eval_polyMap]
        have hcomp : t₁ ∘ (fun r => (⟨⟨i.val, hi⟩, .inr r⟩ : AllTranscript blocks)) =
            t₂ ∘ (fun r => (⟨⟨i.val, hi⟩, .inr r⟩ : AllTranscript blocks)) := by
          funext r; exact h ⟨i.val, hi⟩ (i.isLt.trans (Nat.lt_succ_self j)) r
        rw [hcomp]
      · rfl

/-- Step `j : Fin B` of the assembled `RichChain`. -/
def blockStep (j : Fin B) : RichStep (NewWire blocks) where
  bank := (blocks j).bankPoly (restEmb hB blocks j) (yInEmb hB blocks j)
    (fun y => polyMap (transcriptEmb hB blocks) (frameA blocks j.val y))
    (fun y => polyMap (transcriptEmb hB blocks) (frameB blocks j.val y))
  boundary := liftProgram (restLift hB blocks j) (blocks j).boundaryRest
  boundary_clifford := liftProgram_clifford _ (blocks j).boundaryRest_clifford
  table := liftProgram_pauliTable (restLift hB blocks j) (blocks j).boundaryRestTable

/-- Final terminal-write step (step `B`) of the assembled `RichChain`. -/
def lastStep : RichStep (NewWire blocks) where
  bank := polyMap (termEmb hB blocks) (polyTermWrite (frameA blocks B) (frameB blocks B))
  boundary := []
  boundary_clifford := by simp [IsClifford]
  table := PauliTable.nil (NewWire blocks)

/-- All `B + 1` output `RichStep`s. -/
def nextSteps : List (RichStep (NewWire blocks)) :=
  (List.finRange B).map (blockStep hB blocks) ++ [lastStep hB blocks]

/-- Assembled output `RichChain` of length `B + 1`. -/
def nextChain : RichChain where
  reg := ⟨NewWire blocks, inferInstance, inferInstance⟩
  steps := nextSteps hB blocks

theorem nextSteps_length : (nextSteps hB blocks).length = B + 1 := by
  simp [nextSteps]

theorem blockStep_deg (j : Fin B) : Bank.degreeLE (blockStep hB blocks j).bank 8 :=
  (blocks j).bankPoly_deg _ _ _ _
    (fun y => degree_polyMap _ (frameA_deg blocks j.val y))
    (fun y => degree_polyMap _ (frameB_deg blocks j.val y))

theorem lastStep_deg : Bank.degreeLE (lastStep hB blocks).bank 5 :=
  degree_polyMap _ (degree_polyTermWrite (frameA_deg blocks B) (frameB_deg blocks B))

theorem lastStep_length_le {L_delta : ℕ}
    (hLA : ∀ j y, ((blocks j).deltaA y).length ≤ L_delta)
    (hLB : ∀ j y, ((blocks j).deltaB y).length ≤ L_delta) :
    (lastStep hB blocks).bank.length ≤ Fintype.card Y * ((2 * B * Fintype.card Y + 1) * L_delta) := by
  unfold lastStep
  rw [length_polyMap]
  have h := length_polyTermWrite
    (La := B * Fintype.card Y * L_delta)
    (Lb := (B * Fintype.card Y + 1) * L_delta)
    (frameA_length_le blocks hLA B)
    (frameB_length_le blocks hLA hLB B)
  calc _ ≤ Fintype.card Y * (B * Fintype.card Y * L_delta + (B * Fintype.card Y + 1) * L_delta) := h
    _ = Fintype.card Y * ((2 * B * Fintype.card Y + 1) * L_delta) := by ring

theorem nextSteps_all_deg_le_eight :
    ∀ st ∈ nextSteps hB blocks, Bank.degreeLE st.bank 8 := by
  intro st hst
  rcases List.mem_append.mp hst with h1 | h2
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    exact blockStep_deg hB blocks j
  · obtain rfl := List.mem_singleton.mp h2
    exact Bank.degree_mono (lastStep_deg hB blocks) (by decide)

/-- Parallel Clifford `before` circuit applying all `(blocks j).beforeRest` simultaneously. -/
def passBefore : Program (NewWire blocks) :=
  liftProgram (fibLift hB blocks) (familyProgram (Fiber blocks) fun j => (blocks j).beforeRest)

theorem passBefore_clifford : IsClifford (passBefore hB blocks) :=
  liftProgram_clifford _ (familyProgram_clifford _ _ fun j => (blocks j).beforeRest_clifford)

/-- Partial `before` circuit applying `(blocks j).beforeRest` only for fibers `k ≤ j.val`. -/
def beforeFrom (k : ℕ) : Program (NewWire blocks) :=
  liftProgram (fibLift hB blocks)
    (familyProgram (Fiber blocks) fun j => if k ≤ j.val then (blocks j).beforeRest else [])

/-- Single-fiber `before` circuit applying `(blocks k).beforeRest` only on fiber `k`. -/
def beforeOnly (k : Fin B) : Program (NewWire blocks) :=
  liftProgram (fiberLift hB blocks k) (blocks k).beforeRest

/-- Pure-Clifford `after` circuit: `afterCancel` on `(Y_final, AllTranscript, T_a ⊕ T_b)`
followed by `swapProgram Y` swapping `Y_0 ↔ Y_final`. -/
def passAfter : Program (NewWire blocks) :=
  liftProgram (afterCancelEquiv hB blocks) (afterCancel Y (AllTranscript blocks)) ++
    liftProgram (swapY0YFinalEquiv hB blocks) (swapProgram Y)

theorem passAfter_clifford : IsClifford (passAfter hB blocks) :=
  CubicStage.clifford_append
    (liftProgram_clifford _ (afterCancel_clifford Y (AllTranscript blocks)))
    (liftProgram_clifford _ (swapProgram_clifford Y))

/-! ### 3.4 Exact commutation and single-step contraction lemmas -/

private theorem basis_eq_relabel_tensor {A C W : Type} (e : A ⊕ C ≃ W) (x : W → Bool) :
    basis x = relabel e (tensor (basis (x ∘ e ∘ Sum.inl)) (basis (x ∘ e ∘ Sum.inr))) := by
  funext z
  simp only [relabel, tensor, basis, Function.comp_assoc]
  have hiff : (z = x) ↔ (z ∘ e ∘ Sum.inl = x ∘ e ∘ Sum.inl ∧ z ∘ e ∘ Sum.inr = x ∘ e ∘ Sum.inr) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext w
      rw [← Equiv.apply_symm_apply e w]
      rcases e.symm w with u | v
      · exact congrFun h1 u
      · exact congrFun h2 v
  by_cases hz : z = x
  · simp [hz]
  · have hnot := mt hiff.mpr hz
    by_cases h1 : z ∘ e ∘ Sum.inl = x ∘ e ∘ Sum.inl
    · have h2 : z ∘ e ∘ Sum.inr ≠ x ∘ e ∘ Sum.inr := fun h2 => hnot ⟨h1, h2⟩
      simp [hz, h1, h2]
    · simp [hz, h1]

private theorem beforeFrom_zero : beforeFrom hB blocks 0 = passBefore hB blocks := by
  simp [beforeFrom, passBefore]

private theorem run_beforeFrom_top (φ : Ket (NewWire blocks)) :
    run (beforeFrom hB blocks B) φ = φ := by
  have hnil : (fun j : Fin B => if B ≤ j.val then (blocks j).beforeRest else []) =
      fun _ => [] := by
    funext j
    have hlt : ¬(B ≤ j.val) := Nat.not_le.mpr j.isLt
    simp [hlt]
  unfold beforeFrom
  rw [hnil]
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  rw [basis_eq_relabel_tensor (fibLift hB blocks) x, liftProgram_run_tensor, familyProgram_run_nil]

private theorem run_fiberLift_eq_fam (k : Fin B) (p : Program (Fiber blocks k))
    (φ : Ket (NewWire blocks)) :
    run (liftProgram (fiberLift hB blocks k) p) φ =
      run (liftProgram (fibLift hB blocks)
        (familyProgram (Fiber blocks) fun j => if h : j = k then h ▸ p else [])) φ := by
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  let ef := fibLift hB blocks
  let ek := fiberLift hB blocks k
  conv_lhs => rw [basis_eq_relabel_tensor ek x, liftProgram_run_tensor]
  conv_rhs => rw [basis_eq_relabel_tensor ef x, liftProgram_run_tensor, ← familyKet_basis,
    familyProgram_run_ket]
  funext z
  simp only [relabel, tensor, familyKet, Function.comp_assoc]
  have hprod :
      (∏ i : Fin B,
          run (if h : i = k then h ▸ p else [])
            (basis fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩)
            (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩)) =
      run p (basis (x ∘ ek ∘ Sum.inl)) (z ∘ ek ∘ Sum.inl) *
        ∏ i ∈ Finset.univ.erase k,
          basis (fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩) (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp only [↓reduceDIte]
      rfl
    · apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [hne, run_nil]
  have hrest_eq :
      basis (x ∘ ek ∘ Sum.inr) (z ∘ ek ∘ Sum.inr) =
      (∏ i ∈ Finset.univ.erase k,
        basis (fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩) (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩)) *
      basis (x ∘ ef ∘ Sum.inr) (z ∘ ef ∘ Sum.inr) := by
    by_cases h1 : z ∘ ek ∘ Sum.inr = x ∘ ek ∘ Sum.inr
    · have hA : ∀ i ∈ Finset.univ.erase k,
          (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩) = (fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩) := by
        intro i hi
        funext w
        exact congrFun h1 (.inl ⟨⟨i, Finset.ne_of_mem_erase hi⟩, w⟩)
      have hB' : z ∘ ef ∘ Sum.inr = x ∘ ef ∘ Sum.inr := by
        funext s
        exact congrFun h1 (.inr s)
      simp only [basis, h1, ite_true, hB', mul_one]
      exact (Finset.prod_eq_one fun i hi => by rw [hA i hi]; simp).symm
    · rw [basis, ite_eq_right h1]
      by_cases hB' : z ∘ ef ∘ Sum.inr = x ∘ ef ∘ Sum.inr
      · have hneA : ∃ i ∈ Finset.univ.erase k,
            (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩) ≠ (fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩) := by
          by_contra hall
          push Not at hall
          apply h1
          funext s
          rcases s with ⟨⟨i, hi⟩, w⟩ | s
          · exact congrFun (hall i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) w
          · exact congrFun hB' s
        obtain ⟨i₀, hi₀, hne₀⟩ := hneA
        rw [Finset.prod_eq_zero hi₀ (by rw [basis, ite_eq_right hne₀]), zero_mul]
      · simp [basis, hB']
  change run p (basis (x ∘ ek ∘ Sum.inl)) (z ∘ ek ∘ Sum.inl) *
      basis (x ∘ ek ∘ Sum.inr) (z ∘ ek ∘ Sum.inr) =
    (∏ i : Fin B,
        run (if h : i = k then h ▸ p else [])
          (basis fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩)
          (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩)) *
      basis (x ∘ ef ∘ Sum.inr) (z ∘ ef ∘ Sum.inr)
  rw [hprod, hrest_eq]
  ring

private theorem run_beforeOnly_eq_fam (k : Fin B) (φ : Ket (NewWire blocks)) :
    run (beforeOnly hB blocks k) φ =
      run (liftProgram (fibLift hB blocks)
        (familyProgram (Fiber blocks) fun j => if h : j = k then h ▸ (blocks k).beforeRest else [])) φ :=
  run_fiberLift_eq_fam hB blocks k (blocks k).beforeRest φ

private theorem run_beforeFrom_succ (k : Fin B) (φ : Ket (NewWire blocks)) :
    run (beforeFrom hB blocks k.val) φ =
      run (beforeFrom hB blocks (k.val + 1)) (run (beforeOnly hB blocks k) φ) := by
  rw [run_beforeOnly_eq_fam]
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs =>
    rw [hspan, ← linearRun_apply (liftProgram _ _), map_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  rw [basis_eq_relabel_tensor (fibLift hB blocks) x, beforeFrom, beforeFrom,
    liftProgram_run_tensor, liftProgram_run_tensor, liftProgram_run_tensor,
    ← familyProgram_run_append]
  congr 2
  have hprog :
      (fun j : Fin B => if k.val ≤ j.val then (blocks j).beforeRest else []) =
      (fun j : Fin B =>
        (if h : j = k then h ▸ (blocks k).beforeRest else []) ++
          (if k.val + 1 ≤ j.val then (blocks j).beforeRest else [])) := by
    funext j
    by_cases hjk : j = k
    · subst j
      have h2 : ¬(k.val + 1 ≤ k.val) := by omega
      simp [h2]
    · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      by_cases hle : k.val ≤ j.val
      · have hle' : k.val + 1 ≤ j.val := by omega
        simp [hjk, hle, hle']
      · have hle' : ¬(k.val + 1 ≤ j.val) := by omega
        simp [hjk, hle, hle']
  rw [hprog]

/-- Lift equivalence separating fibers `i ≥ k + 1` (`TailFibers`) from all remaining wires. -/
private def splitTail (k : Fin B) :
    AllTranscript blocks ≃
      ((j : {i : Fin B // k.val + 1 ≤ i.val}) × Fiber blocks j.val) ⊕
      ((j : {i : Fin B // ¬(k.val + 1 ≤ i.val)}) × Fiber blocks j.val) where
  toFun
    | ⟨i, v⟩ => if h : k.val + 1 ≤ i.val then .inl ⟨⟨i, h⟩, v⟩ else .inr ⟨⟨i, h⟩, v⟩
  invFun
    | .inl ⟨⟨i, _⟩, v⟩ => ⟨i, v⟩
    | .inr ⟨⟨i, _⟩, v⟩ => ⟨i, v⟩
  left_inv := by
    rintro ⟨i, v⟩
    by_cases h : k.val + 1 ≤ i.val <;> simp [h]
  right_inv := by
    rintro (⟨⟨i, hi⟩, v⟩ | ⟨⟨i, hi⟩, v⟩) <;> simp [hi]

private def tailLift (k : Fin B) :
    ((j : {i : Fin B // k.val + 1 ≤ i.val}) × Fiber blocks j.val) ⊕
      (((j : {i : Fin B // ¬(k.val + 1 ≤ i.val)}) × Fiber blocks j.val) ⊕
        ((Y ⊕ (Y ⊕ Y)) ⊕ Scratch blocks)) ≃ NewWire blocks :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (splitTail blocks k).symm (Equiv.refl _))).trans (fibLift hB blocks)

private theorem run_beforeFrom_succ_eq_tailLift (k : Fin B) (φ : Ket (NewWire blocks)) :
    run (beforeFrom hB blocks (k.val + 1)) φ =
      run (liftProgram (tailLift hB blocks k)
        (familyProgram (fun j : {i : Fin B // k.val + 1 ≤ i.val} => Fiber blocks j.val)
          fun j => (blocks j.val).beforeRest)) φ := by
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  let ef := fibLift hB blocks
  let et := tailLift hB blocks k
  conv_lhs => rw [basis_eq_relabel_tensor ef x, beforeFrom, liftProgram_run_tensor,
    ← familyKet_basis, familyProgram_run_ket]
  conv_rhs => rw [basis_eq_relabel_tensor et x, liftProgram_run_tensor,
    ← familyKet_basis, familyProgram_run_ket]
  funext z
  simp only [relabel, tensor, familyKet, Function.comp_assoc]
  let P : Fin B → Prop := fun i => k.val + 1 ≤ i.val
  have hsplit_prod :
      (∏ i : Fin B,
          run (if k.val + 1 ≤ i.val then (blocks i).beforeRest else [])
            (basis fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩)
            (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩)) =
      (∏ j : {i : Fin B // k.val + 1 ≤ i.val},
          run (blocks j.val).beforeRest
            (basis fun w => (x ∘ et ∘ Sum.inl) ⟨j, w⟩)
            (fun w => (z ∘ et ∘ Sum.inl) ⟨j, w⟩)) *
      (∏ j : {i : Fin B // ¬(k.val + 1 ≤ i.val)},
          basis (fun w => (x ∘ ef ∘ Sum.inl) ⟨j.val, w⟩)
            (fun w => (z ∘ ef ∘ Sum.inl) ⟨j.val, w⟩)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · intro i hi
        have hP : k.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
        simp only [hP, ↓reduceIte]
        rfl
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · intro i hi
        have hP : ¬(k.val + 1 ≤ i.val) := (Finset.mem_filter.mp hi).2
        simp only [hP, ↓reduceIte, run_nil]
  have hrest_eq :
      basis (x ∘ et ∘ Sum.inr) (z ∘ et ∘ Sum.inr) =
      (∏ j : {i : Fin B // ¬(k.val + 1 ≤ i.val)},
        basis (fun w => (x ∘ ef ∘ Sum.inl) ⟨j.val, w⟩)
          (fun w => (z ∘ ef ∘ Sum.inl) ⟨j.val, w⟩)) *
      basis (x ∘ ef ∘ Sum.inr) (z ∘ ef ∘ Sum.inr) := by
    by_cases h1 : z ∘ et ∘ Sum.inr = x ∘ et ∘ Sum.inr
    · have hA : ∀ j : {i : Fin B // ¬(k.val + 1 ≤ i.val)},
          (fun w => (z ∘ ef ∘ Sum.inl) ⟨j.val, w⟩) = (fun w => (x ∘ ef ∘ Sum.inl) ⟨j.val, w⟩) := by
        intro j; funext w; exact congrFun h1 (.inl ⟨j, w⟩)
      have hB' : z ∘ ef ∘ Sum.inr = x ∘ ef ∘ Sum.inr := by
        funext s; exact congrFun h1 (.inr s)
      simp only [basis, h1, ite_true, hB', mul_one]
      exact (Finset.prod_eq_one fun j _ => by rw [hA j]; simp).symm
    · rw [basis, ite_eq_right h1]
      by_cases hB' : z ∘ ef ∘ Sum.inr = x ∘ ef ∘ Sum.inr
      · have hneA : ∃ j : {i : Fin B // ¬(k.val + 1 ≤ i.val)},
            (fun w => (z ∘ ef ∘ Sum.inl) ⟨j.val, w⟩) ≠ (fun w => (x ∘ ef ∘ Sum.inl) ⟨j.val, w⟩) := by
          by_contra hall; push Not at hall; apply h1; funext s
          rcases s with ⟨j, w⟩ | s
          · exact congrFun (hall j) w
          · exact congrFun hB' s
        obtain ⟨j₀, hne₀⟩ := hneA
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [basis, ite_eq_right hne₀]), zero_mul]
      · simp [basis, hB']
  change (∏ i : Fin B,
        run (if k.val + 1 ≤ i.val then (blocks i).beforeRest else [])
          (basis fun w => (x ∘ ef ∘ Sum.inl) ⟨i, w⟩)
          (fun w => (z ∘ ef ∘ Sum.inl) ⟨i, w⟩)) *
      basis (x ∘ ef ∘ Sum.inr) (z ∘ ef ∘ Sum.inr) =
    (∏ j : {i : Fin B // k.val + 1 ≤ i.val},
        run (blocks j.val).beforeRest
          (basis fun w => (x ∘ et ∘ Sum.inl) ⟨j, w⟩)
          (fun w => (z ∘ et ∘ Sum.inl) ⟨j, w⟩)) *
      basis (x ∘ et ∘ Sum.inr) (z ∘ et ∘ Sum.inr)
  rw [hsplit_prod, hrest_eq]
  ring

private theorem beforeFrom_succ_comm_bank (k : Fin B) (φ : Ket (NewWire blocks)) :
    NativeBank.action (blockStep hB blocks k).bank (run (beforeFrom hB blocks (k.val + 1)) φ) =
      run (beforeFrom hB blocks (k.val + 1)) (NativeBank.action (blockStep hB blocks k).bank φ) := by
  rw [run_beforeFrom_succ_eq_tailLift, run_beforeFrom_succ_eq_tailLift]
  change CliffordLink.diagOp (fun x => Bank.eval (blockStep hB blocks k).bank x) _ =
    run _ (CliffordLink.diagOp (fun x => Bank.eval (blockStep hB blocks k).bank x) φ)
  symm
  apply liftProgram_diag_comm
  intro x₁ x₂ hagree
  have hk_not : ¬(k.val + 1 ≤ k.val) := by omega
  have hY : x₁ ∘ yInEmb hB blocks k = x₂ ∘ yInEmb hB blocks k := by
    funext y
    exact hagree (.inl ⟨⟨k, hk_not⟩, .inl y⟩)
  have hR : x₁ ∘ restEmb hB blocks k = x₂ ∘ restEmb hB blocks k := by
    funext r
    exact hagree (.inl ⟨⟨k, hk_not⟩, .inr r⟩)
  have hA : ∀ y,
      Bank.eval (polyMap (transcriptEmb hB blocks) (frameA blocks k.val y)) x₁ =
      Bank.eval (polyMap (transcriptEmb hB blocks) (frameA blocks k.val y)) x₂ := by
    intro y
    simp only [eval_polyMap]
    apply eval_frameA_congr
    intro i hi r
    have hi_not : ¬(k.val + 1 ≤ i.val) := by omega
    exact hagree (.inl ⟨⟨i, hi_not⟩, .inr r⟩)
  have hB' : ∀ y,
      Bank.eval (polyMap (transcriptEmb hB blocks) (frameB blocks k.val y)) x₁ =
      Bank.eval (polyMap (transcriptEmb hB blocks) (frameB blocks k.val y)) x₂ := by
    intro y
    simp only [eval_polyMap]
    apply eval_frameB_congr
    intro i hi r
    have hi_not : ¬(k.val + 1 ≤ i.val) := by omega
    exact hagree (.inl ⟨⟨i, hi_not⟩, .inr r⟩)
  dsimp only [blockStep]
  rw [(blocks k).bankPoly_eval_eq _ _ _ _
    (fun y => Bank.eval (polyMap (transcriptEmb hB blocks) (frameA blocks k.val y)) x₂)
    (fun y => Bank.eval (polyMap (transcriptEmb hB blocks) (frameB blocks k.val y)) x₂) x₁ hA hB']
  rw [(blocks k).bankPoly_eval_eq _ _ _ _
    (fun y => Bank.eval (polyMap (transcriptEmb hB blocks) (frameA blocks k.val y)) x₂)
    (fun y => Bank.eval (polyMap (transcriptEmb hB blocks) (frameB blocks k.val y)) x₂) x₂
    (fun _ => rfl) (fun _ => rfl)]
  rw [hY, hR]

private theorem run_stepBoundary_eq_fiberLift (k : Fin B) (φ : Ket (NewWire blocks)) :
    run (blockStep hB blocks k).boundary φ =
      run (liftProgram (fiberLift hB blocks k) (parallel ([] : Program Y) (blocks k).boundaryRest)) φ := by
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  let ek := fiberLift hB blocks k
  let er := restLift hB blocks k
  let y0 : Y → Bool := (x ∘ ek ∘ Sum.inl) ∘ Sum.inl
  let r0 : (blocks k).Rest → Bool := (x ∘ ek ∘ Sum.inl) ∘ Sum.inr
  let c0 : FiberCompl blocks k → Bool := x ∘ ek ∘ Sum.inr
  have h1 : basis x = relabel ek (tensor (tensor (basis y0) (basis r0)) (basis c0)) := by
    rw [basis_eq_relabel_tensor ek x]
    congr 1
    congr 1
    exact basis_eq_relabel_tensor (Equiv.refl (Fiber blocks k)) (x ∘ ek ∘ Sum.inl)
  have hswap (φY : Ket Y) (φR : Ket (blocks k).Rest) (φC : Ket (FiberCompl blocks k)) :
      relabel ek (tensor (tensor φY φR) φC) = relabel er (tensor φR (tensor φY φC)) := by
    funext z
    change (φY (fun y => z (ek (.inl (.inl y)))) * φR (fun r => z (ek (.inl (.inr r))))) *
        φC (fun c => z (ek (.inr c))) =
      φR (fun r => z (ek (.inl (.inr r)))) *
        (φY (fun y => z (ek (.inl (.inl y)))) * φC (fun c => z (ek (.inr c))))
    ring
  change run (liftProgram er (blocks k).boundaryRest) (basis x) =
    run (liftProgram ek (parallel ([] : Program Y) (blocks k).boundaryRest)) (basis x)
  conv_lhs => rw [h1, hswap, liftProgram_run_tensor, ← hswap]
  conv_rhs => rw [h1, liftProgram_run_tensor, parallel_run, run_nil]

private theorem beforeFrom_succ_comm_boundary (k : Fin B) (φ : Ket (NewWire blocks)) :
    run (blockStep hB blocks k).boundary (run (beforeFrom hB blocks (k.val + 1)) φ) =
      run (beforeFrom hB blocks (k.val + 1)) (run (blockStep hB blocks k).boundary φ) := by
  let q : Program (Fiber blocks k) := parallel ([] : Program Y) (blocks k).boundaryRest
  rw [run_stepBoundary_eq_fiberLift, run_stepBoundary_eq_fiberLift,
    run_fiberLift_eq_fam hB blocks k q, run_fiberLift_eq_fam hB blocks k q]
  let P : (j : Fin B) → Program (Fiber blocks j) :=
    fun j => if k.val + 1 ≤ j.val then (blocks j).beforeRest else []
  let Q : (j : Fin B) → Program (Fiber blocks j) :=
    fun j => if h : j = k then h ▸ q else []
  have hspan := ket_eq_sum_basis_p φ
  conv_lhs => rw [hspan, ← linearRun_apply (beforeFrom _ _ _), map_sum, ← linearRun_apply, map_sum]
  conv_rhs => rw [hspan, ← linearRun_apply (liftProgram _ _), map_sum, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul, linearRun_apply]
  congr 1
  rw [basis_eq_relabel_tensor (fibLift hB blocks) x]
  change run (liftProgram (fibLift hB blocks) (familyProgram (Fiber blocks) Q))
      (run (liftProgram (fibLift hB blocks) (familyProgram (Fiber blocks) P)) _) =
    run (liftProgram (fibLift hB blocks) (familyProgram (Fiber blocks) P))
      (run (liftProgram (fibLift hB blocks) (familyProgram (Fiber blocks) Q)) _)
  rw [liftProgram_run_tensor, liftProgram_run_tensor, liftProgram_run_tensor, liftProgram_run_tensor,
    ← familyProgram_run_append, ← familyProgram_run_append]
  have hcomm : (fun j : Fin B => P j ++ Q j) = (fun j : Fin B => Q j ++ P j) := by
    funext j
    by_cases hjk : j = k
    · subst j
      simp [P, Q]
    · simp [P, Q, hjk]
  rw [hcomm]

/-! ### 3.5 Multi-block induction invariant, terminal write cancellation, and `pass_correct` -/

/-- The `Y` wire active at block boundary `k ≤ B`: `Y_k` if `k < B`, else `Y_final`. -/
def wireAt (k : ℕ) (y : Y) : NewWire blocks :=
  if h : k < B then yInEmb hB blocks ⟨k, h⟩ y else yFinalEmb hB blocks y

private theorem wireAt_zero (y : Y) : wireAt hB blocks 0 y = Sum.inl y := by
  simp [wireAt, hB, yInEmb_zero]

private theorem wireAt_top (y : Y) : wireAt hB blocks B y = yFinalEmb hB blocks y := by
  simp [wireAt]

private theorem resToSplitScratch_symm_block (j : Fin B) (u : (blocks j).Rest ⊕ Y) :
    (resToSplitScratch blocks).symm (.inl (.inl ⟨j, u⟩)) =
      factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks)
        (.inl (.inl ((regroupCores blocks).symm (.inl ⟨j, (blocks j).coreSplit u⟩)))) := rfl

private theorem restEmb_eq (j : Fin B) (r : (blocks j).Rest) :
    restEmb hB blocks j r =
      Sum.inr ((resToSplitScratch blocks).symm (.inl (.inl ⟨j, .inl r⟩))) := rfl

private theorem wireAt_succ_eq (j : Fin B) (y : Y) :
    wireAt hB blocks (j.val + 1) y =
      Sum.inr ((resToSplitScratch blocks).symm (.inl (.inl ⟨j, .inr y⟩))) := by
  apply (chainEquiv hB blocks).injective
  have hrhs : chainEquiv hB blocks
      (Sum.inr ((resToSplitScratch blocks).symm (.inl (.inl ⟨j, .inr y⟩)))) =
      if h : j.val + 1 < B then .inl (.inl (.inl ⟨⟨j.val + 1, h⟩, .inl y⟩))
      else .inl (.inl (.inr y)) := by
    unfold chainEquiv
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
    change Sum.inl (Sum.inl (shiftChainEquiv hB Y (fun j => (blocks j).Rest)
        (.inr ⟨j, .inr y⟩))) = _
    dsimp only [shiftChainEquiv, Equiv.coe_fn_mk]
    split_ifs <;> simp
  rw [hrhs]
  unfold wireAt
  split_ifs with hlt
  · simp [yInEmb, transcriptEmb]
  · simp [yFinalEmb]

private theorem wireAt_succ_mem_fiberCompl (k : Fin B) (y : Y) :
    ∃ c : FiberCompl blocks k, fiberLift hB blocks k (.inr c) = wireAt hB blocks (k.val + 1) y := by
  unfold wireAt
  split_ifs with hlt
  · have hne : (⟨k.val + 1, hlt⟩ : Fin B) ≠ k := fun h => by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    refine ⟨.inl ⟨⟨⟨k.val + 1, hlt⟩, hne⟩, .inl y⟩, rfl⟩
  · refine ⟨.inr (.inl (.inl y)), rfl⟩

/-- Prefix of `OldSteps` belonging to the first `k` blocks. -/
private def headSteps (k : ℕ) : List (RichStep Y) :=
  ((List.finRange B).take k).flatMap fun j => (blocks j).steps

private theorem headSteps_zero : headSteps blocks 0 = [] := rfl

private theorem headSteps_top : headSteps blocks B = OldSteps blocks := by
  unfold headSteps OldSteps
  rw [List.take_of_length_le (by simp)]

private theorem headSteps_succ (k : Fin B) :
    headSteps blocks (k.val + 1) = headSteps blocks k.val ++ (blocks k).steps := by
  unfold headSteps
  have htake : (List.finRange B).take (k.val + 1) = (List.finRange B).take k.val ++ [k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [k.isLt])]
    simp [Option.toList]
  rw [htake, List.flatMap_append, List.flatMap_singleton]

/-- Evaluated Pauli-frame vectors at block boundary `k ≤ B`. -/
def aEval (t : AllTranscript blocks → Bool) (k : ℕ) : Y → Bool :=
  fun y => Bank.eval (frameA blocks k y) t

def bEval (t : AllTranscript blocks → Bool) (k : ℕ) : Y → Bool :=
  fun y => Bank.eval (frameB blocks k y) t

private theorem aEval_zero (t : AllTranscript blocks → Bool) :
    aEval blocks t 0 = fun _ => false := rfl

private theorem bEval_zero (t : AllTranscript blocks → Bool) :
    bEval blocks t 0 = fun _ => false := rfl

private theorem aEval_succ (t : AllTranscript blocks → Bool) (k : Fin B) :
    aEval blocks t (k.val + 1) =
      fun y => xor (lin (blocks k).N (aEval blocks t k.val) y)
        (Bank.eval ((blocks k).deltaA y) (fun r => t ⟨k, .inr r⟩)) := by
  funext y
  dsimp only [aEval, frameA]
  rw [TrackC2.eval_aIn_succ]
  simp [blockN, blockDeltaA, eval_polyMap]
  rfl

private theorem bEval_succ (t : AllTranscript blocks → Bool) (k : Fin B) :
    bEval blocks t (k.val + 1) =
      fun y => xor (lin (blocks k).P (aEval blocks t k.val) y)
        (Bank.eval ((blocks k).deltaB y) (fun r => t ⟨k, .inr r⟩)) := by
  funext y
  dsimp only [bEval, frameB]
  rw [TrackC2.eval_bIn_succ]
  simp [blockP, blockDeltaB, eval_polyMap]
  rfl

/-- Per-block scalar amplitude contributed by block `i`. -/
def blockScalar (t : AllTranscript blocks → Bool) (i : Fin B) : ℂ :=
  (blocks i).scalar (aEval blocks t i.val) (bEval blocks t i.val)
    (fun y => t ⟨i, .inl y⟩) (fun r => t ⟨i, .inr r⟩)

/-- Accumulated scalar amplitude from blocks `0, ..., k - 1`. -/
def prefixScalar (t : AllTranscript blocks → Bool) (k : ℕ) : ℂ :=
  ∏ i : Fin B, if i.val < k then blockScalar blocks t i else 1

private theorem prefixScalar_zero (t : AllTranscript blocks → Bool) :
    prefixScalar blocks t 0 = 1 := by
  simp [prefixScalar]

private theorem prefixScalar_succ (t : AllTranscript blocks → Bool) (k : Fin B) :
    prefixScalar blocks t (k.val + 1) = prefixScalar blocks t k.val * blockScalar blocks t k := by
  unfold prefixScalar
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hlt : k.val < k.val + 1 := Nat.lt_succ_self _
  have hnot : ¬(k.val < k.val) := Nat.lt_irrefl _
  simp only [hlt, hnot, ↓reduceIte, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i.val ≠ k.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
  have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
  simp [hiff]

/-- Remaining uncontracted `(blocks i).prepSplit` product for blocks `i ≥ k`. -/
private def suffixPrep (x : NewWire blocks → Bool) (k : ℕ) : ℂ :=
  ∏ i : Fin B,
    if k ≤ i.val then
      (blocks i).prepSplit
        (Sum.elim (x ∘ restEmb hB blocks i) (x ∘ wireAt hB blocks (i.val + 1)))
    else 1

private theorem suffixPrep_top (x : NewWire blocks → Bool) :
    suffixPrep hB blocks x B = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have hnot : ¬(B ≤ i.val) := Nat.not_le.mpr i.isLt
  simp [hnot]

private theorem suffixPrep_step (x : NewWire blocks → Bool) (k : Fin B) :
    suffixPrep hB blocks x k.val =
      (blocks k).prepSplit
        (Sum.elim (x ∘ restEmb hB blocks k) (x ∘ wireAt hB blocks (k.val + 1))) *
      suffixPrep hB blocks x (k.val + 1) := by
  unfold suffixPrep
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hle : k.val ≤ k.val := le_rfl
  have hnot : ¬(k.val + 1 ≤ k.val) := by omega
  simp only [hle, hnot, ↓reduceIte, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i.val ≠ k.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
  have hiff : k.val ≤ i.val ↔ k.val + 1 ≤ i.val := by omega
  simp [hiff]

/-- Constant prepared target + clean scratch factor on `(T_a ⊕ T_b) ⊕ Scratch`. -/
private def targetAndScratch (x : NewWire blocks → Bool) : ℂ :=
  run (prepTargets Y) (Relay.vacuum (Y ⊕ Y))
      (Sum.elim (x ∘ targetAEmb hB blocks) (x ∘ targetBEmb hB blocks)) *
    Relay.vacuum (Scratch blocks) (x ∘ scratchEmb hB blocks)

/-- Induction-invariant state after contracting blocks `0, ..., k - 1` (before running
`beforeFrom k` and the remaining steps `k, ..., B`). -/
private def tailInit (ψ : Ket Y) (k : ℕ) : Ket (NewWire blocks) := fun x =>
  let t := x ∘ transcriptEmb hB blocks
  prefixScalar blocks t k *
    pauliXZ (aEval blocks t k) (bEval blocks t k)
      (CliffordChain.execute ((headSteps blocks k).map RichStep.toCliffordStep) ψ)
      (x ∘ wireAt hB blocks k) *
    suffixPrep hB blocks x k *
    targetAndScratch hB blocks x

private theorem tailInit_zero (ψ : Ket Y) :
    tailInit hB blocks ψ 0 =
      tensor ψ (factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks)) := by
  funext x
  dsimp only [tailInit, targetAndScratch]
  rw [prefixScalar_zero, one_mul, headSteps_zero, List.map_nil, execute_nil,
    aEval_zero, bEval_zero]
  have hpauli : pauliXZ (fun _ : Y => false) (fun _ : Y => false) ψ (x ∘ wireAt hB blocks 0) =
      ψ (x ∘ Sum.inl) := by
    have hw : x ∘ wireAt hB blocks 0 = x ∘ Sum.inl := by
      funext y; simp [wireAt_zero]
    rw [hw]
    simp [pauliXZ, charY_zero_left]
    rfl
  rw [hpauli]
  -- Evaluate `factory23CubicKet` via `relabel_regroupCores_prepCore`
  have hfac :
      factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks) (x ∘ Sum.inr) =
        suffixPrep hB blocks x 0 *
          (run (prepTargets Y) (Relay.vacuum (Y ⊕ Y))
              (Sum.elim (x ∘ targetAEmb hB blocks) (x ∘ targetBEmb hB blocks)) *
            Relay.vacuum (Scratch blocks) (x ∘ scratchEmb hB blocks)) := by
    let v : ResWire blocks → Bool := x ∘ Sum.inr
    let z : (((j : Fin B) × BlockCore blocks j) ⊕ (Y ⊕ Y)) → Bool :=
      fun u => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
        (.inl (.inl ((regroupCores blocks).symm u))))
    have hcore := congrFun (relabel_regroupCores_prepCore blocks) z
    have hcomp : z ∘ regroupCores blocks =
        fun u => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
          (.inl (.inl u))) := by
      funext u; simp [z]
    simp only [relabel, hcomp] at hcore
    unfold factory23CubicKet
    simp only [relabel, tensor, clean_tensor]
    change (NativeBank.action (allSw blocks) (run (allCPre blocks)
        (tensor (parallelChoiState (allCatArity blocks)) (Relay.vacuum (AllAux blocks))))
          (fun u => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
            (.inl (.inl u)))) *
        basis (fun _ : CubicStage.Work (allSw blocks) => false)
          (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
            (.inl (.inr w))))) *
        Relay.vacuum (ParallelWork23 (allCatArity blocks))
          (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
            (.inr w))) = _
    rw [hcore]
    simp only [tensor, familyKet]
    have hprod_eq :
        (∏ j : Fin B, (blocks j).prepCore (fun w => (z ∘ Sum.inl) ⟨j, w⟩)) =
        suffixPrep hB blocks x 0 := by
      unfold suffixPrep
      apply Finset.prod_congr rfl
      intro j _
      simp only [Nat.zero_le, ↓reduceIte, BlockKernel.prepSplit, relabel]
      apply congrArg (blocks j).prepCore
      funext w
      change (z ∘ Sum.inl) ⟨j, w⟩ =
        Sum.elim (x ∘ restEmb hB blocks j) (x ∘ wireAt hB blocks (j.val + 1))
          ((blocks j).coreSplit.symm w)
      cases hcs : (blocks j).coreSplit.symm w with
      | inl r =>
        have hback : (blocks j).coreSplit (.inl r) = w := by
          rw [← hcs, Equiv.apply_symm_apply]
        simp only [Function.comp_apply, Sum.elim_inl, restEmb_eq, resToSplitScratch_symm_block,
          hback, z, v]
      | inr y =>
        have hback : (blocks j).coreSplit (.inr y) = w := by
          rw [← hcs, Equiv.apply_symm_apply]
        simp only [Function.comp_apply, Sum.elim_inr, wireAt_succ_eq, resToSplitScratch_symm_block,
          hback, z, v]
    have htarg_eq :
        (z ∘ Sum.inr) =
        Sum.elim (x ∘ targetAEmb hB blocks) (x ∘ targetBEmb hB blocks) := by
      funext u
      cases u <;> rfl
    have hscr_eq :
        basis (fun _ : CubicStage.Work (allSw blocks) => false)
            (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
              (.inl (.inr w)))) *
          Relay.vacuum (ParallelWork23 (allCatArity blocks))
            (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
              (.inr w))) =
        Relay.vacuum (Scratch blocks) (x ∘ scratchEmb hB blocks) := by
      have hsub :
          (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
            (.inr w))) = (x ∘ scratchEmb hB blocks) ∘ Sum.inl := rfl
      have hsub2 :
          (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
            (.inl (.inr w)))) = (x ∘ scratchEmb hB blocks) ∘ Sum.inr := rfl
      rw [hsub, hsub2, mul_comm, basis_zero_sum]
      rfl
    rw [hprod_eq, htarg_eq]
    calc _ = (suffixPrep hB blocks x 0 *
            run (prepTargets Y) (Relay.vacuum (Y ⊕ Y))
              (Sum.elim (x ∘ targetAEmb hB blocks) (x ∘ targetBEmb hB blocks))) *
          (basis (fun _ : CubicStage.Work (allSw blocks) => false)
              (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
                (.inl (.inr w)))) *
            Relay.vacuum (ParallelWork23 (allCatArity blocks))
              (fun w => v ((factory23CubicReassoc (allCatArity blocks) (AllAux blocks) (allSw blocks))
                (.inr w)))) := by ring
      _ = _ := by rw [hscr_eq]; ring
  change (ψ (x ∘ Sum.inl) * suffixPrep hB blocks x 0) * _ =
    ψ (x ∘ Sum.inl) * factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks) (x ∘ Sum.inr)
  rw [hfac]
  ring

private theorem step_contract (ψ : Ket Y) (k : Fin B) :
    CliffordChain.action (blockStep hB blocks k).toCliffordStep
      (run (beforeOnly hB blocks k) (tailInit hB blocks ψ k.val)) =
    tailInit hB blocks ψ (k.val + 1) := by
  funext x
  let ek := fiberLift hB blocks k
  let c : FiberCompl blocks k → Bool := x ∘ ek ∘ Sum.inr
  let t : AllTranscript blocks → Bool := x ∘ transcriptEmb hB blocks
  let a_k : Y → Bool := aEval blocks t k.val
  let b_k : Y → Bool := bEval blocks t k.val
  let ψ_k : Ket Y := CliffordChain.execute ((headSteps blocks k.val).map RichStep.toCliffordStep) ψ
  let y_out : Y → Bool := x ∘ wireAt hB blocks (k.val + 1)
  let C : ℂ := prefixScalar blocks t k.val * suffixPrep hB blocks x (k.val + 1) * targetAndScratch hB blocks x
  let initS : Ket (Fiber blocks k) := fun z =>
    pauliXZ a_k b_k ψ_k (z ∘ Sum.inl) * (blocks k).prepSplit (Sum.elim (z ∘ Sum.inr) y_out)
  let afterBeforeS : Ket (Fiber blocks k) := run (blocks k).beforeRest initS
  let bank : Bank.Poly (Fiber blocks k) :=
    (blocks k).bankPoly Sum.inr Sum.inl (fun y => polyConst (a_k y)) (fun y => polyConst (b_k y))
  let afterBankS : Ket (Fiber blocks k) := fun z => Slots.phase (Bank.eval bank z) * afterBeforeS z
  let afterBdyS : Ket (Fiber blocks k) :=
    run (parallel ([] : Program Y) (blocks k).boundaryRest) afterBankS
  -- Helper: any point `u_z = Sum.elim z c ∘ ek.symm` agrees with `x` on every wire in `FiberCompl k`.
  have hagree (z : Fiber blocks k → Bool) (w : FiberCompl blocks k) :
      (Sum.elim z c ∘ ek.symm) (ek (.inr w)) = x (ek (.inr w)) := by
    simp [c]
  have hagree_ne (z : Fiber blocks k → Bool) (i : Fin B) (hne : i ≠ k) (v : Fiber blocks i) :
      (Sum.elim z c ∘ ek.symm) (transcriptEmb hB blocks ⟨i, v⟩) = x (transcriptEmb hB blocks ⟨i, v⟩) :=
    hagree z (.inl ⟨⟨i, hne⟩, v⟩)
  have hagree_aEval (z : Fiber blocks k → Bool) (m : ℕ) (hm : m ≤ k.val) :
      aEval blocks ((Sum.elim z c ∘ ek.symm) ∘ transcriptEmb hB blocks) m = aEval blocks t m := by
    funext y
    apply eval_frameA_congr
    intro i hi r
    have hne : i ≠ k := fun h => by subst h; omega
    exact hagree_ne z i hne (.inr r)
  have hagree_bEval (z : Fiber blocks k → Bool) (m : ℕ) (hm : m ≤ k.val) :
      bEval blocks ((Sum.elim z c ∘ ek.symm) ∘ transcriptEmb hB blocks) m = bEval blocks t m := by
    funext y
    apply eval_frameB_congr
    intro i hi r
    have hne : i ≠ k := fun h => by subst h; omega
    exact hagree_ne z i hne (.inr r)
  have hagree_prefix (z : Fiber blocks k → Bool) :
      prefixScalar blocks ((Sum.elim z c ∘ ek.symm) ∘ transcriptEmb hB blocks) k.val =
      prefixScalar blocks t k.val := by
    unfold prefixScalar
    apply Finset.prod_congr rfl
    intro i _
    split_ifs with hi
    · have hne : i ≠ k := fun h => by subst h; omega
      unfold blockScalar
      rw [hagree_aEval z i.val (Nat.le_of_lt hi), hagree_bEval z i.val (Nat.le_of_lt hi)]
      have h1 : (fun y => ((Sum.elim z c ∘ ek.symm) ∘ transcriptEmb hB blocks) ⟨i, .inl y⟩) =
          fun y => t ⟨i, .inl y⟩ := funext fun y => hagree_ne z i hne (.inl y)
      have h2 : (fun r => ((Sum.elim z c ∘ ek.symm) ∘ transcriptEmb hB blocks) ⟨i, .inr r⟩) =
          fun r => t ⟨i, .inr r⟩ := funext fun r => hagree_ne z i hne (.inr r)
      rw [h1, h2]
    · rfl
  have hagree_wireAt_succ (z : Fiber blocks k → Bool) (m : ℕ) (hm : k.val < m) :
      (Sum.elim z c ∘ ek.symm) ∘ wireAt hB blocks m = x ∘ wireAt hB blocks m := by
    funext y
    simp only [Function.comp_apply, wireAt]
    split_ifs with hlt
    · have hne : (⟨m, hlt⟩ : Fin B) ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      exact hagree_ne z ⟨m, hlt⟩ hne (.inl y)
    · exact hagree z (.inr (.inl (.inl y)))
  have hagree_suffix (z : Fiber blocks k → Bool) :
      suffixPrep hB blocks (Sum.elim z c ∘ ek.symm) (k.val + 1) =
      suffixPrep hB blocks x (k.val + 1) := by
    unfold suffixPrep
    apply Finset.prod_congr rfl
    intro i _
    split_ifs with hi
    · have hne : i ≠ k := fun h => by subst h; omega
      have hR : (Sum.elim z c ∘ ek.symm) ∘ restEmb hB blocks i = x ∘ restEmb hB blocks i :=
        funext fun r => hagree_ne z i hne (.inr r)
      have hW : (Sum.elim z c ∘ ek.symm) ∘ wireAt hB blocks (i.val + 1) =
          x ∘ wireAt hB blocks (i.val + 1) :=
        hagree_wireAt_succ z (i.val + 1) (by omega)
      rw [hR, hW]
    · rfl
  have hagree_ts (z : Fiber blocks k → Bool) :
      targetAndScratch hB blocks (Sum.elim z c ∘ ek.symm) = targetAndScratch hB blocks x := by
    have hA : (Sum.elim z c ∘ ek.symm) ∘ targetAEmb hB blocks = x ∘ targetAEmb hB blocks :=
      funext fun y => hagree z (.inr (.inl (.inr (.inl y))))
    have hB' : (Sum.elim z c ∘ ek.symm) ∘ targetBEmb hB blocks = x ∘ targetBEmb hB blocks :=
      funext fun y => hagree z (.inr (.inl (.inr (.inr y))))
    have hS : (Sum.elim z c ∘ ek.symm) ∘ scratchEmb hB blocks = x ∘ scratchEmb hB blocks :=
      funext fun s => hagree z (.inr (.inr s))
    simp [targetAndScratch, hA, hB', hS]
  have hwireK (z : Fiber blocks k → Bool) :
      (Sum.elim z c ∘ ek.symm) ∘ wireAt hB blocks k.val = z ∘ Sum.inl := by
    funext y
    simp only [Function.comp_apply, wireAt, k.isLt, ↓reduceDIte, Fin.eta]
    change (Sum.elim z c) (ek.symm (ek (.inl (.inl y)))) = z (.inl y)
    rw [Equiv.symm_apply_apply]
    rfl
  have hrestK (z : Fiber blocks k → Bool) :
      (Sum.elim z c ∘ ek.symm) ∘ restEmb hB blocks k = z ∘ Sum.inr := by
    funext r
    change (Sum.elim z c) (ek.symm (ek (.inl (.inr r)))) = z (.inr r)
    rw [Equiv.symm_apply_apply]
    rfl
  have hyInK (z : Fiber blocks k → Bool) :
      (Sum.elim z c ∘ ek.symm) ∘ yInEmb hB blocks k = z ∘ Sum.inl := by
    funext y
    change (Sum.elim z c) (ek.symm (ek (.inl (.inl y)))) = z (.inl y)
    rw [Equiv.symm_apply_apply]
    rfl
  -- Slice 1: `tailInit ψ k.val` sliced at `c` is `C • initS`.
  have hslice_init :
      Spectator.slice (relabel ek.symm (tailInit hB blocks ψ k.val)) c = C • initS := by
    funext z
    simp only [Spectator.slice, relabel, tailInit, Pi.smul_apply, smul_eq_mul, initS, C]
    rw [hagree_prefix z, hagree_aEval z k.val le_rfl, hagree_bEval z k.val le_rfl,
      hwireK z, suffixPrep_step hB blocks _ k, hrestK z,
      hagree_wireAt_succ z (k.val + 1) (Nat.lt_succ_self _),
      hagree_suffix z, hagree_ts z]
    ring
  -- Slice 2: `run (beforeOnly k) (tailInit ψ k.val)` sliced at `c` is `C • afterBeforeS`.
  have hslice_before :
      Spectator.slice (relabel ek.symm (run (beforeOnly hB blocks k) (tailInit hB blocks ψ k.val))) c =
        C • afterBeforeS := by
    funext z
    have hcomp_inl : ((Sum.elim z c ∘ ek.symm) ∘ ek ∘ Sum.inl) = z := by
      funext u; simp [Function.comp_apply]
    have hcomp_inr : ((Sum.elim z c ∘ ek.symm) ∘ ek ∘ Sum.inr) = c := by
      funext w; simp [Function.comp_apply]
    simp only [Spectator.slice, relabel, beforeOnly]
    rw [liftProgram_run_slice, hcomp_inl, hcomp_inr, hslice_init,
      ← linearRun_apply, map_smul, linearRun_apply]
  -- Slice 3: `NativeBank.action (blockStep k).bank ...` sliced at `c` is `C • afterBankS`.
  have hslice_bank :
      Spectator.slice
        (relabel ek.symm
          (NativeBank.action (blockStep hB blocks k).bank
            (run (beforeOnly hB blocks k) (tailInit hB blocks ψ k.val)))) c =
        C • afterBankS := by
    funext z
    have hbef := congrFun hslice_before z
    simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul] at hbef ⊢
    simp only [NativeBank.action, afterBankS]
    rw [hbef]
    have hbank_eval :
        Bank.eval (blockStep hB blocks k).bank (Sum.elim z c ∘ ek.symm) = Bank.eval bank z := by
      dsimp only [blockStep, bank]
      rw [(blocks k).bankPoly_eval_eq _ _ _ _ a_k b_k (Sum.elim z c ∘ ek.symm)
        (fun y => by
          rw [eval_polyMap]
          exact congrFun (hagree_aEval z k.val le_rfl) y)
        (fun y => by
          rw [eval_polyMap]
          exact congrFun (hagree_bEval z k.val le_rfl) y)]
      rw [hyInK z, hrestK z]
      have hz : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
        funext u; cases u <;> rfl
      rw [hz]
    rw [hbank_eval]
    ring
  -- Step 4: apply `run (blockStep k).boundary` via `run_stepBoundary_eq_fiberLift` + `contract_slice`!
  dsimp only [CliffordChain.action, RichStep.toCliffordStep]
  rw [run_stepBoundary_eq_fiberLift, liftProgram_run_slice]
  have hx_inl : x ∘ ek ∘ Sum.inl = Sum.elim (x ∘ yInEmb hB blocks k) (x ∘ restEmb hB blocks k) := by
    funext u; cases u <;> rfl
  change run (parallel ([] : Program Y) (blocks k).boundaryRest)
      (Spectator.slice (relabel ek.symm (NativeBank.action (blockStep hB blocks k).bank
        (run (beforeOnly hB blocks k) (tailInit hB blocks ψ k.val)))) c)
      (x ∘ ek ∘ Sum.inl) = _
  rw [hslice_bank, hx_inl, ← linearRun_apply, map_smul, linearRun_apply]
  change C * afterBdyS (Sum.elim (x ∘ yInEmb hB blocks k) (x ∘ restEmb hB blocks k)) = _
  dsimp only [afterBdyS, afterBankS, afterBeforeS, bank, initS]
  rw [(blocks k).contract_slice ψ_k a_k b_k (x ∘ yInEmb hB blocks k) (x ∘ restEmb hB blocks k) y_out]
  -- Match with `tailInit ψ (k.val + 1) x`
  dsimp only [tailInit, C]
  rw [prefixScalar_succ blocks t k, headSteps_succ blocks k, List.map_append, execute_append,
    aEval_succ blocks t k, bEval_succ blocks t k]
  have hsc : blockScalar blocks t k =
      (blocks k).scalar a_k b_k (x ∘ yInEmb hB blocks k) (x ∘ restEmb hB blocks k) := rfl
  rw [hsc]
  have hrest_t : (x ∘ restEmb hB blocks k) = fun r => t ⟨k, .inr r⟩ := rfl
  rw [hrest_t]
  dsimp only [a_k, b_k, ψ_k, y_out, t]
  ring

private theorem execute_drop_beforeFrom (ψ : Ket Y) :
    ∀ d : ℕ, d ≤ B →
      CliffordChain.execute
        (((nextSteps hB blocks).map RichStep.toCliffordStep).drop (B - d))
        (run (beforeFrom hB blocks (B - d)) (tailInit hB blocks ψ (B - d))) =
      CliffordChain.action (lastStep hB blocks).toCliffordStep (tailInit hB blocks ψ B) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hdrop :
        ((nextSteps hB blocks).map RichStep.toCliffordStep).drop B =
          [(lastStep hB blocks).toCliffordStep] := by
      simp [nextSteps, List.map_append]
    rw [hdrop, run_beforeFrom_top, execute_cons, execute_nil]
  | succ d ih =>
    intro hd
    let k : ℕ := B - (d + 1)
    have hk : k < B := by omega
    have hk1 : k + 1 = B - d := by omega
    let kf : Fin B := ⟨k, hk⟩
    have hdrop :
        ((nextSteps hB blocks).map RichStep.toCliffordStep).drop k =
          (blockStep hB blocks kf).toCliffordStep ::
            (((nextSteps hB blocks).map RichStep.toCliffordStep).drop (k + 1)) := by
      have hlen : k < ((nextSteps hB blocks).map RichStep.toCliffordStep).length := by
        simp [nextSteps_length]; omega
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      congr 1
      simp only [List.getElem_map, nextSteps]
      rw [List.getElem_append_left (by simp [hk])]
      simp [kf]
    change CliffordChain.execute (((nextSteps hB blocks).map RichStep.toCliffordStep).drop k)
        (run (beforeFrom hB blocks k) (tailInit hB blocks ψ k)) = _
    rw [hdrop, execute_cons]
    have hstep1 :
        CliffordChain.action (blockStep hB blocks kf).toCliffordStep
          (run (beforeFrom hB blocks k) (tailInit hB blocks ψ k)) =
        run (beforeFrom hB blocks (k + 1)) (tailInit hB blocks ψ (k + 1)) := by
      change run (blockStep hB blocks kf).boundary
          (NativeBank.action (blockStep hB blocks kf).bank
            (run (beforeFrom hB blocks kf.val) (tailInit hB blocks ψ kf.val))) = _
      rw [run_beforeFrom_succ hB blocks kf, beforeFrom_succ_comm_bank hB blocks kf,
        beforeFrom_succ_comm_boundary hB blocks kf]
      exact congrArg (run (beforeFrom hB blocks (k + 1))) (step_contract hB blocks ψ kf)
    rw [hstep1, hk1]
    exact ih (by omega)

/-- The `ResWire` coordinate corresponding to `yFinalEmb y`. -/
def yFinalRes (y : Y) : ResWire blocks :=
  (resToSplitScratch blocks).symm (.inl (.inl ⟨⟨B - 1, by omega⟩, .inr y⟩))

theorem yFinalEmb_eq_inr (y : Y) :
    yFinalEmb hB blocks y = Sum.inr (yFinalRes hB blocks y) := rfl

/-- Embed a `ResWire` valuation `v` into `NewWire` by copying `v ∘ yFinalRes` onto `Y_0` (`Sum.inl`). -/
def resToNew (v : ResWire blocks → Bool) : NewWire blocks → Bool :=
  Sum.elim (fun y => v (yFinalRes hB blocks y)) v

/-- Common output transcript ket on `ResWire` produced by the assembled pass. -/
def passTranscript : Ket (ResWire blocks) := fun v =>
  let u := resToNew hB blocks v
  let t := u ∘ transcriptEmb hB blocks
  (if u ∘ targetAEmb hB blocks = aEval blocks t B ∧
      u ∘ targetBEmb hB blocks = bEval blocks t B
   then prefixScalar blocks t B else 0) *
    Relay.vacuum (Scratch blocks) (u ∘ scratchEmb hB blocks)

private theorem afterCancel_final (ψ : Ket Y) :
    run (liftProgram (afterCancelEquiv hB blocks) (afterCancel Y (AllTranscript blocks)))
      (CliffordChain.action (lastStep hB blocks).toCliffordStep (tailInit hB blocks ψ B)) =
    fun x =>
      let t := x ∘ transcriptEmb hB blocks
      CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ (x ∘ yFinalEmb hB blocks) *
        (if x ∘ targetAEmb hB blocks = aEval blocks t B ∧
            x ∘ targetBEmb hB blocks = bEval blocks t B
         then prefixScalar blocks t B else 0) *
        Relay.vacuum (Scratch blocks) (x ∘ scratchEmb hB blocks) := by
  funext x
  let ea := afterCancelEquiv hB blocks
  let s : Scratch blocks → Bool := x ∘ ea ∘ Sum.inr
  let ψ_out : Ket Y := CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ
  let init : Ket ((Y ⊕ AllTranscript blocks) ⊕ (Y ⊕ Y)) := fun u =>
    let y := u ∘ Sum.inl ∘ Sum.inl
    let t := u ∘ Sum.inl ∘ Sum.inr
    let ta := u ∘ Sum.inr ∘ Sum.inl
    let tb := u ∘ Sum.inr ∘ Sum.inr
    prefixScalar blocks t B * pauliXZ (aEval blocks t B) (bEval blocks t B) ψ_out y *
      run (prepTargets Y) (Relay.vacuum (Y ⊕ Y)) (Sum.elim ta tb)
  have hslice :
      Spectator.slice
        (relabel ea.symm
          (CliffordChain.action (lastStep hB blocks).toCliffordStep (tailInit hB blocks ψ B))) s =
        Relay.vacuum (Scratch blocks) s •
          terminalWritePhase (fun t => aEval blocks t B) (fun t => bEval blocks t B) init := by
    funext u
    simp only [Spectator.slice, relabel, CliffordChain.action,
      lastStep, run_nil, NativeBank.action, tailInit, targetAndScratch,
      Pi.smul_apply, smul_eq_mul, terminalWritePhase, init]
    rw [suffixPrep_top, mul_one, headSteps_top]
    have hcomp_t : (Sum.elim u s ∘ ea.symm) ∘ transcriptEmb hB blocks = u ∘ Sum.inl ∘ Sum.inr := by
      funext w
      change (Sum.elim u s) (ea.symm (ea (.inl (.inl (.inr w))))) = u (.inl (.inr w))
      rw [Equiv.symm_apply_apply]; rfl
    have hcomp_y : (Sum.elim u s ∘ ea.symm) ∘ wireAt hB blocks B = u ∘ Sum.inl ∘ Sum.inl := by
      funext y
      rw [Function.comp_apply, wireAt_top]
      change (Sum.elim u s) (ea.symm (ea (.inl (.inl (.inl y))))) = u (.inl (.inl y))
      rw [Equiv.symm_apply_apply]; rfl
    have hcomp_ta : (Sum.elim u s ∘ ea.symm) ∘ targetAEmb hB blocks = u ∘ Sum.inr ∘ Sum.inl := by
      funext y
      change (Sum.elim u s) (ea.symm (ea (.inl (.inr (.inl y))))) = u (.inr (.inl y))
      rw [Equiv.symm_apply_apply]; rfl
    have hcomp_tb : (Sum.elim u s ∘ ea.symm) ∘ targetBEmb hB blocks = u ∘ Sum.inr ∘ Sum.inr := by
      funext y
      change (Sum.elim u s) (ea.symm (ea (.inl (.inr (.inr y))))) = u (.inr (.inr y))
      rw [Equiv.symm_apply_apply]; rfl
    have hcomp_s : (Sum.elim u s ∘ ea.symm) ∘ scratchEmb hB blocks = s := by
      funext w
      change (Sum.elim u s) (ea.symm (ea (.inr w))) = s w
      rw [Equiv.symm_apply_apply]; rfl
    have hbank :
        Bank.eval (polyMap (termEmb hB blocks) (polyTermWrite (frameA blocks B) (frameB blocks B)))
          (Sum.elim u s ∘ ea.symm) =
        xor (bitDot (aEval blocks (u ∘ Sum.inl ∘ Sum.inr) B) (u ∘ Sum.inr ∘ Sum.inl))
            (bitDot (bEval blocks (u ∘ Sum.inl ∘ Sum.inr) B) (u ∘ Sum.inr ∘ Sum.inr)) := by
      rw [eval_polyMap, eval_polyTermWrite_apply]
      have hsub : ((Sum.elim u s ∘ ea.symm) ∘ termEmb hB blocks) ∘ Sum.inl = u ∘ Sum.inl ∘ Sum.inr :=
        hcomp_t
      have hsub_a : (fun y => ((Sum.elim u s ∘ ea.symm) ∘ termEmb hB blocks) (.inr (.inl y))) =
          u ∘ Sum.inr ∘ Sum.inl := hcomp_ta
      have hsub_b : (fun y => ((Sum.elim u s ∘ ea.symm) ∘ termEmb hB blocks) (.inr (.inr y))) =
          u ∘ Sum.inr ∘ Sum.inr := hcomp_tb
      rw [hsub, hsub_a, hsub_b]
      rfl
    rw [hbank, hcomp_t, hcomp_y, hcomp_ta, hcomp_tb, hcomp_s]
    ring
  rw [liftProgram_run_slice]
  change run (afterCancel Y (AllTranscript blocks))
      (Spectator.slice (relabel ea.symm
        (CliffordChain.action (lastStep hB blocks).toCliffordStep (tailInit hB blocks ψ B))) s)
      (x ∘ ea ∘ Sum.inl) = _
  rw [hslice, ← linearRun_apply, map_smul, linearRun_apply]
  have hcan := congrFun (terminalWrite_cancel_exact ψ_out
    (fun t => prefixScalar blocks t B) (fun t => aEval blocks t B) (fun t => bEval blocks t B))
    (x ∘ ea ∘ Sum.inl)
  simp only [Pi.smul_apply, smul_eq_mul]
  change Relay.vacuum (Scratch blocks) s *
      run (afterCancel Y (AllTranscript blocks))
        (terminalWritePhase (fun t => aEval blocks t B) (fun t => bEval blocks t B) _)
        (x ∘ ea ∘ Sum.inl) = _
  rw [hcan]
  have hy : (x ∘ ea ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inl = x ∘ yFinalEmb hB blocks := rfl
  have ht : (x ∘ ea ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inr = x ∘ transcriptEmb hB blocks := rfl
  have hta : (x ∘ ea ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl = x ∘ targetAEmb hB blocks := rfl
  have htb : (x ∘ ea ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr = x ∘ targetBEmb hB blocks := rfl
  have hs : s = x ∘ scratchEmb hB blocks := rfl
  rw [hy, ht, hta, htb, hs]
  dsimp only [ψ_out]
  ring

private theorem swapY0YFinal_tensor (ψ : Ket Y) :
    run (liftProgram (swapY0YFinalEquiv hB blocks) (swapProgram Y))
      (run (liftProgram (afterCancelEquiv hB blocks) (afterCancel Y (AllTranscript blocks)))
        (CliffordChain.action (lastStep hB blocks).toCliffordStep (tailInit hB blocks ψ B))) =
    tensor (CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ)
      (passTranscript hB blocks) := by
  rw [afterCancel_final]
  funext x
  let es := swapY0YFinalEquiv hB blocks
  rw [liftProgram_run_slice]
  have hx_inl : x ∘ es ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) (x ∘ yFinalEmb hB blocks) := by
    funext u
    cases u with
    | inl y =>
      simp only [Function.comp_apply, Sum.elim_inl]
      change x (yInEmb hB blocks ⟨0, hB⟩ y) = x (.inl y)
      rw [yInEmb_zero]
    | inr y => rfl
  rw [hx_inl, swapProgram_action]
  simp only [Spectator.slice, relabel]
  let x' : NewWire blocks → Bool :=
    Sum.elim (Sum.elim (x ∘ yFinalEmb hB blocks) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr) ∘ es.symm
  have hx'_yFinal : x' ∘ yFinalEmb hB blocks = x ∘ Sum.inl := by
    funext y
    change Sum.elim (Sum.elim (x ∘ yFinalEmb hB blocks) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inl (.inr y)))) = x (.inl y)
    rw [Equiv.symm_apply_apply]
    rfl
  have hx'_agree (w : NewWire blocks) (hw : ∀ y, w ≠ yFinalEmb hB blocks y) :
      x' w = resToNew hB blocks (x ∘ Sum.inr) w := by
    rcases hsw : es.symm w with (y0 | yf) | r
    · have hwEq : w = Sum.inl y0 := by
        have := Equiv.apply_symm_apply es w
        rw [hsw] at this
        have h0 : es (.inl (.inl y0)) = Sum.inl y0 := by
          change yInEmb hB blocks ⟨0, hB⟩ y0 = Sum.inl y0
          exact yInEmb_zero hB blocks y0
        exact this.symm.trans h0
      subst hwEq
      change Sum.elim (Sum.elim (x ∘ yFinalEmb hB blocks) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
          (es.symm (Sum.inl y0)) = x (Sum.inr (yFinalRes hB blocks y0))
      rw [hsw, ← yFinalEmb_eq_inr]
      rfl
    · exfalso
      have hwEq : w = yFinalEmb hB blocks yf := by
        have := Equiv.apply_symm_apply es w
        rw [hsw] at this
        exact this.symm
      exact hw yf hwEq
    · have hwNeInl : ∀ y, w ≠ Sum.inl y := by
        intro y heq
        have h1 : es (.inl (.inl y)) = Sum.inl y := by
          change yInEmb hB blocks ⟨0, hB⟩ y = Sum.inl y
          exact yInEmb_zero hB blocks y
        have h2 : es (.inr r) = w := by
          have := Equiv.apply_symm_apply es w
          rw [hsw] at this
          exact this
        have hinj := es.injective (h2.trans (heq.trans h1.symm))
        cases hinj
      cases w with
      | inl y => exact (hwNeInl y rfl).elim
      | inr rv =>
        change Sum.elim (Sum.elim (x ∘ yFinalEmb hB blocks) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
            (es.symm (Sum.inr rv)) = x (Sum.inr rv)
        rw [hsw]
        simp only [Sum.elim_inr, Function.comp_apply]
        have := Equiv.apply_symm_apply es (Sum.inr rv)
        rw [hsw] at this
        rw [this]
  have hx'_t : x' ∘ transcriptEmb hB blocks = resToNew hB blocks (x ∘ Sum.inr) ∘ transcriptEmb hB blocks := by
    funext w
    apply hx'_agree
    intro y heq
    have hc := congrArg (chainEquiv hB blocks) heq
    simp [transcriptEmb, yFinalEmb] at hc
  have hx'_ta : x' ∘ targetAEmb hB blocks = resToNew hB blocks (x ∘ Sum.inr) ∘ targetAEmb hB blocks := by
    funext y
    apply hx'_agree
    intro y' heq
    have hc := congrArg (chainEquiv hB blocks) heq
    simp [targetAEmb, yFinalEmb] at hc
  have hx'_tb : x' ∘ targetBEmb hB blocks = resToNew hB blocks (x ∘ Sum.inr) ∘ targetBEmb hB blocks := by
    funext y
    apply hx'_agree
    intro y' heq
    have hc := congrArg (chainEquiv hB blocks) heq
    simp [targetBEmb, yFinalEmb] at hc
  have hx'_s : x' ∘ scratchEmb hB blocks = resToNew hB blocks (x ∘ Sum.inr) ∘ scratchEmb hB blocks := by
    funext w
    apply hx'_agree
    intro y heq
    have hc := congrArg (chainEquiv hB blocks) heq
    simp [scratchEmb, yFinalEmb] at hc
  change CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ (x' ∘ yFinalEmb hB blocks) *
      (if x' ∘ targetAEmb hB blocks = aEval blocks (x' ∘ transcriptEmb hB blocks) B ∧
          x' ∘ targetBEmb hB blocks = bEval blocks (x' ∘ transcriptEmb hB blocks) B
       then prefixScalar blocks (x' ∘ transcriptEmb hB blocks) B else 0) *
      Relay.vacuum (Scratch blocks) (x' ∘ scratchEmb hB blocks) =
    CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ (x ∘ Sum.inl) *
      passTranscript hB blocks (x ∘ Sum.inr)
  rw [hx'_yFinal, hx'_t, hx'_ta, hx'_tb, hx'_s]
  dsimp only [passTranscript]
  ring

theorem pass_correct (ψ : Ket Y) :
    run (passAfter hB blocks)
      (CliffordChain.execute (nextChain hB blocks).toCliffordSteps
        (run (passBefore hB blocks)
          (relabel (Equiv.refl (NewWire blocks))
            (tensor ψ
              (run ((resSplit blocks).prepare ++ (resSplit blocks).finish.program)
                (basis fun _ : ResWire blocks => false)))))) =
    relabel (Equiv.refl (NewWire blocks))
      (tensor (CliffordChain.execute ((OldSteps blocks).map RichStep.toCliffordStep) ψ)
        (passTranscript hB blocks)) := by
  have hprep :
      run ((resSplit blocks).prepare ++ (resSplit blocks).finish.program)
        (basis fun _ : ResWire blocks => false) =
      factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks) := by
    rw [run_append]
    exact (resSplit blocks).prepared
  have hrefl (φ : Ket (NewWire blocks)) : relabel (Equiv.refl (NewWire blocks)) φ = φ := rfl
  rw [hprep, hrefl, hrefl, ← tailInit_zero hB blocks ψ, ← beforeFrom_zero hB blocks]
  have hchain := execute_drop_beforeFrom hB blocks ψ B le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hchain
  change run (passAfter hB blocks)
      (CliffordChain.execute ((nextSteps hB blocks).map RichStep.toCliffordStep)
        (run (beforeFrom hB blocks 0) (tailInit hB blocks ψ 0))) = _
  rw [hchain, passAfter, run_append, swapY0YFinal_tensor]

/-! ### 3.6 Final pass assembly (`assemblePass`) and exported structural / size theorems -/

set_option backward.isDefEq.respectTransparency false in
theorem factory_eq_mpr_prepare {W : Type} [Fintype W] [DecidableEq W]
    {s₁ s₂ : Ket W} {b : ℕ} {i : Bool} (h : s₁ = s₂) (f : FactorySplit s₂ b i) :
    (Eq.mpr (congrArg (fun s => FactorySplit s b i) h) f).prepare = f.prepare := by
  subst h; rfl

/-- Assemble `B > 0` single-block kernels `blocks : Fin B → BlockKernel Y` into a complete
budget-23 Track C2 unswitched `PassResult Y (OldSteps blocks) (B + 1)`. -/
def assemblePass : PassResult Y (OldSteps blocks) (B + 1) :=
  let rs := resSplit blocks
  let p : Paper.Composition.Pass
      (CliffordChain.banks ⟨Y, inferInstance, inferInstance⟩ ((OldSteps blocks).map RichStep.toCliffordStep))
      (CliffordChain.banks (nextChain hB blocks).reg (nextChain hB blocks).toCliffordSteps) :=
    { resource := ⟨ResWire blocks, inferInstance, inferInstance⟩
      layout := Equiv.refl (NewWire blocks)
      prep := rs.prepare ++ rs.finish.program
      before := passBefore hB blocks
      after := passAfter hB blocks
      transcript := passTranscript hB blocks
      correct := pass_correct hB blocks
      unprep := rs.startCleanup.program ++ rs.cleanup
      restores := by
        rw [run_append, run_append]
        change run rs.cleanup (run rs.startCleanup.program
          (run rs.finish.program (run rs.prepare (Relay.vacuum (ResWire blocks))))) =
          Relay.vacuum (ResWire blocks)
        rw [rs.prepared, rs.restored] }
  have hprep :
      run p.prep (Relay.vacuum p.resource.Wire) =
      factory23CubicKet (allCatArity blocks) (allCPre blocks) (allSw blocks) := by
    change run (rs.prepare ++ rs.finish.program) (Relay.vacuum (ResWire blocks)) = _
    rw [run_append]
    exact rs.prepared
  let fac : FactorySplit (run p.prep (Relay.vacuum p.resource.Wire)) 23 true :=
    Eq.mpr (congrArg (fun s => FactorySplit s 23 true) hprep) rs
  { nextChain := nextChain hB blocks
    pass := p
    cliff := ⟨isClifford_to_cliffordProgram (passBefore_clifford hB blocks),
      isClifford_to_cliffordProgram (passAfter_clifford hB blocks)⟩
    factory := fac
    ent := by
      have heq := factory_eq_mpr_prepare hprep rs
      change EntranceClocks 23 (Eq.mpr (congrArg (fun s => FactorySplit s 23 true) hprep) rs).prepare
      rw [heq]
      exact factorySplit23_with_cubic_entrance (fac23 blocks) (allCPre blocks)
        (allCPre_clifford blocks) (allSw blocks) (allSw_deg blocks)
    steps_length := nextSteps_length hB blocks
    all_deg_le_eight := nextSteps_all_deg_le_eight hB blocks
    last_boundary_nil := fun _ => by
      have hpos : 0 < (nextSteps hB blocks).length := by rw [nextSteps_length]; omega
      change ((nextSteps hB blocks)[(nextSteps hB blocks).length - 1]'(by omega)).boundary = []
      simp only [nextSteps]
      rw [List.getElem_append_right (by simp)]
      simp [lastStep] }

theorem assemblePass_steps_length :
    (assemblePass hB blocks).nextChain.steps.length = B + 1 :=
  nextSteps_length hB blocks

theorem assemblePass_step_eq (j : Fin B) :
    (assemblePass hB blocks).nextChain.steps[j.val]'(by rw [assemblePass_steps_length]; omega) =
      blockStep hB blocks j := by
  change (nextSteps hB blocks)[j.val]'(by rw [nextSteps_length]; omega) = blockStep hB blocks j
  simp only [nextSteps]
  rw [List.getElem_append_left (by simp [j.isLt])]
  simp

theorem assemblePass_last_step :
    (assemblePass hB blocks).nextChain.steps[B]'(by rw [assemblePass_steps_length]; omega) =
      lastStep hB blocks := by
  change (nextSteps hB blocks)[B]'(by rw [nextSteps_length]; omega) = lastStep hB blocks
  simp only [nextSteps]
  rw [List.getElem_append_right (by simp)]
  simp

theorem assemblePass_last_bank :
    ((assemblePass hB blocks).nextChain.steps[B]'(by rw [assemblePass_steps_length]; omega)).bank =
      polyMap (termEmb hB blocks) (polyTermWrite (frameA blocks B) (frameB blocks B)) := by
  rw [assemblePass_last_step]
  rfl

theorem assemblePass_last_boundary :
    ((assemblePass hB blocks).nextChain.steps[B]'(by rw [assemblePass_steps_length]; omega)).boundary = [] := by
  rw [assemblePass_last_step]
  rfl

theorem assemblePass_last_table_fixedOn (w : NewWire blocks) :
    FixedOn ((assemblePass hB blocks).nextChain.steps[B]'(by rw [assemblePass_steps_length]; omega)).table w := by
  have h := assemblePass_last_step hB blocks
  change FixedOn ((nextSteps hB blocks)[B]'(by rw [nextSteps_length]; omega)).table w
  have hstep : (nextSteps hB blocks)[B]'(by rw [nextSteps_length]; omega) = lastStep hB blocks := h
  rw [hstep]
  exact nil_fixedOn (NewWire blocks) w

/-- Core `FixedOn` theorem: for every `j : Fin B`, the boundary `PauliTable` of `blockStep j`
fixes every wire `w : NewWire blocks` outside `restEmb j`. -/
theorem blockStep_table_fixedOn (j : Fin B) (w : NewWire blocks)
    (hw : ∀ r : (blocks j).Rest, w ≠ restEmb hB blocks j r) :
    FixedOn (blockStep hB blocks j).table w := by
  have hnotL : ¬((restLift hB blocks j).symm w).isLeft := by
    rw [← restLift_mem_range_iff]
    rintro ⟨r, hr⟩
    exact hw r hr
  cases hEq : (restLift hB blocks j).symm w with
  | inl r => simp [hEq] at hnotL
  | inr c =>
    have hwEq : w = restLift hB blocks j (.inr c) := by
      rw [← hEq, Equiv.apply_symm_apply]
    rw [hwEq]
    exact liftProgram_pauliTable_fixedOn (restLift hB blocks j) (blocks j).boundaryRestTable c

theorem assemblePass_step_table_fixedOn (j : Fin B) (w : NewWire blocks)
    (hw : ∀ r : (blocks j).Rest, w ≠ restEmb hB blocks j r) :
    FixedOn ((assemblePass hB blocks).nextChain.steps[j.val]'(by rw [assemblePass_steps_length]; omega)).table w := by
  have hstep := assemblePass_step_eq hB blocks j
  change FixedOn ((nextSteps hB blocks)[j.val]'(by rw [nextSteps_length]; omega)).table w
  have hstep' : (nextSteps hB blocks)[j.val]'(by rw [nextSteps_length]; omega) = blockStep hB blocks j := hstep
  rw [hstep']
  exact blockStep_table_fixedOn hB blocks j w hw

theorem assemblePass_step_table_fixedOn_rest_ne {i j : Fin B} (hij : i ≠ j)
    (r : (blocks i).Rest) :
    FixedOn (blockStep hB blocks j).table (restEmb hB blocks i r) := by
  apply blockStep_table_fixedOn
  intro r' heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp only [restEmb, transcriptEmb, Equiv.apply_symm_apply, Sum.inl.injEq, Sigma.mk.inj_iff] at hc
  exact hij hc.1

theorem assemblePass_step_table_fixedOn_yIn (i j : Fin B) (y : Y) :
    FixedOn (blockStep hB blocks j).table (yInEmb hB blocks i y) := by
  apply blockStep_table_fixedOn
  intro r heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp only [yInEmb, restEmb, transcriptEmb, Equiv.apply_symm_apply, Sum.inl.injEq, Sigma.mk.inj_iff] at hc
  rcases hc with ⟨rfl, hheq⟩
  cases eq_of_heq hheq

theorem assemblePass_step_table_fixedOn_yFinal (j : Fin B) (y : Y) :
    FixedOn (blockStep hB blocks j).table (yFinalEmb hB blocks y) := by
  apply blockStep_table_fixedOn
  intro r heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp [yFinalEmb, restEmb, transcriptEmb] at hc

theorem assemblePass_step_table_fixedOn_targetA (j : Fin B) (y : Y) :
    FixedOn (blockStep hB blocks j).table (targetAEmb hB blocks y) := by
  apply blockStep_table_fixedOn
  intro r heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp [targetAEmb, restEmb, transcriptEmb] at hc

theorem assemblePass_step_table_fixedOn_targetB (j : Fin B) (y : Y) :
    FixedOn (blockStep hB blocks j).table (targetBEmb hB blocks y) := by
  apply blockStep_table_fixedOn
  intro r heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp [targetBEmb, restEmb, transcriptEmb] at hc

theorem assemblePass_step_table_fixedOn_scratch (j : Fin B) (s : Scratch blocks) :
    FixedOn (blockStep hB blocks j).table (scratchEmb hB blocks s) := by
  apply blockStep_table_fixedOn
  intro r heq
  have hc := congrArg (chainEquiv hB blocks) heq
  simp [scratchEmb, restEmb, transcriptEmb] at hc

/-- Explicit output wire-count bound for `assemblePass`. -/
theorem assemblePass_card_wire_le :
    Fintype.card (assemblePass hB blocks).nextChain.reg.Wire ≤
      3 * Fintype.card Y +
        ∑ j : Fin B,
          (Fintype.card (ParallelChoi (blocks j).catArity) +
            threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
            Fintype.card (blocks j).Aux +
            784 * (blocks j).sw.length) := by
  change Fintype.card (Y ⊕ ResWire blocks) ≤ _
  rw [Fintype.card_sum]
  have hwid := factorySplit23_with_cubic_width (fac23 blocks) (allSw blocks) (allSw_deg blocks)
  have hchoi :
      Fintype.card (ParallelChoi (allCatArity blocks)) =
        ∑ j : Fin B, Fintype.card (ParallelChoi (blocks j).catArity) := by
    unfold ParallelChoi AllCatIdx
    rw [Fintype.card_sigma]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_sigma]
    rfl
  have hcat :
      Fintype.card (AllCatIdx blocks) = ∑ j : Fin B, Fintype.card (blocks j).CatIdx := by
    unfold AllCatIdx
    rw [Fintype.card_sigma]
  have haux :
      Fintype.card (AllAux blocks) =
        (∑ j : Fin B, Fintype.card (blocks j).Aux) + 2 * Fintype.card Y := by
    unfold AllAux
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sum, two_mul]
  have hsw : (allSw blocks).length = ∑ j : Fin B, (blocks j).sw.length := allSw_length blocks
  have hsum :
      (∑ j : Fin B,
          (Fintype.card (ParallelChoi (blocks j).catArity) +
            threeLevelWidthConstant * Fintype.card (blocks j).CatIdx +
            Fintype.card (blocks j).Aux +
            784 * (blocks j).sw.length)) =
      (∑ j : Fin B, Fintype.card (ParallelChoi (blocks j).catArity)) +
        threeLevelWidthConstant * (∑ j : Fin B, Fintype.card (blocks j).CatIdx) +
        (∑ j : Fin B, Fintype.card (blocks j).Aux) +
        784 * (∑ j : Fin B, (blocks j).sw.length) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [hchoi, hcat, haux, hsw] at hwid
  change Fintype.card Y + Fintype.card (Factory23CubicWire (allCatArity blocks) (AllAux blocks) (allSw blocks)) ≤ _
  omega

/-- Exact total-monomial decomposition of `(assemblePass hB blocks).nextChain`. -/
theorem assemblePass_totalMonomials_eq :
    (assemblePass hB blocks).nextChain.totalMonomials =
      (∑ j : Fin B, (blockStep hB blocks j).bank.length) + (lastStep hB blocks).bank.length := by
  change ((nextSteps hB blocks).map fun st => st.bank.length).sum = _
  simp only [nextSteps, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]
  congr 1

/-- Explicit total-monomial upper bound for `(assemblePass hB blocks).nextChain`. -/
theorem assemblePass_totalMonomials_le {L_bank L_delta : ℕ}
    (hBank : ∀ j : Fin B, (blockStep hB blocks j).bank.length ≤ L_bank)
    (hLA : ∀ j y, ((blocks j).deltaA y).length ≤ L_delta)
    (hLB : ∀ j y, ((blocks j).deltaB y).length ≤ L_delta) :
    (assemblePass hB blocks).nextChain.totalMonomials ≤
      B * L_bank + Fintype.card Y * ((2 * B * Fintype.card Y + 1) * L_delta) := by
  rw [assemblePass_totalMonomials_eq]
  have h1 : (∑ j : Fin B, (blockStep hB blocks j).bank.length) ≤ B * L_bank := by
    calc ∑ j : Fin B, (blockStep hB blocks j).bank.length
        ≤ ∑ _j : Fin B, L_bank := Finset.sum_le_sum fun j _ => hBank j
      _ = B * L_bank := by simp
  exact Nat.add_le_add h1 (lastStep_length_le hB blocks hLA hLB)

end MultiBlock

end
end DepthReduction.Efficient.TrackC2.PassCore

