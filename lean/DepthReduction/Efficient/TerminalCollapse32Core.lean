module

public import DepthReduction.Efficient.UnswitchedPassCore
public import DepthReduction.Efficient.PolyAlgebra
public import DepthReduction.Efficient.UnswitchedBridge
public import DepthReduction.Efficient.FamilyCircuitUtils
public import DepthReduction.Efficient.TrackC2BlockSpec

/-! # Generic 3-to-2 terminal collapse core (`TerminalCollapse32Core`)

Reduces a 3-step `RichStep W` chain `[st0, st1, st2]` (with `st2.boundary = []`) to a 2-step
`CliffordStep` chain `[st''0, st''1]` with:
- `Bank.degreeLE st''0.bank 8`
- `Bank.degreeLE st''1.bank 9`
- `st''1.boundary = []`
- budget-23 `FactorySplit ... 23 true` with `EntranceClocks 23`
- pure-Clifford `before`/`after` and exact `Paper.Composition.Pass` semantics
- explicit wire-count and monomial-count upper bounds

parameterized over ANY `PassCore.BlockKernel W` implementing `[st0, st1]` together with a
positive wire-weight function `wt : W → ℕ` bounding `K0.deltaA x` and `st2.bank` (weighted sum
`≤ 9`).

Also exports `pairDeltaA_degree_of_fixedOn` and `pairWeight`, proving the degree-1 / degree-2 /
degree-4 stratification of `PairBlock.pairDeltaA` under `FamilyCirc.FixedOn`.
-/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.Collapse32Core

open Circuit NativeBank Paper.Composition
open GeneralClifford (IsClifford)
open PolyAlg
open CliffordLink (PauliTable pauliXZ bitDot charY charY_zero_left lin lin_zero)
open Pairing.RoundLayout (ParallelChoi ParallelWork23 parallelChoiState
  parallelSiteFactory23 threeLevelWidthConstant)
open Efficient.Relay.EntrancePrefill (EntranceClocks)
open Efficient.UnswitchedBridge (Factory23CubicWire factory23CubicReassoc factory23CubicKet
  factorySplit23_with_cubic factorySplit23_with_cubic_entrance factorySplit23_with_cubic_width
  prepTargets prepTargets_clifford afterCancel afterCancel_clifford terminalWritePhase
  terminalWrite_cancel_exact)
open Efficient.FamilyCirc (liftProgram liftProgram_clifford liftProgram_run_slice
  FixedOn execute_nil execute_cons)
open Efficient.TrackC2.PassCore (BlockKernel isClifford_to_cliffordProgram swapProgram
  swapProgram_clifford swapProgram_action factory_eq_mpr_prepare)

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

/-! ## 1. Fixed-wire degree stratification for `PairBlock.pairDeltaA` -/

section PairDeltaAFixedOn

private theorem degree_polyLin_of_row_zero {W : Type} {α : Type*} [Fintype W] [DecidableEq W]
    {M : W → W → Bool} {p : W → Bank.Poly α} {x : W}
    (hM : ∀ z, M x z = false) (d : ℕ) :
    Bank.degreeLE (polyLin M p x) d := by
  apply degree_polySum
  intro q hq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  simp [hM z, Bank.degreeLE]

private theorem degree_polyLin_of_row_id {W : Type} {α : Type*} [Fintype W] [DecidableEq W]
    {M : W → W → Bool} {p : W → Bank.Poly α} {x : W} {d : ℕ}
    (hM : ∀ z, M x z = decide (x = z)) (hp : Bank.degreeLE (p x) d) :
    Bank.degreeLE (polyLin M p x) d := by
  apply degree_polySum
  intro q hq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  by_cases hxz : x = z
  · subst hxz
    simpa [hM x] using hp
  · simp [hM z, hxz, Bank.degreeLE]

/-- When `st0.table` fixes wire `x`, `B.deltaAMid x` drops from degree `≤ 2` to degree `≤ 1`. -/
theorem deltaAMid_degree_of_fixedOn {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) {x : W} (h0 : FixedOn B.st0.table x) :
    Bank.degreeLE (B.deltaAMid x) 1 := by
  unfold TrackC2.PairBlock.deltaAMid
  exact Bank.degree_add
    (degree_polyLin_of_row_id h0.1 (Bank.degree_lit _))
    (degree_polyLin_of_row_zero h0.2 1)

/-- When `st1.table` fixes wire `x`, `B.pairDeltaA x` drops from degree `≤ 4` to degree `≤ 2`. -/
theorem pairDeltaA_degree_of_fixedOn_st1 {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) {x : W} (h1 : FixedOn B.st1.table x) :
    Bank.degreeLE (B.pairDeltaA x) 2 := by
  unfold TrackC2.PairBlock.pairDeltaA
  exact Bank.degree_add
    (degree_polyLin_of_row_id h1.1
      (Bank.degree_add (B.deltaAMid_degree x) (Bank.degree_mono (Bank.degree_lit _) (by decide))))
    (degree_polyLin_of_row_zero h1.2 2)

/-- When both `st0.table` and `st1.table` fix wire `x`, `B.pairDeltaA x` has degree `≤ 1`. -/
theorem pairDeltaA_degree_of_fixedOn_both {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) {x : W}
    (h0 : FixedOn B.st0.table x) (h1 : FixedOn B.st1.table x) :
    Bank.degreeLE (B.pairDeltaA x) 1 := by
  unfold TrackC2.PairBlock.pairDeltaA
  exact Bank.degree_add
    (degree_polyLin_of_row_id h1.1
      (Bank.degree_add (deltaAMid_degree_of_fixedOn B h0) (Bank.degree_lit _)))
    (degree_polyLin_of_row_zero h1.2 1)

/-- Combined fixed-wire degree stratification of `PairBlock.pairDeltaA`:
- `FixedOn B.st1.table x` implies `Bank.degreeLE (B.pairDeltaA x) 2`;
- `FixedOn B.st0.table x` and `FixedOn B.st1.table x` imply `Bank.degreeLE (B.pairDeltaA x) 1`. -/
theorem pairDeltaA_degree_of_fixedOn {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) (x : W) :
    (FixedOn B.st1.table x → Bank.degreeLE (B.pairDeltaA x) 2) ∧
    (FixedOn B.st0.table x → FixedOn B.st1.table x → Bank.degreeLE (B.pairDeltaA x) 1) :=
  ⟨pairDeltaA_degree_of_fixedOn_st1 B, pairDeltaA_degree_of_fixedOn_both B⟩

/-- Canonical 1 / 2 / 4 wire-weight assignment for a `PairBlock` under `FixedOn`. -/
def pairWeight {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) (x : W) : ℕ := by
  classical
  exact if FixedOn B.st1.table x then (if FixedOn B.st0.table x then 1 else 2) else 4

theorem pairWeight_pos {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) (x : W) :
    1 ≤ pairWeight B x := by
  classical
  unfold pairWeight
  split_ifs <;> decide

theorem pairDeltaA_degree_pairWeight {W : Type} [Fintype W] [DecidableEq W]
    (B : TrackC2.PairBlock W) (x : W) :
    Bank.degreeLE (B.pairDeltaA x) (pairWeight B x) := by
  classical
  unfold pairWeight
  split_ifs with h1 h0
  · exact pairDeltaA_degree_of_fixedOn_both B h0 h1
  · exact pairDeltaA_degree_of_fixedOn_st1 B h1
  · exact B.pairDeltaA_degree x

end PairDeltaAFixedOn

/-! ## 2. Output bundle `Collapse32Result` -/

/-- Bundled result of a budget-23 3-to-2 terminal collapse `[st0, st1, st2] → [st''0, st''1]`. -/
structure Collapse32Result (W : Type) [Fintype W] [DecidableEq W]
    (st0 st1 st2 : RichStep W) where
  nextReg : Register
  st''0 : CliffordStep nextReg.Wire
  st''1 : CliffordStep nextReg.Wire
  pass : Paper.Composition.Pass
    (CliffordChain.banks ⟨W, inferInstance, inferInstance⟩
      [st0.toCliffordStep, st1.toCliffordStep, st2.toCliffordStep])
    (CliffordChain.banks nextReg [st''0, st''1])
  cliff : pass.cliffords
  factory : FactorySplit (run pass.prep (Relay.vacuum pass.resource.Wire)) 23 true
  ent : EntranceClocks 23 factory.prepare
  deg0 : Bank.degreeLE st''0.bank 8
  deg1 : Bank.degreeLE st''1.bank 9
  bdy1_nil : st''1.boundary = []

namespace Collapse32Result

variable {W : Type} [Fintype W] [DecidableEq W] {st0 st1 st2 : RichStep W}

def steps (r : Collapse32Result W st0 st1 st2) : List (CliffordStep r.nextReg.Wire) :=
  [r.st''0, r.st''1]

theorem steps_length (r : Collapse32Result W st0 st1 st2) :
    r.steps.length = 2 := rfl

theorem allDeg (r : Collapse32Result W st0 st1 st2) :
    ∀ st ∈ r.steps, Bank.degreeLE st.bank 9 := by
  intro st hst
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl
  · exact Bank.degree_mono r.deg0 (by decide)
  · exact r.deg1

theorem outerDeg (r : Collapse32Result W st0 st1 st2) :
    ∀ st ∈ r.steps.dropLast, Bank.degreeLE st.bank 8 := by
  intro st hst
  have hmem : st = r.st''0 := by simpa [steps] using hst
  subst hmem
  exact r.deg0

theorem totalMonomials_eq (r : Collapse32Result W st0 st1 st2) :
    (r.steps.map fun st => st.bank.length).sum = r.st''0.bank.length + r.st''1.bank.length := by
  simp [steps]

end Collapse32Result

/-! ## 3. Core 3-to-2 terminal collapse construction -/

section Collapse32

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem phase_xor_c (u v : Bool) :
    Slots.phase (xor u v) = Slots.phase u * Slots.phase v := by
  cases u <;> cases v <;> norm_num [Slots.phase]

private theorem vacuum_sum_c {A B : Type} [Fintype A] [Fintype B] :
    Relay.vacuum (A ⊕ B) = tensor (Relay.vacuum A) (Relay.vacuum B) := by
  rw [Relay.vacuum, Relay.vacuum, Relay.vacuum, ← tensor_basis]
  congr 1; funext j; cases j <;> rfl

/-! ### 3.1 Factory register, post-exterior Clifford `cPreTot`, and cubic switch `swLifted` -/

variable (K0 : BlockKernel W)

/-- Combined auxiliary register: block ancillas `K0.Aux` plus `(T_a ⊕ T_b)` target wires `W ⊕ W`. -/
abbrev AllAux : Type := K0.Aux ⊕ (W ⊕ W)

/-- Reassociation separating `(ParallelChoi ⊕ K0.Aux)` from `(W ⊕ W)`. -/
def cPreEquiv :
    (ParallelChoi K0.catArity ⊕ K0.Aux) ⊕ (W ⊕ W) ≃
      ParallelChoi K0.catArity ⊕ AllAux K0 :=
  Equiv.sumAssoc (ParallelChoi K0.catArity) K0.Aux (W ⊕ W)

/-- Combined post-exterior Clifford program running `K0.cPre` and `prepTargets W` in parallel. -/
def cPreTot : Program (ParallelChoi K0.catArity ⊕ AllAux K0) :=
  (parallel K0.cPre (prepTargets W)).map (Layer.rename (cPreEquiv K0).toEmbedding)

theorem cPreTot_clifford : IsClifford (cPreTot K0) :=
  CubicStage.map_clifford _
    (CubicStage.clifford_parallel K0.cPre (prepTargets W) K0.cPre_clifford (prepTargets_clifford W))

/-- Cubic switch `K0.sw` lifted into `ParallelChoi K0.catArity ⊕ AllAux K0`. -/
def swLifted : Bank.Poly (ParallelChoi K0.catArity ⊕ AllAux K0) :=
  polyMap (cPreEquiv K0 ∘ Sum.inl) K0.sw

theorem swLifted_deg : Bank.degreeLE (swLifted K0) 3 :=
  degree_polyMap _ K0.sw_deg

theorem swLifted_length : (swLifted K0).length = K0.sw.length :=
  length_polyMap _ K0.sw

theorem prepCoreTot_eq :
    NativeBank.action (swLifted K0)
      (run (cPreTot K0) (tensor (parallelChoiState K0.catArity) (Relay.vacuum (AllAux K0)))) =
    relabel (cPreEquiv K0)
      (tensor K0.prepCore (run (prepTargets W) (Relay.vacuum (W ⊕ W)))) := by
  have hinit :
      tensor (parallelChoiState K0.catArity) (Relay.vacuum (AllAux K0)) =
      relabel (cPreEquiv K0)
        (tensor (tensor (parallelChoiState K0.catArity) (Relay.vacuum K0.Aux))
          (Relay.vacuum (W ⊕ W))) := by
    rw [vacuum_sum_c]
    funext u
    simp only [relabel, tensor]
    have h1 : (u ∘ cPreEquiv K0) ∘ Sum.inl ∘ Sum.inl = u ∘ Sum.inl := rfl
    have h2 : (u ∘ cPreEquiv K0) ∘ Sum.inl ∘ Sum.inr = u ∘ Sum.inr ∘ Sum.inl := rfl
    have h3 : (u ∘ cPreEquiv K0) ∘ Sum.inr = u ∘ Sum.inr ∘ Sum.inr := rfl
    change parallelChoiState K0.catArity (u ∘ Sum.inl) *
        (Relay.vacuum K0.Aux (u ∘ Sum.inr ∘ Sum.inl) *
          Relay.vacuum (W ⊕ W) (u ∘ Sum.inr ∘ Sum.inr)) =
      parallelChoiState K0.catArity ((u ∘ cPreEquiv K0) ∘ Sum.inl ∘ Sum.inl) *
        Relay.vacuum K0.Aux ((u ∘ cPreEquiv K0) ∘ Sum.inl ∘ Sum.inr) *
        Relay.vacuum (W ⊕ W) ((u ∘ cPreEquiv K0) ∘ Sum.inr)
    rw [h1, h2, h3, mul_assoc]
  rw [hinit, cPreTot, rename_run, parallel_run]
  funext u
  simp only [NativeBank.action, relabel, tensor, BlockKernel.prepCore, swLifted, eval_polyMap]
  change Slots.phase (Bank.eval K0.sw ((u ∘ cPreEquiv K0) ∘ Sum.inl)) * _ = _
  ring

/-- Resource wire register for the 3-to-2 collapse (`Factory23CubicWire`). -/
abbrev ResWire : Type :=
  Factory23CubicWire K0.catArity (AllAux K0) (swLifted K0)

/-- Clean scratch wires (`ParallelWork23 ⊕ CubicStage.Work`). -/
abbrev Scratch : Type :=
  ParallelWork23 K0.catArity ⊕ CubicStage.Work (swLifted K0)

/-- Output wire register of the 3-to-2 collapse (`W ⊕ ResWire`). -/
abbrev NewWire : Type := W ⊕ ResWire K0

/-- 23-layer parallel site factory for `K0`'s catalysts. -/
def fac23 :=
  parallelSiteFactory23 K0.catArity K0.catArity_le

/-- Budget-23 `FactorySplit` preparing `factory23CubicKet` with `EntranceClocks 23`. -/
def resSplit :
    FactorySplit (factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0)) 23 true :=
  factorySplit23_with_cubic (fac23 K0) (cPreTot K0) (cPreTot_clifford K0)
    (swLifted K0) (swLifted_deg K0)

/-! ### 3.2 Wire regroupings, embeddings, and program-lifting equivalences -/

/-- Transcript register holding `(Y_in, K0.Rest)`. -/
abbrev Transcript : Type := W ⊕ K0.Rest

/-- Regroup `ResWire` into `((K0.Rest ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch`. -/
def resToSplitScratch :
    ResWire K0 ≃ ((K0.Rest ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0 :=
  let e1 : ResWire K0 ≃ (ParallelChoi K0.catArity ⊕ AllAux K0) ⊕ Scratch K0 :=
    (factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0)).symm.trans
      (Equiv.sumAssoc _ _ _) |>.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))
  let e2 : (ParallelChoi K0.catArity ⊕ AllAux K0) ≃ (K0.Rest ⊕ W) ⊕ (W ⊕ W) :=
    (cPreEquiv K0).symm.trans (Equiv.sumCongr K0.coreSplit.symm (Equiv.refl _))
  e1.trans (Equiv.sumCongr e2 (Equiv.refl _))

/-- Master equivalence decomposing `NewWire := W ⊕ ResWire` into
`((Transcript ⊕ Y_final) ⊕ (T_a ⊕ T_b)) ⊕ Scratch`. -/
def chainEquiv :
    NewWire K0 ≃ ((Transcript K0 ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0 :=
  let e1 : NewWire K0 ≃ W ⊕ (((K0.Rest ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0) :=
    Equiv.sumCongr (Equiv.refl W) (resToSplitScratch K0)
  let e2 : W ⊕ (((K0.Rest ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0) ≃
      ((Transcript K0 ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0 :=
    { toFun
        | .inl y0 => .inl (.inl (.inl (.inl y0)))
        | .inr (.inl (.inl (.inl r))) => .inl (.inl (.inl (.inr r)))
        | .inr (.inl (.inl (.inr yf))) => .inl (.inl (.inr yf))
        | .inr (.inl (.inr ab)) => .inl (.inr ab)
        | .inr (.inr s) => .inr s
      invFun
        | .inl (.inl (.inl (.inl y0))) => .inl y0
        | .inl (.inl (.inl (.inr r))) => .inr (.inl (.inl (.inl r)))
        | .inl (.inl (.inr yf)) => .inr (.inl (.inl (.inr yf)))
        | .inl (.inr ab) => .inr (.inl (.inr ab))
        | .inr s => .inr (.inr s)
      left_inv := by rintro (y0 | (((r | yf) | ab) | s)) <;> rfl
      right_inv := by rintro ((((y0 | r) | yf) | ab) | s) <;> rfl }
  e1.trans e2

def transcriptEmb (t : Transcript K0) : NewWire K0 :=
  (chainEquiv K0).symm (.inl (.inl (.inl t)))

def yInEmb (y : W) : NewWire K0 :=
  transcriptEmb K0 (.inl y)

def restEmb (r : K0.Rest) : NewWire K0 :=
  transcriptEmb K0 (.inr r)

def yFinalEmb (y : W) : NewWire K0 :=
  (chainEquiv K0).symm (.inl (.inl (.inr y)))

def targetAEmb (y : W) : NewWire K0 :=
  (chainEquiv K0).symm (.inl (.inr (.inl y)))

def targetBEmb (y : W) : NewWire K0 :=
  (chainEquiv K0).symm (.inl (.inr (.inr y)))

def scratchEmb (s : Scratch K0) : NewWire K0 :=
  (chainEquiv K0).symm (.inr s)

/-- Embedding `K0.Rest ⊕ (W ⊕ W) → NewWire K0` for `polyTermWrite`. -/
def termEmb : K0.Rest ⊕ (W ⊕ W) → NewWire K0
  | .inl r => restEmb K0 r
  | .inr (.inl y) => targetAEmb K0 y
  | .inr (.inr y) => targetBEmb K0 y

/-- Position of `Y_final` inside `ResWire`. -/
def yFinalRes (y : W) : ResWire K0 :=
  (resToSplitScratch K0).symm (.inl (.inl (.inr y)))

theorem yInEmb_eq_inl (y : W) : yInEmb K0 y = Sum.inl y := rfl

theorem yFinalEmb_eq_inr (y : W) : yFinalEmb K0 y = Sum.inr (yFinalRes K0 y) := rfl

/-- Embed a `ResWire` bit-vector into `NewWire` by copying `Y_final` into the `.inl` slot
(matching the post-SWAP transcript state). -/
def resToNew (rv : ResWire K0 → Bool) : NewWire K0 → Bool :=
  Sum.elim (rv ∘ yFinalRes K0) rv

/-- Complement of `(Y_in ⊕ K0.Rest)` inside `NewWire`. -/
abbrev BeforeCompl : Type := (W ⊕ (W ⊕ W)) ⊕ Scratch K0

/-- Equivalence lifting programs on `W ⊕ K0.Rest` (`K0.beforeRest`) into `NewWire`. -/
def beforeLift : (W ⊕ K0.Rest) ⊕ BeforeCompl K0 ≃ NewWire K0 :=
  let reassoc : (W ⊕ K0.Rest) ⊕ BeforeCompl K0 ≃
      ((Transcript K0 ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0 :=
    { toFun
        | .inl t => .inl (.inl (.inl t))
        | .inr (.inl (.inl yf)) => .inl (.inl (.inr yf))
        | .inr (.inl (.inr ab)) => .inl (.inr ab)
        | .inr (.inr s) => .inr s
      invFun
        | .inl (.inl (.inl t)) => .inl t
        | .inl (.inl (.inr yf)) => .inr (.inl (.inl yf))
        | .inl (.inr ab) => .inr (.inl (.inr ab))
        | .inr s => .inr (.inr s)
      left_inv := by rintro (t | ((yf | ab) | s)) <;> rfl
      right_inv := by rintro (((t | yf) | ab) | s) <;> rfl }
  reassoc.trans (chainEquiv K0).symm

/-- Complement of `K0.Rest` inside `NewWire`. -/
abbrev RestCompl : Type := W ⊕ BeforeCompl K0

/-- Equivalence lifting programs on `K0.Rest` (`K0.boundaryRest`) into `NewWire`. -/
def restLift : K0.Rest ⊕ RestCompl K0 ≃ NewWire K0 :=
  ((Equiv.sumAssoc K0.Rest W (BeforeCompl K0)).symm.trans
    (Equiv.sumCongr (Equiv.sumComm K0.Rest W) (Equiv.refl (BeforeCompl K0)))).trans
    (beforeLift K0)

/-- Equivalence lifting `afterCancel W (Transcript K0)` into `NewWire`. -/
def afterCancelEquiv :
    ((W ⊕ Transcript K0) ⊕ (W ⊕ W)) ⊕ Scratch K0 ≃ NewWire K0 :=
  (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.sumComm W (Transcript K0)) (Equiv.refl (W ⊕ W)))
    (Equiv.refl (Scratch K0))).trans (chainEquiv K0).symm

/-- Complement of `(Y_in, Y_final)` inside `NewWire` for the final Clifford SWAP. -/
abbrev SwapRest : Type := K0.Rest ⊕ ((W ⊕ W) ⊕ Scratch K0)

/-- Equivalence isolating `(Y_in, Y_final)` as `W ⊕ W` inside `NewWire`. -/
def swapY0YFinalEquiv : (W ⊕ W) ⊕ SwapRest K0 ≃ NewWire K0 :=
  let e1 : (W ⊕ W) ⊕ SwapRest K0 ≃
      ((Transcript K0 ⊕ W) ⊕ (W ⊕ W)) ⊕ Scratch K0 :=
    { toFun
        | .inl (.inl y0) => .inl (.inl (.inl (.inl y0)))
        | .inl (.inr yf) => .inl (.inl (.inr yf))
        | .inr (.inl r) => .inl (.inl (.inl (.inr r)))
        | .inr (.inr (.inl ab)) => .inl (.inr ab)
        | .inr (.inr (.inr s)) => .inr s
      invFun
        | .inl (.inl (.inl (.inl y0))) => .inl (.inl y0)
        | .inl (.inl (.inl (.inr r))) => .inr (.inl r)
        | .inl (.inl (.inr yf)) => .inl (.inr yf)
        | .inl (.inr ab) => .inr (.inr (.inl ab))
        | .inr s => .inr (.inr (.inr s))
      left_inv := by rintro ((y0 | yf) | (r | (ab | s))) <;> rfl
      right_inv := by rintro ((((y0 | r) | yf) | ab) | s) <;> rfl }
  e1.trans (chainEquiv K0).symm

/-! ### 3.3 The two output `CliffordStep`s and Clifford `before` / `after` circuits -/

/-- First output `CliffordStep`: `K0`'s sign bank at zero incoming frame, followed by `K0.boundaryRest`. -/
def step0 : CliffordStep (NewWire K0) where
  bank := K0.bankPoly (restEmb K0) (yInEmb K0) (fun _ => []) (fun _ => [])
  boundary := liftProgram (restLift K0) K0.boundaryRest
  boundary_clifford := liftProgram_clifford (restLift K0) K0.boundaryRest_clifford

theorem step0_deg : Bank.degreeLE (step0 K0).bank 8 :=
  K0.bankPoly_deg (restEmb K0) (yInEmb K0) (fun _ => []) (fun _ => [])
    (fun _ => by simp [Bank.degreeLE]) (fun _ => by simp [Bank.degreeLE])

/-- Frame-shifted substitution map `x ↦ Y_final[x] ⊕ deltaA[x](Rest)` for folding `st2.bank`. -/
def substMap (x : W) : Bank.Poly (NewWire K0) :=
  Bank.lit (yFinalEmb K0 x) ++ polyMap (restEmb K0) (K0.deltaA x)

theorem eval_substMap (x : W) (u : NewWire K0 → Bool) :
    Bank.eval (substMap K0 x) u =
      xor (u (yFinalEmb K0 x)) (Bank.eval (K0.deltaA x) (u ∘ restEmb K0)) := by
  simp only [substMap, Bank.eval_add, Bank.eval_lit, eval_polyMap]

theorem degree_substMap {wt : W → ℕ}
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x) (x : W) :
    Bank.degreeLE (substMap K0 x) (wt x) :=
  Bank.degree_add
    (Bank.degree_mono (Bank.degree_lit _) (hwt_pos x))
    (degree_polyMap (restEmb K0) (hwt_deltaA x))

theorem length_substMap (x : W) :
    (substMap K0 x).length = 1 + (K0.deltaA x).length := by
  simp [substMap, length_lit, length_polyMap]

/-- `st2.bank` with each data variable substituted by `Y_final[x] ⊕ deltaA[x](Rest)`. -/
def st2Subst (st2 : RichStep W) : Bank.Poly (NewWire K0) :=
  polySubst (substMap K0) st2.bank

theorem eval_st2Subst (st2 : RichStep W) (u : NewWire K0 → Bool) :
    Bank.eval (st2Subst K0 st2) u =
      Bank.eval st2.bank
        (fun x => xor (u (yFinalEmb K0 x)) (Bank.eval (K0.deltaA x) (u ∘ restEmb K0))) := by
  unfold st2Subst
  rw [eval_polySubst]
  congr 1
  funext x
  exact eval_substMap K0 x u

theorem degree_st2Subst (st2 : RichStep W) {wt : W → ℕ}
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    Bank.degreeLE (st2Subst K0 st2) 9 :=
  degree_polySubst_weighted (degree_substMap K0 hwt_deltaA hwt_pos) hwt_st2

/-- Terminal linear-write bank `(deltaA(Rest) · T_a) ⊕ (deltaB(Rest) · T_b)` (degree `≤ 5`). -/
def termWrite : Bank.Poly (NewWire K0) :=
  polyMap (termEmb K0) (polyTermWrite K0.deltaA K0.deltaB)

theorem eval_termWrite (u : NewWire K0 → Bool) :
    Bank.eval (termWrite K0) u =
      xor
        (bitDot (fun y => Bank.eval (K0.deltaA y) (u ∘ restEmb K0)) (u ∘ targetAEmb K0))
        (bitDot (fun y => Bank.eval (K0.deltaB y) (u ∘ restEmb K0)) (u ∘ targetBEmb K0)) := by
  unfold termWrite
  rw [eval_polyMap, eval_polyTermWrite_apply]
  rfl

theorem degree_termWrite : Bank.degreeLE (termWrite K0) 5 :=
  degree_polyMap (termEmb K0) (degree_polyTermWrite K0.deltaA_deg K0.deltaB_deg)

/-- Second (final) output `CliffordStep`: `st2Subst ++ termWrite`, with empty boundary. -/
def step1 (st2 : RichStep W) : CliffordStep (NewWire K0) where
  bank := st2Subst K0 st2 ++ termWrite K0
  boundary := []
  boundary_clifford := by simp [IsClifford]

theorem step1_deg (st2 : RichStep W) {wt : W → ℕ}
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    Bank.degreeLE (step1 K0 st2).bank 9 :=
  Bank.degree_add
    (degree_st2Subst K0 st2 hwt_deltaA hwt_pos hwt_st2)
    (Bank.degree_mono (degree_termWrite K0) (by decide))

/-- Pure-Clifford `before` program running `K0.beforeRest` on `(Y_in ⊕ K0.Rest)`. -/
def passBefore : Program (NewWire K0) :=
  liftProgram (beforeLift K0) K0.beforeRest

theorem passBefore_clifford : IsClifford (passBefore K0) :=
  liftProgram_clifford (beforeLift K0) K0.beforeRest_clifford

/-- Pure-Clifford `after` program: `afterCancel` on `(Y_final, Transcript, T_a ⊕ T_b)`
followed by `swapProgram` swapping `Y_in ↔ Y_final`. -/
def passAfter : Program (NewWire K0) :=
  liftProgram (afterCancelEquiv K0) (afterCancel W (Transcript K0)) ++
    liftProgram (swapY0YFinalEquiv K0) (swapProgram W)

theorem passAfter_clifford : IsClifford (passAfter K0) :=
  CubicStage.clifford_append
    (liftProgram_clifford (afterCancelEquiv K0) (afterCancel_clifford W (Transcript K0)))
    (liftProgram_clifford (swapY0YFinalEquiv K0) (swapProgram_clifford W))

/-- Output transcript ket on `ResWire K0` (after final `Y_in ↔ Y_final` SWAP). -/
def passTranscript : Ket (ResWire K0) :=
  fun rv =>
    let u := resToNew K0 rv
    let r := u ∘ restEmb K0
    (if u ∘ targetAEmb K0 = (fun y => Bank.eval (K0.deltaA y) r) ∧
        u ∘ targetBEmb K0 = (fun y => Bank.eval (K0.deltaB y) r)
     then K0.scalar (fun _ => false) (fun _ => false) (u ∘ yInEmb K0) r
     else 0) *
    Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0)

/-! ### 3.4 Exact semantic correctness (`pass_correct`) -/

private theorem factory_ket_split :
    factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0) =
      relabel (resToSplitScratch K0).symm
        (tensor
          (tensor K0.prepSplit (run (prepTargets W) (Relay.vacuum (W ⊕ W))))
          (Relay.vacuum (Scratch K0))) := by
  unfold factory23CubicKet
  rw [prepCoreTot_eq K0]
  funext rv
  simp only [relabel, tensor, clean_tensor, BlockKernel.prepSplit]
  have hcore :
      (((((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inl) ∘ Sum.inl) ∘
        ⇑(cPreEquiv K0)) ∘ Sum.inl) =
      ((((rv ∘ ⇑(resToSplitScratch K0).symm) ∘ Sum.inl) ∘ Sum.inl) ∘ ⇑K0.coreSplit.symm) := by
    funext z
    simp only [Function.comp_apply]
    apply congrArg rv
    simp only [resToSplitScratch, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    rfl
  have htarg :
      (((((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inl) ∘ Sum.inl) ∘
        ⇑(cPreEquiv K0)) ∘ Sum.inr) =
      (((rv ∘ ⇑(resToSplitScratch K0).symm) ∘ Sum.inl) ∘ Sum.inr) := by
    funext ab
    simp only [Function.comp_apply]
    apply congrArg rv
    simp only [resToSplitScratch, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
      Equiv.symm_symm]
    rfl
  have hscr :
      basis (fun _ : CubicStage.Work (swLifted K0) => false)
          (((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inl) ∘ Sum.inr) *
        Relay.vacuum (ParallelWork23 K0.catArity)
          ((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inr) =
      Relay.vacuum (Scratch K0) ((rv ∘ ⇑(resToSplitScratch K0).symm) ∘ Sum.inr) := by
    rw [vacuum_sum_c, tensor, Relay.vacuum, Relay.vacuum]
    have h1 : (((rv ∘ ⇑(resToSplitScratch K0).symm) ∘ Sum.inr) ∘ Sum.inl) =
        ((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inr) := rfl
    have h2 : (((rv ∘ ⇑(resToSplitScratch K0).symm) ∘ Sum.inr) ∘ Sum.inr) =
        (((rv ∘ ⇑(factory23CubicReassoc K0.catArity (AllAux K0) (swLifted K0))) ∘ Sum.inl) ∘ Sum.inr) := rfl
    rw [h1, h2, mul_comm]
  rw [hcore, htarg, mul_assoc, hscr]

private theorem init_eval (ψ : Ket W) (u : NewWire K0 → Bool) :
    tensor ψ (factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0)) u =
      ψ (u ∘ yInEmb K0) *
        K0.prepSplit (Sum.elim (u ∘ restEmb K0) (u ∘ yFinalEmb K0)) *
        run (prepTargets W) (Relay.vacuum (W ⊕ W))
          (Sum.elim (u ∘ targetAEmb K0) (u ∘ targetBEmb K0)) *
        Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) := by
  rw [factory_ket_split K0]
  simp only [tensor, relabel]
  have h1 : u ∘ Sum.inl = u ∘ yInEmb K0 := rfl
  have h2 : (u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inl ∘ Sum.inl =
      Sum.elim (u ∘ restEmb K0) (u ∘ yFinalEmb K0) := by
    funext z; cases z <;> rfl
  have h3 : (u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inl ∘ Sum.inr =
      Sum.elim (u ∘ targetAEmb K0) (u ∘ targetBEmb K0) := by
    funext z; cases z <;> rfl
  have h4 : (u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inr = u ∘ scratchEmb K0 := rfl
  change ψ (u ∘ Sum.inl) *
      (K0.prepSplit ((u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inl ∘ Sum.inl) *
        run (prepTargets W) (Relay.vacuum (W ⊕ W))
          ((u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inl ∘ Sum.inr) *
        Relay.vacuum (Scratch K0) ((u ∘ Sum.inr) ∘ (resToSplitScratch K0).symm ∘ Sum.inr)) = _
  rw [h1, h2, h3, h4]
  ring

omit [DecidableEq W] in
private theorem pauliXZ_zero_ket (ψ : Ket W) :
    pauliXZ (fun _ => false) (fun _ => false) ψ = ψ := by
  funext y
  simp [pauliXZ, charY_zero_left]

private theorem step0_eval (ψ : Ket W) (u : NewWire K0 → Bool) :
    let init := tensor ψ (factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0))
    CliffordChain.action (step0 K0) (run (passBefore K0) init) u =
      K0.scalar (fun _ => false) (fun _ => false) (u ∘ yInEmb K0) (u ∘ restEmb K0) *
        pauliXZ
          (fun y => Bank.eval (K0.deltaA y) (u ∘ restEmb K0))
          (fun y => Bank.eval (K0.deltaB y) (u ∘ restEmb K0))
          (CliffordChain.execute (K0.steps.map RichStep.toCliffordStep) ψ)
          (u ∘ yFinalEmb K0) *
        run (prepTargets W) (Relay.vacuum (W ⊕ W))
          (Sum.elim (u ∘ targetAEmb K0) (u ∘ targetBEmb K0)) *
        Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) := by
  intro init
  let c : BeforeCompl K0 → Bool := u ∘ beforeLift K0 ∘ Sum.inr
  let y_out : W → Bool := u ∘ yFinalEmb K0
  let sc : ℂ :=
    run (prepTargets W) (Relay.vacuum (W ⊕ W))
      (Sum.elim (u ∘ targetAEmb K0) (u ∘ targetBEmb K0)) *
    Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0)
  let initS : Ket (W ⊕ K0.Rest) := fun z =>
    pauliXZ (fun _ => false) (fun _ => false) ψ (z ∘ Sum.inl) *
      K0.prepSplit (Sum.elim (z ∘ Sum.inr) y_out)
  let afterBeforeS := run K0.beforeRest initS
  let bank := K0.bankPoly Sum.inr Sum.inl
    (fun _ => polyConst false) (fun _ => polyConst false)
  let afterBankS : Ket (W ⊕ K0.Rest) := fun z => Slots.phase (Bank.eval bank z) * afterBeforeS z
  let afterBdyS := run (parallel ([] : Program W) K0.boundaryRest) afterBankS
  have hslice_init :
      Spectator.slice (relabel (beforeLift K0).symm init) c = sc • initS := by
    funext z
    simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul]
    dsimp only [init]
    rw [init_eval K0 ψ]
    let v : NewWire K0 → Bool := Sum.elim z c ∘ (beforeLift K0).symm
    have hv_yIn : v ∘ yInEmb K0 = z ∘ Sum.inl := by
      funext y
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inl (.inl y)))) = z (.inl y)
      rw [Equiv.symm_apply_apply]; rfl
    have hv_rest : v ∘ restEmb K0 = z ∘ Sum.inr := by
      funext r
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inl (.inr r)))) = z (.inr r)
      rw [Equiv.symm_apply_apply]; rfl
    have hv_yFin : v ∘ yFinalEmb K0 = y_out := by
      funext y
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inr (.inl (.inl y))))) =
        u (beforeLift K0 (.inr (.inl (.inl y))))
      rw [Equiv.symm_apply_apply]; rfl
    have hv_ta : v ∘ targetAEmb K0 = u ∘ targetAEmb K0 := by
      funext y
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inr (.inl (.inr (.inl y)))))) =
        u (beforeLift K0 (.inr (.inl (.inr (.inl y)))))
      rw [Equiv.symm_apply_apply]; rfl
    have hv_tb : v ∘ targetBEmb K0 = u ∘ targetBEmb K0 := by
      funext y
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inr (.inl (.inr (.inr y)))))) =
        u (beforeLift K0 (.inr (.inl (.inr (.inr y)))))
      rw [Equiv.symm_apply_apply]; rfl
    have hv_scr : v ∘ scratchEmb K0 = u ∘ scratchEmb K0 := by
      funext s
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inr (.inr s)))) =
        u (beforeLift K0 (.inr (.inr s)))
      rw [Equiv.symm_apply_apply]; rfl
    change ψ (v ∘ yInEmb K0) * K0.prepSplit (Sum.elim (v ∘ restEmb K0) (v ∘ yFinalEmb K0)) *
        run (prepTargets W) (Relay.vacuum (W ⊕ W))
          (Sum.elim (v ∘ targetAEmb K0) (v ∘ targetBEmb K0)) *
        Relay.vacuum (Scratch K0) (v ∘ scratchEmb K0) =
      sc * initS z
    rw [hv_yIn, hv_rest, hv_yFin, hv_ta, hv_tb, hv_scr]
    dsimp only [sc, initS]
    rw [pauliXZ_zero_ket]
    ring
  have hslice_before :
      Spectator.slice (relabel (beforeLift K0).symm (run (passBefore K0) init)) c =
        sc • afterBeforeS := by
    funext z
    simp only [Spectator.slice, relabel, passBefore, liftProgram_run_slice, Pi.smul_apply, smul_eq_mul]
    have hcomp_inr : (Sum.elim z c ∘ (beforeLift K0).symm) ∘ beforeLift K0 ∘ Sum.inr = c := by
      funext w
      simp [Function.comp_apply]
    have hcomp_inl : (Sum.elim z c ∘ (beforeLift K0).symm) ∘ beforeLift K0 ∘ Sum.inl = z := by
      funext w
      simp [Function.comp_apply]
    rw [hcomp_inr, hcomp_inl, hslice_init, ← linearRun_apply, map_smul, linearRun_apply]
    rfl
  have hslice_bank :
      Spectator.slice
          (relabel (beforeLift K0).symm (NativeBank.action (step0 K0).bank (run (passBefore K0) init)))
          c =
        sc • afterBankS := by
    funext z
    simp only [Spectator.slice, relabel, NativeBank.action, Pi.smul_apply, smul_eq_mul]
    let v : NewWire K0 → Bool := Sum.elim z c ∘ (beforeLift K0).symm
    have hv_yIn : v ∘ yInEmb K0 = z ∘ Sum.inl := by
      funext y
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inl (.inl y)))) = z (.inl y)
      rw [Equiv.symm_apply_apply]; rfl
    have hv_rest : v ∘ restEmb K0 = z ∘ Sum.inr := by
      funext r
      change Sum.elim z c ((beforeLift K0).symm (beforeLift K0 (.inl (.inr r)))) = z (.inr r)
      rw [Equiv.symm_apply_apply]; rfl
    have hbank : Bank.eval (step0 K0).bank v = Bank.eval bank z := by
      dsimp only [step0, bank]
      rw [K0.bankPoly_eval_eq (restEmb K0) (yInEmb K0) (fun _ => []) (fun _ => [])
        (fun _ => false) (fun _ => false) v (fun _ => rfl) (fun _ => rfl)]
      rw [hv_yIn, hv_rest]
      congr 1
      funext j; cases j <;> rfl
    have hbef : run (passBefore K0) init v = sc * afterBeforeS z := by
      have h := congrFun hslice_before z
      simpa [Spectator.slice, relabel, v] using h
    change Slots.phase (Bank.eval (step0 K0).bank v) * run (passBefore K0) init v =
      sc * afterBankS z
    rw [hbank, hbef]
    dsimp only [afterBankS]
    ring
  have hbdy_eq :
      CliffordChain.action (step0 K0) (run (passBefore K0) init) u =
        sc * afterBdyS (Sum.elim (u ∘ yInEmb K0) (u ∘ restEmb K0)) := by
    change run (liftProgram (restLift K0) K0.boundaryRest)
        (NativeBank.action (step0 K0).bank (run (passBefore K0) init)) u = _
    rw [liftProgram_run_slice]
    have hu_r : u ∘ restLift K0 ∘ Sum.inl = u ∘ restEmb K0 := rfl
    have hright :
        Spectator.slice
          (relabel (restLift K0).symm
            (NativeBank.action (step0 K0).bank (run (passBefore K0) init)))
          (u ∘ restLift K0 ∘ Sum.inr) =
        Spectator.rightSlice
          (Spectator.slice
            (relabel (beforeLift K0).symm
              (NativeBank.action (step0 K0).bank (run (passBefore K0) init)))
            c)
          (u ∘ yInEmb K0) := by
      funext r
      simp only [Spectator.slice, Spectator.rightSlice, relabel]
      apply congrArg (NativeBank.action (step0 K0).bank (run (passBefore K0) init))
      funext w
      rcases hbw : (beforeLift K0).symm w with (y | r') | b
      · have hw : w = beforeLift K0 (.inl (.inl y)) := by
          rw [← hbw, Equiv.apply_symm_apply]
        subst hw
        have h1 : (restLift K0).symm (beforeLift K0 (.inl (.inl y))) = Sum.inr (.inl y) := by
          apply (restLift K0).injective
          rw [Equiv.apply_symm_apply]
          rfl
        simp only [Function.comp_apply, h1, Sum.elim_inr, Equiv.symm_apply_apply, Sum.elim_inl]
        rfl
      · have hw : w = beforeLift K0 (.inl (.inr r')) := by
          rw [← hbw, Equiv.apply_symm_apply]
        subst hw
        have h1 : (restLift K0).symm (beforeLift K0 (.inl (.inr r'))) = Sum.inl r' := by
          apply (restLift K0).injective
          rw [Equiv.apply_symm_apply]
          rfl
        simp only [Function.comp_apply, h1, Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr]
      · have hw : w = beforeLift K0 (.inr b) := by
          rw [← hbw, Equiv.apply_symm_apply]
        subst hw
        have h1 : (restLift K0).symm (beforeLift K0 (.inr b)) = Sum.inr (.inr b) := by
          apply (restLift K0).injective
          rw [Equiv.apply_symm_apply]
          rfl
        simp only [Function.comp_apply, h1, Sum.elim_inr, Equiv.symm_apply_apply]
        rfl
    rw [hu_r, hright, hslice_bank]
    have hsmul_rslice :
        Spectator.rightSlice (sc • afterBankS) (u ∘ yInEmb K0) =
          sc • Spectator.rightSlice afterBankS (u ∘ yInEmb K0) := rfl
    rw [hsmul_rslice, ← linearRun_apply, map_smul, linearRun_apply]
    change sc * run K0.boundaryRest (Spectator.rightSlice afterBankS (u ∘ yInEmb K0)) (u ∘ restEmb K0) = _
    rw [← Spectator.parallel_right_slice]
    rfl
  rw [hbdy_eq]
  have hcon := K0.contract_slice ψ (fun _ => false) (fun _ => false)
    (u ∘ yInEmb K0) (u ∘ restEmb K0) (u ∘ yFinalEmb K0)
  dsimp only [afterBdyS, afterBankS, bank, afterBeforeS, initS, y_out]
  rw [hcon]
  simp only [lin_zero, Bool.false_xor]
  dsimp only [sc]
  ring

omit [DecidableEq W] in
private theorem pauliXZ_nativeBank_action (p : Bank.Poly W) (a b : W → Bool) (φ : Ket W)
    (y_out : W → Bool) :
    Slots.phase (Bank.eval p (fun x => xor (y_out x) (a x))) * pauliXZ a b φ y_out =
      pauliXZ a b (NativeBank.action p φ) y_out := by
  unfold pauliXZ NativeBank.action
  ring

private theorem step1_afterCancel_eval (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1])
    (ψ : Ket W) (u : NewWire K0 → Bool) :
    let init := tensor ψ (factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0))
    let ψ₀₁₂ := CliffordChain.execute ([st0, st1, st2].map RichStep.toCliffordStep) ψ
    let afterStep0 := CliffordChain.action (step0 K0) (run (passBefore K0) init)
    let afterStep1 := CliffordChain.action (step1 K0 st2) afterStep0
    run (liftProgram (afterCancelEquiv K0) (afterCancel W (Transcript K0))) afterStep1 u =
      ψ₀₁₂ (u ∘ yFinalEmb K0) *
        (if u ∘ targetAEmb K0 = (fun y => Bank.eval (K0.deltaA y) (u ∘ restEmb K0)) ∧
            u ∘ targetBEmb K0 = (fun y => Bank.eval (K0.deltaB y) (u ∘ restEmb K0))
         then K0.scalar (fun _ => false) (fun _ => false) (u ∘ yInEmb K0) (u ∘ restEmb K0)
         else 0) *
        Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) := by
  intro init ψ₀₁₂ afterStep0 afterStep1
  have hψ012 :
      ψ₀₁₂ = NativeBank.action st2.bank (CliffordChain.execute (K0.steps.map RichStep.toCliffordStep) ψ) := by
    dsimp only [ψ₀₁₂]
    rw [hK0_steps]
    simp only [List.map_cons, List.map_nil, execute_cons, execute_nil]
    simp only [CliffordChain.action, hst2_bdy, run_nil]
  let c_fn : (Transcript K0 → Bool) → ℂ := fun t =>
    K0.scalar (fun _ => false) (fun _ => false) (t ∘ Sum.inl) (t ∘ Sum.inr)
  let a_fn : (Transcript K0 → Bool) → (W → Bool) := fun t y =>
    Bank.eval (K0.deltaA y) (t ∘ Sum.inr)
  let b_fn : (Transcript K0 → Bool) → (W → Bool) := fun t y =>
    Bank.eval (K0.deltaB y) (t ∘ Sum.inr)
  let initTW : Ket ((W ⊕ Transcript K0) ⊕ (W ⊕ W)) := fun z =>
    let y := z ∘ Sum.inl ∘ Sum.inl
    let t := z ∘ Sum.inl ∘ Sum.inr
    let ta := z ∘ Sum.inr ∘ Sum.inl
    let tb := z ∘ Sum.inr ∘ Sum.inr
    c_fn t * pauliXZ (a_fn t) (b_fn t) ψ₀₁₂ y *
      run (prepTargets W) (Relay.vacuum (W ⊕ W)) (Sum.elim ta tb)
  rw [liftProgram_run_slice]
  have hslice :
      Spectator.slice (relabel (afterCancelEquiv K0).symm afterStep1)
        (u ∘ afterCancelEquiv K0 ∘ Sum.inr) =
      Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) •
        terminalWritePhase a_fn b_fn initTW := by
    funext z
    simp only [Spectator.slice, relabel, Pi.smul_apply, smul_eq_mul]
    let scr : Scratch K0 → Bool := u ∘ afterCancelEquiv K0 ∘ Sum.inr
    let v : NewWire K0 → Bool := Sum.elim z scr ∘ (afterCancelEquiv K0).symm
    have hv_yFin : v ∘ yFinalEmb K0 = z ∘ Sum.inl ∘ Sum.inl := by
      funext y
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inl (.inl (.inl y))))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hv_yIn : v ∘ yInEmb K0 = (z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inl := by
      funext y
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inl (.inl (.inr (.inl y)))))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hv_rest : v ∘ restEmb K0 = (z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr := by
      funext r
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inl (.inl (.inr (.inr r)))))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hv_ta : v ∘ targetAEmb K0 = z ∘ Sum.inr ∘ Sum.inl := by
      funext y
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inl (.inr (.inl y))))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hv_tb : v ∘ targetBEmb K0 = z ∘ Sum.inr ∘ Sum.inr := by
      funext y
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inl (.inr (.inr y))))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hv_scr : v ∘ scratchEmb K0 = u ∘ scratchEmb K0 := by
      funext s
      change Sum.elim z scr ((afterCancelEquiv K0).symm (afterCancelEquiv K0 (.inr s))) = _
      rw [Equiv.symm_apply_apply]; rfl
    have hact1 : afterStep1 v =
        Slots.phase (Bank.eval (termWrite K0) v) *
          Slots.phase (Bank.eval (st2Subst K0 st2) v) *
          afterStep0 v := by
      dsimp only [afterStep1, CliffordChain.action, step1]
      rw [run_nil]
      simp only [NativeBank.action, Bank.eval_add, phase_xor_c]
      ring
    change afterStep1 v =
      Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) * terminalWritePhase a_fn b_fn initTW z
    rw [hact1]
    dsimp only [afterStep0, init]
    rw [step0_eval K0 ψ v, eval_st2Subst K0 st2 v, eval_termWrite K0 v,
      hv_yFin, hv_yIn, hv_rest, hv_ta, hv_tb, hv_scr]
    have hv_yFin_app (x : W) : v (yFinalEmb K0 x) = (z ∘ Sum.inl ∘ Sum.inl) x :=
      congrFun hv_yFin x
    simp_rw [hv_yFin_app]
    have hcomm := pauliXZ_nativeBank_action st2.bank
      (a_fn (z ∘ Sum.inl ∘ Sum.inr))
      (b_fn (z ∘ Sum.inl ∘ Sum.inr))
      (CliffordChain.execute (K0.steps.map RichStep.toCliffordStep) ψ)
      (z ∘ Sum.inl ∘ Sum.inl)
    rw [← hψ012] at hcomm
    dsimp only [terminalWritePhase, initTW, c_fn, a_fn, b_fn] at hcomm ⊢
    linear_combination
      (Slots.phase
          (xor (bitDot (fun y => Bank.eval (K0.deltaA y) ((z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr))
              (z ∘ Sum.inr ∘ Sum.inl))
            (bitDot (fun y => Bank.eval (K0.deltaB y) ((z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr))
              (z ∘ Sum.inr ∘ Sum.inr))) *
        K0.scalar (fun _ => false) (fun _ => false)
          ((z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inl) ((z ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr) *
        run (prepTargets W) (Relay.vacuum (W ⊕ W))
          (Sum.elim (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) *
        Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0)) * hcomm
  rw [hslice, ← linearRun_apply, map_smul, linearRun_apply]
  have hcancel := congrFun (terminalWrite_cancel_exact ψ₀₁₂ c_fn a_fn b_fn)
    (u ∘ afterCancelEquiv K0 ∘ Sum.inl)
  change Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) *
      run (afterCancel W (Transcript K0)) (terminalWritePhase a_fn b_fn initTW)
        (u ∘ afterCancelEquiv K0 ∘ Sum.inl) = _
  rw [hcancel]
  have h_yFin : (u ∘ afterCancelEquiv K0 ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inl = u ∘ yFinalEmb K0 := rfl
  have h_yIn : ((u ∘ afterCancelEquiv K0 ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inl = u ∘ yInEmb K0 := rfl
  have h_rest : ((u ∘ afterCancelEquiv K0 ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inr) ∘ Sum.inr = u ∘ restEmb K0 := rfl
  have h_ta : (u ∘ afterCancelEquiv K0 ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl = u ∘ targetAEmb K0 := rfl
  have h_tb : (u ∘ afterCancelEquiv K0 ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inr = u ∘ targetBEmb K0 := rfl
  simp only [c_fn, a_fn, b_fn, h_yFin, h_yIn, h_rest, h_ta, h_tb]
  ring

private theorem swapY0YFinal_tensor (ψ_out : Ket W) :
    let preSwap : Ket (NewWire K0) := fun u =>
      ψ_out (u ∘ yFinalEmb K0) *
        (if u ∘ targetAEmb K0 = (fun y => Bank.eval (K0.deltaA y) (u ∘ restEmb K0)) ∧
            u ∘ targetBEmb K0 = (fun y => Bank.eval (K0.deltaB y) (u ∘ restEmb K0))
         then K0.scalar (fun _ => false) (fun _ => false) (u ∘ yInEmb K0) (u ∘ restEmb K0)
         else 0) *
        Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0)
    run (liftProgram (swapY0YFinalEquiv K0) (swapProgram W)) preSwap =
      tensor ψ_out (passTranscript K0) := by
  intro preSwap
  funext x
  let es := swapY0YFinalEquiv K0
  rw [liftProgram_run_slice]
  have hx_inl : x ∘ es ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) (x ∘ yFinalEmb K0) := by
    funext w; cases w <;> rfl
  rw [hx_inl, swapProgram_action]
  dsimp only [Spectator.slice, relabel, preSwap, tensor]
  let x' : NewWire K0 → Bool :=
    Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr) ∘ es.symm
  have hx'_yFinal : x' ∘ yFinalEmb K0 = x ∘ Sum.inl := by
    funext y
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inl (.inr y)))) = x (Sum.inl y)
    rw [Equiv.symm_apply_apply]; rfl
  have hx'_yIn : x' ∘ yInEmb K0 = resToNew K0 (x ∘ Sum.inr) ∘ yInEmb K0 := by
    funext y
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inl (.inl y)))) = x (Sum.inr (yFinalRes K0 y))
    rw [Equiv.symm_apply_apply, ← yFinalEmb_eq_inr K0]
    rfl
  have hx'_rest : x' ∘ restEmb K0 = resToNew K0 (x ∘ Sum.inr) ∘ restEmb K0 := by
    funext r
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inr (.inl r)))) = resToNew K0 (x ∘ Sum.inr) (restEmb K0 r)
    rw [Equiv.symm_apply_apply]
    rfl
  have hx'_ta : x' ∘ targetAEmb K0 = resToNew K0 (x ∘ Sum.inr) ∘ targetAEmb K0 := by
    funext y
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inr (.inr (.inl (.inl y)))))) = resToNew K0 (x ∘ Sum.inr) (targetAEmb K0 y)
    rw [Equiv.symm_apply_apply]
    rfl
  have hx'_tb : x' ∘ targetBEmb K0 = resToNew K0 (x ∘ Sum.inr) ∘ targetBEmb K0 := by
    funext y
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inr (.inr (.inl (.inr y)))))) = resToNew K0 (x ∘ Sum.inr) (targetBEmb K0 y)
    rw [Equiv.symm_apply_apply]
    rfl
  have hx'_scr : x' ∘ scratchEmb K0 = resToNew K0 (x ∘ Sum.inr) ∘ scratchEmb K0 := by
    funext s
    change Sum.elim (Sum.elim (x ∘ yFinalEmb K0) (x ∘ Sum.inl)) (x ∘ es ∘ Sum.inr)
        (es.symm (es (.inr (.inr (.inr s))))) = resToNew K0 (x ∘ Sum.inr) (scratchEmb K0 s)
    rw [Equiv.symm_apply_apply]
    rfl
  change ψ_out (x' ∘ yFinalEmb K0) *
      (if x' ∘ targetAEmb K0 = (fun y => Bank.eval (K0.deltaA y) (x' ∘ restEmb K0)) ∧
          x' ∘ targetBEmb K0 = (fun y => Bank.eval (K0.deltaB y) (x' ∘ restEmb K0))
       then K0.scalar (fun _ => false) (fun _ => false) (x' ∘ yInEmb K0) (x' ∘ restEmb K0)
       else 0) *
      Relay.vacuum (Scratch K0) (x' ∘ scratchEmb K0) =
    ψ_out (x ∘ Sum.inl) * passTranscript K0 (x ∘ Sum.inr)
  rw [hx'_yFinal, hx'_yIn, hx'_rest, hx'_ta, hx'_tb, hx'_scr]
  dsimp only [passTranscript]
  ring

theorem pass_correct (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1]) (ψ : Ket W) :
    run (passAfter K0)
      (CliffordChain.execute [step0 K0, step1 K0 st2]
        (run (passBefore K0)
          (relabel (Equiv.refl (NewWire K0))
            (tensor ψ
              (run ((resSplit K0).prepare ++ (resSplit K0).finish.program)
                (basis fun _ : ResWire K0 => false)))))) =
    relabel (Equiv.refl (NewWire K0))
      (tensor
        (CliffordChain.execute [st0.toCliffordStep, st1.toCliffordStep, st2.toCliffordStep] ψ)
        (passTranscript K0)) := by
  have hprep :
      run ((resSplit K0).prepare ++ (resSplit K0).finish.program)
        (basis fun _ : ResWire K0 => false) =
      factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0) := by
    rw [run_append]
    exact (resSplit K0).prepared
  have hrefl (φ : Ket (NewWire K0)) : relabel (Equiv.refl (NewWire K0)) φ = φ := rfl
  rw [hprep, hrefl, hrefl, passAfter, run_append]
  simp only [execute_cons, execute_nil]
  have hstep1 :
      run (liftProgram (afterCancelEquiv K0) (afterCancel W (Transcript K0)))
        (CliffordChain.action (step1 K0 st2)
          (CliffordChain.action (step0 K0)
            (run (passBefore K0)
              (tensor ψ (factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0)))))) =
      fun u =>
        CliffordChain.execute [st0.toCliffordStep, st1.toCliffordStep, st2.toCliffordStep] ψ
            (u ∘ yFinalEmb K0) *
          (if u ∘ targetAEmb K0 = (fun y => Bank.eval (K0.deltaA y) (u ∘ restEmb K0)) ∧
              u ∘ targetBEmb K0 = (fun y => Bank.eval (K0.deltaB y) (u ∘ restEmb K0))
           then K0.scalar (fun _ => false) (fun _ => false) (u ∘ yInEmb K0) (u ∘ restEmb K0)
           else 0) *
          Relay.vacuum (Scratch K0) (u ∘ scratchEmb K0) := by
    funext u
    simpa [List.map_cons, List.map_nil] using
      step1_afterCancel_eval K0 st0 st1 st2 hst2_bdy hK0_steps ψ u
  rw [hstep1]
  exact swapY0YFinal_tensor K0 _

/-! ### 3.5 Top-level 3-to-2 collapse assembler (`collapse32Core`) and size bounds -/

/-- Assemble the budget-23 3-to-2 terminal collapse `[st0, st1, st2] → [st''0, st''1]`
from any `BlockKernel W` for `[st0, st1]` and weighted degree certificate `wt`. -/
def collapse32Core (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = [])
    (hK0_steps : K0.steps = [st0, st1])
    (wt : W → ℕ)
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    Collapse32Result W st0 st1 st2 :=
  let rs := resSplit K0
  let nextReg : Register := ⟨NewWire K0, inferInstance, inferInstance⟩
  let p : Paper.Composition.Pass
      (CliffordChain.banks ⟨W, inferInstance, inferInstance⟩
        [st0.toCliffordStep, st1.toCliffordStep, st2.toCliffordStep])
      (CliffordChain.banks nextReg [step0 K0, step1 K0 st2]) :=
    { resource := ⟨ResWire K0, inferInstance, inferInstance⟩
      layout := Equiv.refl (NewWire K0)
      prep := rs.prepare ++ rs.finish.program
      before := passBefore K0
      after := passAfter K0
      transcript := passTranscript K0
      correct := pass_correct K0 st0 st1 st2 hst2_bdy hK0_steps
      unprep := rs.startCleanup.program ++ rs.cleanup
      restores := by
        rw [run_append, run_append]
        change run rs.cleanup (run rs.startCleanup.program
          (run rs.finish.program (run rs.prepare (Relay.vacuum (ResWire K0))))) =
          Relay.vacuum (ResWire K0)
        rw [rs.prepared, rs.restored] }
  have hprep :
      run p.prep (Relay.vacuum p.resource.Wire) =
      factory23CubicKet K0.catArity (cPreTot K0) (swLifted K0) := by
    change run (rs.prepare ++ rs.finish.program) (Relay.vacuum (ResWire K0)) = _
    rw [run_append]
    exact rs.prepared
  let fac : FactorySplit (run p.prep (Relay.vacuum p.resource.Wire)) 23 true :=
    Eq.mpr (congrArg (fun s => FactorySplit s 23 true) hprep) rs
  { nextReg := nextReg
    st''0 := step0 K0
    st''1 := step1 K0 st2
    pass := p
    cliff := ⟨isClifford_to_cliffordProgram (passBefore_clifford K0),
      isClifford_to_cliffordProgram (passAfter_clifford K0)⟩
    factory := fac
    ent := by
      have heq := factory_eq_mpr_prepare hprep rs
      change EntranceClocks 23 (Eq.mpr (congrArg (fun s => FactorySplit s 23 true) hprep) rs).prepare
      rw [heq]
      exact factorySplit23_with_cubic_entrance (fac23 K0) (cPreTot K0)
        (cPreTot_clifford K0) (swLifted K0) (swLifted_deg K0)
    deg0 := step0_deg K0
    deg1 := step1_deg K0 st2 hwt_deltaA hwt_pos hwt_st2
    bdy1_nil := rfl }

/-- Explicit wire-count upper bound on `NewWire K0`. -/
theorem card_newWire_le :
    Fintype.card (NewWire K0) ≤
      Fintype.card W + Fintype.card (ParallelChoi K0.catArity) +
        threeLevelWidthConstant * Fintype.card K0.CatIdx +
        Fintype.card K0.Aux + 2 * Fintype.card W + 784 * K0.sw.length := by
  change Fintype.card (W ⊕ ResWire K0) ≤ _
  rw [Fintype.card_sum]
  have hwid := factorySplit23_with_cubic_width (fac23 K0) (swLifted K0) (swLifted_deg K0)
  have haux : Fintype.card (AllAux K0) = Fintype.card K0.Aux + 2 * Fintype.card W := by
    unfold AllAux
    rw [Fintype.card_sum, Fintype.card_sum, two_mul]
  rw [haux, swLifted_length K0] at hwid
  change Fintype.card W + Fintype.card (Factory23CubicWire K0.catArity (AllAux K0) (swLifted K0)) ≤ _
  omega

/-- Exact monomial count of `st''0`. -/
theorem step0_bank_length :
    (step0 K0).bank.length =
      (K0.bankPoly (restEmb K0) (yInEmb K0) (fun _ => []) (fun _ => [])).length := rfl

/-- Explicit monomial-count upper bound on `termWrite K0`. -/
theorem termWrite_length_le {L_d : ℕ}
    (hL : ∀ y : W, (K0.deltaA y).length ≤ L_d ∧ (K0.deltaB y).length ≤ L_d) :
    (termWrite K0).length ≤ 2 * Fintype.card W * L_d := by
  unfold termWrite
  rw [length_polyMap]
  have h := length_polyTermWrite (a := K0.deltaA) (b := K0.deltaB) (La := L_d) (Lb := L_d)
    (fun y => (hL y).1) (fun y => (hL y).2)
  calc (polyTermWrite K0.deltaA K0.deltaB).length
      ≤ Fintype.card W * (L_d + L_d) := h
    _ = 2 * Fintype.card W * L_d := by ring

/-- Explicit monomial-count upper bound on `step1 K0 st2` for any degree `D` of `st2.bank`. -/
theorem step1_bank_length_le_of_deg (st2 : RichStep W) {D L_d : ℕ}
    (hdeg : Bank.degreeLE st2.bank D)
    (hL : ∀ y : W, (K0.deltaA y).length ≤ L_d ∧ (K0.deltaB y).length ≤ L_d) :
    (step1 K0 st2).bank.length ≤
      st2.bank.length * (L_d + 2) ^ D + 2 * Fintype.card W * L_d := by
  change (st2Subst K0 st2 ++ termWrite K0).length ≤ _
  rw [List.length_append]
  have hsub : ∀ x : W, (substMap K0 x).length ≤ L_d + 1 := by
    intro x
    rw [length_substMap K0 x]
    have hA := (hL x).1
    omega
  have h1 : (st2Subst K0 st2).length ≤ st2.bank.length * (L_d + 2) ^ D := by
    have h := length_polySubst (sub := substMap K0) (p := st2.bank) (D := D) (L := L_d + 1)
      hsub hdeg
    simpa [st2Subst, Nat.add_assoc] using h
  exact Nat.add_le_add h1 (termWrite_length_le K0 hL)

/-- Explicit monomial-count upper bound on `step1 K0 st2` when `Bank.degreeLE st2.bank 5`. -/
theorem step1_bank_length_le (st2 : RichStep W) {L_d : ℕ}
    (hdeg : Bank.degreeLE st2.bank 5)
    (hL : ∀ y : W, (K0.deltaA y).length ≤ L_d ∧ (K0.deltaB y).length ≤ L_d) :
    (step1 K0 st2).bank.length ≤
      st2.bank.length * (L_d + 2) ^ 5 + 2 * Fintype.card W * L_d :=
  step1_bank_length_le_of_deg K0 st2 hdeg hL

/-- Wire-count upper bound projected directly onto `collapse32Core`. -/
theorem collapse32Core_card_wire_le (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1])
    (wt : W → ℕ)
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    Fintype.card
      (collapse32Core K0 st0 st1 st2 hst2_bdy hK0_steps wt hwt_deltaA hwt_pos hwt_st2).nextReg.Wire ≤
      Fintype.card W + Fintype.card (ParallelChoi K0.catArity) +
        threeLevelWidthConstant * Fintype.card K0.CatIdx +
        Fintype.card K0.Aux + 2 * Fintype.card W + 784 * K0.sw.length :=
  card_newWire_le K0

/-- Exact `st''0.bank.length` projected directly onto `collapse32Core`. -/
theorem collapse32Core_st''0_bank_length (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1])
    (wt : W → ℕ)
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9) :
    (collapse32Core K0 st0 st1 st2 hst2_bdy hK0_steps wt hwt_deltaA hwt_pos hwt_st2).st''0.bank.length =
      (K0.bankPoly (restEmb K0) (yInEmb K0) (fun _ => []) (fun _ => [])).length := rfl

/-- Explicit `st''1.bank.length` bound projected directly onto `collapse32Core`. -/
theorem collapse32Core_st''1_bank_length_le (st0 st1 st2 : RichStep W)
    (hst2_bdy : st2.boundary = []) (hK0_steps : K0.steps = [st0, st1])
    (wt : W → ℕ)
    (hwt_deltaA : ∀ x : W, Bank.degreeLE (K0.deltaA x) (wt x))
    (hwt_pos : ∀ x : W, 1 ≤ wt x)
    (hwt_st2 : ∀ m ∈ st2.bank, (m.map wt).sum ≤ 9)
    {L_d : ℕ} (hdeg : Bank.degreeLE st2.bank 5)
    (hL : ∀ y : W, (K0.deltaA y).length ≤ L_d ∧ (K0.deltaB y).length ≤ L_d) :
    (collapse32Core K0 st0 st1 st2 hst2_bdy hK0_steps wt hwt_deltaA hwt_pos hwt_st2).st''1.bank.length ≤
      st2.bank.length * (L_d + 2) ^ 5 + 2 * Fintype.card W * L_d :=
  step1_bank_length_le K0 st2 hdeg hL

end Collapse32

end
end DepthReduction.Efficient.TrackC2.Collapse32Core
