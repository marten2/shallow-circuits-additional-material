module

public import DepthReduction.Efficient.SingleBlockKernel
public import DepthReduction.Efficient.UnswitchedPassCore

/-! # Adapter from `SingleBlockKernel` into `UnswitchedPassCore.BlockKernel`

Factors `SingleKernel.singleBefore` and `SingleKernel.singleBoundaryCore` onto
`SingleRest S` (leaving the output register `Y` untouched), adapts `S.singleBankPoly`,
`S.singleDeltaA`, and `S.singleDeltaB` onto `SingleRest S`, packages the result as
`singleBlockKernel S : PassCore.BlockKernel Y`, and exports `FixedOn`, weighted-degree,
cardinality, and monomial-length bounds. -/

@[expose] public section

namespace DepthReduction.Efficient.TrackC2.SingleAdapter

open Circuit NativeBank
open GeneralClifford (IsClifford)
open CubicStage (clifford_append clifford_parallel)
open Catalyst Encoding SignResource
open Pairing.RoundLayout (ChoiBits ParallelChoi parallelChoiState)
open Efficient.PolyAlg (polyConst eval_polyConst polyMap eval_polyMap degree_polyMap length_polyMap)
open Efficient.CliffordLink (PauliTable pauliXZ lin allHLayer allHLayer_clifford
  bellMeasure bellMeasure_clifford)
open Efficient.FamilyCirc (familyProgram familyProgram_clifford familyProgram_pauliTable
  liftProgram liftProgram_clifford liftProgram_run_slice
  FixedOn nil_fixedOn parallel_fixedOn_inl parallel_fixedOn_inr familyProgram_pauliTable_fixedOn)
open Efficient.TrackC2.SingleKernel
open Efficient.TrackC2.PassCore

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

/-! ## 0. Small local circuit slicing helpers -/

section Helpers

private theorem scatter_clifford {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (src : B → Option A) :
    IsClifford [Scatter.layer src] := by
  intro l hl g hg i bad
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases bad

private theorem parallel_nil_append {A B : Type} [DecidableEq A] [DecidableEq B]
    (p q : Program A) :
    parallel (p ++ q) ([] : Program B) = parallel p ([] : Program B) ++ parallel q ([] : Program B) := by
  have pad (z : Program A) :
      parallel z ([] : Program B) = z.map (parallelLayer · (idle : Layer B)) := by
    cases z <;> rfl
  simp only [pad, List.map_append]

private theorem parallel_split_run {A B : Type} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] (p : Program A) (q : Program B) (ψ : Ket (A ⊕ B)) :
    run (parallel p q) ψ =
      run (parallel p ([] : Program B)) (run (parallel ([] : Program A) q) ψ) := by
  have split : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext v
    have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    simp [Finset.sum_apply, tensor, basis, Spectator.slice, mul_ite, hrec]
  conv_lhs => rw [← linearRun_apply, split, map_sum]
  conv_rhs => rw [← linearRun_apply, ← linearRun_apply, split, map_sum, map_sum]
  simp only [linearRun_apply, parallel_run, run_nil]

private theorem run_parallel_left_eval {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (p : Program A) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel p ([] : Program B)) ψ x =
      run p (Spectator.slice ψ (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_slice p ψ (x ∘ Sum.inr)) (x ∘ Sum.inl)

private theorem run_parallel_right_eval {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A]
    (q : Program B) (ψ : Ket (A ⊕ B)) (x : A ⊕ B → Bool) :
    run (parallel ([] : Program A) q) ψ x =
      run q (Spectator.rightSlice ψ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have hrec : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  rw [← hrec]
  exact congrFun (Spectator.parallel_right_slice q ψ (x ∘ Sum.inl)) (x ∘ Sum.inr)

end Helpers

/-! ## 1. Factoring `singleBefore` onto `Y ⊕ SingleRest S` -/

section BeforeRest

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Combined equivalence `(Y ⊕ SingleRest S) ⊕ Y ≃ Y ⊕ S.SingleCore`. -/
def singleFullEquiv : (Y ⊕ SingleRest S) ⊕ Y ≃ Y ⊕ S.SingleCore :=
  (Equiv.sumAssoc Y (SingleRest S) Y).trans
    (Equiv.sumCongr (Equiv.refl Y) (singleCoreSplit S))

/-- Scatter map on `Y ⊕ SingleRest S` copying `Y[S.var0 i r]` into catalyst port `PortIn i r`. -/
def singleScatterRestSrc : SingleRest S → Option Y
  | .inl ⟨i, .inl (.inl r)⟩ => some (S.var0 i r)
  | _ => none

/-- `PortOut` Hadamard layer on `Y ⊕ SingleRest S`. -/
def singlePortOutHRest : Program (Y ⊕ SingleRest S) :=
  parallel ([] : Program Y) (parallel (singlePortOutHCat S) ([] : Program (Y ⊕ Y)))

/-- Equivalence isolating `(Y_in ⊕ InPort)` inside `Y ⊕ SingleRest S`. -/
def singleBellRestEquiv :
    (Y ⊕ Y) ⊕ (ParallelChoi S.arity0 ⊕ Y) ≃ Y ⊕ SingleRest S where
  toFun
    | .inl (.inl y) => .inl y
    | .inl (.inr y) => .inr (.inr (.inl y))
    | .inr (.inl c) => .inr (.inl c)
    | .inr (.inr y) => .inr (.inr (.inr y))
  invFun
    | .inl y => .inl (.inl y)
    | .inr (.inl c) => .inr (.inl c)
    | .inr (.inr (.inl y)) => .inl (.inr y)
    | .inr (.inr (.inr y)) => .inr (.inr y)
  left_inv := by rintro ((y | y) | (c | y)) <;> rfl
  right_inv := by rintro (y | (c | (y | y))) <;> rfl

/-- Bell measurement on `(Y_in, InPort)` lifted into `Y ⊕ SingleRest S`. -/
def singleBellMeasureRest : Program (Y ⊕ SingleRest S) :=
  liftProgram (singleBellRestEquiv S) (bellMeasure Y)

/-- Factored before-Clifford on `Y ⊕ SingleRest S` (leaving `embSInPost` untouched). -/
def singleBeforeRest : Program (Y ⊕ SingleRest S) :=
  [Scatter.layer (singleScatterRestSrc S)] ++ singlePortOutHRest S ++ singleBellMeasureRest S

theorem singleBeforeRest_clifford : IsClifford (singleBeforeRest S) := by
  have h1 : IsClifford [Scatter.layer (singleScatterRestSrc S)] := scatter_clifford _
  have h2 : IsClifford (singlePortOutHRest S) :=
    clifford_parallel _ _ (by simp [IsClifford])
      (clifford_parallel _ _
        (familyProgram_clifford _ _ fun i => sitePortOutH_clifford (S.k0 i))
        (by simp [IsClifford]))
  have h3 : IsClifford (singleBellMeasureRest S) :=
    liftProgram_clifford _ bellMeasure_clifford
  exact clifford_append (clifford_append h1 h2) h3

private theorem singleScatterRest_eq (φ : Ket (Y ⊕ S.SingleCore)) :
    run (parallel [Scatter.layer (singleScatterRestSrc S)] ([] : Program Y))
        (relabel (singleFullEquiv S).symm φ) =
      relabel (singleFullEquiv S).symm (run [Scatter.layer (singleScatterSrc S)] φ) := by
  funext u
  rw [run_parallel_left_eval, run_singleton, Scatter.layer_act]
  change φ (Sum.elim (Scatter.copyWord (singleScatterRestSrc S) (u ∘ Sum.inl)) (u ∘ Sum.inr) ∘
      (singleFullEquiv S).symm) =
    run [Scatter.layer (singleScatterSrc S)] φ (u ∘ (singleFullEquiv S).symm)
  rw [run_singleton, Scatter.layer_act]
  apply congrArg φ
  funext z
  rcases z with y | (⟨i, (r | r) | ⟨m, p⟩⟩ | (y | (y | y)))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [singleScatterSrc, Scatter.copyWord, singleFullEquiv, singleCoreSplit]

private theorem singlePortOutHRest_eq (φ : Ket (Y ⊕ S.SingleCore)) :
    run (parallel (singlePortOutHRest S) ([] : Program Y))
        (relabel (singleFullEquiv S).symm φ) =
      relabel (singleFullEquiv S).symm (run (singlePortOutH S) φ) := by
  funext u
  unfold singlePortOutHRest singlePortOutH
  rw [run_parallel_left_eval, run_parallel_right_eval, run_parallel_left_eval]
  change run (singlePortOutHCat S) _ _ =
    run (parallel ([] : Program Y) (parallel (singlePortOutHCat S) ([] : Program (Y ⊕ (Y ⊕ Y)))))
      φ (u ∘ (singleFullEquiv S).symm)
  rw [run_parallel_right_eval, run_parallel_left_eval]
  congr 1
  funext cCat
  dsimp only [Spectator.slice, Spectator.rightSlice, relabel]
  apply congrArg φ
  funext z
  rcases z with y | (c | (y | (y | y))) <;> rfl

private theorem singleBellMeasureRest_eq (φ : Ket (Y ⊕ S.SingleCore)) :
    run (parallel (singleBellMeasureRest S) ([] : Program Y))
        (relabel (singleFullEquiv S).symm φ) =
      relabel (singleFullEquiv S).symm (run (singleBellMeasure S) φ) := by
  funext u
  unfold singleBellMeasureRest singleBellMeasure
  rw [run_parallel_left_eval, liftProgram_run_slice]
  change run (bellMeasure Y) _ _ =
    run (liftProgram (singleLinkCatEquiv S) (parallel (bellMeasure Y) ([] : Program (Y ⊕ Y))))
      φ (u ∘ (singleFullEquiv S).symm)
  rw [liftProgram_run_slice, run_parallel_left_eval]
  congr 1
  · funext ab
    dsimp only [Spectator.slice, relabel]
    apply congrArg φ
    funext z
    rcases z with y | (c | (y | (y | y))) <;> rfl
  · funext ab
    cases ab <;> rfl

/-- Exact intertwining between `singleBeforeRest S` on `(Y ⊕ SingleRest S) ⊕ Y` and
`singleBefore S` on `Y ⊕ S.SingleCore`. -/
theorem singleBeforeRest_eq (φ : Ket (Y ⊕ S.SingleCore)) :
    run (parallel (singleBeforeRest S) ([] : Program Y))
        (relabel (singleFullEquiv S).symm φ) =
      relabel (singleFullEquiv S).symm (run (singleBefore S) φ) := by
  unfold singleBeforeRest singleBefore
  rw [parallel_nil_append, parallel_nil_append, run_append, run_append, run_append, run_append,
    singleScatterRest_eq, singlePortOutHRest_eq, singleBellMeasureRest_eq]

/-- Tensor-input form of `singleBeforeRest_eq` matching `PassCore.BlockKernel.contract`. -/
theorem singleBeforeRest_tensor_eq (φ : Ket Y) (χ : Ket S.SingleCore) :
    run (parallel (singleBeforeRest S) ([] : Program Y))
        (relabel (Equiv.sumAssoc Y (SingleRest S) Y).symm
          (tensor φ (relabel (singleCoreSplit S).symm χ))) =
      relabel (Equiv.sumAssoc Y (SingleRest S) Y).symm
        (relabel (Equiv.sumCongr (Equiv.refl Y) (singleCoreSplit S).symm)
          (run (singleBefore S) (tensor φ χ))) := by
  have hinit :
      relabel (Equiv.sumAssoc Y (SingleRest S) Y).symm
          (tensor φ (relabel (singleCoreSplit S).symm χ)) =
        relabel (singleFullEquiv S).symm (tensor φ χ) := rfl
  rw [hinit, singleBeforeRest_eq]
  rfl

end BeforeRest

/-! ## 2. Factoring `singleBoundaryCore` onto `SingleRest S`, `PauliTable`, and `FixedOn` -/

section BoundaryRest

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Factored boundary Clifford on `SingleRest S`: `cKappa` on catalysts and `H` on `InPre`. -/
def singleBoundaryRest : Program (SingleRest S) :=
  parallel (singleBoundaryCat S) (parallel ([] : Program Y) [allHLayer Y])

theorem singleBoundaryRest_clifford : IsClifford (singleBoundaryRest S) :=
  clifford_parallel _ _
    (familyProgram_clifford _ _ fun i => siteCKappa_clifford (S.k0 i))
    (clifford_parallel _ _ (by simp [IsClifford]) allHLayer_clifford)

/-- Explicit `PauliTable` for `singleBoundaryRest S`. -/
def singleBoundaryRestTable : PauliTable (SingleRest S) (singleBoundaryRest S) :=
  (familyProgram_pauliTable (fun i : S.I0 => siteCKappaPauliTable (S.k0 i))).parallel
    ((PauliTable.nil Y).parallel (PauliTable.allH Y))

theorem singleBoundaryRestTable_fixedOn_portIn (i : S.I0) (r : Fin (S.k0 i + 1)) :
    FixedOn (singleBoundaryRestTable S) (.inl ⟨i, .inl (.inl r)⟩) :=
  parallel_fixedOn_inl
    (familyProgram_pauliTable_fixedOn (fun j : S.I0 => siteCKappaPauliTable (S.k0 j))
      (siteCKappaPauliTable_fixedOn_portIn (S.k0 i) r))

theorem singleBoundaryRestTable_fixedOn_portOut (i : S.I0) (r : Fin (S.k0 i + 1)) :
    FixedOn (singleBoundaryRestTable S) (.inl ⟨i, .inl (.inr r)⟩) :=
  parallel_fixedOn_inl
    (familyProgram_pauliTable_fixedOn (fun j : S.I0 => siteCKappaPauliTable (S.k0 j))
      (siteCKappaPauliTable_fixedOn_portOut (S.k0 i) r))

theorem singleBoundaryRestTable_fixedOn_inPort (y : Y) :
    FixedOn (singleBoundaryRestTable S) (.inr (.inl y)) :=
  parallel_fixedOn_inr (parallel_fixedOn_inl (nil_fixedOn Y y))

/-- Exact intertwining between `singleBoundaryRest S` on `(Y ⊕ SingleRest S) ⊕ Y` and
`singleBoundary S` on `Y ⊕ S.SingleCore`. -/
theorem singleBoundaryRest_eq (φ : Ket (Y ⊕ S.SingleCore)) :
    run (parallel (parallel ([] : Program Y) (singleBoundaryRest S)) ([] : Program Y))
        (relabel (singleFullEquiv S).symm φ) =
      relabel (singleFullEquiv S).symm (run (singleBoundary S) φ) := by
  funext u
  rw [run_parallel_left_eval, run_parallel_right_eval]
  unfold singleBoundaryRest
  rw [parallel_split_run (singleBoundaryCat S), run_parallel_left_eval (singleBoundaryCat S)]
  change run (singleBoundaryCat S) _ _ =
    run (singleBoundary S) φ (u ∘ (singleFullEquiv S).symm)
  unfold singleBoundary singleBoundaryCore
  rw [run_parallel_right_eval, parallel_split_run (singleBoundaryCat S) (singleBoundaryLink Y),
    run_parallel_left_eval (singleBoundaryCat S)]
  congr 1
  funext cCat
  dsimp only [Spectator.slice, Spectator.rightSlice]
  rw [run_parallel_right_eval, run_parallel_right_eval]
  unfold singleBoundaryLink
  rw [run_parallel_right_eval, run_parallel_right_eval, run_parallel_left_eval]
  congr 1
  funext ePre
  dsimp only [Spectator.slice, Spectator.rightSlice, relabel]
  apply congrArg φ
  funext z
  rcases z with y | (c | (y | (y | y))) <;> rfl

end BoundaryRest

/-! ## 3. Polynomial adapters (`bankPoly`, `deltaA`, `deltaB`) and `singleBlockKernel` -/

section Adapter

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Embed `S.SingleCore` into an ambient register `W_amb` given `rEmb : SingleRest S → W_amb`
and `yEmb : Y → W_amb` (the unused `embSInPost` wire maps via `yEmb`). -/
def coreToAmb {W_amb : Type} (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb) :
    S.SingleCore → W_amb :=
  fun c => Sum.elim rEmb yEmb ((singleCoreSplit S).symm c)

/-- Projection `S.SingleCore → SingleRest S` agreeing with `(singleCoreSplit S).symm` on
all `SingleRest S` wires (mapping the unused `embSInPost y` to `.inr (.inl y)`). -/
def coreToRest : S.SingleCore → SingleRest S
  | .inl c => .inl c
  | .inr (.inl y) => .inr (.inl y)
  | .inr (.inr (.inl y)) => .inr (.inr y)
  | .inr (.inr (.inr y)) => .inr (.inl y)

/-- Adapted Singleton Block sign bank taking embeddings of `SingleRest S` and `Y`. -/
def singleBankPolyRest {W_amb : Type} (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) : Bank.Poly W_amb :=
  S.singleBankPoly (coreToAmb S rEmb yEmb) yEmb aIn bIn

/-- Adapted outgoing local `X`-frame delta on `SingleRest S`. -/
def singleDeltaARest (y : Y) : Bank.Poly (SingleRest S) :=
  polyMap (coreToRest S) (S.singleDeltaA y)

/-- Adapted outgoing local `Z`-frame delta on `SingleRest S`. -/
def singleDeltaBRest (y : Y) : Bank.Poly (SingleRest S) :=
  polyMap (coreToRest S) (S.singleDeltaB y)

theorem singleBankPolyRest_eval_eq {W_amb : Type}
    (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb)
    (aInPoly bInPoly : Y → Bank.Poly W_amb) (aIn bIn : Y → Bool) (u : W_amb → Bool)
    (ha : ∀ y, Bank.eval (aInPoly y) u = aIn y)
    (hb : ∀ y, Bank.eval (bInPoly y) u = bIn y) :
    Bank.eval (singleBankPolyRest S rEmb yEmb aInPoly bInPoly) u =
      Bank.eval (singleBankPolyRest S Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (Sum.elim (u ∘ yEmb) (u ∘ rEmb)) := by
  unfold singleBankPolyRest
  rw [eval_singleBankPoly_eq S (coreToAmb S rEmb yEmb) yEmb aInPoly bInPoly aIn bIn u ha hb,
    eval_singleBankPoly_eq S (coreToAmb S Sum.inr Sum.inl) Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)) aIn bIn
      (Sum.elim (u ∘ yEmb) (u ∘ rEmb))
      (fun y => eval_polyConst (aIn y) _) (fun y => eval_polyConst (bIn y) _)]
  apply eval_singleBankPoly_indep S Sum.inr Sum.inl
    (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
  · intro r
    simp only [Sum.elim_inr, Function.comp_apply, coreToAmb, Equiv.symm_apply_apply, Sum.elim_inl]
  · intro y
    simp only [Sum.elim_inl, Function.comp_apply]
  · intro y; simp [eval_polyConst]
  · intro y; simp [eval_polyConst]

private theorem singleBankPolyRest_eval_core (aIn bIn : Y → Bool)
    (u : (Y ⊕ SingleRest S) ⊕ Y → Bool) :
    Bank.eval (singleBankPolyRest S Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))) (u ∘ Sum.inl) =
      Bank.eval (S.singleBankPoly Sum.inr Sum.inl
        (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)))
        (u ∘ (singleFullEquiv S).symm) := by
  unfold singleBankPolyRest
  rw [eval_singleBankPoly_eq S (coreToAmb S Sum.inr Sum.inl) Sum.inl
    (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y)) aIn bIn (u ∘ Sum.inl)
    (fun y => eval_polyConst (aIn y) _) (fun y => eval_polyConst (bIn y) _)]
  apply eval_singleBankPoly_indep S Sum.inr Sum.inl
    (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
  · intro r
    simp only [Sum.elim_inr, Function.comp_apply, coreToAmb, Equiv.symm_apply_apply]
    rcases r with c | (y | y) <;> rfl
  · intro y
    rfl
  · intro y; simp [eval_polyConst]
  · intro y; simp [eval_polyConst]

theorem singleBankPolyRest_deg_le_six {W_amb : Type}
    (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hA : ∀ y, Bank.degreeLE (aIn y) 4) (hB : ∀ y, Bank.degreeLE (bIn y) 4) :
    Bank.degreeLE (singleBankPolyRest S rEmb yEmb aIn bIn) 6 :=
  S.singleBankPoly_degree_le_six (coreToAmb S rEmb yEmb) yEmb hA hB

theorem singleBankPolyRest_deg_le_three {W_amb : Type}
    (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hA : ∀ y, Bank.degreeLE (aIn y) 0) (hB : ∀ y, Bank.degreeLE (bIn y) 0) :
    Bank.degreeLE (singleBankPolyRest S rEmb yEmb aIn bIn) 3 :=
  S.singleBankPoly_degree_le_three (coreToAmb S rEmb yEmb) yEmb hA hB

theorem singleBankPolyRest_deg {W_amb : Type}
    (rEmb : SingleRest S → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb)
    (hA : ∀ y, Bank.degreeLE (aIn y) 4) (hB : ∀ y, Bank.degreeLE (bIn y) 4) :
    Bank.degreeLE (singleBankPolyRest S rEmb yEmb aIn bIn) 8 :=
  Bank.degree_mono (singleBankPolyRest_deg_le_six S rEmb yEmb aIn bIn hA hB) (by decide)

theorem eval_singleDeltaARest (r : SingleRest S → Bool) (y_out : Y → Bool) (y : Y) :
    Bank.eval (singleDeltaARest S y) r =
      Bank.eval (S.singleDeltaA y) (Sum.elim r y_out ∘ (singleCoreSplit S).symm) := by
  unfold singleDeltaARest
  rw [eval_polyMap]
  apply eval_singleDeltaA_indep S
  intro q
  rcases q with c | (z | z) <;> rfl

theorem eval_singleDeltaBRest (r : SingleRest S → Bool) (y_out : Y → Bool) (y : Y) :
    Bank.eval (singleDeltaBRest S y) r =
      Bank.eval (S.singleDeltaB y) (Sum.elim r y_out ∘ (singleCoreSplit S).symm) := by
  unfold singleDeltaBRest
  rw [eval_polyMap]
  apply eval_singleDeltaB_indep S
  intro q
  rcases q with c | (z | z) <;> rfl

theorem singleDeltaARest_deg_le_two (y : Y) : Bank.degreeLE (singleDeltaARest S y) 2 :=
  degree_polyMap (coreToRest S) (S.singleDeltaA_degree y)

theorem singleDeltaBRest_deg_le_two (y : Y) : Bank.degreeLE (singleDeltaBRest S y) 2 :=
  degree_polyMap (coreToRest S) (S.singleDeltaB_degree y)

theorem singleDeltaARest_deg (y : Y) : Bank.degreeLE (singleDeltaARest S y) 4 :=
  Bank.degree_mono (singleDeltaARest_deg_le_two S y) (by decide)

theorem singleDeltaBRest_deg (y : Y) : Bank.degreeLE (singleDeltaBRest S y) 4 :=
  Bank.degree_mono (singleDeltaBRest_deg_le_two S y) (by decide)

/-- Adapt any `S : TrackC2.SingleBlock Y` into an `UnswitchedPassCore.BlockKernel Y`. -/
def singleBlockKernel : BlockKernel Y where
  steps := [S.st0]
  CatIdx := S.I0
  catArity := S.arity0
  catArity_le := S.arity0_le
  Aux := Y ⊕ (Y ⊕ Y)
  Rest := SingleRest S
  coreSplit := singleCoreSplit S
  cPre := singleCPre S
  cPre_clifford := singleCPre_clifford S
  sw := []
  sw_deg := by simp [Bank.degreeLE]
  beforeRest := singleBeforeRest S
  beforeRest_clifford := singleBeforeRest_clifford S
  boundaryRest := singleBoundaryRest S
  boundaryRest_clifford := singleBoundaryRest_clifford S
  boundaryRestTable := singleBoundaryRestTable S
  bankPoly := fun rEmb yEmb aIn bIn => singleBankPolyRest S rEmb yEmb aIn bIn
  bankPoly_eval_eq := fun rEmb yEmb aInPoly bInPoly aIn bIn u ha hb =>
    singleBankPolyRest_eval_eq S rEmb yEmb aInPoly bInPoly aIn bIn u ha hb
  bankPoly_deg := fun rEmb yEmb aInPoly bInPoly hA hB =>
    singleBankPolyRest_deg S rEmb yEmb aInPoly bInPoly hA hB
  N := S.singleN
  P := S.singleP
  deltaA := singleDeltaARest S
  deltaB := singleDeltaBRest S
  deltaA_deg := singleDeltaARest_deg S
  deltaB_deg := singleDeltaBRest_deg S
  scalar := singleScalar S
  contract := by
    intro ψ aIn bIn β₀ r y_out
    dsimp only
    let bankCore := S.singleBankPoly Sum.inr Sum.inl
      (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))
    have hsw : NativeBank.action ([] : Bank.Poly S.SingleCore) (singlePrepKet S) =
        singlePrepKet S := by
      funext x; simp [NativeBank.action, Bank.eval, Slots.phase]
    have hinit :
        relabel (Equiv.sumAssoc Y (SingleRest S) Y).symm
            (tensor (pauliXZ aIn bIn ψ)
              (relabel (singleCoreSplit S).symm
                (NativeBank.action ([] : Bank.Poly S.SingleCore)
                  (run (singleCPre S)
                    (tensor (parallelChoiState S.arity0) (Relay.vacuum (Y ⊕ (Y ⊕ Y)))))))) =
          relabel (singleFullEquiv S).symm (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S)) := by
      change relabel (Equiv.sumAssoc Y (SingleRest S) Y).symm
          (tensor (pauliXZ aIn bIn ψ)
            (relabel (singleCoreSplit S).symm
              (NativeBank.action ([] : Bank.Poly S.SingleCore) (singlePrepKet S)))) = _
      rw [hsw]
      rfl
    rw [hinit, singleBeforeRest_eq]
    have hbank :
        (fun u : (Y ⊕ SingleRest S) ⊕ Y → Bool =>
            Slots.phase (Bank.eval (singleBankPolyRest S Sum.inr Sum.inl
              (fun y => polyConst (aIn y)) (fun y => polyConst (bIn y))) (u ∘ Sum.inl)) *
              relabel (singleFullEquiv S).symm
                (run (singleBefore S) (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S))) u) =
          relabel (singleFullEquiv S).symm
            (NativeBank.action bankCore
              (run (singleBefore S) (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S)))) := by
      funext u
      simp only [relabel, NativeBank.action]
      rw [singleBankPolyRest_eval_core S aIn bIn u]
    rw [hbank, singleBoundaryRest_eq]
    let c : S.SingleCore → Bool := Sum.elim r y_out ∘ (singleCoreSplit S).symm
    have hpt : (Sum.elim (Sum.elim β₀ r) y_out) ∘ (singleFullEquiv S).symm = Sum.elim β₀ c := by
      funext z
      rcases z with y | (cat | (y | (y | y))) <;> rfl
    change run (singleBoundary S)
        (NativeBank.action bankCore
          (run (singleBefore S) (tensor (pauliXZ aIn bIn ψ) (singlePrepKet S))))
        ((Sum.elim (Sum.elim β₀ r) y_out) ∘ (singleFullEquiv S).symm) = _
    rw [hpt, singleBlock_contract S ψ aIn bIn β₀ r y_out]
    have hA_eq :
        (fun y => xor (lin S.singleN aIn y) (Bank.eval (S.singleDeltaA y) c)) =
          (fun y => xor (lin S.singleN aIn y) (Bank.eval (singleDeltaARest S y) r)) := by
      funext y; rw [eval_singleDeltaARest S r y_out y]
    have hB_eq :
        (fun y => xor (lin S.singleP aIn y) (Bank.eval (S.singleDeltaB y) c)) =
          (fun y => xor (lin S.singleP aIn y) (Bank.eval (singleDeltaBRest S y) r)) := by
      funext y; rw [eval_singleDeltaBRest S r y_out y]
    rw [hA_eq, hB_eq]
    rfl

end Adapter

/-! ## 4. Weighted-degree, cardinality, and polynomial length bounds -/

section Bounds

variable {Y : Type} [Fintype Y] [DecidableEq Y] (S : SingleBlock Y)

/-- Weighted-degree bound for `(singleBlockKernel S).deltaA` under any wire weight `wt`. -/
theorem singleKernel_deltaA_weighted (wt : (singleBlockKernel S).Rest → ℕ) {wPort wAct : ℕ}
    (hport : ∀ z : Y, wt (.inr (.inl z)) ≤ wPort)
    (hcat : ∀ i row u, wt (.inl ⟨i, .inr (row, posOfFin u)⟩) ≤ wAct)
    (hpre : ∀ z : Y, wt (.inr (.inr z)) ≤ wAct) (y : Y)
    {m : List (singleBlockKernel S).Rest} (hm : m ∈ (singleBlockKernel S).deltaA y) :
    (m.map wt).sum ≤ max wPort (2 * wAct) := by
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  rw [List.map_map]
  exact S.singleDeltaA_weighted (wt ∘ coreToRest S) hport hcat hpre y hm₀

/-- Weighted-degree bound for `(singleBlockKernel S).deltaB` under any wire weight `wt`. -/
theorem singleKernel_deltaB_weighted (wt : (singleBlockKernel S).Rest → ℕ) {wPort wAct : ℕ}
    (hport : ∀ z : Y, wt (.inr (.inl z)) ≤ wPort)
    (hcat : ∀ i row u, wt (.inl ⟨i, .inr (row, posOfFin u)⟩) ≤ wAct)
    (hpre : ∀ z : Y, wt (.inr (.inr z)) ≤ wAct) (y : Y)
    {m : List (singleBlockKernel S).Rest} (hm : m ∈ (singleBlockKernel S).deltaB y) :
    (m.map wt).sum ≤ max wPort (2 * wAct) := by
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  rw [List.map_map]
  exact S.singleDeltaB_weighted (wt ∘ coreToRest S) hport hcat hpre y hm₀

/-- Weighted-degree bound for `(singleBlockKernel S).deltaA` stated directly in terms of
`FixedOn (singleBlockKernel S).boundaryRestTable`. -/
theorem singleKernel_deltaA_weighted_of_fixedOn (wt : (singleBlockKernel S).Rest → ℕ)
    {wFix wAct : ℕ}
    (hfix : ∀ w, FixedOn (singleBlockKernel S).boundaryRestTable w → wt w ≤ wFix)
    (hact : ∀ w, wt w ≤ wAct) (y : Y)
    {m : List (singleBlockKernel S).Rest} (hm : m ∈ (singleBlockKernel S).deltaA y) :
    (m.map wt).sum ≤ max wFix (2 * wAct) :=
  singleKernel_deltaA_weighted S wt
    (fun z => hfix _ (singleBoundaryRestTable_fixedOn_inPort S z))
    (fun _ _ _ => hact _)
    (fun _ => hact _) y hm

/-- Weighted-degree bound for `(singleBlockKernel S).deltaB` stated directly in terms of
`FixedOn (singleBlockKernel S).boundaryRestTable`. -/
theorem singleKernel_deltaB_weighted_of_fixedOn (wt : (singleBlockKernel S).Rest → ℕ)
    {wFix wAct : ℕ}
    (hfix : ∀ w, FixedOn (singleBlockKernel S).boundaryRestTable w → wt w ≤ wFix)
    (hact : ∀ w, wt w ≤ wAct) (y : Y)
    {m : List (singleBlockKernel S).Rest} (hm : m ∈ (singleBlockKernel S).deltaB y) :
    (m.map wt).sum ≤ max wFix (2 * wAct) :=
  singleKernel_deltaB_weighted S wt
    (fun z => hfix _ (singleBoundaryRestTable_fixedOn_inPort S z))
    (fun _ _ _ => hact _)
    (fun _ => hact _) y hm

theorem singleBlockKernel_card_catIdx :
    Fintype.card (singleBlockKernel S).CatIdx ≤ S.st0.bank.length := by
  change Fintype.card (Fin S.p0.length) ≤ S.st0.bank.length
  rw [Fintype.card_fin]
  exact S.p0_length_le

theorem singleBlockKernel_card_aux :
    Fintype.card (singleBlockKernel S).Aux = 3 * Fintype.card Y := by
  change Fintype.card (Y ⊕ (Y ⊕ Y)) = 3 * Fintype.card Y
  simp only [Fintype.card_sum]
  ring

private theorem card_choiBits_succ_le_tight {k : ℕ} (hk : k ≤ 7) :
    Fintype.card (ChoiBits (k + 1)) ≤ 65552 := by
  change Fintype.card ((Fin (k + 1) ⊕ Fin (k + 1)) ⊕ (SignResource.Rows k × ZMod (2 ^ (k + 1)))) ≤ 65552
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card]
  have h1 : Fintype.card (SignResource.Rows k) ≤ 256 := TrackC2.card_rows_le_256 hk
  have h2 : 2 ^ (k + 1) ≤ 256 := TrackC2.two_pow_succ_le_256 hk
  have hmul : Fintype.card (SignResource.Rows k) * 2 ^ (k + 1) ≤ 256 * 256 :=
    Nat.mul_le_mul h1 h2
  omega

theorem singleBlockKernel_card_parallelChoi :
    Fintype.card (ParallelChoi (singleBlockKernel S).catArity) ≤ 65552 * S.st0.bank.length := by
  change Fintype.card ((i : S.I0) × ChoiBits (S.arity0 i)) ≤ 65552 * S.st0.bank.length
  rw [Fintype.card_sigma]
  calc ∑ i : S.I0, Fintype.card (ChoiBits (S.arity0 i))
      ≤ ∑ _i : S.I0, 65552 :=
        Finset.sum_le_sum fun i _ => card_choiBits_succ_le_tight (S.k0_le i)
    _ = S.p0.length * 65552 := by simp [SingleBlock.I0]
    _ = 65552 * S.p0.length := Nat.mul_comm _ _
    _ ≤ 65552 * S.st0.bank.length := Nat.mul_le_mul_left 65552 S.p0_length_le

theorem singleBlockKernel_card_rest :
    Fintype.card (singleBlockKernel S).Rest ≤ 65552 * S.st0.bank.length + 2 * Fintype.card Y := by
  change Fintype.card (ParallelChoi (singleBlockKernel S).catArity ⊕ (Y ⊕ Y)) ≤ _
  simp only [Fintype.card_sum]
  have hC := singleBlockKernel_card_parallelChoi S
  omega

theorem singleBlockKernel_sw_length :
    (singleBlockKernel S).sw.length = 0 := rfl

theorem singleBlockKernel_bankPoly_length {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (singleBlockKernel S).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (hB : ∀ y, (bIn y).length ≤ L_in) :
    ((singleBlockKernel S).bankPoly rEmb yEmb aIn bIn).length ≤
      2 ^ 19 * S.p0.length * (1 + L_in) +
        Fintype.card Y * (L_in + 1 + 8 * S.p0.length) :=
  S.singleBankPoly_length (coreToAmb S rEmb yEmb) yEmb hA hB

theorem singleBlockKernel_bankPoly_length_of_bank {W_amb : Type} [DecidableEq W_amb]
    (rEmb : (singleBlockKernel S).Rest → W_amb) (yEmb : Y → W_amb)
    (aIn bIn : Y → Bank.Poly W_amb) {L_in : ℕ}
    (hA : ∀ y, (aIn y).length ≤ L_in) (hB : ∀ y, (bIn y).length ≤ L_in) :
    ((singleBlockKernel S).bankPoly rEmb yEmb aIn bIn).length ≤
      2 ^ 19 * S.st0.bank.length * (1 + L_in) +
        Fintype.card Y * (L_in + 1 + 8 * S.st0.bank.length) := by
  have h1 := singleBlockKernel_bankPoly_length S rEmb yEmb aIn bIn hA hB
  have hp := S.p0_length_le
  exact h1.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hp) _)))

theorem singleBlockKernel_deltaA_length (y : Y) :
    ((singleBlockKernel S).deltaA y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by
  change (polyMap (coreToRest S) (S.singleDeltaA y)).length ≤ _
  rw [length_polyMap]
  exact S.singleDeltaA_length y

theorem singleBlockKernel_deltaB_length (y : Y) :
    ((singleBlockKernel S).deltaB y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.p0.length) := by
  change (polyMap (coreToRest S) (S.singleDeltaB y)).length ≤ _
  rw [length_polyMap]
  exact S.singleDeltaB_length y

theorem singleBlockKernel_deltaA_length_of_bank (y : Y) :
    ((singleBlockKernel S).deltaA y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.st0.bank.length) :=
  (singleBlockKernel_deltaA_length S y).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ S.p0_length_le) 2))

theorem singleBlockKernel_deltaB_length_of_bank (y : Y) :
    ((singleBlockKernel S).deltaB y).length ≤ Fintype.card Y * (2 + 2 ^ 18 * S.st0.bank.length) :=
  (singleBlockKernel_deltaB_length S y).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ S.p0_length_le) 2))

end Bounds

end
end DepthReduction.Efficient.TrackC2.SingleAdapter
