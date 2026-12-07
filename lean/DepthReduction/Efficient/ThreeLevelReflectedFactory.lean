module

public import DepthReduction.Efficient.FactorySharedTail23
public import DepthReduction.Efficient.FiveLevelFactory
public import DepthReduction.Efficient.PairingConjugateFactory
public import DepthReduction.Efficient.RelayEntrancePrefill

/-! # Reflected three-level (23-layer) factories on pairing Choi ports

Wraps `SharedTail23` (arities `3 ≤ n ≤ 8`) and `SmallPaper23` (arities `n ∈ {1, 2}`)
into:
1. A bare-Choi 23-layer site factory (`choiSitePrefix23`, `choiSiteExterior23`,
   `choiSiteInverseExterior23`, `choiSiteSuffix23`) on `ChoiBits n ⊕ ThreeLevelExtra n`
   for all `n ≤ 8`, with `depth ≤ 23`, `EntranceClocks 23`, `ExitClocks`, Clifford
   exteriors, and exact preparation/restoration.
2. A `RoundLayout` site factory (`sitePrefix23`, `siteExterior23`,
   `siteInverseExterior23`, `siteSuffix23`) and `OccurrenceGraph` batch placement
   (`threeLevelPlacedPrefix`, `threeLevelPlacedExterior`, `threeLevelPlacedInverseExterior`,
   `threeLevelPlacedSuffix`) mirroring `FiveLevelReflectedFactory` + `FiveLevelRelayCleanup`
   at `budget = 23` for arity `≤ 8`.
3. A generic finite-index `parallelSiteFactory23` over any `[Fintype I] [DecidableEq I]`
   with `arity : I → ℕ` (`∀ i, arity i ≤ 8`) and linear work width
   `Fintype.card (ParallelWork23 arity) ≤ threeLevelWidthConstant * Fintype.card I`.
-/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout

open Circuit NativeBank FamilyPreparation OccurrenceGraph
open Catalyst SignResource
open Efficient.Factory
open Schedule.Rows.CodedPlacement (Seed)
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail23
  (Work23 positivePrefix23 negativePrefix23 commonTail23
   positive_prefix23_depth negative_prefix23_depth reverse_negative_prefix23_depth
   common_tail23_clifford reverse_common_tail23_clifford
   exit_clocks_reverse_negativePrefix23 entrance_clocks_positivePrefix23
   positive23_exact negative23_exact clear23_exact)
open Schedule.TreeClock (ExitClocks)
open Efficient.Relay.EntrancePrefill (EntranceClocks)
open PreparationUndo (reverse reverse_depth conjKet conjKet_tensor conjKet_basis reverse_of_conj)

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance seedEq23 (n : ℕ) : DecidableEq (Seed n) := FastDecoder.seedEq n

noncomputable instance choiBitsEq23 : (n : ℕ) → DecidableEq (ChoiBits n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 => SignResource.physicalEq k

/-! ## 1. Auxiliary lemmas for placement, clocks, and reversals -/

private theorem zero_tensor_23 {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  apply congrArg basis
  funext j
  cases j <;> rfl

private theorem zero_relabel_23 {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext x
  have eq : x ∘ e = (fun _ => false) ↔ x = fun _ => false :=
    ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => h ▸ rfl⟩
  simp only [relabel, basis, eq]

private theorem reverse_append_23 {A : Type} [DecidableEq A] (p q : Program A) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp only [reverse, List.reverse_append, List.map_append]

private theorem reverse_clifford_23 {A : Type} [DecidableEq A] {p : Program A}
    (h : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (reverse p) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact h r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

private theorem placement_append_23 {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p q : Program ((S ⊕ Q) ⊕ W)) :
    Placement.program e (p ++ q) = Placement.program e p ++ Placement.program e q := by
  classical
  have padded (z : Program ((S ⊕ Q) ⊕ W)) :
      parallel z ([] : Program (Placement.Unused e)) = z.map (parallelLayer · idle) := by
    cases z <;> rfl
  simp only [Placement.program, padded, List.map_append]

set_option linter.style.haveILetI false in
private theorem placement_clifford_23 {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W))
    (cliff : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  exact Efficient.CubicStage.map_clifford _
    (Efficient.CubicStage.clifford_parallel _ _ cliff (by simp [GeneralClifford.IsClifford]))

set_option linter.style.haveILetI false in
private theorem placement_exit_clocks_23 {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W))
    (hc : ExitClocks p) : ExitClocks (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  exact (hc.parallel ExitClocks.nil).rename _

set_option linter.style.haveILetI false in
private theorem placement_entrance_clocks_23 {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W))
    {n : ℕ} (hn : 1 ≤ n) (hc : EntranceClocks n p) :
    EntranceClocks n (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  exact (hc.parallel (EntranceClocks.nil hn)).rename _

private theorem reverse_map_rename_23 {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : Program A) :
    reverse (p.map (Layer.rename e)) = (reverse p).map (Layer.rename e) := by
  simp only [reverse, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  cases l
  simp [Function.comp_apply, Inverse.reversed, Layer.rename, List.map_reverse]

private theorem reverse_parallel_nil_left_23 {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Program A) :
    reverse (parallel p ([] : Program B)) = parallel (reverse p) ([] : Program B) := by
  have pad (q : Program A) : parallel q ([] : Program B) = q.map (parallelLayer · (idle : Layer B)) := by
    cases q <;> rfl
  rw [pad p, pad (reverse p)]
  simp only [reverse, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  cases l
  simp [Function.comp_apply, Inverse.reversed, parallelLayer, idle, Layer.rename, List.map_reverse]

private theorem product_zero_23 {J : Type} (U : J → Type) (js : List J) :
    product U (fun _ => basis (fun _ => false)) js = basis (fun _ => false) :=
  product_basis U (fun _ => false) js

set_option linter.style.haveILetI false in
private theorem placement_reverse_23 {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W)) :
    Placement.program e (reverse p) = reverse (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  rw [reverse_map_rename_23, reverse_parallel_nil_left_23]

/-! ## 2. Scratch allocation and width constant for arity ≤ 8 -/

/-- Private scratch wires for a single 23-layer site factory.
Arities `1, 2` use `SmallPaper23`; arities `n ≥ 3` use `SharedTail23` (positive and
negative prefixes share the same `Work23 n`). -/
def ThreeLevelExtra : ℕ → Type
  | 0 => Empty
  | 1 => SmallExtra 0
  | 2 => SmallExtra 1
  | k + 3 => Seed (k + 3) ⊕ Work23 (k + 3)

noncomputable instance threeLevelExtraEq : (n : ℕ) → DecidableEq (ThreeLevelExtra n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq (SmallExtra 0))
  | 2 => inferInstanceAs (DecidableEq (SmallExtra 1))
  | k + 3 => inferInstanceAs (DecidableEq (Seed (k + 3) ⊕ Work23 (k + 3)))

noncomputable instance threeLevelExtraFinite : (n : ℕ) → Fintype (ThreeLevelExtra n)
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype (SmallExtra 0))
  | 2 => inferInstanceAs (Fintype (SmallExtra 1))
  | k + 3 => inferInstanceAs (Fintype (Seed (k + 3) ⊕ Work23 (k + 3)))

/-- Fixed scratch wire allowance covering every site of arity at most 8. -/
def threeLevelWidthConstant : ℕ := ∑ n : Fin 9, Fintype.card (ThreeLevelExtra n.val)

theorem three_level_site_width (n : ℕ) (h : n ≤ 8) :
    Fintype.card (ThreeLevelExtra n) ≤ threeLevelWidthConstant := by
  let i : Fin 9 := ⟨n, Nat.lt_succ_of_le h⟩
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (Fintype.card (ThreeLevelExtra j.val)))
    (Finset.mem_univ i)

/-! ## 3. Bare-Choi 23-layer site factory on `ChoiBits n ⊕ ThreeLevelExtra n` -/

def smallChoiPlace23 (k : ℕ)
    (p : Program (SmallPaper.Register (SmallPaper.paperCoordinates k))) :
    Program (ChoiBits (k + 1) ⊕ SmallExtra k) :=
  Placement.program (Function.Embedding.refl (SmallExtra k)) p

def largeChoiPlace23 (k : ℕ)
    (p : Program ((Seed (k + 3) ⊕ ChoiBits (k + 3)) ⊕ Work23 (k + 3))) :
    Program (ChoiBits (k + 3) ⊕ ThreeLevelExtra (k + 3)) :=
  Placement.program (Function.Embedding.refl (Seed (k + 3) ⊕ Work23 (k + 3))) p

private theorem small_choi_prepare23_exact (k : ℕ) :
    run (smallChoiPlace23 k (SmallPaper23.phasePrefix23 (SmallPaper.paperCoordinates k)) ++
        smallChoiPlace23 k (SmallPaper23.exterior23 (SmallPaper.paperCoordinates k)))
      (basis fun _ => false) =
      tensor (SignResource.state k) (basis (fun _ : SmallExtra k => false)) := by
  rw [smallChoiPlace23, smallChoiPlace23, ← placement_append_23]
  exact Placement.prepare_exact (Function.Embedding.refl (SmallExtra k)) _ _
    (SmallPaper23.prepare23_exact (SmallPaper.paperCoordinates k))

private theorem small_choi_restore23_exact (k : ℕ) :
    run (smallChoiPlace23 k (SmallPaper23.reverseExterior23 (SmallPaper.paperCoordinates k)) ++
        smallChoiPlace23 k (SmallPaper23.reversePrefix23 (SmallPaper.paperCoordinates k)))
      (tensor (SignResource.state k) (basis (fun _ : SmallExtra k => false))) =
      basis fun _ => false := by
  rw [← small_choi_prepare23_exact k, smallChoiPlace23, smallChoiPlace23, smallChoiPlace23,
    smallChoiPlace23, ← placement_append_23, ← placement_append_23,
    ← SmallPaper23.unprepare23_split]
  exact Placement.unprepare_exact (Function.Embedding.refl (SmallExtra k)) _ _
    (SmallPaper23.unprepare23_exact (SmallPaper.paperCoordinates k))

private theorem large_choi_prepare23_exact (k : ℕ) :
    run (largeChoiPlace23 k (positivePrefix23 (k + 3) ++ commonTail23 (k + 3)))
      (basis fun _ => false) =
      tensor (resourceKet codedFactoryAmplitude (k + 3))
        (basis (fun _ : ThreeLevelExtra (k + 3) => false)) := by
  exact Placement.prepare_exact (Function.Embedding.refl (Seed (k + 3) ⊕ Work23 (k + 3))) _ _
    (positive23_exact (k + 2) (by omega))

private theorem large_choi_restore23_exact (k : ℕ) :
    run (largeChoiPlace23 k (reverse (negativePrefix23 (k + 3) ++ commonTail23 (k + 3))))
      (tensor (resourceKet codedFactoryAmplitude (k + 3))
        (basis (fun _ : ThreeLevelExtra (k + 3) => false))) =
      basis fun _ => false := by
  let χ := resourceKet codedFactoryAmplitude (k + 3)
  have hneg : run (largeChoiPlace23 k (negativePrefix23 (k + 3) ++ commonTail23 (k + 3)))
      (basis fun _ => false) =
      conjKet (tensor χ (basis (fun _ : ThreeLevelExtra (k + 3) => false))) := by
    rw [conjKet_tensor, conjKet_basis]
    exact Placement.prepare_exact (Function.Embedding.refl (Seed (k + 3) ⊕ Work23 (k + 3))) _
      (conjKet χ) (negative23_exact (k + 2) (by omega))
  rw [largeChoiPlace23, placement_reverse_23]
  exact (reverse_of_conj _ _ _ hneg).trans (conjKet_basis _)

/-- Bare-Choi 23-layer preparation prefix for any arity `n` (`depth ≤ 23` and
`EntranceClocks 23` for all `n ≤ 8`). -/
def choiSitePrefix23 : (n : ℕ) → Program (ChoiBits n ⊕ ThreeLevelExtra n)
  | 0 => []
  | 1 => smallChoiPlace23 0 (SmallPaper23.phasePrefix23 (SmallPaper.paperCoordinates 0))
  | 2 => smallChoiPlace23 1 (SmallPaper23.phasePrefix23 (SmallPaper.paperCoordinates 1))
  | k + 3 =>
    if k + 3 ≤ 8 then
      largeChoiPlace23 k (positivePrefix23 (k + 3))
    else
      largeChoiPlace23 k (positivePrefix23 (k + 3) ++ commonTail23 (k + 3))

/-- Bare-Choi Clifford preparation exterior for any arity `n`. -/
def choiSiteExterior23 : (n : ℕ) → Program (ChoiBits n ⊕ ThreeLevelExtra n)
  | 0 => []
  | 1 => smallChoiPlace23 0 (SmallPaper23.exterior23 (SmallPaper.paperCoordinates 0))
  | 2 => smallChoiPlace23 1 (SmallPaper23.exterior23 (SmallPaper.paperCoordinates 1))
  | k + 3 =>
    if k + 3 ≤ 8 then largeChoiPlace23 k (commonTail23 (k + 3)) else []

/-- Bare-Choi Clifford inverse exterior for any arity `n`. -/
def choiSiteInverseExterior23 : (n : ℕ) → Program (ChoiBits n ⊕ ThreeLevelExtra n)
  | 0 => []
  | 1 => smallChoiPlace23 0 (SmallPaper23.reverseExterior23 (SmallPaper.paperCoordinates 0))
  | 2 => smallChoiPlace23 1 (SmallPaper23.reverseExterior23 (SmallPaper.paperCoordinates 1))
  | k + 3 =>
    if k + 3 ≤ 8 then largeChoiPlace23 k (reverse (commonTail23 (k + 3))) else []

/-- Bare-Choi 23-layer cleanup suffix for any arity `n` (`depth ≤ 23` and
`ExitClocks` for all `n ≤ 8`). -/
def choiSiteSuffix23 : (n : ℕ) → Program (ChoiBits n ⊕ ThreeLevelExtra n)
  | 0 => []
  | 1 => smallChoiPlace23 0 (SmallPaper23.reversePrefix23 (SmallPaper.paperCoordinates 0))
  | 2 => smallChoiPlace23 1 (SmallPaper23.reversePrefix23 (SmallPaper.paperCoordinates 1))
  | k + 3 =>
    if k + 3 ≤ 8 then
      largeChoiPlace23 k (reverse (negativePrefix23 (k + 3)))
    else
      largeChoiPlace23 k (reverse (negativePrefix23 (k + 3) ++ commonTail23 (k + 3)))

theorem choi_prefix23_depth (n : ℕ) (hn : n ≤ 8) : depth (choiSitePrefix23 n) ≤ 23 := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 =>
    rw [choiSitePrefix23, smallChoiPlace23, Placement.program_depth]
    exact SmallPaper23.prefix23_depth _ (by decide)
  | 2 =>
    rw [choiSitePrefix23, smallChoiPlace23, Placement.program_depth]
    exact SmallPaper23.prefix23_depth _ (by decide)
  | k + 3 =>
    rw [choiSitePrefix23, ite_eq_left hn, largeChoiPlace23, Placement.program_depth]
    exact positive_prefix23_depth _ (by omega) hn

theorem choi_suffix23_depth (n : ℕ) (hn : n ≤ 8) : depth (choiSiteSuffix23 n) ≤ 23 := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 =>
    rw [choiSiteSuffix23, smallChoiPlace23, Placement.program_depth]
    exact SmallPaper23.reverse_prefix23_depth _ (by decide)
  | 2 =>
    rw [choiSiteSuffix23, smallChoiPlace23, Placement.program_depth]
    exact SmallPaper23.reverse_prefix23_depth _ (by decide)
  | k + 3 =>
    rw [choiSiteSuffix23, ite_eq_left hn, largeChoiPlace23, Placement.program_depth]
    exact reverse_negative_prefix23_depth _ (by omega) hn

theorem choi_prefix23_entrance (n : ℕ) (hn : n ≤ 8) :
    EntranceClocks 23 (choiSitePrefix23 n) := by
  match n with
  | 0 => exact EntranceClocks.nil (by decide)
  | 1 =>
    exact placement_entrance_clocks_23 _ _ (by decide)
      (SmallPaper23.entrance_clocks_phasePrefix23 _ (by decide))
  | 2 =>
    exact placement_entrance_clocks_23 _ _ (by decide)
      (SmallPaper23.entrance_clocks_phasePrefix23 _ (by decide))
  | k + 3 =>
    rw [choiSitePrefix23, ite_eq_left hn, largeChoiPlace23]
    exact placement_entrance_clocks_23 _ _ (by decide)
      (entrance_clocks_positivePrefix23 _ (by omega) hn)

theorem choi_suffix23_exit (n : ℕ) (hn : n ≤ 8) :
    ExitClocks (choiSiteSuffix23 n) := by
  match n with
  | 0 => exact ExitClocks.nil
  | 1 =>
    exact placement_exit_clocks_23 _ _ (SmallPaper23.exit_clocks_reversePrefix23 _)
  | 2 =>
    exact placement_exit_clocks_23 _ _ (SmallPaper23.exit_clocks_reversePrefix23 _)
  | k + 3 =>
    rw [choiSiteSuffix23, ite_eq_left hn, largeChoiPlace23]
    exact placement_exit_clocks_23 _ _ (exit_clocks_reverse_negativePrefix23 _)

theorem choi_exterior23_clifford (n : ℕ) :
    GeneralClifford.IsClifford (choiSiteExterior23 n) := by
  match n with
  | 0 => simp [choiSiteExterior23, GeneralClifford.IsClifford]
  | 1 =>
    exact placement_clifford_23 _ _ (SmallPaper23.exterior23_clifford _ (by decide))
  | 2 =>
    exact placement_clifford_23 _ _ (SmallPaper23.exterior23_clifford _ (by decide))
  | k + 3 =>
    by_cases h : k + 3 ≤ 8
    · rw [choiSiteExterior23, ite_eq_left h]
      exact placement_clifford_23 _ _ (common_tail23_clifford _ (by omega) h)
    · simp [choiSiteExterior23, h, GeneralClifford.IsClifford]

theorem choi_inverse_exterior23_clifford (n : ℕ) :
    GeneralClifford.IsClifford (choiSiteInverseExterior23 n) := by
  match n with
  | 0 => simp [choiSiteInverseExterior23, GeneralClifford.IsClifford]
  | 1 =>
    exact placement_clifford_23 _ _ (SmallPaper23.reverse_exterior23_clifford _ (by decide))
  | 2 =>
    exact placement_clifford_23 _ _ (SmallPaper23.reverse_exterior23_clifford _ (by decide))
  | k + 3 =>
    by_cases h : k + 3 ≤ 8
    · rw [choiSiteInverseExterior23, ite_eq_left h]
      exact placement_clifford_23 _ _ (reverse_common_tail23_clifford _ (by omega) h)
    · simp [choiSiteInverseExterior23, h, GeneralClifford.IsClifford]

theorem choi_prepare23_exact (n : ℕ) :
    run (choiSiteExterior23 n) (run (choiSitePrefix23 n) (basis fun _ => false)) =
      tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false) := by
  rw [← run_append]
  match n with
  | 0 =>
    change basis (fun _ : Empty ⊕ Empty => false) =
      tensor (fun _ : Empty → Bool => (1 : ℂ)) (basis (fun _ : Empty => false))
    funext x
    classical
    have hx : x = fun _ => false := funext fun w => by cases w with | inl e => exact nomatch e | inr e => exact nomatch e
    simp [tensor, basis, hx]
  | 1 =>
    simpa only [choiSitePrefix23, choiSiteExterior23, ThreeLevelExtra, resourceKet,
      codedFactoryAmplitude, paper_siteState] using small_choi_prepare23_exact 0
  | 2 =>
    simpa only [choiSitePrefix23, choiSiteExterior23, ThreeLevelExtra, resourceKet,
      codedFactoryAmplitude, paper_siteState] using small_choi_prepare23_exact 1
  | k + 3 =>
    by_cases h : k + 3 ≤ 8
    · rw [choiSitePrefix23, choiSiteExterior23, ite_eq_left h, ite_eq_left h,
        largeChoiPlace23, largeChoiPlace23, ← placement_append_23]
      exact large_choi_prepare23_exact k
    · rw [choiSitePrefix23, choiSiteExterior23, ite_eq_right h, ite_eq_right h, List.append_nil]
      exact large_choi_prepare23_exact k

theorem choi_restore23_exact (n : ℕ) :
    run (choiSiteSuffix23 n)
        (run (choiSiteInverseExterior23 n)
          (tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false))) =
      basis fun _ => false := by
  rw [← run_append]
  match n with
  | 0 =>
    change tensor (fun _ : Empty → Bool => (1 : ℂ)) (basis (fun _ : Empty => false)) =
      basis (fun _ : Empty ⊕ Empty => false)
    funext x
    classical
    have hx : x = fun _ => false := funext fun w => by cases w with | inl e => exact nomatch e | inr e => exact nomatch e
    simp [tensor, basis, hx]
  | 1 =>
    simpa only [choiSiteInverseExterior23, choiSiteSuffix23, ThreeLevelExtra, resourceKet,
      codedFactoryAmplitude, paper_siteState] using small_choi_restore23_exact 0
  | 2 =>
    simpa only [choiSiteInverseExterior23, choiSiteSuffix23, ThreeLevelExtra, resourceKet,
      codedFactoryAmplitude, paper_siteState] using small_choi_restore23_exact 1
  | k + 3 =>
    by_cases h : k + 3 ≤ 8
    · rw [choiSiteInverseExterior23, choiSiteSuffix23, ite_eq_left h, ite_eq_left h,
        largeChoiPlace23, largeChoiPlace23, ← placement_append_23, ← reverse_append_23]
      exact large_choi_restore23_exact k
    · rw [choiSiteInverseExterior23, choiSiteSuffix23, ite_eq_right h, ite_eq_right h, List.nil_append]
      exact large_choi_restore23_exact k

/-! ## 4. RoundLayout site factory on `SitePart n ⊕ ThreeLevelExtra n` (for `ProbeSix`) -/

noncomputable instance siteWorkEq23 : (n : ℕ) → DecidableEq (SiteWork n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 => oldWorkEq k

def sitePartLiftLayout (n : ℕ) :
    (ChoiBits n ⊕ ThreeLevelExtra n) ⊕ SiteWork n ≃ SitePart n ⊕ ThreeLevelExtra n where
  toFun
    | .inl (.inl c) => .inl (.inl c)
    | .inl (.inr e) => .inr e
    | .inr w => .inl (.inr w)
  invFun
    | .inl (.inl c) => .inl (.inl c)
    | .inl (.inr w) => .inr w
    | .inr e => .inl (.inr e)
  left_inv := by rintro ((c | e) | w) <;> rfl
  right_inv := by rintro ((c | w) | e) <;> rfl

def liftToSitePart23 (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n)) :
    Program (SitePart n ⊕ ThreeLevelExtra n) :=
  (parallel p ([] : Program (SiteWork n))).map (Layer.rename (sitePartLiftLayout n).toEmbedding)

private theorem lift_sitePart_depth (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n)) :
    depth (liftToSitePart23 n p) = depth p := by
  simp only [liftToSitePart23, depth, List.length_map]
  change depth (parallel p ([] : Program (SiteWork n))) = depth p
  rw [parallel_depth, show depth ([] : Program (SiteWork n)) = 0 from rfl, Nat.max_zero]

private theorem lift_sitePart_clifford (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n))
    (h : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (liftToSitePart23 n p) :=
  Efficient.CubicStage.map_clifford _
    (Efficient.CubicStage.clifford_parallel _ _ h (by simp [GeneralClifford.IsClifford]))

private theorem lift_sitePart_exit (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n))
    (h : ExitClocks p) : ExitClocks (liftToSitePart23 n p) :=
  (h.parallel ExitClocks.nil).rename _

private theorem lift_sitePart_entrance (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n))
    {b : ℕ} (hb : 1 ≤ b) (h : EntranceClocks b p) :
    EntranceClocks b (liftToSitePart23 n p) :=
  (h.parallel (EntranceClocks.nil hb)).rename _

private theorem lift_sitePart_run (n : ℕ) (p : Program (ChoiBits n ⊕ ThreeLevelExtra n))
    (φ : Ket (ChoiBits n ⊕ ThreeLevelExtra n)) :
    run (liftToSitePart23 n p)
        (relabel (sitePartLiftLayout n) (tensor φ (basis (fun _ : SiteWork n => false)))) =
      relabel (sitePartLiftLayout n)
        (tensor (run p φ) (basis (fun _ : SiteWork n => false))) := by
  rw [liftToSitePart23, rename_run, parallel_run, run_nil]

private theorem lift_sitePart_resource (n : ℕ) :
    relabel (sitePartLiftLayout n)
        (tensor (tensor (resourceKet codedFactoryAmplitude n) (basis fun _ => false))
          (basis (fun _ : SiteWork n => false))) =
      siteResource ThreeLevelExtra codedFactoryAmplitude n := by
  funext y
  change (resourceKet codedFactoryAmplitude n (fun c => y (.inl (.inl c))) *
      basis (fun _ : ThreeLevelExtra n => false) (fun e => y (.inr e))) *
      basis (fun _ : SiteWork n => false) (fun w => y (.inl (.inr w))) =
    (resourceKet codedFactoryAmplitude n (fun c => y (.inl (.inl c))) *
      basis (fun _ : SiteWork n => false) (fun w => y (.inl (.inr w)))) *
      basis (fun _ : ThreeLevelExtra n => false) (fun e => y (.inr e))
  ring

def sitePrefix23 (n : ℕ) : Program (SitePart n ⊕ ThreeLevelExtra n) :=
  liftToSitePart23 n (choiSitePrefix23 n)

def siteExterior23 (n : ℕ) : Program (SitePart n ⊕ ThreeLevelExtra n) :=
  liftToSitePart23 n (choiSiteExterior23 n)

def siteInverseExterior23 (n : ℕ) : Program (SitePart n ⊕ ThreeLevelExtra n) :=
  liftToSitePart23 n (choiSiteInverseExterior23 n)

def siteSuffix23 (n : ℕ) : Program (SitePart n ⊕ ThreeLevelExtra n) :=
  liftToSitePart23 n (choiSiteSuffix23 n)

theorem site_prefix23_depth (n : ℕ) (hn : n ≤ 8) : depth (sitePrefix23 n) ≤ 23 := by
  rw [sitePrefix23, lift_sitePart_depth]
  exact choi_prefix23_depth n hn

theorem site_suffix23_depth (n : ℕ) (hn : n ≤ 8) : depth (siteSuffix23 n) ≤ 23 := by
  rw [siteSuffix23, lift_sitePart_depth]
  exact choi_suffix23_depth n hn

theorem site_prefix23_entrance (n : ℕ) (hn : n ≤ 8) : EntranceClocks 23 (sitePrefix23 n) :=
  lift_sitePart_entrance n _ (by decide) (choi_prefix23_entrance n hn)

theorem site_suffix23_exit (n : ℕ) (hn : n ≤ 8) : ExitClocks (siteSuffix23 n) :=
  lift_sitePart_exit n _ (choi_suffix23_exit n hn)

theorem site_exterior23_clifford (n : ℕ) : GeneralClifford.IsClifford (siteExterior23 n) :=
  lift_sitePart_clifford n _ (choi_exterior23_clifford n)

theorem site_inverse_exterior23_clifford (n : ℕ) :
    GeneralClifford.IsClifford (siteInverseExterior23 n) :=
  lift_sitePart_clifford n _ (choi_inverse_exterior23_clifford n)

theorem site_prepare23_exact (n : ℕ) :
    run (siteExterior23 n) (run (sitePrefix23 n) (basis fun _ => false)) =
      siteResource ThreeLevelExtra codedFactoryAmplitude n := by
  rw [sitePrefix23, siteExterior23, ← zero_relabel_23 (sitePartLiftLayout n), ← zero_tensor_23,
    lift_sitePart_run, lift_sitePart_run, choi_prepare23_exact, lift_sitePart_resource]

theorem site_restore23_exact (n : ℕ) :
    run (siteSuffix23 n)
        (run (siteInverseExterior23 n) (siteResource ThreeLevelExtra codedFactoryAmplitude n)) =
      basis fun _ => false := by
  rw [siteInverseExterior23, siteSuffix23, ← lift_sitePart_resource n,
    lift_sitePart_run, lift_sitePart_run, choi_restore23_exact, zero_tensor_23, zero_relabel_23]

/-! Placed 23-layer factory stages on the `OccurrenceGraph` pairing layout
(`Fresh ps cut ⊕ FactoryExtra ps ThreeLevelExtra`). -/
section PlacedOccurrenceGraph

variable {A : Type} [DecidableEq A] (ps : List (Bank.Poly A)) (cut : ℕ → A → Bool)

def threeLevelPlacedPrefix : Program (Fresh ps cut ⊕ FactoryExtra ps ThreeLevelExtra) :=
  factoryStage ps cut ThreeLevelExtra fun v => sitePrefix23 (term ps v).length

def threeLevelPlacedExterior : Program (Fresh ps cut ⊕ FactoryExtra ps ThreeLevelExtra) :=
  factoryStage ps cut ThreeLevelExtra fun v => siteExterior23 (term ps v).length

def threeLevelPlacedInverseExterior : Program (Fresh ps cut ⊕ FactoryExtra ps ThreeLevelExtra) :=
  factoryStage ps cut ThreeLevelExtra fun v => siteInverseExterior23 (term ps v).length

def threeLevelPlacedSuffix : Program (Fresh ps cut ⊕ FactoryExtra ps ThreeLevelExtra) :=
  factoryStage ps cut ThreeLevelExtra fun v => siteSuffix23 (term ps v).length

theorem three_level_placed_exact :
    run (threeLevelPlacedPrefix ps cut ++ threeLevelPlacedExterior ps cut) (basis fun _ => false) =
      tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false) := by
  rw [threeLevelPlacedPrefix, threeLevelPlacedExterior, factory_stage_append_run]
  exact factoryStage_exact ps cut ThreeLevelExtra codedFactoryAmplitude _ fun v => by
    rw [run_append]; exact site_prepare23_exact (term ps v).length

theorem three_level_placed_cancel :
    run (threeLevelPlacedInverseExterior ps cut ++ threeLevelPlacedSuffix ps cut)
        (run (threeLevelPlacedPrefix ps cut ++ threeLevelPlacedExterior ps cut)
          (basis fun _ => false)) =
      basis fun _ => false := by
  rw [threeLevelPlacedPrefix, threeLevelPlacedExterior, threeLevelPlacedInverseExterior,
    threeLevelPlacedSuffix, factory_stage_append_run, factory_stage_append_run]
  apply factoryStage_undo
  intro v
  rw [run_append, run_append, site_prepare23_exact, site_restore23_exact]

theorem three_level_placed_clear :
    run (threeLevelPlacedInverseExterior ps cut ++ threeLevelPlacedSuffix ps cut)
        (tensor (resourceProduct ps cut codedFactoryAmplitude) (basis fun _ => false)) =
      basis fun _ => false := by
  rw [← three_level_placed_exact ps cut, three_level_placed_cancel]

theorem three_level_placed_prefix_depth (h : ∀ v : Site ps, (term ps v).length ≤ 8) :
    depth (threeLevelPlacedPrefix ps cut) ≤ 23 :=
  factoryStage_depth ps cut ThreeLevelExtra _ _ fun v => site_prefix23_depth _ (h v)

theorem three_level_placed_suffix_depth (h : ∀ v : Site ps, (term ps v).length ≤ 8) :
    depth (threeLevelPlacedSuffix ps cut) ≤ 23 :=
  factoryStage_depth ps cut ThreeLevelExtra _ _ fun v => site_suffix23_depth _ (h v)

theorem three_level_placed_exterior_clifford :
    GeneralClifford.IsClifford (threeLevelPlacedExterior ps cut) :=
  factory_stage_clifford ps cut ThreeLevelExtra _ fun _ => site_exterior23_clifford _

theorem three_level_placed_inverse_exterior_clifford :
    GeneralClifford.IsClifford (threeLevelPlacedInverseExterior ps cut) :=
  factory_stage_clifford ps cut ThreeLevelExtra _ fun _ => site_inverse_exterior23_clifford _

theorem three_level_placed_exit_clocks (h : ∀ v : Site ps, (term ps v).length ≤ 8) :
    ExitClocks (threeLevelPlacedSuffix ps cut) := by
  classical
  unfold threeLevelPlacedSuffix factoryStage FamilyPreparation.program
  exact ((ExitClocks.together (FactorySite ps ThreeLevelExtra)
    (fun v => siteSuffix23 (term ps v).length) (siteIndices ps)
    (fun v _ => site_suffix23_exit _ (h v))).parallel ExitClocks.nil).rename _

theorem three_level_placed_entrance_clocks (h : ∀ v : Site ps, (term ps v).length ≤ 8) :
    EntranceClocks 23 (threeLevelPlacedPrefix ps cut) := by
  classical
  unfold threeLevelPlacedPrefix factoryStage FamilyPreparation.program
  exact ((EntranceClocks.together (FactorySite ps ThreeLevelExtra)
    (fun v => sitePrefix23 (term ps v).length) (siteIndices ps) (by decide)
    (fun v _ => site_prefix23_entrance _ (h v))).parallel (EntranceClocks.nil (by decide))).rename _

omit [DecidableEq A] in
theorem three_level_factory_width
    (h : ∀ v : Site ps, (term ps v).length ≤ 8) :
    Fintype.card (FactoryExtra ps ThreeLevelExtra) ≤
      (ps.map List.length).sum * threeLevelWidthConstant := by
  rw [← OccurrenceGraph.sites ps]
  exact factory_extra_card ps (extra := ThreeLevelExtra) fun v => three_level_site_width _ (h v)

end PlacedOccurrenceGraph

/-! ## 5. Generic finite-index `parallelSiteFactory23` over any `[Fintype I] [DecidableEq I]` -/

section GenericParallel

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev ParallelChoi (arity : I → ℕ) := (i : I) × ChoiBits (arity i)
abbrev ParallelWork23 (arity : I → ℕ) := (i : I) × ThreeLevelExtra (arity i)
abbrev ParallelSiteWire (arity : I → ℕ) (i : I) := ChoiBits (arity i) ⊕ ThreeLevelExtra (arity i)

/-- Product of site resource kets across any finite index set `I`. -/
def parallelChoiState (arity : I → ℕ) : Ket (ParallelChoi arity) :=
  fun x => ∏ i : I, resourceKet codedFactoryAmplitude (arity i) (fun w => x ⟨i, w⟩)

omit [Fintype I] [DecidableEq I] in
theorem index_surjective_of_mem {W : I → Type} (is : List I)
    (cov : ∀ i : I, i ∈ is) : Function.Surjective (FamilyPreparation.index W is) := by
  intro ⟨i, w⟩
  have aux : ∀ ls : List I, i ∈ ls → ∃ u : Bundle W ls, FamilyPreparation.index W ls u = ⟨i, w⟩ := by
    intro ls
    induction ls with
    | nil => intro hi; exact (List.not_mem_nil hi).elim
    | cons a ls ih =>
      intro hi
      rcases List.mem_cons.mp hi with rfl | htail
      · exact ⟨.inl w, rfl⟩
      · obtain ⟨u, hu⟩ := ih htail
        exact ⟨.inr u, hu⟩
  exact aux is (cov i)

/-- Canonical equivalence between the list-indexed bundle over `Finset.univ.toList` and
`ParallelChoi arity ⊕ ParallelWork23 arity`. -/
def parallelSiteLayout (arity : I → ℕ) :
    Bundle (ParallelSiteWire arity) (Finset.univ : Finset I).toList ≃
      ParallelChoi arity ⊕ ParallelWork23 arity :=
  let toSigma : Bundle (ParallelSiteWire arity) (Finset.univ : Finset I).toList ≃
      ((i : I) × ParallelSiteWire arity i) :=
    Equiv.ofBijective (FamilyPreparation.index (ParallelSiteWire arity) (Finset.univ : Finset I).toList)
      ⟨FamilyPreparation.index_injective _ (Finset.nodup_toList _),
       index_surjective_of_mem _ (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))⟩
  let splitSigma : ((i : I) × ParallelSiteWire arity i) ≃
      ParallelChoi arity ⊕ ParallelWork23 arity :=
    { toFun := fun ⟨i, u⟩ => match u with | .inl c => .inl ⟨i, c⟩ | .inr w => .inr ⟨i, w⟩
      invFun := fun z => match z with | .inl ⟨i, c⟩ => ⟨i, .inl c⟩ | .inr ⟨i, w⟩ => ⟨i, .inr w⟩
      left_inv := by rintro ⟨i, c | w⟩ <;> rfl
      right_inv := by rintro (⟨i, c⟩ | ⟨i, w⟩) <;> rfl }
  toSigma.trans splitSigma

omit [Fintype I] in
private theorem product_eval_index {W : I → Type} (ψ : (i : I) → Ket (W i))
    (is : List I) (nd : is.Nodup) (z : ((i : I) × W i) → Bool) :
    product W ψ is (z ∘ FamilyPreparation.index W is) =
      ∏ i ∈ is.toFinset, ψ i (fun w => z ⟨i, w⟩) := by
  induction is with
  | nil =>
    simp [product]
  | cons a is ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nd
    have hnot : a ∉ is.toFinset := by simpa [List.mem_toFinset] using hfresh
    rw [List.toFinset_cons, Finset.prod_insert hnot]
    change ψ a (fun w => z ⟨a, w⟩) * product W ψ is (z ∘ FamilyPreparation.index W is) = _
    rw [ih hnd]

private theorem parallel_layout_state (arity : I → ℕ) :
    relabel (parallelSiteLayout arity)
      (product (ParallelSiteWire arity)
        (fun i => tensor (resourceKet codedFactoryAmplitude (arity i)) (basis fun _ => false))
        (Finset.univ : Finset I).toList) =
      tensor (parallelChoiState arity) (basis (fun _ : ParallelWork23 arity => false)) := by
  classical
  funext x
  let z : ((i : I) × ParallelSiteWire arity i) → Bool := fun ⟨i, u⟩ =>
    match u with
    | .inl c => x (.inl ⟨i, c⟩)
    | .inr w => x (.inr ⟨i, w⟩)
  change product (ParallelSiteWire arity)
      (fun i => tensor (resourceKet codedFactoryAmplitude (arity i)) (basis fun _ => false))
      (Finset.univ : Finset I).toList (x ∘ parallelSiteLayout arity) =
    parallelChoiState arity (x ∘ Sum.inl) * basis (fun _ : ParallelWork23 arity => false) (x ∘ Sum.inr)
  have hdirect : x ∘ parallelSiteLayout arity =
      z ∘ FamilyPreparation.index (ParallelSiteWire arity) (Finset.univ : Finset I).toList := by
    funext u
    simp only [Function.comp_apply, parallelSiteLayout, Equiv.trans_apply,
      Equiv.ofBijective_apply, Equiv.coe_fn_mk, z]
    cases FamilyPreparation.index (ParallelSiteWire arity) (Finset.univ : Finset I).toList u with
    | mk i q => cases q <;> rfl
  rw [hdirect, product_eval_index _ _ (Finset.nodup_toList _)]
  have hfin : (Finset.univ : Finset I).toList.toFinset = Finset.univ := by
    ext i; simp
  rw [hfin, parallelChoiState]
  simp only [tensor, Finset.prod_mul_distrib]
  congr 1
  have hbasis : (∏ i : I, basis (fun _ : ThreeLevelExtra (arity i) => false)
      (fun w => x (.inr ⟨i, w⟩))) =
      basis (fun _ : ParallelWork23 arity => false) (x ∘ Sum.inr) := by
    by_cases hall : ∀ i : I, ∀ w : ThreeLevelExtra (arity i), x (.inr ⟨i, w⟩) = false
    · have h1 : ∀ i : I, (fun w => x (.inr ⟨i, w⟩)) = fun _ => false :=
        fun i => funext (hall i)
      have h2 : x ∘ Sum.inr = fun _ => false := funext fun ⟨i, w⟩ => hall i w
      simp [basis, h1, h2]
    · push Not at hall
      obtain ⟨i₀, w₀, hw₀⟩ := hall
      have hne1 : (fun w => x (.inr ⟨i₀, w⟩)) ≠ fun _ => false := fun h => hw₀ (congrFun h w₀)
      have hne2 : x ∘ Sum.inr ≠ fun _ => false := fun h => hw₀ (congrFun h ⟨i₀, w₀⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [basis, hne1])]
      simp [basis, hne2]
  exact hbasis

def parallelSiteBatch (arity : I → ℕ)
    (f : (n : ℕ) → Program (ChoiBits n ⊕ ThreeLevelExtra n)) :
    Program (ParallelChoi arity ⊕ ParallelWork23 arity) :=
  (runTogether (ParallelSiteWire arity) (fun i => f (arity i))
    (Finset.univ : Finset I).toList).map (Layer.rename (parallelSiteLayout arity).toEmbedding)

/-- Bundled 23-layer parallel site factory over any finite index type `I` with `arity i ≤ 8`. -/
structure ParallelSiteFactory23 (arity : I → ℕ) where
  prefix23 : Program (ParallelChoi arity ⊕ ParallelWork23 arity)
  exterior23 : Program (ParallelChoi arity ⊕ ParallelWork23 arity)
  inverseExterior23 : Program (ParallelChoi arity ⊕ ParallelWork23 arity)
  suffix23 : Program (ParallelChoi arity ⊕ ParallelWork23 arity)
  prefix_depth : depth prefix23 ≤ 23
  suffix_depth : depth suffix23 ≤ 23
  prefix_entrance : EntranceClocks 23 prefix23
  suffix_exit : ExitClocks suffix23
  exterior_clifford : GeneralClifford.IsClifford exterior23
  inverseExterior_clifford : GeneralClifford.IsClifford inverseExterior23
  prepared : run exterior23 (run prefix23 (basis fun _ => false)) =
    tensor (parallelChoiState arity) (basis fun _ => false)
  restored : run suffix23 (run inverseExterior23
      (tensor (parallelChoiState arity) (basis fun _ => false))) =
    basis fun _ => false
  width : Fintype.card (ParallelWork23 arity) ≤ threeLevelWidthConstant * Fintype.card I

def parallelSiteFactory23 (arity : I → ℕ) (h : ∀ i : I, arity i ≤ 8) :
    ParallelSiteFactory23 arity where
  prefix23 := parallelSiteBatch arity choiSitePrefix23
  exterior23 := parallelSiteBatch arity choiSiteExterior23
  inverseExterior23 := parallelSiteBatch arity choiSiteInverseExterior23
  suffix23 := parallelSiteBatch arity choiSiteSuffix23
  prefix_depth := by
    simp only [parallelSiteBatch, depth, List.length_map]
    exact runTogether_depth _ _ _ 23 fun i _ => choi_prefix23_depth (arity i) (h i)
  suffix_depth := by
    simp only [parallelSiteBatch, depth, List.length_map]
    exact runTogether_depth _ _ _ 23 fun i _ => choi_suffix23_depth (arity i) (h i)
  prefix_entrance := by
    unfold parallelSiteBatch
    exact (EntranceClocks.together _ _ _ (by decide)
      fun i _ => choi_prefix23_entrance (arity i) (h i)).rename _
  suffix_exit := by
    unfold parallelSiteBatch
    exact (ExitClocks.together _ _ _
      fun i _ => choi_suffix23_exit (arity i) (h i)).rename _
  exterior_clifford := by
    unfold parallelSiteBatch
    exact Efficient.CubicStage.map_clifford _
      (Efficient.FamilyClocks.together_clifford _ _ _ fun i => choi_exterior23_clifford (arity i))
  inverseExterior_clifford := by
    unfold parallelSiteBatch
    exact Efficient.CubicStage.map_clifford _
      (Efficient.FamilyClocks.together_clifford _ _ _
        fun i => choi_inverse_exterior23_clifford (arity i))
  prepared := by
    have hzero : relabel (parallelSiteLayout arity)
        (product (ParallelSiteWire arity) (fun _ => basis fun _ => false)
          (Finset.univ : Finset I).toList) = basis fun _ => false := by
      rw [product_zero_23, zero_relabel_23]
    rw [parallelSiteBatch, parallelSiteBatch, ← hzero, rename_run, rename_run,
      runTogether_exact, runTogether_exact]
    have hstep : (fun i => run (choiSiteExterior23 (arity i))
        (run (choiSitePrefix23 (arity i)) (basis fun _ => false))) =
        (fun i => tensor (resourceKet codedFactoryAmplitude (arity i)) (basis fun _ => false)) :=
      funext fun i => choi_prepare23_exact (arity i)
    rw [hstep, parallel_layout_state]
  restored := by
    rw [parallelSiteBatch, parallelSiteBatch, ← parallel_layout_state arity,
      rename_run, rename_run, runTogether_exact, runTogether_exact]
    have hstep : (fun i => run (choiSiteSuffix23 (arity i))
        (run (choiSiteInverseExterior23 (arity i))
          (tensor (resourceKet codedFactoryAmplitude (arity i)) (basis fun _ => false)))) =
        (fun _ => basis fun _ => false) :=
      funext fun i => choi_restore23_exact (arity i)
    rw [hstep, product_zero_23, zero_relabel_23]
  width := by
    rw [Fintype.card_sigma]
    calc
      ∑ i : I, Fintype.card (ThreeLevelExtra (arity i))
          ≤ ∑ _ : I, threeLevelWidthConstant :=
        Finset.sum_le_sum fun i _ => three_level_site_width (arity i) (h i)
      _ = threeLevelWidthConstant * Fintype.card I := by
        simp [Nat.mul_comm]

end GenericParallel

end
end DepthReduction.Pairing.RoundLayout
