module

public import DepthReduction.Efficient.FactorySplitPhase
public import DepthReduction.Efficient.FactoryFusedRowsAt
public import DepthReduction.Efficient.FactorySharedTail
public import DepthReduction.Efficient.TerminalHotInverse
public import DepthReduction.Efficient.SmallPaperFactory

/-! # 23-layer height-3 factories for arities up to 8

Using the degree-split height-3 phase rows (`splitCodedPhases 8 k`) and the
leaf-fused downward cut at `cut = 7` (`leadingWithCenterAt 7`), all three
factory families fit in at most `23` layers on both preparation and cleanup
sides while satisfying both `ExitClocks` and `EntranceClocks 23`:

1. Arity-8 pairing factories (`3 ≤ k ≤ 8`): `positivePrefix23`, `negativePrefix23`,
   `commonTail23`, with shared Clifford tail and exact cancellation.
2. Arity-8 terminal hot factories (`3 ≤ k + 1 ≤ 8`): `hotPrefix23`, `hotTail23`,
   `reverseHotExterior23`, `reverseHotSuffix23`, with exact preparation and cleanup.
3. Small-arity paper factories (`k ≤ 1`): `SmallPaper23.phasePrefix23`,
   `SmallPaper23.reversePrefix23`, dropping the extra `+1` clock from `24` to `≤ 23`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail23

open Circuit NativeBank TemporaryAnd FamilyPreparation CodeSeed
open Pairing.PreparationUndo
open Schedule.LeafFusion (leadingWithCenterAt leading_with_center_at_depth
  leading_with_center_at_short_depth leading_with_center_at_exact
  leading_with_center_at_finish_run leading_with_standard_center_at_finish)
open Schedule.TreeClock (ExitClocks exit_clocks_leadingWithCenterAt
  entrance_clocks_of_exit_clocks_reverse alignedForward alignedForward_run
  alignedForward_depth alignedForward_exit_clocks_reverse alignedForward_entrance_clocks
  reverse_alignedForward alignedReverse_exit_clocks)
open WithPhases.SharedTail (maskedCenter masked_center_exact masked_center_depth maskedPower)
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

local instance shared23SeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance shared23SiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

/-! ## Parametric masked leading factory at arbitrary downward cut -/

def maskedLeadingAt {X : Type} [Fintype X] [DecidableEq X] (cut : ℕ) (seed : Layer X)
    (ps ws : Polys X) (mask : List Bool) : Program (X ⊕ Rows.Work ps ws) :=
  leadingWithCenterAt cut seed ps ws (maskedCenter ps ws mask)

theorem masked_leading_at_depth {X : Type} [Fintype X] [DecidableEq X] (h : ℕ) (hh : 1 ≤ h)
    (seed : Layer X) (ps ws : Polys X) (mask : List Bool)
    (ht : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ h) :
    depth (maskedLeadingAt (3 * h - 2) seed ps ws mask) ≤ 6 * h + 5 :=
  leading_with_center_at_depth h hh seed ps ws _ (masked_center_depth ps ws mask) ht

theorem masked_leading_at_short_depth {X : Type} [Fintype X] [DecidableEq X] (h : ℕ) (hh : 1 ≤ h)
    (seed : Layer X) (ps ws : Polys X) (mask : List Bool)
    (ht : ∀ ts ∈ ps ++ ws, ∀ t ∈ ts, t.height ≤ h)
    (short : (down [] (ps ++ ws)).length < 3 * h - 2) :
    depth (maskedLeadingAt (3 * h - 2) seed ps ws mask) ≤ 6 * h + 4 :=
  leading_with_center_at_short_depth h hh seed ps ws _ (masked_center_depth ps ws mask) ht short

private theorem masked_program_exact_at {X : Type} (x : X → Bool) (ps ws : Polys X)
    (mask : List Bool) :
    run (setup [] (ps ++ ws) ++ up [] (ps ++ ws) ++ maskedCenter ps ws mask ++ down [] (ps ++ ws))
      (basis fun w => ((workOrigin [] (ps ++ ws) w).map x).getD false) =
      eighthRoot ^ maskedPower x ps mask • output x ps ws := by
  rw [← raw_state_basis, run_append, run_append, run_append, initialize_exact, up_exact,
    masked_center_exact, ← linearRun_apply, map_smul, linearRun_apply, down_exact]

theorem masked_finish_at_exact {X : Type} [Fintype X] [DecidableEq X] (cut : ℕ)
    (seed : Layer X) (ps ws : Polys X) (mask : List Bool) (ψ : Ket (X ⊕ Rows.Work ps ws))
    (φ : Ket X) (h : run (parallel [seed] []) ψ = cleanInput φ) :
    run (SmallClock.finishAt cut ps ws) (run (maskedLeadingAt cut seed ps ws mask) ψ) =
      ∑ x : X → Bool, (φ x * eighthRoot ^ maskedPower x ps mask) •
        basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
  classical
  rw [maskedLeadingAt, leading_with_center_at_finish_run cut seed ps ws _ ψ φ h, h]
  have expand : cleanInput (A := Rows.Work ps ws) φ =
      ∑ x : X → Bool, φ x • basis (Sum.elim x (fun _ => false)) := by
    funext y
    simp only [tensor_basis, clean_tensor, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp [basis, mul_ite]
  rw [expand, ← run_append, ← run_append, ← linearRun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, linearRun_apply, run_append, run_append, copy_literals_exact,
    parallel_run, run_nil, masked_program_exact_at]
  have pull : tensor (basis x)
      (eighthRoot ^ maskedPower x ps mask • output x ps ws) =
      eighthRoot ^ maskedPower x ps mask • tensor (basis x) (output x ps ws) := by
    funext y
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring
  rw [pull, ← linearRun_apply, map_smul, linearRun_apply, cleanup_exact, cleared_eq, smul_smul]

theorem first_mask_power_at {X : Type} (x : X → Bool) (ps : Polys X) :
    maskedPower x (replicateRows ps)
      (ps.flatMap fun _ => [true, false, false, false, false, false, false]) = power x ps := by
  induction ps with
  | nil => rfl
  | cons ts ps ih =>
    simp only [replicateRows, List.flatMap_cons, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append, maskedPower, List.headD_cons, List.tail_cons,
      ite_true, Bool.false_eq_true, ite_false, Nat.zero_add] at ih ⊢
    rw [ih]
    rfl

/-! ## General Clifford exterior at arbitrary height `h` and cut `3 * h - 2` -/

def exteriorAt (cut : ℕ) (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor k ps) :=
  placeRows k ps (SmallClock.finishAt cut ps (codedWrites k)) ++ correct k ps ++ erase k ps

private theorem reflection_clifford_at {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : GeneralClifford.IsClifford p := by
  intro l hl g hg i e
  subst g
  exact h l hl _ hg

private theorem nil_clifford_at {W : Type} [DecidableEq W] :
    GeneralClifford.IsClifford ([] : Program W) := by
  simp [GeneralClifford.IsClifford]

private theorem toggle_clifford_at (k : ℕ) : GeneralClifford.IsClifford (toggleSite k) := by
  have pauli (n : ℕ) (a b : Fin n → Bool) :
      GeneralClifford.IsClifford (NativePauli.program a b) := by
    have kind (s : NativePauli.Kind) (x : Fin n → Bool) :
        ∀ g ∈ (NativePauli.gates s x).gates, ∀ i, g ≠ .T i := by
      intro g hg i
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      cases s <;> simp [NativePauli.Kind.gate]
    intro l hl
    simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kind _ _
  unfold toggleSite
  apply map_clifford
  intro l hl
  exact pauli _ _ _ l (List.mem_of_mem_take hl)

theorem exteriorAt_clifford (h : ℕ) (k : ℕ) (ps : Polys (Seed k))
    (ht : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ h) :
    GeneralClifford.IsClifford (exteriorAt (3 * h - 2) k ps) := by
  have a : GeneralClifford.IsClifford
      (placeRows k ps (SmallClock.finishAt (3 * h - 2) ps (codedWrites k))) :=
    map_clifford _ (clifford_parallel _ _
      (reflection_clifford_at (SmallClock.finishAt_reflection h ps (codedWrites k) ht))
      nil_clifford_at)
  have b : GeneralClifford.IsClifford (correct k ps) :=
    clifford_parallel _ _ (clifford_parallel _ _ nil_clifford_at (toggle_clifford_at k))
      nil_clifford_at
  have c : GeneralClifford.IsClifford (erase k ps) := by
    apply reflection_clifford_at
    unfold erase
    exact reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)
  exact clifford_append (clifford_append a b) c

theorem exteriorAt_depth (h : ℕ) (hh : 1 ≤ h) (k : ℕ) (ps : Polys (Seed k))
    (ht : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ h) :
    depth (exteriorAt (3 * h - 2) k ps) ≤ 15 := by
  have htail := SmallClock.tailAt_depth (3 * h - 2) h ps (codedWrites k) ht
  have hclean := cleanup_depth ps (codedWrites k)
  have hfin : depth (SmallClock.finishAt (3 * h - 2) ps (codedWrites k)) ≤ 6 := by
    simp only [SmallClock.finishAt, depth, List.length_append] at *
    omega
  have hc := correct_depth k ps
  have he := erase_depth k ps
  simp only [exteriorAt, depth, List.length_append] at ⊢
  change depth (placeRows k ps (SmallClock.finishAt (3 * h - 2) ps (codedWrites k))) +
    (depth (correct k ps) + depth (erase k ps)) ≤ _
  rw [place_depth]
  omega

private theorem reverse_append_23 {W : Type} [DecidableEq W] (p q : Program W) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp only [reverse, List.reverse_append, List.map_append]

private theorem reverse_undo_of_real_basis_23 {W : Type} [Fintype W] [DecidableEq W]
    (p : Program W) (h : ∀ x, conjKet (run p (basis x)) = run p (basis x)) :
    Undoes p (reverse p) := by
  classical
  intro ψ
  have expand : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have act (x : W → Bool) : run (p ++ reverse p) (basis x) = basis x := by
    rw [run_append]
    simpa only [h x, conjKet_basis] using reverse_conj_undo p (basis x)
  rw [← run_append, ← linearRun_apply]
  conv_lhs => arg 2; rw [expand]
  conv_rhs => rw [expand]
  simp only [map_sum, map_smul, linearRun_apply, act]

private theorem correct_undo_23 (k : ℕ) (ps : Polys (Seed k)) :
    Undoes (correct k ps) (reverse (correct k ps)) := by
  apply reverse_undo_of_real_basis_23
  intro x
  have split :
      basis x = tensor (tensor (basis fun s => x (.inl (.inl s))) (basis fun s => x (.inl (.inr s))))
          (basis fun w => x (.inr w)) := by
    rw [← tensor_basis, ← tensor_basis]
    congr 1
    funext w
    rcases w with (w | w) | w <;> rfl
  rw [split, correct, parallel_run, parallel_run, run_nil, run_nil, CodedPlacement.toggle_basis]
  simp only [conjKet_tensor, conjKet_basis]

theorem exteriorAt_undo (h : ℕ) (k : ℕ) (ps : Polys (Seed k))
    (ht : ∀ ts ∈ ps ++ codedWrites k, ∀ t ∈ ts, t.height ≤ h) :
    Undoes (exteriorAt (3 * h - 2) k ps) (reverse (exteriorAt (3 * h - 2) k ps)) := by
  have cleanupReflection :
      reflectionProgram (placeRows k ps (SmallClock.finishAt (3 * h - 2) ps (codedWrites k))) :=
    reflection_rename _ (reflection_parallel
      (SmallClock.finishAt_reflection h ps (codedWrites k) ht) reflection_nil)
  have eraseReflection : reflectionProgram (erase k ps) :=
    reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)
  unfold exteriorAt
  rw [reverse_append_23, reverse_append_23]
  exact append_undo (append_undo (reverse_undo _ cleanupReflection) (correct_undo_23 _ _))
    (reverse_undo _ eraseReflection)

/-! ## Shared helpers for zero states and logical states -/

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext y
  have key : y ∘ e = (fun _ => false) ↔ y = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      rw [h]
      rfl
  simp [relabel, basis, key]

private theorem place_append_23 (k : ℕ) (ps : Polys (Seed k))
    (p q : Program (Seed k ⊕ FactoryWorkFor k ps)) :
    placeRows k ps (p ++ q) = placeRows k ps p ++ placeRows k ps q := by
  have h (u : Program (Seed k ⊕ FactoryWorkFor k ps)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

private theorem uniform_seed_exact (k : ℕ) (ps : Polys (Seed k)) :
    run (parallel [SignedCube.uniformLayer] ([] : Program (FactoryWorkFor k ps)))
      (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
  rw [← zero_tensor, parallel_run, run_nil, ← clean_tensor]
  congr 1
  funext x
  exact SignedCube.uniform_action x

/-! ## Part 1: 23-layer arity-8 pairing factories (`3 ≤ k ≤ 8`) -/

def phases23 (k : ℕ) : Polys (Seed k) := splitCodedPhases 8 k
def negativePhases23 (k : ℕ) : Polys (Seed k) := replicateRows (phases23 k)

abbrev Work23 (k : ℕ) := WorkFor k (negativePhases23 k)
abbrev Register23 (k : ℕ) := RegisterFor k (negativePhases23 k)

theorem negative23_height (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    ∀ ts ∈ negativePhases23 k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 3 := by
  intro ts hts
  rcases List.mem_append.mp hts with h | h
  · obtain ⟨rs, hrs, hts⟩ := List.mem_flatMap.mp h
    obtain rfl := List.eq_of_mem_replicate hts
    exact split_coded_height_three k lo hi ts hrs
  · exact split_coded_rows_height_three k lo hi ts (List.mem_append_right _ h)

def mask23 (k : ℕ) : List Bool :=
  (phases23 k).flatMap fun _ => [true, false, false, false, false, false, false]

def downLen23 (k : ℕ) : ℕ :=
  (down [] (negativePhases23 k ++ codedWrites k)).length

def rawPositivePrefix23 (k : ℕ) : Program (Register23 k) :=
  placeRows k (negativePhases23 k)
    (maskedLeadingAt 7 SignedCube.uniformLayer (negativePhases23 k) (codedWrites k) (mask23 k))

def rawNegativePrefix23 (k : ℕ) : Program (Register23 k) :=
  placeRows k (negativePhases23 k)
    (leadingWithCenterAt 7 SignedCube.uniformLayer (negativePhases23 k) (codedWrites k)
      (Rows.center (negativePhases23 k) (codedWrites k)))

/-- 23-layer positive prefix for arities `3 ≤ k ≤ 8`, aligned so both
`EntranceClocks 23` and `ExitClocks (reverse ...)` hold unconditionally. -/
def positivePrefix23 (k : ℕ) : Program (Register23 k) :=
  alignedForward 7 (downLen23 k) (rawPositivePrefix23 k)

/-- 23-layer negative prefix for arities `3 ≤ k ≤ 8`, aligned so
`ExitClocks (reverse ...)` holds unconditionally at depth `≤ 23`. -/
def negativePrefix23 (k : ℕ) : Program (Register23 k) :=
  alignedForward 7 (downLen23 k) (rawNegativePrefix23 k)

/-- Shared Clifford exterior tail for `positivePrefix23` and `negativePrefix23`. -/
def commonTail23 (k : ℕ) : Program (Register23 k) :=
  exteriorAt 7 k (negativePhases23 k)

theorem positive_prefix23_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    depth (positivePrefix23 k) ≤ 23 := by
  apply alignedForward_depth
  · rw [rawPositivePrefix23, place_depth]
    exact masked_leading_at_depth 3 (by decide) _ _ _ _ (negative23_height k lo hi)
  · intro hs
    rw [rawPositivePrefix23, place_depth]
    have h := masked_leading_at_short_depth 3 (by decide) SignedCube.uniformLayer
      (negativePhases23 k) (codedWrites k) (mask23 k) (negative23_height k lo hi) hs
    exact Nat.add_le_add_right h 1

theorem negative_prefix23_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    depth (negativePrefix23 k) ≤ 23 := by
  apply alignedForward_depth
  · rw [rawNegativePrefix23, place_depth]
    exact leading_with_center_at_depth 3 (by decide) _ _ _ _
      (Rows.center_depth _ _) (negative23_height k lo hi)
  · intro hs
    rw [rawNegativePrefix23, place_depth]
    have h := leading_with_center_at_short_depth 3 (by decide) SignedCube.uniformLayer
      (negativePhases23 k) (codedWrites k) (Rows.center _ _)
      (Rows.center_depth _ _) (negative23_height k lo hi) hs
    exact Nat.add_le_add_right h 1

theorem reverse_negative_prefix23_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    depth (reverse (negativePrefix23 k)) ≤ 23 := by
  rw [reverse_depth]
  exact negative_prefix23_depth k lo hi

theorem common_tail23_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    depth (commonTail23 k) ≤ 15 :=
  exteriorAt_depth 3 (by decide) k _ (negative23_height k lo hi)

theorem common_tail23_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    GeneralClifford.IsClifford (commonTail23 k) :=
  exteriorAt_clifford 3 k _ (negative23_height k lo hi)

theorem reverse_common_tail23_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    GeneralClifford.IsClifford (reverse (commonTail23 k)) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact common_tail23_clifford k lo hi r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

theorem common_tail23_undo (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    Undoes (commonTail23 k) (reverse (commonTail23 k)) :=
  exteriorAt_undo 3 k _ (negative23_height k lo hi)

private theorem raw_positive23_exit_clocks (k : ℕ) (enough : 7 ≤ downLen23 k) :
    ExitClocks (reverse (rawPositivePrefix23 k)) := by
  unfold rawPositivePrefix23 placeRows
  exact ((exit_clocks_leadingWithCenterAt 3 (by decide) SignedCube.uniformLayer
    (negativePhases23 k) (codedWrites k) _ enough).reverseParallelLeft).reverseRename _

private theorem raw_negative23_exit_clocks (k : ℕ) (enough : 7 ≤ downLen23 k) :
    ExitClocks (reverse (rawNegativePrefix23 k)) := by
  unfold rawNegativePrefix23 placeRows
  exact ((exit_clocks_leadingWithCenterAt 3 (by decide) SignedCube.uniformLayer
    (negativePhases23 k) (codedWrites k) _ enough).reverseParallelLeft).reverseRename _

theorem exit_clocks_reverse_negativePrefix23 (k : ℕ) :
    ExitClocks (reverse (negativePrefix23 k)) :=
  alignedForward_exit_clocks_reverse (raw_negative23_exit_clocks k)

theorem exit_clocks_reverse_positivePrefix23 (k : ℕ) :
    ExitClocks (reverse (positivePrefix23 k)) :=
  alignedForward_exit_clocks_reverse (raw_positive23_exit_clocks k)

theorem entrance_clocks_positivePrefix23 (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    Relay.EntrancePrefill.EntranceClocks 23 (positivePrefix23 k) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (positive_prefix23_depth k lo hi)
    (fun _ => exit_clocks_reverse_positivePrefix23 k)

private theorem logical_phases23_eq (k : ℕ) (lo : 3 ≤ k) :
    logical k (phases23 k) = logical k (codedPhases k) := by
  unfold logical
  apply Finset.sum_congr rfl
  intro x _
  rw [phases23, split_coded_phase_eq_coded 8 k lo x]

private theorem logical_positive_ref (k : ℕ) (lo : 3 ≤ k + 1) :
    logical (k + 1) (phases23 (k + 1)) =
      tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))) := by
  rw [logical_phases23_eq (k + 1) lo]
  have h := WithPhases.positive_exact k lo
  rw [prepare_logical] at h
  funext y
  let z := fun _ : WorkFor (k + 1) (codedPhases (k + 1)) => false
  have e := congrFun h (Sum.elim y z)
  change logical (k + 1) (codedPhases (k + 1)) y * basis z z =
    tensor (basis (fun _ : Seed (k + 1) => false))
      (siteState (codedAmplitude k (Encoded.normalization k))) y * basis z z at e
  have bz : basis z z = 1 := by classical simp [basis]
  simpa only [bz, mul_one] using e

set_option maxHeartbeats 700000 in
private theorem positive23_logical (k : ℕ) :
    run (positivePrefix23 k ++ commonTail23 k) (basis fun _ => false) =
      tensor (logical k (phases23 k)) (basis (fun _ : Work23 k => false)) := by
  rw [run_append, positivePrefix23, alignedForward_run, ← run_append]
  let ps := negativePhases23 k
  let ws := codedWrites k
  let q := maskedLeadingAt 7 SignedCube.uniformLayer ps ws (mask23 k) ++
    SmallClock.finishAt 7 ps ws
  let start := basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)
  have prefix_action : run q start =
      ∑ x : Seed k → Bool, (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x (phases23 k)) •
        basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
    change run (maskedLeadingAt 7 SignedCube.uniformLayer ps ws (mask23 k) ++
      SmallClock.finishAt 7 ps ws) start = _
    rw [run_append, masked_finish_at_exact 7 _ _ _ _ _ _ (uniform_seed_exact k ps)]
    simp only [ps, ws, negativePhases23, mask23, first_mask_power_at]
  have initial : relabel (rowLayout k ps)
      (tensor start (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    change relabel (rowLayout k ps) (tensor (basis (fun _ => false)) (basis (fun _ => false))) = _
    rw [zero_tensor, relabel_zero]
  have split : rawPositivePrefix23 k ++ commonTail23 k =
      placeRows k ps q ++ (correct k ps ++ erase k ps) := by
    simp only [rawPositivePrefix23, commonTail23, exteriorAt, q, ps, ws, mask23,
      place_append_23, List.append_assoc]
  rw [← initial, split, run_append, place_exact, prefix_action]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x : Seed k → Bool, relabel (rowLayout k ps)
          (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  have expand : tensor (logical k (phases23 k)) (basis (fun _ : Work23 k => false)) =
      ∑ x : Seed k → Bool,
        (Slots.scale ^ Fintype.card (Seed k) * eighthRoot ^ power x (phases23 k)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
            (basis (fun _ : Work23 k => false)) := by
    funext w
    simp [logical, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [expand]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed k ⊕ FactoryWorkFor k ps)) :
      relabel (rowLayout k ps) (tensor (c • φ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout k ps) (tensor φ (basis (fun _ : DecoderWork k => false))) := by
    funext w
    simp [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

theorem positive23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (positivePrefix23 (k + 1) ++ commonTail23 (k + 1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work23 (k + 1) => false)) := by
  rw [positive23_logical, logical_positive_ref k lo]

theorem negative23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (negativePrefix23 (k + 1) ++ commonTail23 (k + 1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (conjKet (siteState (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : Work23 (k + 1) => false)) := by
  let actual := k + 1
  let ps := negativePhases23 actual
  let ws := codedWrites actual
  rw [run_append, negativePrefix23, alignedForward_run, ← run_append]
  have initial : relabel (rowLayout actual ps)
      (tensor (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false))
        (basis (fun _ : DecoderWork actual => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_zero]
  have split : rawNegativePrefix23 actual ++ commonTail23 actual =
      placeRows actual ps (leadingWithCenterAt 7 SignedCube.uniformLayer ps ws (Rows.center ps ws) ++
        SmallClock.finishAt 7 ps ws) ++ (correct actual ps ++ erase actual ps) := by
    simp only [rawNegativePrefix23, commonTail23, exteriorAt, ps, ws, place_append_23,
      List.append_assoc]
  have sameRow :
      run (leadingWithCenterAt 7 SignedCube.uniformLayer ps ws (Rows.center ps ws) ++
        SmallClock.finishAt 7 ps ws)
        (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false)) =
      run (rowProgram actual ps)
        (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false)) := by
    rw [run_append, leading_with_standard_center_at_finish 7 _ _ _ _ _ (uniform_seed_exact actual ps),
      rowProgram_run, uniform]
  have eqPrep : run (rawNegativePrefix23 actual ++ commonTail23 actual) (basis fun _ => false) =
      run (prepare actual ps) (basis fun _ => false) := by
    rw [← initial, split, run_append, place_exact, sameRow]
    symm
    rw [prepare, List.append_assoc, run_append, place_exact]
  rw [eqPrep, prepare_logical]
  have hneg : logical actual ps = conjKet (logical actual (phases23 actual)) :=
    logical_negative actual (phases23 actual)
  rw [hneg, logical_positive_ref k lo, conjKet_tensor, conjKet_basis]

theorem clear23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (reverse (commonTail23 (k + 1)) ++ reverse (negativePrefix23 (k + 1)))
      (tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work23 (k + 1) => false))) =
      basis fun _ => false := by
  rw [← reverse_append_23]
  apply (reverse_of_conj _ (basis fun _ => false) _ ?_).trans (conjKet_basis _)
  rw [negative23_exact k lo, conjKet_tensor, conjKet_tensor, conjKet_basis, conjKet_basis]

theorem suffix23_undo_prefix23 (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    run (reverse (negativePrefix23 (k + 1))) (run (positivePrefix23 (k + 1)) (basis fun _ => false)) =
      basis fun _ => false := by
  have cancel := clear23_exact k lo
  rw [← positive23_exact k lo, run_append, run_append, common_tail23_undo _ lo hi] at cancel
  exact cancel

/-! ## Part 2: 23-layer arity-8 terminal hot factories (`3 ≤ k + 1 ≤ 8`) -/

open TerminalBellBank (HotWires hotState)

abbrev HotScratch23 (k : ℕ) :=
  Seed (k + 1) ⊕ ((Fin (k + 1) ⊕ Fin (k + 1)) ⊕ Work23 (k + 1))

instance hotWire23Eq (k : ℕ) : DecidableEq (HotWires k) := Terminal.hotWireEq k

instance hotScratch23Eq (k : ℕ) : DecidableEq (HotScratch23 k) := by
  unfold HotScratch23
  infer_instance

def hotLayout23 (k : ℕ) : Register23 (k + 1) ≃ HotWires k ⊕ HotScratch23 k where
  toFun
    | .inl (.inl s) => .inr (.inl s)
    | .inl (.inr (.inl b)) => .inr (.inr (.inl b))
    | .inl (.inr (.inr q)) => .inl q
    | .inr w => .inr (.inr (.inr w))
  invFun
    | .inl q => .inl (.inr (.inr q))
    | .inr (.inl s) => .inl (.inl s)
    | .inr (.inr (.inl b)) => .inl (.inr (.inl b))
    | .inr (.inr (.inr w)) => .inr w
  left_inv := by rintro ((s | (b | q)) | w) <;> rfl
  right_inv := by rintro (q | (s | (b | w))) <;> rfl

def rawHotPrefix23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  (placeRows (k + 1) (negativePhases23 (k + 1))
    (maskedLeadingAt 7 (Terminal.seedLayer (k + 1)) (negativePhases23 (k + 1))
      (codedWrites (k + 1)) (mask23 (k + 1)))).map (Layer.rename (hotLayout23 k).toEmbedding)

def rawNegHotPrefix23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  (placeRows (k + 1) (negativePhases23 (k + 1))
    (leadingWithCenterAt 7 (Terminal.seedLayer (k + 1)) (negativePhases23 (k + 1))
      (codedWrites (k + 1)) (Rows.center (negativePhases23 (k + 1)) (codedWrites (k + 1))))).map
        (Layer.rename (hotLayout23 k).toEmbedding)

def hotPrefix23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  alignedForward 7 (downLen23 (k + 1)) (rawHotPrefix23 k)

def negHotPrefix23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  alignedForward 7 (downLen23 (k + 1)) (rawNegHotPrefix23 k)

def hotTail23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  (commonTail23 (k + 1)).map (Layer.rename (hotLayout23 k).toEmbedding)

def reverseHotExterior23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  reverse (hotTail23 k)

def reverseHotSuffix23 (k : ℕ) : Program (HotWires k ⊕ HotScratch23 k) :=
  reverse (negHotPrefix23 k)

theorem hot_prefix23_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    depth (hotPrefix23 k) ≤ 23 := by
  apply alignedForward_depth
  · simp only [rawHotPrefix23, depth, List.length_map]
    change depth (placeRows _ _ _) ≤ 23
    rw [place_depth]
    exact masked_leading_at_depth 3 (by decide) _ _ _ _ (negative23_height (k + 1) lo hi)
  · intro hs
    simp only [rawHotPrefix23, depth, List.length_map]
    change depth (placeRows _ _ _) + 1 ≤ 23
    rw [place_depth]
    have h := masked_leading_at_short_depth 3 (by decide) (Terminal.seedLayer (k + 1))
      (negativePhases23 (k + 1)) (codedWrites (k + 1)) (mask23 (k + 1))
      (negative23_height (k + 1) lo hi) hs
    exact Nat.add_le_add_right h 1

theorem reverse_hot_suffix23_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    depth (reverseHotSuffix23 k) ≤ 23 := by
  rw [reverseHotSuffix23, reverse_depth]
  apply alignedForward_depth
  · simp only [rawNegHotPrefix23, depth, List.length_map]
    change depth (placeRows _ _ _) ≤ 23
    rw [place_depth]
    exact leading_with_center_at_depth 3 (by decide) _ _ _ _
      (Rows.center_depth _ _) (negative23_height (k + 1) lo hi)
  · intro hs
    simp only [rawNegHotPrefix23, depth, List.length_map]
    change depth (placeRows _ _ _) + 1 ≤ 23
    rw [place_depth]
    have h := leading_with_center_at_short_depth 3 (by decide) (Terminal.seedLayer (k + 1))
      (negativePhases23 (k + 1)) (codedWrites (k + 1)) (Rows.center _ _)
      (Rows.center_depth _ _) (negative23_height (k + 1) lo hi) hs
    exact Nat.add_le_add_right h 1

theorem hot_tail23_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    depth (hotTail23 k) ≤ 15 := by
  simpa only [hotTail23, depth, List.length_map] using common_tail23_depth (k + 1) lo hi

theorem reverse_hot_exterior23_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    depth (reverseHotExterior23 k) ≤ 15 := by
  rw [reverseHotExterior23, reverse_depth]
  exact hot_tail23_depth k lo hi

theorem hot_tail23_clifford (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    GeneralClifford.IsClifford (hotTail23 k) :=
  map_clifford _ (common_tail23_clifford (k + 1) lo hi)

theorem reverse_hot_exterior23_clifford (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    GeneralClifford.IsClifford (reverseHotExterior23 k) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact hot_tail23_clifford k lo hi r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

private theorem raw_hot_prefix23_exit_clocks (k : ℕ) (enough : 7 ≤ downLen23 (k + 1)) :
    ExitClocks (reverse (rawHotPrefix23 k)) := by
  unfold rawHotPrefix23 placeRows
  exact (((exit_clocks_leadingWithCenterAt 3 (by decide) (Terminal.seedLayer (k + 1))
    (negativePhases23 (k + 1)) (codedWrites (k + 1)) _ enough).reverseParallelLeft).reverseRename
      _).reverseRename _

private theorem raw_neg_hot_prefix23_exit_clocks (k : ℕ) (enough : 7 ≤ downLen23 (k + 1)) :
    ExitClocks (reverse (rawNegHotPrefix23 k)) := by
  unfold rawNegHotPrefix23 placeRows
  exact (((exit_clocks_leadingWithCenterAt 3 (by decide) (Terminal.seedLayer (k + 1))
    (negativePhases23 (k + 1)) (codedWrites (k + 1)) _ enough).reverseParallelLeft).reverseRename
      _).reverseRename _

theorem exit_clocks_reverseHotSuffix23 (k : ℕ) :
    ExitClocks (reverseHotSuffix23 k) :=
  alignedForward_exit_clocks_reverse (raw_neg_hot_prefix23_exit_clocks k)

theorem exit_clocks_reverse_hotPrefix23 (k : ℕ) :
    ExitClocks (reverse (hotPrefix23 k)) :=
  alignedForward_exit_clocks_reverse (raw_hot_prefix23_exit_clocks k)

theorem entrance_clocks_hotPrefix23 (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 8) :
    Relay.EntrancePrefill.EntranceClocks 23 (hotPrefix23 k) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (hot_prefix23_depth k lo hi)
    (fun _ => exit_clocks_reverse_hotPrefix23 k)

private theorem terminal_seed_exact_23 (k : ℕ) (ps : Polys (Seed k)) :
    run (parallel [Terminal.seedLayer k] ([] : Program (FactoryWorkFor k ps)))
      (basis (fun _ : Seed k ⊕ FactoryWorkFor k ps => false)) = cleanInput (Terminal.seedState k) := by
  rw [← zero_tensor, parallel_run, run_nil, ← clean_tensor]
  apply congrArg cleanInput
  rw [← zero_tensor (A := Fin k) (B := Terminal.CodeWire k)]
  change run (parallel ([] : Program (Fin k)) [SignedCube.uniformLayer])
    (tensor (basis fun _ : Fin k => false) (basis fun _ : Terminal.CodeWire k => false)) = _
  rw [parallel_run, run_nil]
  simp only [Terminal.seedState]
  congr 1
  funext x
  exact SignedCube.uniform_action x

private theorem terminal_logical_phases23_eq (k : ℕ) (lo : 3 ≤ k) :
    Terminal.logicalWith k (phases23 k) = Terminal.logicalWith k (codedPhases k) := by
  unfold Terminal.logicalWith
  apply Finset.sum_congr rfl
  intro x _
  rw [phases23, split_coded_phase_eq_coded 8 k lo x]

private theorem terminal_logical_positive_ref (k : ℕ) (lo : 3 ≤ k + 1) :
    Terminal.logicalWith (k + 1) (phases23 (k + 1)) =
      tensor (basis (fun _ : Seed (k + 1) => false))
        (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  rw [terminal_logical_phases23_eq (k + 1) lo]
  have h : run (Terminal.prepareWith (k + 1) (codedPhases (k + 1))) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : WorkFor (k + 1) (codedPhases (k + 1)) => false)) :=
    Terminal.prepare_exact k lo
  rw [Terminal.prepare_logical] at h
  funext y
  let z := fun _ : WorkFor (k + 1) (codedPhases (k + 1)) => false
  have q := congrFun h (Sum.elim y z)
  change Terminal.logicalWith (k + 1) (codedPhases (k + 1)) y * basis z z =
    tensor (basis (fun _ : Seed (k + 1) => false))
      (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
        (hotState k (codedAmplitude k (Encoded.normalization k)))) y * basis z z at q
  have bz : basis z z = 1 := by classical simp [basis]
  simpa only [bz, mul_one] using q

private theorem root_star_23 : star eighthRoot = eighthRoot ^ 7 := by
  have e := congrArg Complex.normSq root_sq
  simp only [map_pow, Complex.normSq_I] at e
  have h : Complex.normSq eighthRoot = 1 := by
    nlinarith [Complex.normSq_nonneg eighthRoot]
  have unit : eighthRoot * star eighthRoot = 1 := by simpa [h] using Complex.mul_conj eighthRoot
  have ne : eighthRoot ≠ 0 := by intro he; simp [he] at unit
  apply mul_left_cancel₀ ne
  rw [unit, ← pow_succ']
  exact root_eight.symm

private theorem terminal_logical_negative_23 (k : ℕ) (ps : Polys (Seed k)) :
    Terminal.logicalWith k (replicateRows ps) = conjKet (Terminal.logicalWith k ps) := by
  have conj_seed (x : Seed k → Bool) : star (Terminal.seedState k x) = Terminal.seedState k x := by
    have s : star Slots.scale = Slots.scale := by simp [Slots.scale]
    change conjKet (Terminal.seedState k) x = _
    rw [Terminal.seedState, conjKet_tensor, conjKet_basis]
    simp only [tensor, conjKet, star_pow, s]
  rw [Terminal.logicalWith, Terminal.logicalWith, conjKet_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [conjKet_smul, conjKet_basis, star_mul, conj_seed, star_pow, root_star_23, ← pow_mul,
    replicate_rows_power, mul_comm (Terminal.seedState k x)]

set_option maxHeartbeats 700000 in
private theorem hot23_unplaced_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (placeRows (k + 1) (negativePhases23 (k + 1))
        (maskedLeadingAt 7 (Terminal.seedLayer (k + 1)) (negativePhases23 (k + 1))
          (codedWrites (k + 1)) (mask23 (k + 1))) ++ commonTail23 (k + 1))
        (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : Work23 (k + 1) => false)) := by
  let actual := k + 1
  let ps := negativePhases23 actual
  let ws := codedWrites actual
  let q := maskedLeadingAt 7 (Terminal.seedLayer actual) ps ws (mask23 actual) ++
    SmallClock.finishAt 7 ps ws
  let start := basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false)
  have prefix_action : run q start =
      ∑ x : Seed actual → Bool,
        (Terminal.seedState actual x * eighthRoot ^ power x (phases23 actual)) •
          basis (Sum.elim x (Sum.elim (fun _ => false) (writeBits x ps ws))) := by
    change run (maskedLeadingAt 7 (Terminal.seedLayer actual) ps ws (mask23 actual) ++
      SmallClock.finishAt 7 ps ws) start = _
    rw [run_append, masked_finish_at_exact 7 _ _ _ _ _ _ (terminal_seed_exact_23 actual ps)]
    simp only [ps, ws, negativePhases23, mask23, first_mask_power_at]
  have initial : relabel (rowLayout actual ps)
      (tensor start (basis (fun _ : DecoderWork actual => false))) = basis (fun _ => false) := by
    change relabel (rowLayout actual ps) (tensor (basis (fun _ => false)) (basis (fun _ => false))) = _
    rw [zero_tensor, relabel_zero]
  have split : placeRows actual ps
      (maskedLeadingAt 7 (Terminal.seedLayer actual) ps ws (mask23 actual)) ++
      commonTail23 actual = placeRows actual ps q ++ (correct actual ps ++ erase actual ps) := by
    simp only [commonTail23, exteriorAt, q, ps, ws, place_append_23, List.append_assoc]
  rw [← initial, split, run_append, place_exact, prefix_action]
  have port_sum (f : (Seed actual → Bool) → Ket (Seed actual ⊕ FactoryWorkFor actual ps)) :
      relabel (rowLayout actual ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork actual => false))) =
        ∑ x : Seed actual → Bool, relabel (rowLayout actual ps)
          (tensor (f x) (basis (fun _ : DecoderWork actual => false))) := by
    funext w
    simp [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum, ← terminal_logical_positive_ref k lo]
  have expand : tensor (Terminal.logicalWith actual (phases23 actual))
      (basis (fun _ : Work23 actual => false)) =
      ∑ x : Seed actual → Bool,
        (Terminal.seedState actual x * eighthRoot ^ power x (phases23 actual)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed actual) (controlledEncode actual x)))
            (basis (fun _ : Work23 actual => false)) := by
    funext w
    simp [Terminal.logicalWith, tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  rw [expand]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (φ : Ket (Seed actual ⊕ FactoryWorkFor actual ps)) :
      relabel (rowLayout actual ps) (tensor (c • φ) (basis (fun _ : DecoderWork actual => false))) =
        c • relabel (rowLayout actual ps) (tensor φ (basis (fun _ : DecoderWork actual => false))) := by
    funext w
    simp [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed, run_append, correct_basis, erase_basis]

theorem hot23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (hotPrefix23 k ++ hotTail23 k) (basis fun _ => false) =
      cleanInput (hotState k (codedAmplitude k (Encoded.normalization k))) := by
  rw [run_append, hotPrefix23, alignedForward_run, ← run_append,
    rawHotPrefix23, hotTail23, ← List.map_append, ← relabel_zero (hotLayout23 k), rename_run,
    hot23_unplaced_exact k lo, clean_tensor]
  have zeros : tensor (basis (fun _ : Seed (k + 1) => false))
      (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
        (basis (fun _ : Work23 (k + 1) => false))) =
        basis (fun _ : HotScratch23 k => false) := by
    rw [zero_tensor, zero_tensor]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k + 1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := hotState k (codedAmplitude k (Encoded.normalization k)) (z ∘ Sum.inl)
  let work := basis (fun _ : Work23 (k + 1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

private theorem neg_hot23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (negHotPrefix23 k ++ hotTail23 k) (basis fun _ => false) =
      conjKet (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  let actual := k + 1
  let ps := negativePhases23 actual
  let ws := codedWrites actual
  rw [run_append, negHotPrefix23, alignedForward_run, ← run_append,
    rawNegHotPrefix23, hotTail23, ← List.map_append, ← relabel_zero (hotLayout23 k), rename_run]
  have initial : relabel (rowLayout actual ps)
      (tensor (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false))
        (basis (fun _ : DecoderWork actual => false))) = basis (fun _ => false) := by
    rw [zero_tensor, relabel_zero]
  have split : placeRows actual ps
      (leadingWithCenterAt 7 (Terminal.seedLayer actual) ps ws (Rows.center ps ws)) ++
      commonTail23 actual =
      placeRows actual ps (leadingWithCenterAt 7 (Terminal.seedLayer actual) ps ws (Rows.center ps ws) ++
        SmallClock.finishAt 7 ps ws) ++ (correct actual ps ++ erase actual ps) := by
    simp only [commonTail23, exteriorAt, ps, ws, place_append_23, List.append_assoc]
  have sameRow :
      run (leadingWithCenterAt 7 (Terminal.seedLayer actual) ps ws (Rows.center ps ws) ++
        SmallClock.finishAt 7 ps ws)
        (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false)) =
      run (SeedClock.leadingWith (Terminal.seedLayer actual) ps ws ++ finish ps ws)
        (basis (fun _ : Seed actual ⊕ FactoryWorkFor actual ps => false)) := by
    rw [run_append, leading_with_standard_center_at_finish 7 _ _ _ _ _
      (terminal_seed_exact_23 actual ps), run_append, SeedClock.leading_with_run]
  have unplaced : run (placeRows actual ps
      (leadingWithCenterAt 7 (Terminal.seedLayer actual) ps ws (Rows.center ps ws)) ++
      commonTail23 actual) (basis fun _ => false) =
      run (Terminal.prepareWith actual ps) (basis fun _ => false) := by
    rw [← initial, split, run_append, place_exact, sameRow]
    symm
    rw [Terminal.prepareWith, run_append, place_exact]
  rw [unplaced, Terminal.prepare_logical]
  have hneg : Terminal.logicalWith actual ps = conjKet (Terminal.logicalWith actual (phases23 actual)) :=
    terminal_logical_negative_23 actual (phases23 actual)
  rw [hneg, terminal_logical_positive_ref k lo, conjKet_tensor, conjKet_tensor, conjKet_basis,
    conjKet_basis, clean_tensor, conjKet_tensor, conjKet_basis]
  have zeros : tensor (basis (fun _ : Seed (k + 1) => false))
      (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
        (basis (fun _ : Work23 (k + 1) => false))) =
        basis (fun _ : HotScratch23 k => false) := by
    rw [zero_tensor, zero_tensor]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k + 1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := conjKet (hotState k (codedAmplitude k (Encoded.normalization k))) (z ∘ Sum.inl)
  let work := basis (fun _ : Work23 (k + 1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

theorem clear_hot23_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (reverseHotExterior23 k ++ reverseHotSuffix23 k)
      (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) =
      basis fun _ => false := by
  have undo := reverse_of_conj _ _ _ (neg_hot23_exact k lo)
  simpa only [reverseHotExterior23, reverseHotSuffix23, reverse, List.reverse_append,
    List.map_append, conjKet_basis] using undo

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.SharedTail23

/-! ## Part 3: 23-layer SmallPaperFactory (`k ≤ 1`, using `leadingWithCenterAt 7`) -/

namespace DepthReduction.Efficient.Factory.SmallPaper23

open Circuit NativeBank Schedule Schedule.Rows GeneralClifford
open Pairing.PreparationUndo
open SmallPaper (Coordinates Register Work Seed Site phaseForests writeForests placeRows place_depth
  place_exact exterior exterior_depth exterior_clifford reverse_exterior_clifford
  height_three paper_real prepare prepare_exact uniform)
open Schedule.LeafFusion (leadingWithCenterAt leading_with_center_at_depth
  leading_with_center_at_short_depth leading_with_standard_center_at_finish)
open Schedule.TreeClock (ExitClocks exit_clocks_leadingWithCenterAt
  entrance_clocks_of_exit_clocks_reverse alignedForward alignedForward_run
  alignedForward_depth alignedForward_exit_clocks_reverse)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {k : ℕ}

def smallDownLen (c : Coordinates k) : ℕ :=
  (down [] (phaseForests c ++ writeForests c)).length

def rawPhasePrefix23 (c : Coordinates k) : Program (Register c) :=
  placeRows c (leadingWithCenterAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c)
    (Rows.center (phaseForests c) (writeForests c)))

/-- 23-layer phase prefix for `SmallPaper` (`k ≤ 1`), aligned so both
`EntranceClocks 23` and `ExitClocks (reverse ...)` hold unconditionally without
exceeding 23 layers (dropping the old `+1` `idle ::` overhead). -/
def phasePrefix23 (c : Coordinates k) : Program (Register c) :=
  alignedForward 7 (smallDownLen c) (rawPhasePrefix23 c)

def exterior23 (c : Coordinates k) : Program (Register c) := exterior c

def prepare23 (c : Coordinates k) : Program (Register c) :=
  phasePrefix23 c ++ exterior23 c

def unprepare23 (c : Coordinates k) : Program (Register c) :=
  reverse (prepare23 c)

def reversePrefix23 (c : Coordinates k) : Program (Register c) :=
  reverse (phasePrefix23 c)

def reverseExterior23 (c : Coordinates k) : Program (Register c) :=
  reverse (exterior23 c)

theorem unprepare23_split (c : Coordinates k) :
    unprepare23 c = reverseExterior23 c ++ reversePrefix23 c := by
  simp [unprepare23, prepare23, reverseExterior23, reversePrefix23, reverse]

theorem prefix23_depth (c : Coordinates k) (hk : k ≤ 1) :
    depth (phasePrefix23 c) ≤ 23 := by
  apply alignedForward_depth
  · rw [rawPhasePrefix23, place_depth]
    exact leading_with_center_at_depth 3 (by decide) _ _ _ _
      (Rows.center_depth _ _) (height_three c hk)
  · intro hs
    rw [rawPhasePrefix23, place_depth]
    have h := leading_with_center_at_short_depth 3 (by decide) SignedCube.uniformLayer
      (phaseForests c) (writeForests c) (Rows.center _ _)
      (Rows.center_depth _ _) (height_three c hk) hs
    exact Nat.add_le_add_right h 1

theorem reverse_prefix23_depth (c : Coordinates k) (hk : k ≤ 1) :
    depth (reversePrefix23 c) ≤ 23 := by
  rw [reversePrefix23, reverse_depth]
  exact prefix23_depth c hk

theorem exterior23_depth (c : Coordinates k) (hk : k ≤ 1) :
    depth (exterior23 c) ≤ 15 := exterior_depth c hk

theorem exterior23_clifford (c : Coordinates k) (hk : k ≤ 1) :
    IsClifford (exterior23 c) := exterior_clifford c hk

theorem reverse_exterior23_clifford (c : Coordinates k) (hk : k ≤ 1) :
    IsClifford (reverseExterior23 c) := reverse_exterior_clifford c hk

private theorem raw_small23_exit_clocks (c : Coordinates k) (enough : 7 ≤ smallDownLen c) :
    ExitClocks (reverse (rawPhasePrefix23 c)) := by
  unfold rawPhasePrefix23 SmallPaper.placeRows
  exact ((exit_clocks_leadingWithCenterAt 3 (by decide) SignedCube.uniformLayer
    (phaseForests c) (writeForests c) _ enough).reverseParallelLeft).reverseRename _

theorem exit_clocks_reversePrefix23 (c : Coordinates k) :
    ExitClocks (reversePrefix23 c) :=
  alignedForward_exit_clocks_reverse (raw_small23_exit_clocks c)

theorem entrance_clocks_phasePrefix23 (c : Coordinates k) (hk : k ≤ 1) :
    Relay.EntrancePrefill.EntranceClocks 23 (phasePrefix23 c) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (prefix23_depth c hk)
    (fun _ => exit_clocks_reversePrefix23 c)

private theorem small_zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem small_relabel_zero {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext y
  have key : y ∘ e = (fun _ => false) ↔ y = (fun _ => false) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      rw [h]
      rfl
  simp [relabel, basis, key]

private theorem small_place_append (c : Coordinates k)
    (p q : Program (Seed k ⊕ SmallPaper.FactoryWork c)) :
    placeRows c (p ++ q) = placeRows c p ++ placeRows c q := by
  have h (u : Program (Seed k ⊕ SmallPaper.FactoryWork c)) :
      parallel u ([] : Program (SmallPaper.Decoder.Work k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows, h, List.map_append]

theorem prepare23_exact (c : Coordinates k) :
    run (prepare23 c) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
        (basis (fun _ : Work c => false)) := by
  rw [prepare23, run_append, phasePrefix23, alignedForward_run, ← run_append]
  have seed : run (parallel [SignedCube.uniformLayer] ([] : Program (SmallPaper.FactoryWork c)))
      (basis (fun _ : Seed k ⊕ SmallPaper.FactoryWork c => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
    rw [← small_zero_tensor, parallel_run, run_nil, ← clean_tensor]
    congr 1
    funext x
    exact SignedCube.uniform_action x
  have init : relabel (SmallPaper.rowLayout c)
      (tensor (basis (fun _ : Seed k ⊕ SmallPaper.FactoryWork c => false))
        (basis (fun _ : SmallPaper.Decoder.Work k => false))) = basis (fun _ => false) := by
    rw [small_zero_tensor, small_relabel_zero]
  have split23 : rawPhasePrefix23 c ++ exterior23 c =
      placeRows c (leadingWithCenterAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c)
          (Rows.center (phaseForests c) (writeForests c)) ++
        SmallClock.finishAt 7 (phaseForests c) (writeForests c)) ++
      (SmallPaper.correct c ++ SmallPaper.erase c) := by
    simp only [rawPhasePrefix23, exterior23, exterior, small_place_append, List.append_assoc]
  have splitOld : prepare c =
      placeRows c (SmallClock.leadingWithAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c) ++
        SmallClock.finishAt 7 (phaseForests c) (writeForests c)) ++
      (SmallPaper.correct c ++ SmallPaper.erase c) := by
    simp only [prepare, SmallPaper.phasePrefix, exterior, small_place_append, List.append_assoc]
  have sameRow :
      run (leadingWithCenterAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c)
          (Rows.center (phaseForests c) (writeForests c)) ++
        SmallClock.finishAt 7 (phaseForests c) (writeForests c))
        (basis (fun _ : Seed k ⊕ SmallPaper.FactoryWork c => false)) =
      run (SmallClock.leadingWithAt 7 SignedCube.uniformLayer (phaseForests c) (writeForests c) ++
        SmallClock.finishAt 7 (phaseForests c) (writeForests c))
        (basis (fun _ : Seed k ⊕ SmallPaper.FactoryWork c => false)) := by
    rw [run_append, leading_with_standard_center_at_finish 7 _ _ _ _ _ seed,
      run_append, SmallClock.run_finishAt_same, SeedClock.leading_with_run]
  rw [← prepare_exact c, ← init, split23, splitOld, run_append, place_exact, sameRow]
  symm
  rw [run_append, place_exact]

theorem unprepare23_exact (c : Coordinates k) :
    run (unprepare23 c) (run (prepare23 c) (basis fun _ => false)) = basis (fun _ => false) := by
  let res := tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
    (basis (fun _ : Work c => false))
  have conj : conjKet res = res := by simp [res, conjKet_tensor, paper_real]
  have h : run (prepare23 c) (basis fun _ => false) = conjKet res := by
    rw [conj]
    exact prepare23_exact c
  rw [prepare23_exact, unprepare23]
  change run (reverse (prepare23 c)) res = _
  rw [reverse_of_conj _ _ _ h, conjKet_basis]

end
end DepthReduction.Efficient.Factory.SmallPaper23
