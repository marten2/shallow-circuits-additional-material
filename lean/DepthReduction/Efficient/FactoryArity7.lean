module

public import DepthReduction.Efficient.FactorySplitPhase
public import DepthReduction.Efficient.FactoryAnchorWrite
public import DepthReduction.Efficient.FactorySharedTail23
public import DepthReduction.Efficient.SmallPaperFactory

/-! # 17-layer height-2 factories for arities up to 7

Combines the height-2 degree-split phase rows (`splitCodedPhases 4 k`) with the
17-layer `AnchorWrite` engine (`2 + 6 + 5 + 4 = 17`), splitting `oneHotRows` at
`take 4` / `drop 4` for `3 ≤ k ≤ 7`, and builds:

1. 17-layer arity-7 pairing factories (`3 ≤ k ≤ 7`): `positivePrefix17`,
   `negativePrefix17`, `commonTail17`, with shared reflection tail, exact
   preparation and restoration, `ExitClocks`, and `EntranceClocks 17`.
2. 17-layer arity-7 terminal hot factories (`3 ≤ k + 1 ≤ 7`): `hotPrefix17`,
   `hotTail17`, `reverseHotExterior17`, `reverseHotSuffix17`, with exactness,
   `ExitClocks`, and `EntranceClocks 17`.
3. 17-layer `SmallPaper17` (`k ≤ 1`): degree-2 explicit write rows and
   degree-4 split Z-phase rows with `leadingWithCenterAt 4`, exactness,
   `ExitClocks`, and `EntranceClocks 17`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.Arity7

open Circuit NativeBank TemporaryAnd FamilyPreparation CodeSeed
open Pairing.PreparationUndo
open Schedule.AnchorWrite
open Schedule.TreeClock (ExitClocks entrance_clocks_of_exit_clocks_reverse
  alignedForward alignedForward_run alignedForward_depth alignedForward_exit_clocks_reverse)
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail (maskedPower)
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail23 (first_mask_power_at)
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

local instance arity7SeedEq (k : ℕ) : DecidableEq (Seed k) := FastDecoder.seedEq k
local instance arity7SiteEq (k : ℕ) : DecidableEq (Site k) := FastDecoder.siteEq k

/-! ## 1. Splitting `controlledEncodeRows` into height-2 `AnchorRow`s (`k ≤ 7`) -/

/-- Individual linear bit-equality tests for one one-hot column, lifted to `ControlledWire k`. -/
def bitTests (k : ℕ) (i : PhysicalColumns k) : List (Bank.Poly (ControlledWire k)) :=
  let label := bitsEquiv k (orient k (maskBits k i.1.val) i.2)
  (Finset.univ : Finset (Fin k)).toList.map fun j =>
    renamePoly Sum.inr
      (matchesBit (tableRows (lowPlanes k) k (j, rowMask k i.1)) (label.getLsbD j.val))

private theorem bitTests_linear (k : ℕ) (i : PhysicalColumns k)
    (p : Bank.Poly (ControlledWire k)) (hp : p ∈ bitTests k i) : Bank.degreeLE p 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact renamePoly_degree _ _ _ (matchesBit_degree _ _ (tableRows_linear _ _ _))

private theorem bitTests_exact (k : ℕ) (i : PhysicalColumns k) (x : ControlledWire k → Bool) :
    (bitTests k i).all (fun p => Bank.eval p x) = controlledEncode k x (.inr i) := by
  have h1 := oneHotRows_exact k (x ∘ Sum.inr) i
  rw [oneHotRows, multiplyRows_exact] at h1
  change _ = oneHotWord k (physicalSeedEquiv k (x ∘ Sum.inr)).val i
  rw [← h1]
  unfold bitTests
  rw [List.all_map, List.all_map]
  congr 1
  funext j
  exact renamePoly_exact Sum.inr _ x

/-- Split each encoded output column into an `AnchorRow` of two height-2 forests (`take 4` / `drop 4`). -/
def anchorRowOfColumn (k : ℕ) : ControlledColumn k → AnchorRow (ControlledWire k)
  | .inl (.inl j) => ⟨false, true, ofPoly (Bank.lit (.inl j)), []⟩
  | .inl (.inr j) => ⟨false, true, ofPoly (Bank.lit (.inl j)), []⟩
  | .inr i =>
    let pA := multiplyRows ((bitTests k i).take 4)
    let pB := multiplyRows ((bitTests k i).drop 4)
    ⟨bias pA, bias pB, ofPoly pA, ofPoly pB⟩

theorem anchorRowOfColumn_exact (k : ℕ) (i : ControlledColumn k) (x : ControlledWire k → Bool) :
    (anchorRowOfColumn k i).eval x = controlledEncode k x i := by
  rcases i with (j | j) | i
  · simp [anchorRowOfColumn, AnchorRow.eval, value, Junction.parity, ofPoly, Bank.lit, AndTree.ofList,
      AndTree.all, controlledEncode]
  · simp [anchorRowOfColumn, AnchorRow.eval, value, Junction.parity, ofPoly, Bank.lit, AndTree.ofList,
      AndTree.all, controlledEncode]
  · simp only [anchorRowOfColumn, AnchorRow.eval, ofPoly_value, multiplyRows_exact]
    rw [← List.all_append, List.take_append_drop]
    exact bitTests_exact k i x

theorem anchorRowOfColumn_height (k : ℕ) (hi : k ≤ 8) (i : ControlledColumn k) :
    (∀ t ∈ (anchorRowOfColumn k i).treesA, t.height ≤ 2) ∧
      (∀ t ∈ (anchorRowOfColumn k i).treesB, t.height ≤ 2) := by
  rcases i with (j | j) | i
  · constructor
    · exact ofPoly_height _ 2 (Bank.degree_mono (Bank.degree_lit _) (by decide))
    · intro t ht; exact False.elim (List.not_mem_nil ht)
  · constructor
    · exact ofPoly_height _ 2 (Bank.degree_mono (Bank.degree_lit _) (by decide))
    · intro t ht; exact False.elim (List.not_mem_nil ht)
  · have hlin := bitTests_linear k i
    have hlen : (bitTests k i).length = k := by simp [bitTests]
    have dA : Bank.degreeLE (multiplyRows ((bitTests k i).take 4)) 4 := by
      have h := multiplyRows_degree ((bitTests k i).take 4)
        (fun q hq => hlin q (List.mem_of_mem_take hq))
      exact Bank.degree_mono h (by simp [List.length_take])
    have dB : Bank.degreeLE (multiplyRows ((bitTests k i).drop 4)) 4 := by
      have h := multiplyRows_degree ((bitTests k i).drop 4)
        (fun q hq => hlin q (List.mem_of_mem_drop hq))
      exact Bank.degree_mono h (by simp [List.length_drop, hlen]; omega)
    exact ⟨ofPoly_height _ 2 dA, ofPoly_height _ 2 dB⟩

def anchorColumns (k : ℕ) : List (ControlledColumn k) := Finset.univ.toList

def anchorWrites17 (k : ℕ) : List (AnchorRow (ControlledWire k)) :=
  (anchorColumns k).map (anchorRowOfColumn k)

theorem anchorWrites17_height (k : ℕ) (hi : k ≤ 8) :
    ∀ r ∈ anchorWrites17 k, (∀ t ∈ r.treesA, t.height ≤ 2) ∧ (∀ t ∈ r.treesB, t.height ≤ 2) := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact anchorRowOfColumn_height k hi i

def colEquiv17 (k : ℕ) : Fin (anchorWrites17 k).length ≃ Site k :=
  (Fin.castOrderIso (List.length_map _)).toEquiv.trans
    (Equiv.ofBijective (fun i => (anchorColumns k).get i)
      ⟨fun i j h => (List.Nodup.get_inj_iff (Finset.nodup_toList _)).mp h,
       fun c => by
         have hm : c ∈ anchorColumns k := Finset.mem_toList.mpr (Finset.mem_univ c)
         obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
         exact ⟨i, hi⟩⟩)

theorem anchorWrites17_get (k : ℕ) (i : Fin (anchorWrites17 k).length) :
    (anchorWrites17 k).get i = anchorRowOfColumn k (colEquiv17 k i) := by
  simp [anchorWrites17, colEquiv17]

/-! ## 2. Physical placement for the AnchorWrite factory -/

abbrev FactoryWork17 (k : ℕ) (ps : Polys (Seed k)) := BankWork ps (anchorWrites17 k)

def address17 (k : ℕ) (ps : Polys (Seed k)) : Site k ↪ FactoryWork17 k ps where
  toFun i := .inr (anchorAddress (anchorWrites17 k) ((colEquiv17 k).symm i))
  inj' := by
    intro i j he
    apply (colEquiv17 k).symm.injective
    exact Option.some.inj <| by
      have h := congrArg (anchorIndex (anchorWrites17 k)) (Sum.inr.inj he)
      simpa only [anchor_index_address] using h

abbrev Scratch17 (k : ℕ) (ps : Polys (Seed k)) :=
  {w : FactoryWork17 k ps // w ∉ Set.range (address17 k ps)}

def layout17 (k : ℕ) (ps : Polys (Seed k)) : Site k ⊕ Scratch17 k ps ≃ FactoryWork17 k ps :=
  (Equiv.sumCongr (Equiv.ofInjective (address17 k ps) (address17 k ps).injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (address17 k ps)))

theorem write_word17 (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    (Sum.elim (fun _ => false) (anchorResultWord x (anchorWrites17 k))) ∘ layout17 k ps =
      Sum.elim (controlledEncode k x) (fun _ => false) := by
  funext q
  cases q with
  | inl i =>
    change anchorResultWord x (anchorWrites17 k)
      (anchorAddress (anchorWrites17 k) ((colEquiv17 k).symm i)) = controlledEncode k x i
    simp only [anchorResultWord_at, anchor_index_address]
    rw [anchorWrites17_get, Equiv.apply_symm_apply, anchorRowOfColumn_exact]
  | inr w =>
    change (Sum.elim (fun _ => false) (anchorResultWord x (anchorWrites17 k))) w.val = false
    rcases w with ⟨w | w, hw⟩
    · rfl
    · change anchorResultWord x (anchorWrites17 k) w = false
      rw [anchorResultWord_at]
      cases h : anchorIndex (anchorWrites17 k) w with
      | none => rfl
      | some j =>
        exfalso
        apply hw
        refine ⟨colEquiv17 k j, ?_⟩
        change Sum.inr (anchorAddress (anchorWrites17 k)
          ((colEquiv17 k).symm (colEquiv17 k j))) = _
        rw [Equiv.symm_apply_apply, anchor_address_of_index _ _ _ h]

abbrev WorkFor17 (k : ℕ) (ps : Polys (Seed k)) := DecoderWork k ⊕ Scratch17 k ps
abbrev RegisterFor17 (k : ℕ) (ps : Polys (Seed k)) := CodedPlacement.Logical k ⊕ WorkFor17 k ps

def rowLayout17 (k : ℕ) (ps : Polys (Seed k)) :
    ((Seed k ⊕ FactoryWork17 k ps) ⊕ DecoderWork k) ≃ RegisterFor17 k ps :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (layout17 k ps).symm).trans
    (Equiv.sumAssoc _ _ _).symm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

def placeRows17 (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWork17 k ps)) :
    Program (RegisterFor17 k ps) :=
  (parallel p ([] : Program (DecoderWork k))).map (Layer.rename (rowLayout17 k ps).toEmbedding)

theorem place17_depth (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWork17 k ps)) :
    depth (placeRows17 k ps p) = depth p := by
  simp only [placeRows17, depth, List.length_map]
  change depth (parallel p ([] : Program (DecoderWork k))) = depth p
  rw [parallel_depth, show depth ([] : Program (DecoderWork k)) = 0 from rfl, Nat.max_zero]

theorem place17_exact (k : ℕ) (ps : Polys (Seed k)) (p : Program (Seed k ⊕ FactoryWork17 k ps))
    (ψ : Ket (Seed k ⊕ FactoryWork17 k ps)) :
    run (placeRows17 k ps p)
        (relabel (rowLayout17 k ps) (tensor ψ (basis (fun _ : DecoderWork k => false)))) =
      relabel (rowLayout17 k ps) (tensor (run p ψ) (basis (fun _ : DecoderWork k => false))) := by
  rw [placeRows17, rename_run, parallel_run, run_nil]

private theorem relabel_basis_17 {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext y
  have key : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (e.symm i)
    · intro h; rw [h]; funext i; simp [Function.comp_def]
  simp [relabel, basis, key]

theorem word_placed17 (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    relabel (rowLayout17 k ps)
      (tensor (basis (Sum.elim x (Sum.elim (fun _ => false) (anchorResultWord x (anchorWrites17 k)))))
        (basis (fun _ : DecoderWork k => false))) =
      tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : WorkFor17 k ps => false)) := by
  rw [← tensor_basis, ← tensor_basis, relabel_basis_17]
  congr 1
  funext w
  rcases w with (i | i) | (d | a)
  · rfl
  · exact congrFun (write_word17 k ps x) (Sum.inl i)
  · rfl
  · exact congrFun (write_word17 k ps x) (Sum.inr a)

def erase17 (k : ℕ) (ps : Polys (Seed k)) : Program (RegisterFor17 k ps) :=
  (parallel (FastDecoder.compile k) ([] : Program (Scratch17 k ps))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

theorem erase17_depth (k : ℕ) (ps : Polys (Seed k)) : depth (erase17 k ps) ≤ 5 := by
  simp only [erase17, depth, List.length_map]
  change depth (parallel (FastDecoder.compile k) ([] : Program (Scratch17 k ps))) ≤ _
  rw [parallel_depth, FastDecoder.compile_depth]
  simp [depth]

private theorem zero_tensor_17 {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  congr 1
  funext w
  cases w <;> rfl

private theorem relabel_zero_17 {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext y
  have key : y ∘ e = (fun _ => false) ↔ y = (fun _ => false) := by
    constructor
    · intro h; funext i; simpa using congrFun h (e.symm i)
    · intro h; rw [h]; rfl
  simp [relabel, basis, key]

theorem erase17_basis (k : ℕ) (ps : Polys (Seed k)) (x : Seed k → Bool) :
    run (erase17 k ps)
        (tensor (basis (Sum.elim x (controlledEncode k x))) (basis (fun _ : WorkFor17 k ps => false))) =
      tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
        (basis (fun _ : WorkFor17 k ps => false)) := by
  let E := Equiv.sumAssoc (CodedPlacement.Logical k) (DecoderWork k) (Scratch17 k ps)
  have shuffle (ψ : Ket (CodedPlacement.Logical k)) :
      relabel E (tensor (cleanInput (A := DecoderWork k) ψ) (basis (fun _ : Scratch17 k ps => false))) =
        tensor ψ (basis (fun _ : WorkFor17 k ps => false)) := by
    rw [clean_tensor, ← zero_tensor_17]
    funext w
    change (ψ (w ∘ Sum.inl) * basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl)) *
      basis (fun _ : Scratch17 k ps => false) (w ∘ Sum.inr ∘ Sum.inr) =
      ψ (w ∘ Sum.inl) * (basis (fun _ : DecoderWork k => false) (w ∘ Sum.inr ∘ Sum.inl) *
        basis (fun _ : Scratch17 k ps => false) (w ∘ Sum.inr ∘ Sum.inr))
    exact mul_assoc _ _ _
  rw [erase17, ← shuffle, rename_run, parallel_run, run_nil, FastDecoder.erase_basis, shuffle]

private theorem place17_append (k : ℕ) (ps : Polys (Seed k))
    (p q : Program (Seed k ⊕ FactoryWork17 k ps)) :
    placeRows17 k ps (p ++ q) = placeRows17 k ps p ++ placeRows17 k ps q := by
  have h (u : Program (Seed k ⊕ FactoryWork17 k ps)) :
      parallel u ([] : Program (DecoderWork k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows17, h, List.map_append]

private theorem maskedPower_nil_mask {X : Type} (x : X → Bool) (ps : Polys X) :
    maskedPower x ps [] = power x ps := by
  induction ps with
  | nil => rfl
  | cons ts ps ih =>
    simp only [maskedPower, List.headD_nil, List.tail_nil, ite_true, power, List.map_cons,
      List.sum_cons, ih]

/-! ## 3. Part 1: 17-layer arity-7 pairing factories (`3 ≤ k ≤ 7`) -/

def phases17 (k : ℕ) : Polys (Seed k) := splitCodedPhases 4 k
def negativePhases17 (k : ℕ) : Polys (Seed k) := replicateRows (phases17 k)

abbrev Work17 (k : ℕ) := WorkFor17 k (negativePhases17 k)
abbrev Register17 (k : ℕ) := RegisterFor17 k (negativePhases17 k)

theorem negative17_height (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    ∀ ts ∈ negativePhases17 k, ∀ t ∈ ts, t.height ≤ 2 := by
  intro ts hts
  obtain ⟨rs, hrs, hts⟩ := List.mem_flatMap.mp hts
  obtain rfl := List.eq_of_mem_replicate hts
  exact split_coded_height_two k lo hi ts hrs

def mask17 (k : ℕ) : List Bool :=
  (phases17 k).flatMap fun _ => [true, false, false, false, false, false, false]

def downLen17 (k : ℕ) : ℕ :=
  (bankDown (negativePhases17 k) (anchorWrites17 k)).length

def rawPositivePrefix17 (k : ℕ) : Program (Register17 k) :=
  placeRows17 k (negativePhases17 k)
    (anchorLeadingAt 4 SignedCube.uniformLayer (negativePhases17 k) (anchorWrites17 k) (mask17 k))

def rawNegativePrefix17 (k : ℕ) : Program (Register17 k) :=
  placeRows17 k (negativePhases17 k)
    (anchorLeadingAt 4 SignedCube.uniformLayer (negativePhases17 k) (anchorWrites17 k) [])

def positivePrefix17 (k : ℕ) : Program (Register17 k) :=
  alignedForward 4 (downLen17 k) (rawPositivePrefix17 k)

def negativePrefix17 (k : ℕ) : Program (Register17 k) :=
  alignedForward 4 (downLen17 k) (rawNegativePrefix17 k)

/-- Pure-reflection exterior tail shared by `positivePrefix17` and `negativePrefix17`
(depth `≤ 11`, no X-correction needed!). -/
def commonTail17 (k : ℕ) : Program (Register17 k) :=
  placeRows17 k (negativePhases17 k) (anchorFinishAt 4 (negativePhases17 k) (anchorWrites17 k)) ++
    erase17 k (negativePhases17 k)

theorem positive_prefix17_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    depth (positivePrefix17 k) ≤ 17 := by
  apply alignedForward_depth
  · rw [rawPositivePrefix17, place17_depth]
    exact anchor_leading_depth 2 (by decide) _ _ _ _
      (negative17_height k lo hi) (anchorWrites17_height k (by omega))
  · intro hs
    rw [rawPositivePrefix17, place17_depth]
    have h := anchor_leading_short_depth 2 (by decide) SignedCube.uniformLayer
      (negativePhases17 k) (anchorWrites17 k) (mask17 k)
      (negative17_height k lo hi) (anchorWrites17_height k (by omega)) hs
    exact Nat.add_le_add_right h 1

theorem negative_prefix17_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    depth (negativePrefix17 k) ≤ 17 := by
  apply alignedForward_depth
  · rw [rawNegativePrefix17, place17_depth]
    exact anchor_leading_depth 2 (by decide) _ _ _ _
      (negative17_height k lo hi) (anchorWrites17_height k (by omega))
  · intro hs
    rw [rawNegativePrefix17, place17_depth]
    have h := anchor_leading_short_depth 2 (by decide) SignedCube.uniformLayer
      (negativePhases17 k) (anchorWrites17 k) []
      (negative17_height k lo hi) (anchorWrites17_height k (by omega)) hs
    exact Nat.add_le_add_right h 1

theorem reverse_negative_prefix17_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    depth (reverse (negativePrefix17 k)) ≤ 17 := by
  rw [reverse_depth]
  exact negative_prefix17_depth k lo hi

theorem common_tail17_depth (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    depth (commonTail17 k) ≤ 11 := by
  have hf := anchor_finish_depth 2 (by decide) (negativePhases17 k) (anchorWrites17 k)
    (negative17_height k lo hi) (anchorWrites17_height k (by omega))
  change depth (anchorFinishAt 4 (negativePhases17 k) (anchorWrites17 k)) ≤ 6 at hf
  have he := erase17_depth k (negativePhases17 k)
  simp only [commonTail17, depth, List.length_append] at ⊢
  change depth (placeRows17 k _ _) + depth (erase17 k _) ≤ 11
  rw [place17_depth]
  omega

theorem common_tail17_reflection (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    reflectionProgram (commonTail17 k) := by
  unfold commonTail17
  apply reflection_append
  · exact reflection_rename _ (reflection_parallel
      (anchor_finish_reflection 2 _ _ (negative17_height k lo hi)
        (anchorWrites17_height k (by omega))) reflection_nil)
  · exact reflection_rename _ (reflection_parallel (FastDecoder.compile_reflection k) reflection_nil)

theorem common_tail17_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    GeneralClifford.IsClifford (commonTail17 k) := by
  intro l hl g hg i e
  subst g
  exact common_tail17_reflection k lo hi l hl _ hg

theorem reverse_common_tail17_clifford (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    GeneralClifford.IsClifford (reverse (commonTail17 k)) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact common_tail17_clifford k lo hi r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

theorem common_tail17_undo (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    Undoes (commonTail17 k) (reverse (commonTail17 k)) :=
  reverse_undo _ (common_tail17_reflection k lo hi)

private theorem raw_positive17_exit_clocks (k : ℕ) (enough : 4 ≤ downLen17 k) :
    ExitClocks (reverse (rawPositivePrefix17 k)) := by
  unfold rawPositivePrefix17 placeRows17
  exact ((exit_clocks_anchorLeadingAt 2 (by decide) SignedCube.uniformLayer
    (negativePhases17 k) (anchorWrites17 k) (mask17 k) enough).reverseParallelLeft).reverseRename _

private theorem raw_negative17_exit_clocks (k : ℕ) (enough : 4 ≤ downLen17 k) :
    ExitClocks (reverse (rawNegativePrefix17 k)) := by
  unfold rawNegativePrefix17 placeRows17
  exact ((exit_clocks_anchorLeadingAt 2 (by decide) SignedCube.uniformLayer
    (negativePhases17 k) (anchorWrites17 k) [] enough).reverseParallelLeft).reverseRename _

theorem exit_clocks_reverse_negativePrefix17 (k : ℕ) :
    ExitClocks (reverse (negativePrefix17 k)) :=
  alignedForward_exit_clocks_reverse (raw_negative17_exit_clocks k)

theorem exit_clocks_reverse_positivePrefix17 (k : ℕ) :
    ExitClocks (reverse (positivePrefix17 k)) :=
  alignedForward_exit_clocks_reverse (raw_positive17_exit_clocks k)

theorem entrance_clocks_positivePrefix17 (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    Relay.EntrancePrefill.EntranceClocks 17 (positivePrefix17 k) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (positive_prefix17_depth k lo hi)
    (fun _ => exit_clocks_reverse_positivePrefix17 k)

private theorem logical_phases17_eq (k : ℕ) (lo : 3 ≤ k) :
    logical k (phases17 k) = logical k (codedPhases k) := by
  unfold logical
  apply Finset.sum_congr rfl
  intro x _
  rw [phases17, split_coded_phase_eq_coded 4 k lo x]

private theorem logical_positive17_ref (k : ℕ) (lo : 3 ≤ k + 1) :
    logical (k + 1) (phases17 (k + 1)) =
      tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))) := by
  rw [logical_phases17_eq (k + 1) lo]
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

private theorem anchor_uniform_seed_exact (k : ℕ) (ps : Polys (Seed k)) :
    run (parallel [SignedCube.uniformLayer] ([] : Program (FactoryWork17 k ps)))
      (basis (fun _ : Seed k ⊕ FactoryWork17 k ps => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
  rw [← zero_tensor_17, parallel_run, run_nil, ← clean_tensor]
  congr 1
  funext x
  exact SignedCube.uniform_action x

set_option maxHeartbeats 700000 in
private theorem anchor_placed_logical (k : ℕ) (mask : List Bool)
    (seed : Layer (Seed k)) (φ : Ket (Seed k))
    (hseed : run (parallel [seed] ([] : Program (FactoryWork17 k (negativePhases17 k))))
      (basis (fun _ : Seed k ⊕ FactoryWork17 k (negativePhases17 k) => false)) = cleanInput φ) :
    run (placeRows17 k (negativePhases17 k)
          (anchorLeadingAt 4 seed (negativePhases17 k) (anchorWrites17 k) mask) ++
        commonTail17 k)
        (basis fun _ => false) =
      tensor
        (∑ x : Seed k → Bool, (φ x * eighthRoot ^ maskedPower x (negativePhases17 k) mask) •
          basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
        (basis (fun _ : Work17 k => false)) := by
  let ps := negativePhases17 k
  let as := anchorWrites17 k
  let start := basis (fun _ : Seed k ⊕ FactoryWork17 k ps => false)
  have initial : relabel (rowLayout17 k ps)
      (tensor start (basis (fun _ : DecoderWork k => false))) = basis (fun _ => false) := by
    change relabel (rowLayout17 k ps) (tensor (basis (fun _ => false)) (basis (fun _ => false))) = _
    rw [zero_tensor_17, relabel_zero_17]
  have split : placeRows17 k ps (anchorLeadingAt 4 seed ps as mask) ++ commonTail17 k =
      placeRows17 k ps (anchorLeadingAt 4 seed ps as mask ++ anchorFinishAt 4 ps as) ++
        erase17 k ps := by
    simp only [commonTail17, ps, as, place17_append, List.append_assoc]
  rw [← initial, split, run_append, place17_exact, run_append,
    anchor_factory_exact 4 seed ps as mask start φ hseed]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWork17 k ps)) :
      relabel (rowLayout17 k ps) (tensor (∑ x, f x) (basis (fun _ : DecoderWork k => false))) =
        ∑ x : Seed k → Bool, relabel (rowLayout17 k ps)
          (tensor (f x) (basis (fun _ : DecoderWork k => false))) := by
    funext w; simp [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum]
  have expand : tensor
      (∑ x : Seed k → Bool, (φ x * eighthRoot ^ maskedPower x ps mask) •
        basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
      (basis (fun _ : Work17 k => false)) =
      ∑ x : Seed k → Bool, (φ x * eighthRoot ^ maskedPower x ps mask) •
        tensor (basis (ResourceEncoding.outputWord (A := Seed k) (controlledEncode k x)))
          (basis (fun _ : Work17 k => false)) := by
    funext w
    simp [tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [expand]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (c : ℂ) (χ : Ket (Seed k ⊕ FactoryWork17 k ps)) :
      relabel (rowLayout17 k ps) (tensor (c • χ) (basis (fun _ : DecoderWork k => false))) =
        c • relabel (rowLayout17 k ps) (tensor χ (basis (fun _ : DecoderWork k => false))) := by
    funext w; simp [relabel, tensor, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [scalar, map_smul, linearRun_apply, word_placed17, erase17_basis]

theorem positive17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (positivePrefix17 (k + 1) ++ commonTail17 (k + 1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work17 (k + 1) => false)) := by
  rw [run_append, positivePrefix17, alignedForward_run, ← run_append, rawPositivePrefix17,
    anchor_placed_logical (k + 1) (mask17 (k + 1)) SignedCube.uniformLayer _
      (anchor_uniform_seed_exact (k + 1) _)]
  have hlog : (∑ x : Seed (k + 1) → Bool,
        (Slots.scale ^ Fintype.card (Seed (k + 1)) *
            eighthRoot ^ maskedPower x (negativePhases17 (k + 1)) (mask17 (k + 1))) •
          basis (ResourceEncoding.outputWord (A := Seed (k + 1)) (controlledEncode (k + 1) x))) =
      logical (k + 1) (phases17 (k + 1)) := by
    unfold logical
    apply Finset.sum_congr rfl
    intro x _
    simp only [negativePhases17, mask17, first_mask_power_at]
  rw [hlog, logical_positive17_ref k lo]

theorem negative17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (negativePrefix17 (k + 1) ++ commonTail17 (k + 1)) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (conjKet (siteState (codedAmplitude k (Encoded.normalization k)))))
        (basis (fun _ : Work17 (k + 1) => false)) := by
  rw [run_append, negativePrefix17, alignedForward_run, ← run_append, rawNegativePrefix17,
    anchor_placed_logical (k + 1) [] SignedCube.uniformLayer _
      (anchor_uniform_seed_exact (k + 1) _)]
  have hlog : (∑ x : Seed (k + 1) → Bool,
        (Slots.scale ^ Fintype.card (Seed (k + 1)) *
            eighthRoot ^ maskedPower x (negativePhases17 (k + 1)) []) •
          basis (ResourceEncoding.outputWord (A := Seed (k + 1)) (controlledEncode (k + 1) x))) =
      logical (k + 1) (negativePhases17 (k + 1)) := by
    unfold logical
    apply Finset.sum_congr rfl
    intro x _
    rw [maskedPower_nil_mask]
  rw [hlog, negativePhases17, logical_negative, logical_positive17_ref k lo,
    conjKet_tensor, conjKet_basis]

private theorem reverse_append_17 {W : Type} [DecidableEq W] (p q : Program W) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp only [reverse, List.reverse_append, List.map_append]

theorem clear17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (reverse (commonTail17 (k + 1)) ++ reverse (negativePrefix17 (k + 1)))
      (tensor (tensor (basis (fun _ : Seed (k + 1) => false))
        (siteState (codedAmplitude k (Encoded.normalization k))))
        (basis (fun _ : Work17 (k + 1) => false))) =
      basis fun _ => false := by
  rw [← reverse_append_17]
  apply (reverse_of_conj _ (basis fun _ => false) _ ?_).trans (conjKet_basis _)
  rw [negative17_exact k lo, conjKet_tensor, conjKet_tensor, conjKet_basis, conjKet_basis]

theorem suffix17_undo_prefix17 (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    run (reverse (negativePrefix17 (k + 1))) (run (positivePrefix17 (k + 1)) (basis fun _ => false)) =
      basis fun _ => false := by
  have cancel := clear17_exact k lo
  rw [← positive17_exact k lo, run_append, run_append, common_tail17_undo _ lo hi] at cancel
  exact cancel

/-! ## 4. Part 2: 17-layer arity-7 terminal hot factories (`3 ≤ k + 1 ≤ 7`) -/

open TerminalBellBank (HotWires hotState)

abbrev HotScratch17 (k : ℕ) :=
  Seed (k + 1) ⊕ ((Fin (k + 1) ⊕ Fin (k + 1)) ⊕ Work17 (k + 1))

instance hotWire17Eq (k : ℕ) : DecidableEq (HotWires k) := Terminal.hotWireEq k

instance hotScratch17Eq (k : ℕ) : DecidableEq (HotScratch17 k) := by
  unfold HotScratch17
  infer_instance

def hotLayout17 (k : ℕ) : Register17 (k + 1) ≃ HotWires k ⊕ HotScratch17 k where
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

def rawHotPrefix17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  (placeRows17 (k + 1) (negativePhases17 (k + 1))
    (anchorLeadingAt 4 (Terminal.seedLayer (k + 1)) (negativePhases17 (k + 1))
      (anchorWrites17 (k + 1)) (mask17 (k + 1)))).map (Layer.rename (hotLayout17 k).toEmbedding)

def rawNegHotPrefix17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  (placeRows17 (k + 1) (negativePhases17 (k + 1))
    (anchorLeadingAt 4 (Terminal.seedLayer (k + 1)) (negativePhases17 (k + 1))
      (anchorWrites17 (k + 1)) [])).map (Layer.rename (hotLayout17 k).toEmbedding)

def hotPrefix17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  alignedForward 4 (downLen17 (k + 1)) (rawHotPrefix17 k)

def negHotPrefix17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  alignedForward 4 (downLen17 (k + 1)) (rawNegHotPrefix17 k)

def hotTail17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  (commonTail17 (k + 1)).map (Layer.rename (hotLayout17 k).toEmbedding)

def reverseHotExterior17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  reverse (hotTail17 k)

def reverseHotSuffix17 (k : ℕ) : Program (HotWires k ⊕ HotScratch17 k) :=
  reverse (negHotPrefix17 k)

theorem hot_prefix17_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    depth (hotPrefix17 k) ≤ 17 := by
  apply alignedForward_depth
  · simp only [rawHotPrefix17, depth, List.length_map]
    change depth (placeRows17 _ _ _) ≤ 17
    rw [place17_depth]
    exact anchor_leading_depth 2 (by decide) _ _ _ _
      (negative17_height (k + 1) lo hi) (anchorWrites17_height (k + 1) (by omega))
  · intro hs
    simp only [rawHotPrefix17, depth, List.length_map]
    change depth (placeRows17 _ _ _) + 1 ≤ 17
    rw [place17_depth]
    have h := anchor_leading_short_depth 2 (by decide) (Terminal.seedLayer (k + 1))
      (negativePhases17 (k + 1)) (anchorWrites17 (k + 1)) (mask17 (k + 1))
      (negative17_height (k + 1) lo hi) (anchorWrites17_height (k + 1) (by omega)) hs
    exact Nat.add_le_add_right h 1

theorem reverse_hot_suffix17_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    depth (reverseHotSuffix17 k) ≤ 17 := by
  rw [reverseHotSuffix17, reverse_depth]
  apply alignedForward_depth
  · simp only [rawNegHotPrefix17, depth, List.length_map]
    change depth (placeRows17 _ _ _) ≤ 17
    rw [place17_depth]
    exact anchor_leading_depth 2 (by decide) _ _ _ _
      (negative17_height (k + 1) lo hi) (anchorWrites17_height (k + 1) (by omega))
  · intro hs
    simp only [rawNegHotPrefix17, depth, List.length_map]
    change depth (placeRows17 _ _ _) + 1 ≤ 17
    rw [place17_depth]
    have h := anchor_leading_short_depth 2 (by decide) (Terminal.seedLayer (k + 1))
      (negativePhases17 (k + 1)) (anchorWrites17 (k + 1)) []
      (negative17_height (k + 1) lo hi) (anchorWrites17_height (k + 1) (by omega)) hs
    exact Nat.add_le_add_right h 1

theorem hot_tail17_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    depth (hotTail17 k) ≤ 11 := by
  simpa only [hotTail17, depth, List.length_map] using common_tail17_depth (k + 1) lo hi

theorem reverse_hot_exterior17_depth (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    depth (reverseHotExterior17 k) ≤ 11 := by
  rw [reverseHotExterior17, reverse_depth]
  exact hot_tail17_depth k lo hi

theorem hot_tail17_clifford (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    GeneralClifford.IsClifford (hotTail17 k) :=
  map_clifford _ (common_tail17_clifford (k + 1) lo hi)

theorem reverse_hot_exterior17_clifford (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    GeneralClifford.IsClifford (reverseHotExterior17 k) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact hot_tail17_clifford k lo hi r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

private theorem raw_hot_prefix17_exit_clocks (k : ℕ) (enough : 4 ≤ downLen17 (k + 1)) :
    ExitClocks (reverse (rawHotPrefix17 k)) := by
  unfold rawHotPrefix17 placeRows17
  exact (((exit_clocks_anchorLeadingAt 2 (by decide) (Terminal.seedLayer (k + 1))
    (negativePhases17 (k + 1)) (anchorWrites17 (k + 1)) (mask17 (k + 1))
      enough).reverseParallelLeft).reverseRename _).reverseRename _

private theorem raw_neg_hot_prefix17_exit_clocks (k : ℕ) (enough : 4 ≤ downLen17 (k + 1)) :
    ExitClocks (reverse (rawNegHotPrefix17 k)) := by
  unfold rawNegHotPrefix17 placeRows17
  exact (((exit_clocks_anchorLeadingAt 2 (by decide) (Terminal.seedLayer (k + 1))
    (negativePhases17 (k + 1)) (anchorWrites17 (k + 1)) []
      enough).reverseParallelLeft).reverseRename _).reverseRename _

theorem exit_clocks_reverseHotSuffix17 (k : ℕ) : ExitClocks (reverseHotSuffix17 k) :=
  alignedForward_exit_clocks_reverse (raw_neg_hot_prefix17_exit_clocks k)

theorem exit_clocks_reverse_hotPrefix17 (k : ℕ) : ExitClocks (reverse (hotPrefix17 k)) :=
  alignedForward_exit_clocks_reverse (raw_hot_prefix17_exit_clocks k)

theorem entrance_clocks_hotPrefix17 (k : ℕ) (lo : 3 ≤ k + 1) (hi : k + 1 ≤ 7) :
    Relay.EntrancePrefill.EntranceClocks 17 (hotPrefix17 k) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (hot_prefix17_depth k lo hi)
    (fun _ => exit_clocks_reverse_hotPrefix17 k)

private theorem terminal_seed_exact_17 (k : ℕ) (ps : Polys (Seed k)) :
    run (parallel [Terminal.seedLayer k] ([] : Program (FactoryWork17 k ps)))
      (basis (fun _ : Seed k ⊕ FactoryWork17 k ps => false)) = cleanInput (Terminal.seedState k) := by
  rw [← zero_tensor_17, parallel_run, run_nil, ← clean_tensor]
  apply congrArg cleanInput
  rw [← zero_tensor_17 (A := Fin k) (B := Terminal.CodeWire k)]
  change run (parallel ([] : Program (Fin k)) [SignedCube.uniformLayer])
    (tensor (basis fun _ : Fin k => false) (basis fun _ : Terminal.CodeWire k => false)) = _
  rw [parallel_run, run_nil]
  simp only [Terminal.seedState]
  congr 1
  funext x
  exact SignedCube.uniform_action x

private theorem terminal_logical_phases17_eq (k : ℕ) (lo : 3 ≤ k) :
    Terminal.logicalWith k (phases17 k) = Terminal.logicalWith k (codedPhases k) := by
  unfold Terminal.logicalWith
  apply Finset.sum_congr rfl
  intro x _
  rw [phases17, split_coded_phase_eq_coded 4 k lo x]

private theorem terminal_logical_positive17_ref (k : ℕ) (lo : 3 ≤ k + 1) :
    Terminal.logicalWith (k + 1) (phases17 (k + 1)) =
      tensor (basis (fun _ : Seed (k + 1) => false))
        (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
          (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  rw [terminal_logical_phases17_eq (k + 1) lo]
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

private theorem root_star_17 : star eighthRoot = eighthRoot ^ 7 := by
  have e := congrArg Complex.normSq root_sq
  simp only [map_pow, Complex.normSq_I] at e
  have h : Complex.normSq eighthRoot = 1 := by
    nlinarith [Complex.normSq_nonneg eighthRoot]
  have unit : eighthRoot * star eighthRoot = 1 := by simpa [h] using Complex.mul_conj eighthRoot
  have ne : eighthRoot ≠ 0 := by intro he; simp [he] at unit
  apply mul_left_cancel₀ ne
  rw [unit, ← pow_succ']
  exact root_eight.symm

private theorem terminal_logical_negative_17 (k : ℕ) (ps : Polys (Seed k)) :
    Terminal.logicalWith k (replicateRows ps) = conjKet (Terminal.logicalWith k ps) := by
  have conj_seed (x : Seed k → Bool) : star (Terminal.seedState k x) = Terminal.seedState k x := by
    have s : star Slots.scale = Slots.scale := by simp [Slots.scale]
    change conjKet (Terminal.seedState k) x = _
    rw [Terminal.seedState, conjKet_tensor, conjKet_basis]
    simp only [tensor, conjKet, star_pow, s]
  rw [Terminal.logicalWith, Terminal.logicalWith, conjKet_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [conjKet_smul, conjKet_basis, star_mul, conj_seed, star_pow, root_star_17, ← pow_mul,
    replicate_rows_power, mul_comm (Terminal.seedState k x)]

theorem hot17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (hotPrefix17 k ++ hotTail17 k) (basis fun _ => false) =
      cleanInput (hotState k (codedAmplitude k (Encoded.normalization k))) := by
  rw [run_append, hotPrefix17, alignedForward_run, ← run_append,
    rawHotPrefix17, hotTail17, ← List.map_append, ← relabel_zero_17 (hotLayout17 k), rename_run,
    anchor_placed_logical (k + 1) (mask17 (k + 1)) (Terminal.seedLayer (k + 1)) _
      (terminal_seed_exact_17 (k + 1) _)]
  have hlog : (∑ x : Seed (k + 1) → Bool,
        (Terminal.seedState (k + 1) x *
            eighthRoot ^ maskedPower x (negativePhases17 (k + 1)) (mask17 (k + 1))) •
          basis (ResourceEncoding.outputWord (A := Seed (k + 1)) (controlledEncode (k + 1) x))) =
      Terminal.logicalWith (k + 1) (phases17 (k + 1)) := by
    unfold Terminal.logicalWith
    apply Finset.sum_congr rfl
    intro x _
    simp only [negativePhases17, mask17, first_mask_power_at]
  rw [hlog, terminal_logical_positive17_ref k lo, clean_tensor]
  have zeros : tensor (basis (fun _ : Seed (k + 1) => false))
      (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
        (basis (fun _ : Work17 (k + 1) => false))) =
        basis (fun _ : HotScratch17 k => false) := by
    rw [zero_tensor_17, zero_tensor_17]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k + 1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := hotState k (codedAmplitude k (Encoded.normalization k)) (z ∘ Sum.inl)
  let work := basis (fun _ : Work17 (k + 1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

private theorem neg_hot17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (negHotPrefix17 k ++ hotTail17 k) (basis fun _ => false) =
      conjKet (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) := by
  rw [run_append, negHotPrefix17, alignedForward_run, ← run_append,
    rawNegHotPrefix17, hotTail17, ← List.map_append, ← relabel_zero_17 (hotLayout17 k), rename_run,
    anchor_placed_logical (k + 1) [] (Terminal.seedLayer (k + 1)) _
      (terminal_seed_exact_17 (k + 1) _)]
  have hlog : (∑ x : Seed (k + 1) → Bool,
        (Terminal.seedState (k + 1) x *
            eighthRoot ^ maskedPower x (negativePhases17 (k + 1)) []) •
          basis (ResourceEncoding.outputWord (A := Seed (k + 1)) (controlledEncode (k + 1) x))) =
      Terminal.logicalWith (k + 1) (negativePhases17 (k + 1)) := by
    unfold Terminal.logicalWith
    apply Finset.sum_congr rfl
    intro x _
    rw [maskedPower_nil_mask]
  have hneg : Terminal.logicalWith (k + 1) (negativePhases17 (k + 1)) =
      conjKet (Terminal.logicalWith (k + 1) (phases17 (k + 1))) :=
    terminal_logical_negative_17 (k + 1) (phases17 (k + 1))
  rw [hlog, hneg, terminal_logical_positive17_ref k lo,
    conjKet_tensor, conjKet_tensor, conjKet_basis, conjKet_basis, clean_tensor, conjKet_tensor,
    conjKet_basis]
  have zeros : tensor (basis (fun _ : Seed (k + 1) => false))
      (tensor (basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false))
        (basis (fun _ : Work17 (k + 1) => false))) =
        basis (fun _ : HotScratch17 k => false) := by
    rw [zero_tensor_17, zero_tensor_17]
  rw [← zeros]
  funext z
  let seed := basis (fun _ : Seed (k + 1) => false) (fun s => z (.inr (.inl s)))
  let bells := basis (fun _ : Fin (k + 1) ⊕ Fin (k + 1) => false) (fun b => z (.inr (.inr (.inl b))))
  let hot := conjKet (hotState k (codedAmplitude k (Encoded.normalization k))) (z ∘ Sum.inl)
  let work := basis (fun _ : Work17 (k + 1) => false) (fun w => z (.inr (.inr (.inr w))))
  change (seed * (bells * hot)) * work = hot * (seed * (bells * work))
  ring

theorem clear_hot17_exact (k : ℕ) (lo : 3 ≤ k + 1) :
    run (reverseHotExterior17 k ++ reverseHotSuffix17 k)
      (cleanInput (hotState k (codedAmplitude k (Encoded.normalization k)))) =
      basis fun _ => false := by
  have undo := reverse_of_conj _ _ _ (neg_hot17_exact k lo)
  simpa only [reverseHotExterior17, reverseHotSuffix17, reverse, List.reverse_append,
    List.map_append, conjKet_basis] using undo

end
end DepthReduction.Efficient.Factory.Schedule.Rows.CodedPlacement.WithPhases.Arity7

/-! ## 5. Part 3: 17-layer SmallPaperFactory (`k ≤ 1`) -/

namespace DepthReduction.Efficient.Factory.SmallPaper17

open Circuit NativeBank Schedule Schedule.Rows GeneralClifford
open Pairing.PreparationUndo
open Catalyst SignResource Encoding SiteCompiler ResourceEncoding
open CodeSeed (matchesBit matchesBit_degree matchesBit_exact)
open SmallPaper (Coordinates Seed Site paperCoordinates encode signBit phaseRow columns
  state_sum paper_real)
open Schedule.LeafFusion (leadingWithCenterAt leading_with_center_at_depth
  leading_with_center_at_short_depth leading_with_standard_center_at_finish)
open Schedule.TreeClock (ExitClocks exit_clocks_leadingWithCenterAt
  entrance_clocks_of_exit_clocks_reverse alignedForward alignedForward_run
  alignedForward_depth alignedForward_exit_clocks_reverse)
open Efficient.CubicStage (map_clifford clifford_append clifford_parallel)

noncomputable section

/-! ### Height-2 Z-phase splitting for any polynomial of degree ≤ 8 -/

/-- Split every monomial of length `> 4` into `take 4` / `drop 4` using
`2a + 2b + 6(a ⊕ b) ≡ 4(a ∧ b) (mod 8)`. -/
def splitZPhasePoly {X : Type} (p : Bank.Poly X) : List (Bank.Poly X) :=
  p.flatMap fun m =>
    if 4 < m.length then
      let a : Bank.Poly X := [m.take 4]
      let b : Bank.Poly X := [m.drop 4]
      [a, a, b, b, a ++ b, a ++ b, a ++ b, a ++ b, a ++ b, a ++ b]
    else
      List.replicate 4 [m]

private theorem eighth_pow_mod_17 (n : ℕ) : eighthRoot ^ n = eighthRoot ^ (n % 8) := by
  conv_lhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul, root_eight, one_pow, mul_one]

private theorem splitZPhase_exact {X : Type} (p : Bank.Poly X) (x : X → Bool) :
    eighthRoot ^ ((splitZPhasePoly p).map fun q => (Bank.eval q x).toNat).sum =
      Slots.phase (Bank.eval p x) := by
  induction p with
  | nil => simp [splitZPhasePoly, Bank.eval, Slots.phase]
  | cons m p ih =>
    have hph (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
      cases a <;> cases b <;> simp [Slots.phase]
    change eighthRoot ^ (((if 4 < m.length then _ else List.replicate 4 [m]) ++
        splitZPhasePoly p).map fun q => (Bank.eval q x).toNat).sum =
      Slots.phase (xor (m.all x) (Bank.eval p x))
    rw [List.map_append, List.sum_append, pow_add, ih, hph]
    congr 1
    split
    · have ha : Bank.eval [m.take 4] x = (m.take 4).all x := by simp [Bank.eval]
      have hb : Bank.eval [m.drop 4] x = (m.drop 4).all x := by simp [Bank.eval]
      have hab : Bank.eval ([m.take 4] ++ [m.drop 4]) x =
          xor ((m.take 4).all x) ((m.drop 4).all x) := by
        rw [Bank.eval_add, ha, hb]
      have hall : m.all x = ((m.take 4).all x && (m.drop 4).all x) := by
        conv_lhs => rw [← List.take_append_drop 4 m]
        exact List.all_append
      have arith (a b : Bool) :
          (a.toNat + (a.toNat + (b.toNat + (b.toNat + ((xor a b).toNat + ((xor a b).toNat +
            ((xor a b).toNat + ((xor a b).toNat + ((xor a b).toNat + ((xor a b).toNat + 0)))))))))) % 8 =
            if a && b then 4 else 0 := by
        cases a <;> cases b <;> decide
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, hab]
      rw [eighth_pow_mod_17, arith, ← hall]
      cases m.all x <;> simp [Slots.phase, root_four]
    · have hm : Bank.eval [m] x = m.all x := by simp [Bank.eval]
      simp only [List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hm]
      cases m.all x <;> simp [Slots.phase, root_four]

private theorem splitZPhase_degree {X : Type} (p : Bank.Poly X) (hd : Bank.degreeLE p 8)
    (q : Bank.Poly X) (hq : q ∈ splitZPhasePoly p) : Bank.degreeLE q 4 := by
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  have hml : m.length ≤ 8 := hd m hm
  split at hqm
  · have da : Bank.degreeLE [m.take 4] 4 := by
      intro t ht; obtain rfl := List.mem_singleton.mp ht; simp [List.length_take]
    have db : Bank.degreeLE [m.drop 4] 4 := by
      intro t ht; obtain rfl := List.mem_singleton.mp ht; simp [List.length_drop]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact da | exact db | exact Bank.degree_add da db
  · rename_i hle
    rw [List.eq_of_mem_replicate hqm]
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    omega

def phaseTables17 {k : ℕ} (c : Coordinates k) : List (Bank.Poly (Seed k)) :=
  splitZPhasePoly (phaseRow c)

def phaseForests17 {k : ℕ} (c : Coordinates k) : Polys (Seed k) :=
  phasePolys (phaseTables17 c)

private theorem all_false_17 {X : Type} (t : AndTree X) : t.all (fun _ => false) = false := by
  induction t with
  | leaf _ => rfl
  | node l r hl hr => simp [AndTree.all, hl, hr]

private theorem value_false_17 {X : Type} (ts : Trees X) : value (fun _ => false) ts = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [value, Junction.parity, all_false_17] using ih

private theorem power_false_17 {X : Type} (ps : Polys X) : Rows.power (fun _ => false) ps = 0 := by
  simp [Rows.power, value_false_17]

theorem phase_weight17 {k : ℕ} (c : Coordinates k) (s : Seed k → Bool) :
    eighthRoot ^ Rows.power s (phaseForests17 c) = Slots.phase (signBit c s) := by
  have h0 := phasePolys_power (fun _ => false) (phaseTables17 c)
  rw [phaseTables17, splitZPhase_exact, SmallPaper.phase_row_exact, SmallPaper.sign_zero] at h0
  change eighthRoot ^ phaseConstant (phaseTables17 c) *
    eighthRoot ^ Rows.power (fun _ => false) (phaseForests17 c) = Slots.phase false at h0
  rw [power_false_17, pow_zero, mul_one] at h0
  have hc : eighthRoot ^ phaseConstant (phaseTables17 c) = 1 := by
    simpa [Slots.phase] using h0
  have h := phasePolys_power s (phaseTables17 c)
  rw [hc, one_mul, phaseTables17, splitZPhase_exact, SmallPaper.phase_row_exact] at h
  exact h

private theorem seed_card_le_seven (k : ℕ) (hk : k ≤ 1) : Fintype.card (Seed k) ≤ 7 := by
  have emp (m : ℕ) : SiteCompiler.maskPositions m (SiteCompiler.emptyMask m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [SiteCompiler.emptyMask, SiteCompiler.maskPositions, ih]
  have live := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : SignResource.Rows k → BitMask (k + 1)) Subtype.val_injective (by
      intro h
      obtain ⟨m, hm⟩ := h (SiteCompiler.emptyMask (k + 1))
      exact m.property (by rw [hm, emp]))
  rw [SiteCompiler.mask_card] at live
  change Fintype.card (SignResource.Rows k) < 2 ^ (k + 1) at live
  have nonpivot := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {i : SignResource.Rows k // i ≠ pivotMask k} → SignResource.Rows k)
    Subtype.val_injective (by
      intro h
      obtain ⟨m, hm⟩ := h (pivotMask k)
      exact m.property hm)
  have masks : 2 ^ (k + 1) ≤ 4 := Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ 2)
  have small : Fintype.card {i : SignResource.Rows k // i ≠ pivotMask k} ≤ 2 := by omega
  change Fintype.card (SignResource.SeedBit k) ≤ 7
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have top : k + 1 ≤ 2 := by omega
  exact Nat.add_le_add top (Nat.add_le_add_left (Nat.mul_le_mul small top) 1)

theorem phaseForests17_height {k : ℕ} (c : Coordinates k) (hk : k ≤ 1) :
    ∀ ts ∈ phaseForests17 c, ∀ t ∈ ts, t.height ≤ 2 := by
  apply phasePolys_height (phaseTables17 c) 2
  intro q hq
  exact splitZPhase_degree (phaseRow c)
    (Bank.degree_mono (ResourceEncoding.rows_degree _ _) ((seed_card_le_seven k hk).trans (by decide)))
    q hq

/-! ### Explicit degree-2 write rows for `paperCoordinates k` (`k ≤ 1`) -/

private theorem binary_testBit_17 (w : ℕ) (q : ZMod (2 ^ w)) (j : Fin w) :
    binary w q j = q.val.testBit j.val := by
  have value (n : ℕ) [NeZero n] (z : ZMod n) : ((ZMod.finEquiv n).symm z).val = z.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  unfold binary
  change ((ZMod.finEquiv (2 ^ w)).symm q).val.testBit j.val = _
  rw [value]

private theorem zmod4_A_lsb (p : Bool) (z : Position 1) :
    binary 2 (Catalyst.A p z) 0 = binary 2 z 0 := by
  rw [binary_testBit_17, binary_testBit_17]
  revert p z
  decide

private theorem zmod4_reflection_lsb (x : Fin 2 → Bool) (r : SignResource.Rows 1) (z : Position 1) :
    binary 2 (SignResource.reflection 1 x r z) 0 = binary 2 z 0 := by
  unfold SignResource.reflection
  rcases controlWord 2 x false false r.val with ⟨p, b⟩
  cases b
  · rfl
  · exact zmod4_A_lsb p z

private theorem zmod4_sub_lsb (a b : Position 1) :
    binary 2 (a - b) 0 = xor (binary 2 a 0) (binary 2 b 0) := by
  rw [binary_testBit_17, binary_testBit_17, binary_testBit_17]
  revert a b
  decide

private theorem zmod4_add_lsb (a b : Position 1) :
    binary 2 (a + b) 0 = xor (binary 2 a 0) (binary 2 b 0) := by
  rw [binary_testBit_17, binary_testBit_17, binary_testBit_17]
  revert a b
  decide

private theorem zmod4_sector_lsb (b : Bool) : binary 2 (sector 1 b) 0 = false := by
  rw [binary_testBit_17]
  cases b <;> decide

private theorem zmod4_sum_lsb {ι : Type*} (l : List ι) (f : ι → Position 1) :
    binary 2 (l.map f).sum 0 = Junction.parity (l.map fun i => binary 2 (f i) 0) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, binary_testBit_17]
    rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, zmod4_add_lsb, ih]
    rfl

def pivotLowPoly1 : Bank.Poly (Seed 1) :=
  (Finset.univ : Finset {r : SignResource.Rows 1 // r ≠ pivotMask 1}).toList.map
    fun r => [.inr (.inr (r, (0 : Fin 2)))]

private theorem pivotLowPoly1_linear : Bank.degreeLE pivotLowPoly1 1 := by
  intro m hm
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
  rfl

private theorem pivotLowPoly1_exact (s : Seed 1 → Bool) :
    Bank.eval pivotLowPoly1 s =
      binary 2 (SignResource.reflection 1 (((SmallPaperSeed.equiv 1).symm s) ∘ Sum.inl)
        (pivotMask 1) (positions (pivotMask 1) 1 (((SmallPaperSeed.equiv 1).symm s) ∘ Sum.inr)
          (pivotMask 1))) 0 := by
  let u := (SmallPaperSeed.equiv 1).symm s
  have hu : SmallPaperSeed.transform 1 u = s := by
    change SmallPaperSeed.equiv 1 ((SmallPaperSeed.equiv 1).symm s) = s
    exact (SmallPaperSeed.equiv 1).apply_symm_apply s
  rw [zmod4_reflection_lsb]
  have hpiv : positions (pivotMask 1) 1 (u ∘ Sum.inr) (pivotMask 1) =
      sector 1 (u (.inr (.inl ()))) -
        ∑ r : {r : SignResource.Rows 1 // r ≠ pivotMask 1}, freeRow (pivotMask 1) 1 (u ∘ Sum.inr) r := by
    simp [positions]
  rw [hpiv, zmod4_sub_lsb, zmod4_sector_lsb, Bool.false_xor]
  have hsum : (∑ r : {r : SignResource.Rows 1 // r ≠ pivotMask 1},
      freeRow (pivotMask 1) 1 (u ∘ Sum.inr) r) =
      ((Finset.univ : Finset {r : SignResource.Rows 1 // r ≠ pivotMask 1}).toList.map
        (fun r => freeRow (pivotMask 1) 1 (u ∘ Sum.inr) r)).sum := by
    rw [Finset.sum_map_toList]
  rw [hsum, zmod4_sum_lsb]
  have hlist (ls : List {r : SignResource.Rows 1 // r ≠ pivotMask 1}) :
      Bank.eval (ls.map fun r => ([.inr (.inr (r, (0 : Fin 2)))] : List (Seed 1))) s =
        Junction.parity (ls.map fun r => binary 2 (freeRow (pivotMask 1) 1 (u ∘ Sum.inr) r) 0) := by
    induction ls with
    | nil => rfl
    | cons r ls ih =>
      change xor (s (.inr (.inr (r, 0))) && true)
          (Bank.eval (ls.map fun r => [.inr (.inr (r, (0 : Fin 2)))]) s) =
        xor (binary 2 (freeRow (pivotMask 1) 1 (u ∘ Sum.inr) r) 0) _
      rw [Bool.and_true, ih]
      congr 1
      rw [← hu]
      change binary 2 (SignResource.reflection 1 (u ∘ Sum.inl) r.val
        (positions (pivotMask 1) 1 (u ∘ Sum.inr) r.val)) 0 = _
      rw [zmod4_reflection_lsb]
      simp [positions, r.property]
  exact hlist _

/-- Explicit degree-2 write polynomials for `k = 1` on `paperCoordinates 1`. -/
def writeRow1 : Site 1 → Bank.Poly (Seed 1)
  | .inl (.inl a) => Bank.lit (.inl a)
  | .inl (.inr a) => Bank.lit (.inl a)
  | .inr (i, col) =>
    if hi : i = pivotMask 1 then
      Bank.mul (matchesBit pivotLowPoly1 (binary 2 col 0))
        (matchesBit (Bank.lit (.inr (.inl ()))) (binary 2 col 1))
    else
      Bank.mul (matchesBit (Bank.lit (.inr (.inr (⟨i, hi⟩, 0)))) (binary 2 col 0))
        (matchesBit (Bank.lit (.inr (.inr (⟨i, hi⟩, 1)))) (binary 2 col 1))

private theorem writeRow1_degree (j : Site 1) : Bank.degreeLE (writeRow1 j) 2 := by
  rcases j with (a | a) | ⟨i, col⟩
  · exact Bank.degree_mono (Bank.degree_lit _) (by decide)
  · exact Bank.degree_mono (Bank.degree_lit _) (by decide)
  · simp only [writeRow1]
    split
    · exact Bank.degree_mul (matchesBit_degree _ _ pivotLowPoly1_linear)
        (matchesBit_degree _ _ (Bank.degree_lit _))
    · exact Bank.degree_mul (matchesBit_degree _ _ (Bank.degree_lit _))
        (matchesBit_degree _ _ (Bank.degree_lit _))

private theorem writeRow1_exact (s : Seed 1 → Bool) (j : Site 1) :
    Bank.eval (writeRow1 j) s = encode (paperCoordinates 1) s j := by
  let u := (SmallPaperSeed.equiv 1).symm s
  have hu : SmallPaperSeed.transform 1 u = s := (SmallPaperSeed.equiv 1).apply_symm_apply s
  rcases j with (a | a) | ⟨i, col⟩
  · rw [writeRow1, Bank.eval_lit]
    change s (.inl a) = u (.inl a)
    rw [← hu]; rfl
  · rw [writeRow1, Bank.eval_lit]
    change s (.inl a) = u (.inl a)
    rw [← hu]; rfl
  · let q := SignResource.reflection 1 (u ∘ Sum.inl) i (positions (pivotMask 1) 1 (u ∘ Sum.inr) i)
    have hq_eq : encode (paperCoordinates 1) s (.inr (i, col)) =
        (decide (binary 2 q 0 = binary 2 col 0) && decide (binary 2 q 1 = binary 2 col 1)) := by
      change decide (q = col) = _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        apply (binary 2).injective
        funext m
        fin_cases m
        · exact h0
        · exact h1
    rw [hq_eq]
    simp only [writeRow1]
    split
    · rename_i hi
      subst hi
      rw [Bank.eval_mul, matchesBit_exact, matchesBit_exact, pivotLowPoly1_exact, Bank.eval_lit]
      congr 2
      rw [← hu]
      rfl
    · rename_i hi
      rw [Bank.eval_mul, matchesBit_exact, matchesBit_exact, Bank.eval_lit, Bank.eval_lit]
      congr 2
      · rw [← hu]; rfl
      · rw [← hu]; rfl

/-- Degree-≤-4 write rows for `paperCoordinates k` (`k ≤ 1`). -/
def writeRows17 : (k : ℕ) → Site k → Bank.Poly (Seed k)
  | 1 => writeRow1
  | k => SmallPaper.writeRows (paperCoordinates k)

theorem writeRows17_exact (k : ℕ) (s : Seed k → Bool) (j : Site k) :
    Bank.eval (writeRows17 k j) s = encode (paperCoordinates k) s j := by
  match k with
  | 1 => exact writeRow1_exact s j
  | 0 => exact SmallPaper.write_rows_exact (paperCoordinates 0) s j
  | k + 2 => exact SmallPaper.write_rows_exact (paperCoordinates (k + 2)) s j

private theorem seed0_card_le_four : Fintype.card (Seed 0) ≤ 4 := by
  have emp (m : ℕ) : SiteCompiler.maskPositions m (SiteCompiler.emptyMask m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [SiteCompiler.emptyMask, SiteCompiler.maskPositions, ih]
  have live := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : SignResource.Rows 0 → BitMask 1) Subtype.val_injective (by
      intro h
      obtain ⟨m, hm⟩ := h (SiteCompiler.emptyMask 1)
      exact m.property (by rw [hm, emp]))
  rw [SiteCompiler.mask_card] at live
  change Fintype.card (SignResource.Rows 0) < 2 ^ 1 at live
  have nonpivot := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {i : SignResource.Rows 0 // i ≠ pivotMask 0} → SignResource.Rows 0)
    Subtype.val_injective (by
      intro h
      obtain ⟨m, hm⟩ := h (pivotMask 0)
      exact m.property hm)
  change Fintype.card (SignResource.SeedBit 0) ≤ 4
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hzero : Fintype.card {i : SignResource.Rows 0 // i ≠ pivotMask 0} = 0 := by omega
  rw [hzero]
  decide

theorem writeRows17_degree (k : ℕ) (hk : k ≤ 1) (j : Site k) :
    Bank.degreeLE (writeRows17 k j) 4 := by
  match k with
  | 0 =>
    exact Bank.degree_mono (ResourceEncoding.rows_degree _ _) seed0_card_le_four
  | 1 =>
    exact Bank.degree_mono (writeRow1_degree j) (by decide)

def writeForests17 (k : ℕ) : Polys (Seed k) :=
  ((columns k).map (writeRows17 k)).map ofPoly

theorem small17_height (k : ℕ) (hk : k ≤ 1) :
    ∀ ts ∈ phaseForests17 (paperCoordinates k) ++ writeForests17 k, ∀ t ∈ ts, t.height ≤ 2 := by
  intro ts hts
  rcases List.mem_append.mp hts with hp | hw
  · exact phaseForests17_height (paperCoordinates k) hk ts hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ofPoly_height _ 2 (writeRows17_degree k hk j)

/-! ### Placement and 17-layer SmallPaperFactory17 -/

abbrev FactoryWork17 (k : ℕ) :=
  Rows.Work (phaseForests17 (paperCoordinates k)) (writeForests17 k)

def smallColOrder17 (k : ℕ) : Fin (writeForests17 k).length ≃ Site k :=
  (Fin.castOrderIso (by simp [writeForests17])).toEquiv.trans
    (Equiv.ofBijective (fun i => (columns k).get i)
      ⟨fun i j h => (List.Nodup.get_inj_iff (Finset.nodup_toList _)).mp h,
       fun c => by
         have hm : c ∈ columns k := Finset.mem_toList.mpr (Finset.mem_univ c)
         obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
         exact ⟨i, hi⟩⟩)

def smallAddress17 (k : ℕ) : Site k ↪ FactoryWork17 k where
  toFun j := .inr (writeAddress (phaseForests17 (paperCoordinates k)) (writeForests17 k)
    ((smallColOrder17 k).symm j))
  inj' := by
    intro i j he
    apply (smallColOrder17 k).symm.injective
    exact Option.some.inj <| by
      have h := congrArg (writeIndex (phaseForests17 (paperCoordinates k)) (writeForests17 k))
        (Sum.inr.inj he)
      simpa only [write_index] using h

abbrev Scratch17 (k : ℕ) := {w : FactoryWork17 k // w ∉ Set.range (smallAddress17 k)}
abbrev Work17 (k : ℕ) := SmallPaper.Decoder.Work k ⊕ Scratch17 k
abbrev Register17 (k : ℕ) := SmallPaper.Logical k ⊕ Work17 k

def smallLayout17 (k : ℕ) : Site k ⊕ Scratch17 k ≃ FactoryWork17 k :=
  (Equiv.sumCongr (Equiv.ofInjective (smallAddress17 k) (smallAddress17 k).injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range (smallAddress17 k)))

def unbiased17 (k : ℕ) (x : Seed k → Bool) (j : Site k) : Bool :=
  value x (ofPoly (writeRows17 k j))

def columnBias17 (k : ℕ) (j : Site k) : Bool := bias (writeRows17 k j)

private theorem small_write_word17 (k : ℕ) (x : Seed k → Bool) :
    (Sum.elim (fun _ => false)
        (writeBits x (phaseForests17 (paperCoordinates k)) (writeForests17 k))) ∘
      smallLayout17 k = Sum.elim (unbiased17 k x) (fun _ => false) := by
  funext q
  cases q with
  | inl i =>
    change writeBits x _ _ (writeAddress _ _ ((smallColOrder17 k).symm i)) = unbiased17 k x i
    rw [write_bits_index, write_index]
    have hget : (writeForests17 k).get ((smallColOrder17 k).symm i) =
        ofPoly (writeRows17 k i) := by
      have hlen : (writeForests17 k).length = (columns k).length := by simp [writeForests17]
      have heq := Equiv.apply_symm_apply (smallColOrder17 k) i
      change (columns k).get (Fin.cast hlen ((smallColOrder17 k).symm i)) = i at heq
      simp only [writeForests17, List.get_eq_getElem, List.getElem_map]
      congr 2
    exact congrArg (value x) hget
  | inr w =>
    change (Sum.elim (fun _ => false) (writeBits x _ _)) w.val = false
    rcases w with ⟨w | w, hw⟩
    · exact nomatch w
    · change writeBits x _ _ w = false
      rw [write_bits_index]
      cases h : writeIndex (phaseForests17 (paperCoordinates k)) (writeForests17 k) w with
      | none => rfl
      | some j =>
        exfalso
        apply hw
        refine ⟨smallColOrder17 k j, ?_⟩
        change Sum.inr (writeAddress _ _ ((smallColOrder17 k).symm (smallColOrder17 k j))) = _
        rw [Equiv.symm_apply_apply, write_address _ _ _ _ h]

def rowLayout17 (k : ℕ) :
    ((Seed k ⊕ FactoryWork17 k) ⊕ SmallPaper.Decoder.Work k) ≃ Register17 k :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (smallLayout17 k).symm).trans
    (Equiv.sumAssoc _ _ _).symm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))

def placeRows17 (k : ℕ) (p : Program (Seed k ⊕ FactoryWork17 k)) : Program (Register17 k) :=
  (parallel p ([] : Program (SmallPaper.Decoder.Work k))).map
    (Layer.rename (rowLayout17 k).toEmbedding)

theorem place17_depth (k : ℕ) (p : Program (Seed k ⊕ FactoryWork17 k)) :
    depth (placeRows17 k p) = depth p := by
  simp only [placeRows17, depth, List.length_map]
  change depth (parallel p ([] : Program (SmallPaper.Decoder.Work k))) = depth p
  rw [parallel_depth, show depth ([] : Program (SmallPaper.Decoder.Work k)) = 0 from rfl,
    Nat.max_zero]

theorem place17_exact (k : ℕ) (p : Program (Seed k ⊕ FactoryWork17 k))
    (ψ : Ket (Seed k ⊕ FactoryWork17 k)) :
    run (placeRows17 k p)
        (relabel (rowLayout17 k) (tensor ψ (basis (fun _ : SmallPaper.Decoder.Work k => false)))) =
      relabel (rowLayout17 k) (tensor (run p ψ) (basis (fun _ : SmallPaper.Decoder.Work k => false))) := by
  rw [placeRows17, rename_run, parallel_run, run_nil]

def toggleSite17 (k : ℕ) : Program (Site k) :=
  let e := Fintype.equivFin (Site k)
  ((NativePauli.program (columnBias17 k ∘ e.symm) (fun _ => false)).take 4).map
    (Layer.rename e.symm.toEmbedding)

def correct17 (k : ℕ) : Program (Register17 k) :=
  parallel (parallel ([] : Program (Seed k)) (toggleSite17 k)) ([] : Program (Work17 k))

def erase17 (k : ℕ) : Program (Register17 k) :=
  (parallel (SmallPaper.Decoder.compile k) ([] : Program (Scratch17 k))).map
    (Layer.rename (Equiv.sumAssoc _ _ _).toEmbedding)

def smallDownLen17 (k : ℕ) : ℕ :=
  (down [] (phaseForests17 (paperCoordinates k) ++ writeForests17 k)).length

def rawPhasePrefix17 (k : ℕ) : Program (Register17 k) :=
  placeRows17 k (leadingWithCenterAt 4 SignedCube.uniformLayer
    (phaseForests17 (paperCoordinates k)) (writeForests17 k)
    (Rows.center (phaseForests17 (paperCoordinates k)) (writeForests17 k)))

/-- 17-layer phase prefix for `SmallPaper17` (`k ≤ 1`), aligned for both
`EntranceClocks 17` and `ExitClocks (reverse ...)` unconditionally. -/
def phasePrefix17 (k : ℕ) : Program (Register17 k) :=
  alignedForward 4 (smallDownLen17 k) (rawPhasePrefix17 k)

def exterior17 (k : ℕ) : Program (Register17 k) :=
  placeRows17 k (SmallClock.finishAt 4 (phaseForests17 (paperCoordinates k)) (writeForests17 k)) ++
    correct17 k ++ erase17 k

def prepare17 (k : ℕ) : Program (Register17 k) := phasePrefix17 k ++ exterior17 k
def unprepare17 (k : ℕ) : Program (Register17 k) := reverse (prepare17 k)
def reversePrefix17 (k : ℕ) : Program (Register17 k) := reverse (phasePrefix17 k)
def reverseExterior17 (k : ℕ) : Program (Register17 k) := reverse (exterior17 k)

theorem unprepare17_split (k : ℕ) :
    unprepare17 k = reverseExterior17 k ++ reversePrefix17 k := by
  simp [unprepare17, prepare17, reverseExterior17, reversePrefix17, reverse]

theorem prefix17_depth (k : ℕ) (hk : k ≤ 1) : depth (phasePrefix17 k) ≤ 17 := by
  apply alignedForward_depth
  · rw [rawPhasePrefix17, place17_depth]
    exact leading_with_center_at_depth 2 (by decide) _ _ _ _
      (Rows.center_depth _ _) (small17_height k hk)
  · intro hs
    rw [rawPhasePrefix17, place17_depth]
    have h := leading_with_center_at_short_depth 2 (by decide) SignedCube.uniformLayer
      (phaseForests17 (paperCoordinates k)) (writeForests17 k) (Rows.center _ _)
      (Rows.center_depth _ _) (small17_height k hk) hs
    exact Nat.add_le_add_right h 1

theorem reverse_prefix17_depth (k : ℕ) (hk : k ≤ 1) : depth (reversePrefix17 k) ≤ 17 := by
  rw [reversePrefix17, reverse_depth]
  exact prefix17_depth k hk

theorem exterior17_depth (k : ℕ) (hk : k ≤ 1) : depth (exterior17 k) ≤ 15 := by
  have ht := SmallClock.tailAt_depth 4 2 (phaseForests17 (paperCoordinates k)) (writeForests17 k)
    (small17_height k hk)
  have hcl := cleanup_depth (phaseForests17 (paperCoordinates k)) (writeForests17 k)
  have hf : depth (SmallClock.finishAt 4 (phaseForests17 (paperCoordinates k)) (writeForests17 k)) ≤ 6 := by
    simp only [SmallClock.finishAt, depth, List.length_append] at *
    omega
  have hc : depth (correct17 k) ≤ 4 := by
    have htog : depth (toggleSite17 k) = 4 := by
      unfold toggleSite17; simp only [depth, List.length_map, List.length_take]; rfl
    rw [correct17, parallel_depth, parallel_depth, htog]; simp [depth]
  have he : depth (erase17 k) ≤ 5 := by
    simp only [erase17, depth, List.length_map]
    change depth (parallel (SmallPaper.Decoder.compile k) ([] : Program (Scratch17 k))) ≤ _
    rw [parallel_depth, SmallPaper.Decoder.compile_depth]; simp [depth]
  have len_add (p q : Program (Register17 k)) : depth (p ++ q) = depth p + depth q := List.length_append
  simp only [exterior17, len_add, place17_depth]
  omega

private theorem reflection_clifford_s17 {W : Type} [DecidableEq W] {p : Program W}
    (h : reflectionProgram p) : IsClifford p := by
  intro l hl g hg i e; subst g; exact h l hl _ hg

private theorem nil_clifford_s17 {W : Type} [DecidableEq W] : IsClifford ([] : Program W) := by
  simp [IsClifford]

theorem exterior17_clifford (k : ℕ) (hk : k ≤ 1) : IsClifford (exterior17 k) := by
  have refl := SmallClock.finishAt_reflection 2 (phaseForests17 (paperCoordinates k))
    (writeForests17 k) (small17_height k hk)
  have a : IsClifford (placeRows17 k (SmallClock.finishAt 4 _ _)) :=
    map_clifford _ (clifford_parallel _ _ (reflection_clifford_s17 refl) nil_clifford_s17)
  have b : IsClifford (correct17 k) := by
    have tog : IsClifford (toggleSite17 k) := by
      have pauli (n : ℕ) (u v : Fin n → Bool) : IsClifford (NativePauli.program u v) := by
        have kind (s : NativePauli.Kind) (x : Fin n → Bool) :
            ∀ g ∈ (NativePauli.gates s x).gates, ∀ i, g ≠ .T i := by
          intro g hg i; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
          cases s <;> simp [NativePauli.Kind.gate]
        intro l hl
        simp only [NativePauli.program, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kind _ _
      unfold toggleSite17
      apply map_clifford
      intro l hl
      exact pauli _ _ _ l (List.mem_of_mem_take hl)
    exact clifford_parallel _ _ (clifford_parallel _ _ nil_clifford_s17 tog) nil_clifford_s17
  have d : IsClifford (erase17 k) := by
    apply reflection_clifford_s17
    unfold erase17
    exact reflection_rename _ (reflection_parallel (SmallPaper.Decoder.compile_reflection k) reflection_nil)
  exact clifford_append (clifford_append a b) d

theorem reverse_exterior17_clifford (k : ℕ) (hk : k ≤ 1) : IsClifford (reverseExterior17 k) := by
  intro l hl g hg i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  exact exterior17_clifford k hk r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

private theorem raw_small17_exit_clocks (k : ℕ) (enough : 4 ≤ smallDownLen17 k) :
    ExitClocks (reverse (rawPhasePrefix17 k)) := by
  unfold rawPhasePrefix17 placeRows17
  exact ((exit_clocks_leadingWithCenterAt 2 (by decide) SignedCube.uniformLayer
    (phaseForests17 (paperCoordinates k)) (writeForests17 k) _ enough).reverseParallelLeft).reverseRename _

theorem exit_clocks_reversePrefix17 (k : ℕ) : ExitClocks (reversePrefix17 k) :=
  alignedForward_exit_clocks_reverse (raw_small17_exit_clocks k)

theorem entrance_clocks_phasePrefix17 (k : ℕ) (hk : k ≤ 1) :
    Relay.EntrancePrefill.EntranceClocks 17 (phasePrefix17 k) :=
  entrance_clocks_of_exit_clocks_reverse (by decide)
    (prefix17_depth k hk)
    (fun _ => exit_clocks_reversePrefix17 k)

private theorem s17_zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]; congr 1; funext w; cases w <;> rfl

private theorem s17_relabel_basis {A B : Type} (e : A ≃ B) (x : A → Bool) :
    relabel e (basis x) = basis (x ∘ e.symm) := by
  classical
  funext y
  have key : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (e.symm i)
    · intro h; rw [h]; funext i; simp [Function.comp_def]
  simp [relabel, basis, key]

private theorem s17_word_placed (k : ℕ) (x : Seed k → Bool) :
    relabel (rowLayout17 k)
      (tensor (basis (Sum.elim x (Sum.elim (fun _ => false)
          (writeBits x (phaseForests17 (paperCoordinates k)) (writeForests17 k)))))
        (basis (fun _ : SmallPaper.Decoder.Work k => false))) =
      tensor (basis (Sum.elim x (unbiased17 k x))) (basis (fun _ : Work17 k => false)) := by
  rw [← tensor_basis, ← tensor_basis, s17_relabel_basis]
  congr 1
  funext w
  rcases w with (i | i) | (d | a)
  · rfl
  · exact congrFun (small_write_word17 k x) (Sum.inl i)
  · rfl
  · exact congrFun (small_write_word17 k x) (Sum.inr a)

private theorem s17_toggle_basis (k : ℕ) (v : Site k → Bool) :
    run (toggleSite17 k) (basis v) = basis (fun i => xor (v i) (columnBias17 k i)) := by
  let e := Fintype.equivFin (Site k)
  let a := columnBias17 k ∘ e.symm
  have b : relabel e.symm (basis (v ∘ e.symm)) = basis v := by
    rw [s17_relabel_basis]; congr 1; funext i; simp [Function.comp_def]
  rw [toggleSite17, ← b, rename_run]
  have four : run ((NativePauli.program a (fun _ => false)).take 4) (basis (v ∘ e.symm)) =
      run (NativePauli.program a (fun _ => false)) (basis (v ∘ e.symm)) := by
    simp [NativePauli.program, NativePauli.gates, run_cons, sweep_nil]
  rw [four, NativePauli.exact_action]
  have words : PauliRigidity.pauli a (fun _ => false) (basis (v ∘ e.symm)) =
      basis (fun j => xor (v (e.symm j)) (a j)) := by
    classical
    funext y
    have twice (z : Fin (Fintype.card (Site k)) → Bool) :
        PauliRigidity.shift a (PauliRigidity.shift a z) = z := by
      funext j; simp [PauliRigidity.shift]
    have h : PauliRigidity.shift a y = v ∘ e.symm ↔
        y = PauliRigidity.shift a (v ∘ e.symm) :=
      ⟨fun h => by rw [← h, twice], fun h => by rw [h, twice]⟩
    have sh : PauliRigidity.shift a (v ∘ e.symm) = fun j => xor (v (e.symm j)) (a j) := rfl
    simp [PauliRigidity.pauli, PauliRigidity.weight, Slots.phase, basis, h, sh]
  rw [words, s17_relabel_basis]
  congr 1
  funext i
  change xor (v (e.symm (e i))) (columnBias17 k (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply]

private theorem s17_correct_basis (k : ℕ) (x : Seed k → Bool) :
    run (correct17 k)
        (tensor (basis (Sum.elim x (unbiased17 k x))) (basis (fun _ : Work17 k => false))) =
      tensor (basis (Sum.elim x (encode (paperCoordinates k) x)))
        (basis (fun _ : Work17 k => false)) := by
  rw [tensor_basis x (unbiased17 k x), tensor_basis x (encode (paperCoordinates k) x),
    correct17, parallel_run, parallel_run, run_nil, run_nil, s17_toggle_basis]
  have h : (fun i => xor (unbiased17 k x i) (columnBias17 k i)) = encode (paperCoordinates k) x := by
    funext i
    rw [Bool.xor_comm]
    exact (ofPoly_value x (writeRows17 k i)).trans (writeRows17_exact k x i)
  rw [h]

private theorem s17_erase_basis (k : ℕ) (x : Seed k → Bool) :
    run (erase17 k)
        (tensor (basis (Sum.elim x (encode (paperCoordinates k) x)))
          (basis (fun _ : Work17 k => false))) =
      tensor (basis (ResourceEncoding.outputWord (A := Seed k) (encode (paperCoordinates k) x)))
        (basis (fun _ : Work17 k => false)) := by
  let E := Equiv.sumAssoc (SmallPaper.Logical k) (SmallPaper.Decoder.Work k) (Scratch17 k)
  have shuffle (ψ : Ket (SmallPaper.Logical k)) :
      relabel E (tensor (cleanInput (A := SmallPaper.Decoder.Work k) ψ)
          (basis (fun _ : Scratch17 k => false))) =
        tensor ψ (basis (fun _ : Work17 k => false)) := by
    rw [clean_tensor, ← s17_zero_tensor]
    funext w
    change (ψ (w ∘ Sum.inl) * basis (fun _ : SmallPaper.Decoder.Work k => false) (w ∘ Sum.inr ∘ Sum.inl)) *
      basis (fun _ : Scratch17 k => false) (w ∘ Sum.inr ∘ Sum.inr) =
      ψ (w ∘ Sum.inl) * (basis (fun _ : SmallPaper.Decoder.Work k => false) (w ∘ Sum.inr ∘ Sum.inl) *
        basis (fun _ : Scratch17 k => false) (w ∘ Sum.inr ∘ Sum.inr))
    exact mul_assoc _ _ _
  rw [erase17, ← shuffle, rename_run, parallel_run, run_nil,
    SmallPaper.Decoder.erase_basis (paperCoordinates k), shuffle]

private theorem s17_place_append (k : ℕ) (p q : Program (Seed k ⊕ FactoryWork17 k)) :
    placeRows17 k (p ++ q) = placeRows17 k p ++ placeRows17 k q := by
  have h (u : Program (Seed k ⊕ FactoryWork17 k)) :
      parallel u ([] : Program (SmallPaper.Decoder.Work k)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [placeRows17, h, List.map_append]

set_option maxHeartbeats 1000000 in
theorem prepare17_exact (k : ℕ) :
    run (prepare17 k) (basis fun _ => false) =
      tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
        (basis (fun _ : Work17 k => false)) := by
  rw [prepare17, run_append, phasePrefix17, alignedForward_run, ← run_append]
  have seed : run (parallel [SignedCube.uniformLayer] ([] : Program (FactoryWork17 k)))
      (basis (fun _ : Seed k ⊕ FactoryWork17 k => false)) =
      cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)) := by
    rw [← s17_zero_tensor, parallel_run, run_nil, ← clean_tensor]
    congr 1; funext x; exact SignedCube.uniform_action x
  have initial : relabel (rowLayout17 k)
      (tensor (basis (fun _ : Seed k ⊕ FactoryWork17 k => false))
        (basis (fun _ : SmallPaper.Decoder.Work k => false))) = basis (fun _ => false) := by
    rw [s17_zero_tensor, s17_relabel_basis]; rfl
  have split : rawPhasePrefix17 k ++ exterior17 k =
      placeRows17 k (leadingWithCenterAt 4 SignedCube.uniformLayer
          (phaseForests17 (paperCoordinates k)) (writeForests17 k)
          (Rows.center (phaseForests17 (paperCoordinates k)) (writeForests17 k)) ++
        SmallClock.finishAt 4 (phaseForests17 (paperCoordinates k)) (writeForests17 k)) ++
      (correct17 k ++ erase17 k) := by
    simp only [rawPhasePrefix17, exterior17, s17_place_append, List.append_assoc]
  have inner : run (leadingWithCenterAt 4 SignedCube.uniformLayer
      (phaseForests17 (paperCoordinates k)) (writeForests17 k)
      (Rows.center (phaseForests17 (paperCoordinates k)) (writeForests17 k)) ++
      SmallClock.finishAt 4 (phaseForests17 (paperCoordinates k)) (writeForests17 k))
      (basis fun _ => false) =
      run (finish (phaseForests17 (paperCoordinates k)) (writeForests17 k))
        (run (Rows.leading (phaseForests17 (paperCoordinates k)) (writeForests17 k))
          (cleanInput (fun _ => Slots.scale ^ Fintype.card (Seed k)))) := by
    rw [run_append, leading_with_standard_center_at_finish 4 _ _ _ _ _ seed, seed]
  rw [← initial, split, run_append, place17_exact, inner, finish_exact]
  have port_sum (f : (Seed k → Bool) → Ket (Seed k ⊕ FactoryWork17 k)) :
      relabel (rowLayout17 k)
          (tensor (∑ x, f x) (basis (fun _ : SmallPaper.Decoder.Work k => false))) =
        ∑ x, relabel (rowLayout17 k)
          (tensor (f x) (basis (fun _ : SmallPaper.Decoder.Work k => false))) := by
    funext w; simp only [relabel, tensor, Finset.sum_apply, Finset.sum_mul]
  rw [port_sum, ← linearRun_apply, map_sum, state_sum (paperCoordinates k)]
  have pure (x : Seed k → Bool) :
      basis (ResourceEncoding.outputWord (A := Seed k) (encode (paperCoordinates k) x)) =
        tensor (basis (fun _ : Seed k => false)) (basis (encode (paperCoordinates k) x)) :=
    tensor_basis _ _
  have target : tensor (tensor (basis (fun _ : Seed k => false))
        (∑ s : Seed k → Bool,
          (Slots.scale ^ Fintype.card (Seed k) * Slots.phase (signBit (paperCoordinates k) s)) •
            basis (encode (paperCoordinates k) s)))
      (basis (fun _ : Work17 k => false)) =
      ∑ x : Seed k → Bool,
        (Slots.scale ^ Fintype.card (Seed k) * Slots.phase (signBit (paperCoordinates k) x)) •
          tensor (basis (ResourceEncoding.outputWord (A := Seed k) (encode (paperCoordinates k) x)))
            (basis (fun _ : Work17 k => false)) := by
    simp_rw [pure]
    funext w
    simp only [tensor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [target]
  apply Finset.sum_congr rfl
  intro x _
  have scalar (z : ℂ) (φ : Ket (Seed k ⊕ FactoryWork17 k)) :
      relabel (rowLayout17 k)
          (tensor (z • φ) (basis (fun _ : SmallPaper.Decoder.Work k => false))) =
        z • relabel (rowLayout17 k)
          (tensor φ (basis (fun _ : SmallPaper.Decoder.Work k => false))) := by
    funext w; simp only [relabel, tensor, Pi.smul_apply, smul_eq_mul]; rw [mul_assoc]
  rw [scalar, map_smul, linearRun_apply, s17_word_placed, run_append, s17_correct_basis,
    s17_erase_basis, phase_weight17]

theorem unprepare17_exact (k : ℕ) :
    run (unprepare17 k) (run (prepare17 k) (basis fun _ => false)) = basis (fun _ => false) := by
  let res := tensor (tensor (basis (fun _ : Seed k => false)) (Catalyst.SignResource.state k))
    (basis (fun _ : Work17 k => false))
  have conj : conjKet res = res := by simp [res, conjKet_tensor, paper_real]
  have h : run (prepare17 k) (basis fun _ => false) = conjKet res := by
    rw [conj]
    exact prepare17_exact k
  rw [prepare17_exact, unprepare17]
  change run (reverse (prepare17 k)) res = _
  rw [reverse_of_conj _ _ _ h, conjKet_basis]

end
end DepthReduction.Efficient.Factory.SmallPaper17
