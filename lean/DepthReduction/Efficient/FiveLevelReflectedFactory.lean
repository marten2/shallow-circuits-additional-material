module

public import DepthReduction.Efficient.FiveLevelFactory
public import DepthReduction.Efficient.FactorySharedTail
public import DepthReduction.Efficient.PairingConjugateFactory

/-! # The reflected five-level factory on the pairing Choi ports -/

@[expose] public section

namespace DepthReduction.Pairing.RoundLayout

open Circuit NativeBank
open Catalyst SignResource
open Efficient.Factory
open Schedule.Rows.CodedPlacement (Seed)
open Schedule.Rows.CodedPlacement.WithPhases (NegativeWork)
open Schedule.Rows.CodedPlacement.WithPhases.SharedTail
  (positivePrefix negativePrefix commonTail positive_prefix_depth negative_prefix_depth common_tail_clifford)
open PreparationUndo (reverse reverse_depth conjKet conjKet_tensor conjKet_basis reverse_of_conj)

noncomputable section

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance seedEq (n : ℕ) : DecidableEq (Seed n) := FastDecoder.seedEq n
local instance choiEq (k : ℕ) : DecidableEq (ChoiBits (k+1)) := SignResource.physicalEq k

private theorem zero_tensor {A B : Type} :
    tensor (basis (fun _ : A => false)) (basis (fun _ : B => false)) =
      basis (fun _ : A ⊕ B => false) := by
  rw [← tensor_basis]
  apply congrArg basis
  funext j
  cases j <;> rfl

private theorem zero_relabel {A B : Type} (e : A ≃ B) :
    relabel e (basis (fun _ : A => false)) = basis (fun _ : B => false) := by
  classical
  funext x
  have eq : x ∘ e = (fun _ => false) ↔ x = fun _ => false :=
    ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => h ▸ rfl⟩
  simp only [relabel, basis, eq]

private theorem reverse_append {A : Type} [DecidableEq A] (p q : Program A) :
    reverse (p ++ q) = reverse q ++ reverse p := by
  simp only [reverse, List.reverse_append, List.map_append]

private theorem reverse_clifford {A : Type} [DecidableEq A] {p : Program A}
    (h : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (reverse p) := by
  intro l hl g hg i
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact h r (List.mem_reverse.mp hr) g (List.mem_reverse.mp hg) i

private theorem placement_append {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p q : Program ((S ⊕ Q) ⊕ W)) :
    Placement.program e (p ++ q) = Placement.program e p ++ Placement.program e q := by
  classical
  have padded (z : Program ((S ⊕ Q) ⊕ W)) :
      parallel z ([] : Program (Placement.Unused e)) = z.map (parallelLayer · idle) := by
    cases z <;> rfl
  simp only [Placement.program, padded, List.map_append]

set_option linter.style.haveILetI false in
private theorem placement_clifford {S Q W X : Type} [DecidableEq S] [DecidableEq Q]
    [DecidableEq W] [DecidableEq X] (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W))
    (cliff : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) := inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  exact Efficient.CubicStage.map_clifford _
    (Efficient.CubicStage.clifford_parallel _ _ cliff (by simp [GeneralClifford.IsClifford]))

/-- Place the common work in the conjugate part of the existing site's
allocation. Both phase intervals use this same layout. -/
def fiveLevelPlace (k : ℕ)
    (p : Program ((Seed (k+3) ⊕ ChoiBits (k+3)) ⊕ NegativeWork (k+3))) :
    Program (SitePart (k+3) ⊕ ConjugateExtra (k+3)) :=
  (Placement.program (negativeInto k) p).map (Layer.rename (moveConjugate k).toEmbedding)

theorem five_level_place_append (k : ℕ)
    (p q : Program ((Seed (k+3) ⊕ ChoiBits (k+3)) ⊕ NegativeWork (k+3))) :
    fiveLevelPlace k (p ++ q) = fiveLevelPlace k p ++ fiveLevelPlace k q := by
  simp only [fiveLevelPlace, placement_append, List.map_append]

theorem five_level_place_depth (k : ℕ)
    (p : Program ((Seed (k+3) ⊕ ChoiBits (k+3)) ⊕ NegativeWork (k+3))) :
    depth (fiveLevelPlace k p) = depth p := by
  simpa only [fiveLevelPlace, depth, List.length_map] using Placement.program_depth (negativeInto k) p

theorem five_level_place_clifford (k : ℕ)
    (p : Program ((Seed (k+3) ⊕ ChoiBits (k+3)) ⊕ NegativeWork (k+3)))
    (cliff : GeneralClifford.IsClifford p) : GeneralClifford.IsClifford (fiveLevelPlace k p) :=
  Efficient.CubicStage.map_clifford _ (placement_clifford (negativeInto k) p cliff)

private theorem five_level_place_exact (k : ℕ) (χ : Ket (ChoiBits (k+3)))
    (p : Program ((Seed (k+3) ⊕ ChoiBits (k+3)) ⊕ NegativeWork (k+3)))
    (h : run p (basis fun _ => false) =
      tensor (tensor (basis fun _ => false) χ) (basis fun _ => false)) :
    run (fiveLevelPlace k p) (basis fun _ => false) =
      tensor (tensor χ (basis (fun _ : SiteWork (k+3) => false)))
        (basis (fun _ : ConjugateExtra (k+3) => false)) := by
  rw [fiveLevelPlace, ← zero_relabel (moveConjugate k), rename_run]
  apply (congrArg (relabel (moveConjugate k)) (Placement.prepare_exact (negativeInto k) p χ h)).trans
  rw [← zero_tensor]
  funext y
  simp only [relabel, tensor, moveConjugate, Function.comp_def, Equiv.sumAssoc_symm_apply_inl,
    Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr, mul_assoc]

private theorem large_prepare (k : ℕ) :
    run (fiveLevelPlace k (positivePrefix (k+3)) ++ fiveLevelPlace k (commonTail (k+3)))
      (basis fun _ => false) = siteResource ConjugateExtra codedFactoryAmplitude (k+3) := by
  rw [← five_level_place_append]
  exact five_level_place_exact k _ _
    (Schedule.Rows.CodedPlacement.WithPhases.SharedTail.positive_exact (k+2) (by omega))

private theorem large_clear (k : ℕ) :
    run (reverse (fiveLevelPlace k (commonTail (k+3))) ++ reverse (fiveLevelPlace k (negativePrefix (k+3))))
      (siteResource ConjugateExtra codedFactoryAmplitude (k+3)) = basis fun _ => false := by
  let χ := resourceKet codedFactoryAmplitude (k+3)
  have h : run (fiveLevelPlace k (negativePrefix (k+3) ++ commonTail (k+3))) (basis fun _ => false) =
      conjKet (siteResource ConjugateExtra codedFactoryAmplitude (k+3)) := by
    have e := five_level_place_exact k (conjKet χ) _
      (Schedule.Rows.CodedPlacement.WithPhases.SharedTail.negative_exact (k+2) (by omega))
    simp only [siteResource, conjKet_tensor, conjKet_basis]
    exact e
  rw [← reverse_append, ← five_level_place_append, reverse_of_conj _ _ _ h, conjKet_basis]

def smallPlace (k : ℕ)
    (p : Program (ChoiBits (k+1) ⊕ (SiteWork (k+1) ⊕ SmallExtra k))) :
    Program (SitePart (k+1) ⊕ SmallExtra k) :=
  p.map (Layer.rename (moveSmall k).toEmbedding)

private theorem small_place_append (k : ℕ)
    (p q : Program (ChoiBits (k+1) ⊕ (SiteWork (k+1) ⊕ SmallExtra k))) :
    smallPlace k (p ++ q) = smallPlace k p ++ smallPlace k q := List.map_append ..

private theorem small_place_depth (k : ℕ)
    (p : Program (ChoiBits (k+1) ⊕ (SiteWork (k+1) ⊕ SmallExtra k))) :
    depth (smallPlace k p) = depth p := List.length_map ..

private theorem small_place_clifford (k : ℕ)
    (p : Program (ChoiBits (k+1) ⊕ (SiteWork (k+1) ⊕ SmallExtra k))) (h : GeneralClifford.IsClifford p) :
    GeneralClifford.IsClifford (smallPlace k p) :=
  Efficient.CubicStage.map_clifford _ h

def smallLeading (k : ℕ) := smallPlace k (SmallPaper.placedPrefix (smallInto k))
def smallExterior (k : ℕ) := smallPlace k (SmallPaper.placedExterior (smallInto k))
def smallInverseExterior (k : ℕ) := smallPlace k (SmallPaper.placedInverseExterior (smallInto k))
def smallEnding (k : ℕ) := smallPlace k (SmallPaper.placedInverseSuffix (smallInto k))

private theorem small_prepare_split (k : ℕ) :
    smallLeading k ++ smallExterior k = smallPrepare k := by
  rw [smallLeading, smallExterior, ← small_place_append, ← SmallPaper.placed_prepare_split]
  rfl

private theorem small_unprepare_split (k : ℕ) :
    smallInverseExterior k ++ smallEnding k = smallUnprepare k := by
  rw [smallInverseExterior, smallEnding, ← small_place_append, ← SmallPaper.placed_unprepare_split]
  rfl

private theorem small_leading_depth (k : ℕ) (h : k ≤ 1) : depth (smallLeading k) ≤ 35 := by
  rw [smallLeading, small_place_depth]
  exact (SmallPaper.placed_prefix_depth (smallInto k) h).trans (by decide)

private theorem small_ending_depth (k : ℕ) (h : k ≤ 1) : depth (smallEnding k) ≤ 35 := by
  rw [smallEnding, small_place_depth]
  exact (SmallPaper.placed_inverse_suffix_depth (smallInto k) h).trans (by decide)

private theorem small_exterior_clifford (k : ℕ) (h : k ≤ 1) : GeneralClifford.IsClifford (smallExterior k) :=
  small_place_clifford k _ (SmallPaper.placed_exterior_clifford (smallInto k) h)

private theorem small_inverse_exterior_clifford (k : ℕ) (h : k ≤ 1) :
    GeneralClifford.IsClifford (smallInverseExterior k) :=
  small_place_clifford k _ (SmallPaper.placed_inverse_exterior_clifford (smallInto k) h)

def siteLeading : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => conjugateSitePrepare 0
  | 1 => smallLeading 0
  | 2 => smallLeading 1
  | k+3 => if k+3 ≤ 10 then fiveLevelPlace k (positivePrefix (k+3)) else conjugateSitePrepare (k+3)

def siteExterior : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => []
  | 1 => smallExterior 0
  | 2 => smallExterior 1
  | k+3 => if k+3 ≤ 10 then fiveLevelPlace k (commonTail (k+3)) else []

def siteInverseExterior : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => []
  | 1 => smallInverseExterior 0
  | 2 => smallInverseExterior 1
  | k+3 => if k+3 ≤ 10 then reverse (fiveLevelPlace k (commonTail (k+3))) else []

def siteEnding : (n : ℕ) → Program (SitePart n ⊕ ConjugateExtra n)
  | 0 => conjugateSiteUnprepare 0
  | 1 => smallEnding 0
  | 2 => smallEnding 1
  | k+3 => if k+3 ≤ 10 then reverse (fiveLevelPlace k (negativePrefix (k+3))) else conjugateSiteUnprepare (k+3)

private theorem prepares (n : ℕ) :
    run (siteLeading n ++ siteExterior n) (basis fun _ => false) = siteResource ConjugateExtra codedFactoryAmplitude n := by
  match n with
  | 0 => exact conjugateSitePrepare_exact 0
  | 1 =>
    rw [siteLeading, siteExterior, small_prepare_split]
    exact conjugateSitePrepare_exact 1
  | 2 =>
    rw [siteLeading, siteExterior, small_prepare_split]
    exact conjugateSitePrepare_exact 2
  | k+3 =>
    by_cases h : k+3 ≤ 10
    · simpa only [siteLeading, siteExterior, ite_eq_left h] using large_prepare k
    · simpa only [siteLeading, siteExterior, ite_eq_right h, List.append_nil, siteResource] using conjugateSitePrepare_exact (k+3)

private theorem clears (n : ℕ) :
    run (siteInverseExterior n ++ siteEnding n) (siteResource ConjugateExtra codedFactoryAmplitude n) =
      basis fun _ => false := by
  have clearsOriginal (n : ℕ) : run (conjugateSiteUnprepare n) (siteResource ConjugateExtra codedFactoryAmplitude n) =
      basis fun _ => false := by
    rw [siteResource, ← conjugateSitePrepare_exact, conjugateSiteUnprepare_exact]
  match n with
  | 0 => exact clearsOriginal 0
  | 1 =>
    rw [siteInverseExterior, siteEnding, small_unprepare_split]
    exact clearsOriginal 1
  | 2 =>
    rw [siteInverseExterior, siteEnding, small_unprepare_split]
    exact clearsOriginal 2
  | k+3 =>
    by_cases h : k+3 ≤ 10
    · simpa only [siteInverseExterior, siteEnding, ite_eq_left h] using large_clear k
    · simpa only [siteInverseExterior, siteEnding, ite_eq_right h, List.nil_append] using clearsOriginal (k+3)

/-- A split at the last and first non-Clifford clocks for sites of arity at most ten. -/
def fiveLevelReflected : FactorySplit ConjugateExtra codedFactoryAmplitude 35 where
  leading := siteLeading
  exterior := siteExterior
  inverseExterior := siteInverseExterior
  inverseSuffix := siteEnding
  prepares n := by exact prepares n
  clears n := by exact clears n
  prefixDepth n hi := by
    match n with
    | 0 => exact Nat.zero_le _
    | 1 => exact small_leading_depth 0 (by decide)
    | 2 => exact small_leading_depth 1 (by decide)
    | k+3 =>
      rw [siteLeading, ite_eq_left hi, five_level_place_depth]
      exact positive_prefix_depth _ (by omega) hi
  suffixDepth n hi := by
    match n with
    | 0 => exact Nat.zero_le _
    | 1 => exact small_ending_depth 0 (by decide)
    | 2 => exact small_ending_depth 1 (by decide)
    | k+3 =>
      rw [siteEnding, ite_eq_left hi, reverse_depth, five_level_place_depth]
      exact negative_prefix_depth _ (by omega) hi
  exteriorClifford n := by
    match n with
    | 0 => simp [siteExterior, GeneralClifford.IsClifford]
    | 1 => exact small_exterior_clifford 0 (by decide)
    | 2 => exact small_exterior_clifford 1 (by decide)
    | k+3 =>
      by_cases h : k+3 ≤ 10
      · rw [siteExterior, ite_eq_left h]
        exact five_level_place_clifford k _ (common_tail_clifford _ (by omega) h)
      · simp [siteExterior, h, GeneralClifford.IsClifford]
  inverseExteriorClifford n := by
    match n with
    | 0 => simp [siteInverseExterior, GeneralClifford.IsClifford]
    | 1 => exact small_inverse_exterior_clifford 0 (by decide)
    | 2 => exact small_inverse_exterior_clifford 1 (by decide)
    | k+3 =>
      by_cases h : k+3 ≤ 10
      · rw [siteInverseExterior, ite_eq_left h]
        exact reverse_clifford (five_level_place_clifford k _ (common_tail_clifford _ (by omega) h))
      · simp [siteInverseExterior, h, GeneralClifford.IsClifford]

/-- The fixed scratch allowance for one site of arity at most ten. -/
def fiveLevelWidthConstant : ℕ := ∑ n : Fin 11, Fintype.card (ConjugateExtra n.val)

theorem five_level_site_width (n : ℕ) (h : n ≤ 10) :
    Fintype.card (ConjugateExtra n) ≤ fiveLevelWidthConstant := by
  let i : Fin 11 := ⟨n, Nat.lt_succ_of_le h⟩
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (Fintype.card (ConjugateExtra j.val))) (Finset.mem_univ i)

theorem five_level_factory_width {A : Type} (ps : List (Bank.Poly A))
    (h : ∀ v : OccurrenceGraph.Site ps, (OccurrenceGraph.term ps v).length ≤ 10) :
    Fintype.card (FactoryExtra ps ConjugateExtra) ≤ (ps.map List.length).sum * fiveLevelWidthConstant := by
  rw [← OccurrenceGraph.sites ps]
  exact factory_extra_card ps (extra := ConjugateExtra) (fun v => five_level_site_width _ (h v))

end
end DepthReduction.Pairing.RoundLayout
