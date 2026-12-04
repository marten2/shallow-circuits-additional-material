module

public import DepthReduction.Efficient.PairingFactoryPlacement
public import DepthReduction.Efficient.FamilyClocks
public import DepthReduction.Efficient.FactoryTranspose

/-! # Place the two phase intervals of the reflected catalyst family

The same Choi labels and scratch allocation serve each clock interval.
Batching preserves the four local phases of execution even when sites
require different numbers of native clocks in one interval.
-/

@[expose] public section

namespace DepthReduction.Circuit.FamilyPreparation

open NativeBank

variable {I B : Type} (W : I → Type) [∀ i, DecidableEq (W i)] [DecidableEq B]
variable (e : ((i : I) × W i) ↪ B) (is : List I) (nd : is.Nodup)

private theorem run_of_basis [Fintype B] (p q : Program B)
    (h : ∀ x, run p (basis x) = run q (basis x)) (ψ : Ket B) :
    run p ψ = run q ψ := by
  classical
  have exp : ψ = ∑ x, ψ x • basis x := by
    funext y
    simp [basis, Finset.sum_apply, mul_ite]
  rw [← linearRun_apply p, ← linearRun_apply q, exp, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_smul, linearRun_apply, linearRun_apply, h]

/-- Running two families in order agrees with batching the corresponding
two local programs together. The dependence on idle padding disappears
at the level of the action on the full register. -/
theorem program_append_run [Fintype B] (p q : (i : I) → Program (W i)) (ψ : Ket B) :
    run (program W e is nd p ++ program W e is nd q) ψ =
      run (program W e is nd (fun i => p i ++ q i)) ψ := by
  apply run_of_basis
  intro x
  rw [run_append, program_basis W e is nd p, program_exact, program_basis]
  simp only [run_append]

/-- A family of Cliffords occupies the same physical wires as its local
programs and remains Clifford after batching and placement. -/
theorem program_clifford (p : (i : I) → Program (W i))
    (h : ∀ i, GeneralClifford.IsClifford (p i)) :
    GeneralClifford.IsClifford (program W e is nd p) := by
  classical
  unfold program
  apply Efficient.CubicStage.map_clifford
  exact Efficient.CubicStage.clifford_parallel _ _
    (Efficient.FamilyClocks.together_clifford W _ is h) (by simp [GeneralClifford.IsClifford])

end DepthReduction.Circuit.FamilyPreparation

namespace DepthReduction.Pairing.RoundLayout

open Circuit Bank NativeBank FamilyPreparation OccurrenceGraph
open Preparation.SiteReadout (Amplitudes)
open PreparationUndo (Undoes)

noncomputable section

set_option synthInstance.maxSize 4096

/-- The local input to the next part of a pairing resource pass. -/
def siteResource (extra : ℕ → Type) (κ : Amplitudes) (n : ℕ) :
    Ket (SitePart n ⊕ extra n) :=
  tensor (tensor (resourceKet κ n) (basis fun _ => false)) (basis fun _ => false)

/-- A split factory on the existing physical Choi labels. -/
structure FactorySplit (extra : ℕ → Type) [∀ n, DecidableEq (extra n)] (κ : Amplitudes) (budget : ℕ := 36) where
  leading (n : ℕ) : Program (SitePart n ⊕ extra n)
  exterior (n : ℕ) : Program (SitePart n ⊕ extra n)
  inverseExterior (n : ℕ) : Program (SitePart n ⊕ extra n)
  inverseSuffix (n : ℕ) : Program (SitePart n ⊕ extra n)
  prepares (n : ℕ) :
    run (leading n ++ exterior n) (basis fun _ => false) = siteResource extra κ n
  clears (n : ℕ) :
    run (inverseExterior n ++ inverseSuffix n) (siteResource extra κ n) = basis fun _ => false
  prefixDepth (n : ℕ) : n ≤ 10 → depth (leading n) ≤ budget
  suffixDepth (n : ℕ) : n ≤ 10 → depth (inverseSuffix n) ≤ budget
  exteriorClifford (n : ℕ) : GeneralClifford.IsClifford (exterior n)
  inverseExteriorClifford (n : ℕ) : GeneralClifford.IsClifford (inverseExterior n)

variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)
variable (extra : ℕ → Type) [∀ n, DecidableEq (extra n)] [∀ n, Fintype (extra n)]

theorem factory_stage_append_run (p q : (v : Site ps) → Program (FactorySite ps extra v))
    (ψ : Ket (Fresh ps cut ⊕ FactoryExtra ps extra)) :
    run (factoryStage ps cut extra p ++ factoryStage ps cut extra q) ψ =
      run (factoryStage ps cut extra (fun v => p v ++ q v)) ψ :=
  FamilyPreparation.program_append_run _ _ _ _ p q ψ

omit [∀ n, Fintype (extra n)] in
theorem factory_stage_clifford (p : (v : Site ps) → Program (FactorySite ps extra v))
    (h : ∀ v, GeneralClifford.IsClifford (p v)) :
    GeneralClifford.IsClifford (factoryStage ps cut extra p) :=
  FamilyPreparation.program_clifford _ _ _ _ p h

variable {extra} {κ : Amplitudes} {budget : ℕ} (f : FactorySplit extra κ budget)

namespace FactorySplit

def placedPrefix : Program (Fresh ps cut ⊕ FactoryExtra ps extra) :=
  factoryStage ps cut extra fun v => f.leading (term ps v).length

def placedExterior : Program (Fresh ps cut ⊕ FactoryExtra ps extra) :=
  factoryStage ps cut extra fun v => f.exterior (term ps v).length

def placedInverseExterior : Program (Fresh ps cut ⊕ FactoryExtra ps extra) :=
  factoryStage ps cut extra fun v => f.inverseExterior (term ps v).length

def placedInverseSuffix : Program (Fresh ps cut ⊕ FactoryExtra ps extra) :=
  factoryStage ps cut extra fun v => f.inverseSuffix (term ps v).length

theorem placed_exact :
    run (f.placedPrefix ps cut ++ f.placedExterior ps cut) (basis fun _ => false) =
      tensor (resourceProduct ps cut κ) (basis fun _ => false) := by
  rw [placedPrefix, placedExterior, factory_stage_append_run]
  exact factoryStage_exact ps cut extra κ _ (fun v => f.prepares (term ps v).length)

theorem placed_cancel :
    run (f.placedInverseExterior ps cut ++ f.placedInverseSuffix ps cut)
      (run (f.placedPrefix ps cut ++ f.placedExterior ps cut) (basis fun _ => false)) =
        basis (fun _ => false) := by
  rw [placedPrefix, placedExterior, placedInverseExterior, placedInverseSuffix, factory_stage_append_run,
    factory_stage_append_run]
  apply factoryStage_undo
  intro v
  exact (congrArg (run (f.inverseExterior (term ps v).length ++ f.inverseSuffix (term ps v).length))
    (f.prepares (term ps v).length)).trans (f.clears (term ps v).length)

theorem placed_clear :
    run (f.placedInverseExterior ps cut ++ f.placedInverseSuffix ps cut)
      (tensor (resourceProduct ps cut κ) (basis fun _ => false)) =
        basis (fun _ => false) := by
  rw [← f.placed_exact ps cut, f.placed_cancel]

omit [∀ n, Fintype (extra n)] in
theorem placed_prefix_depth (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    depth (f.placedPrefix ps cut) ≤ budget :=
  factoryStage_depth ps cut extra _ _ (fun v => f.prefixDepth _ (h v))

omit [∀ n, Fintype (extra n)] in
theorem placed_suffix_depth (h : ∀ v : Site ps, (term ps v).length ≤ 10) :
    depth (f.placedInverseSuffix ps cut) ≤ budget :=
  factoryStage_depth ps cut extra _ _ (fun v => f.suffixDepth _ (h v))

omit [∀ n, Fintype (extra n)] in
theorem placed_exterior_clifford :
    GeneralClifford.IsClifford (f.placedExterior ps cut) :=
  factory_stage_clifford ps cut extra _ (fun v => f.exteriorClifford (term ps v).length)

omit [∀ n, Fintype (extra n)] in
theorem placed_inverse_exterior_clifford :
    GeneralClifford.IsClifford (f.placedInverseExterior ps cut) :=
  factory_stage_clifford ps cut extra _ (fun v => f.inverseExteriorClifford (term ps v).length)

theorem placed_tail_undo (h : ∀ n, Undoes (f.exterior n) (f.inverseExterior n)) :
    Undoes (f.placedExterior ps cut) (f.placedInverseExterior ps cut) :=
  PreparationUndo.family_undo _ _ _ _ (fun v => h (term ps v).length)

end FactorySplit

omit [DecidableEq A] [∀ n, DecidableEq (extra n)] in
/-- A uniform local allowance is multiplied only by the number of sites. -/
theorem factory_extra_card {M : ℕ}
    (h : ∀ v : Site ps, Fintype.card (extra (term ps v).length) ≤ M) :
    Fintype.card (FactoryExtra ps extra) ≤ Fintype.card (Site ps) * M := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum (fun v _ => h v)).trans_eq (by simp)

end
end DepthReduction.Pairing.RoundLayout
