module

public import DepthReduction.Efficient.SmallPaperFactory
public import DepthReduction.Efficient.FactoryPlacement

/-! # Placing the small paper factory on its existing Choi wires -/

@[expose] public section

namespace DepthReduction.Efficient.Factory.SmallPaper

open Circuit NativeBank GeneralClifford
open Efficient.CubicStage (map_clifford clifford_parallel)
open Pairing.PreparationUndo

noncomputable section

variable {k : ℕ} {X : Type} [DecidableEq X]

/-- Allocate only the new seed and work in the scratch. Keep the paper
resource's physical outputs on the existing site ports. -/
def placedPrepare (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (prepare (paperCoordinates k))

def placedUnprepare (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (unprepare (paperCoordinates k))

theorem placed_prepare_exact (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) :
    run (placedPrepare e) (basis fun _ => false) =
      tensor (Catalyst.SignResource.state k) (basis (fun _ : X => false)) :=
  Placement.prepare_exact e _ _ (prepare_exact _)

theorem placed_unprepare_exact (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) :
    run (placedUnprepare e) (run (placedPrepare e) (basis fun _ => false)) = basis (fun _ => false) :=
  Placement.unprepare_exact e _ _ (unprepare_exact _)

theorem prepare_depth (c : Coordinates k) (hk : k ≤ 1) : depth (prepare c) ≤ 39 := by
  have a := prefix_depth c hk
  have b := exterior_depth c hk
  simp only [prepare, depth, List.length_append] at *
  omega

theorem unprepare_depth (c : Coordinates k) (hk : k ≤ 1) : depth (unprepare c) ≤ 39 := by
  rw [unprepare, reverse_depth]
  exact prepare_depth c hk

theorem placed_depth (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    depth (placedPrepare e) ≤ 39 ∧ depth (placedUnprepare e) ≤ 39 := by
  rw [placedPrepare,placedUnprepare,Placement.program_depth,Placement.program_depth]
  exact ⟨prepare_depth _ hk, unprepare_depth _ hk⟩

private theorem append_placement (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X)
    (p q : Program (Register (paperCoordinates k))) :
    Placement.program e (p ++ q) = Placement.program e p ++ Placement.program e q := by
  classical
  have h (u : Program (Register (paperCoordinates k))) :
      parallel u ([] : Program (Placement.Unused e)) = u.map (parallelLayer · idle) := by
    cases u <;> rfl
  simp only [Placement.program, h, List.map_append]

def placedPrefix (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (phasePrefix (paperCoordinates k))

def placedExterior (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (exterior (paperCoordinates k))

def placedInverseExterior (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (reverse (exterior (paperCoordinates k)))

def placedInverseSuffix (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) : Program (Site k ⊕ X) :=
  Placement.program e (reverse (phasePrefix (paperCoordinates k)))

theorem placed_prepare_split (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) :
    placedPrepare e = placedPrefix e ++ placedExterior e := by
  rw [placedPrepare, prepare, append_placement, placedPrefix, placedExterior]

theorem placed_unprepare_split (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) :
    placedUnprepare e = placedInverseExterior e ++ placedInverseSuffix e := by
  rw [placedUnprepare, unprepare_split, append_placement, placedInverseExterior, placedInverseSuffix]

theorem placed_prefix_depth (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    depth (placedPrefix e) ≤ 24 := by
  rw [placedPrefix, Placement.program_depth]
  exact prefix_depth _ hk

theorem placed_inverse_suffix_depth (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    depth (placedInverseSuffix e) ≤ 24 := by
  rw [placedInverseSuffix, Placement.program_depth, reverse_depth]
  exact prefix_depth _ hk

theorem placed_exterior_depth (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    depth (placedExterior e) ≤ 15 := by
  rw [placedExterior, Placement.program_depth]
  exact exterior_depth _ hk

theorem placed_inverse_exterior_depth (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    depth (placedInverseExterior e) ≤ 15 := by
  rw [placedInverseExterior, Placement.program_depth, reverse_depth]
  exact exterior_depth _ hk

set_option linter.style.haveILetI false in
private theorem placed_clifford {S Q W : Type} [DecidableEq S] [DecidableEq Q] [DecidableEq W]
    (e : (S ⊕ W) ↪ X) (p : Program ((S ⊕ Q) ⊕ W)) (h : IsClifford p) :
    IsClifford (Placement.program e p) := by
  letI : DecidableEq (Placement.Unused e) :=
    inferInstanceAs (DecidableEq {i : X // i ∉ Set.range e})
  letI : DecidableEq (((S ⊕ Q) ⊕ W) ⊕ Placement.Unused e) :=
    @instDecidableEqSum _ _ inferInstance inferInstance
  unfold Placement.program
  apply map_clifford
  apply clifford_parallel _ _ h
  simp [IsClifford]

theorem placed_exterior_clifford (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    IsClifford (placedExterior e) := placed_clifford e _ (exterior_clifford _ hk)

theorem placed_inverse_exterior_clifford (e : (Seed k ⊕ Work (paperCoordinates k)) ↪ X) (hk : k ≤ 1) :
    IsClifford (placedInverseExterior e) := placed_clifford e _ (reverse_exterior_clifford _ hk)

end
end DepthReduction.Efficient.Factory.SmallPaper
