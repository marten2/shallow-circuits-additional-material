module

public import DepthReduction.CleanCompose
public import DepthReduction.CircuitInverse

/-! # Native realization of flagged restoration

The data are on the left, followed by the flag register and the resource
register. A single driver wire permits preparation or complementation of
arbitrarily many flags in six native layers.
-/

@[expose] public section

namespace DepthReduction.Paper.Restoration
open Circuit NativeBank

variable {L F R : Type} [DecidableEq L] [DecidableEq F] [DecidableEq R]
variable [Fintype F] [Fintype R]

abbrev Flags (F : Type) := Unit ⊕ F
abbrev Wires (L F R : Type) := L ⊕ (Flags F ⊕ R)

noncomputable def toggleFlags : Program (Flags F) :=
  let fan := Scatter.layer (fun _ : F => some ())
  [fan] ++ serial (xGate (.inl ())) ++ [fan]

theorem toggleFlags_action (ψ : Ket (Flags F)) (x : Flags F → Bool) :
    run toggleFlags ψ x = ψ (fun j => !x j) := by
  simp only [toggleFlags,run_append,run_serial,run_singleton,Scatter.layer_act,xGate_act]
  apply congrArg ψ
  funext j
  cases j with
  | inl u => cases u; rfl
  | inr j =>
    change xor (xor (x (.inr j)) (x (.inl ()))) (!(x (.inl ()))) = !x (.inr j)
    cases x (.inr j) <;> cases x (.inl ()) <;> rfl

theorem toggleFlags_uniform (b : Bool) :
    run (toggleFlags (F := F)) (basis (fun _ => b)) = basis (fun _ => !b) := by
  funext x
  rw [toggleFlags_action]
  have eq : (fun j => !x j) = (fun _ => b) ↔ x = (fun _ => !b) := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun j => by cases x j <;> cases b <;> decide
  simp [basis,eq]

noncomputable def sector (b : Bool) (ψ : Ket L) (η : Ket R) : Ket (Wires L F R) :=
  tensor ψ (tensor (basis (fun _ => b)) η)

omit [DecidableEq L] [DecidableEq F] [DecidableEq R] in
theorem zero_sector (ψ : Ket L) :
    sector (F := F) false ψ (basis fun _ : R => false) = cleanInput ψ := by
  rw [clean_tensor,sector,← tensor_basis]
  have eq : Sum.elim (fun _ : Flags F => false) (fun _ : R => false) = (fun _ => false) := by
    funext j; cases j <;> rfl
  rw [eq]

noncomputable def toggle : Program (Wires L F R) :=
  parallel [] (parallel toggleFlags [])

omit [Fintype R] in
theorem toggle_sector (b : Bool) (ψ : Ket L) (η : Ket R) :
    run (toggle (F := F)) (sector b ψ η) = sector (!b) ψ η := by
  simp only [toggle,sector,parallel_run,run_nil,toggleFlags_uniform]

def onData (C : Program L) : Program (Wires L F R) := parallel C []

omit [Fintype F] [Fintype R] in
theorem data_sector (C : Program L) (b : Bool) (ψ : Ket L) (η : Ket R) :
    run (onData (F := F) C) (sector b ψ η) = sector b (run C ψ) η := by
  simp only [onData,sector,parallel_run,run_nil]

omit [Fintype R] in
theorem toggle_depth : depth (toggle (L := L) (F := F) (R := R)) = 6 := by
  simp only [toggle,parallel_depth]; rfl

/-- Run the one-sector dilation, turn the flags, apply the zero-sector data
operation and undo the same dilation. Both calls share every physical wire. -/
noncomputable def restore (W : Program (Wires L F R)) (C : Program L) :
    Program (Wires L F R) :=
  toggle ++ W ++ parallel C (parallel toggleFlags []) ++ Inverse.program W

theorem restore_exact (W : Program (Wires L F R)) (C : Program L)
    (U : Ket L → Ket L) (η : Ket R)
    (onOne : ∀ ψ, run W (sector true ψ (basis fun _ => false)) = sector true (U ψ) η)
    (onZero : ∀ ψ, run W (sector false ψ (basis fun _ => false)) = sector false (run C ψ) η)
    (ψ : Ket L) :
    run (restore W C) (cleanInput ψ) = cleanInput (U ψ) := by
  rw [← zero_sector (F := F) ψ,restore]
  simp only [run_append,toggle_sector,Bool.not_false,onOne]
  have turn : run (parallel C (parallel toggleFlags ([] : Program R))) (sector true (U ψ) η) =
      sector (F := F) false (run C (U ψ)) η := by
    simp only [sector,parallel_run,toggleFlags_uniform,run_nil,Bool.not_true]
  rw [turn,← onZero,Inverse.cancel,zero_sector]

theorem restore_clean (W : Program (Wires L F R)) (C : Program L)
    (U : Ket L → Ket L) (η : Ket R)
    (onOne : ∀ ψ, run W (sector true ψ (basis fun _ => false)) = sector true (U ψ) η)
    (onZero : ∀ ψ, run W (sector false ψ (basis fun _ => false)) = sector false (run C ψ) η) :
    Clean (restore W C) U :=
  ⟨1,norm_one,fun ψ => by rw [one_smul]; exact restore_exact W C U η onOne onZero ψ⟩

omit [Fintype R] in
theorem restore_depth (W : Program (Wires L F R)) (C : Program L) :
    depth (restore W C) = 6 + 5*depth W + max (depth C) 6 := by
  have turn : depth (parallel C (parallel (toggleFlags (F := F)) ([] : Program R))) =
      max (depth C) 6 := by rw [parallel_depth,parallel_depth]; rfl
  have init := toggle_depth (L := L) (F := F) (R := R)
  have undo := Inverse.depth_program W
  simp only [restore,depth,List.length_append] at *
  omega

/-- The same restoration with a separately supplied program undoing the dilation. -/
noncomputable def restoreWith (W V : Program (Wires L F R)) (C : Program L) :
    Program (Wires L F R) :=
  toggle ++ W ++ parallel C (parallel toggleFlags []) ++ V

omit [Fintype R] in
theorem restoreWith_depth (W V : Program (Wires L F R)) (C : Program L) :
    depth (restoreWith W V C) = 6 + depth W + max (depth C) 6 + depth V := by
  have turn : depth (parallel C (parallel (toggleFlags (F := F)) ([] : Program R))) =
      max (depth C) 6 := by rw [parallel_depth,parallel_depth]; rfl
  have init := toggle_depth (L := L) (F := F) (R := R)
  simp only [restoreWith,depth,List.length_append] at *
  omega

end DepthReduction.Paper.Restoration
