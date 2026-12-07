module

public import DepthReduction.Uniform.ShorIntervalTreeSourceEmit
public import DepthReduction.Uniform.TerminalMiddleBank

/-! # Initialize and erase the physical dual-rail bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit NativeBank CircuitCode TerminalSource TerminalScatterEmit
open ShorUniform ShorWideCorrectionTape ShorProductCoefficientStream
open Exact.VasconcelosWideCircuit (relabel_basis)

abbrev RailCells (w : ℕ) := Fin w ⊕ Fin (w+1)

def railCellsChart (w : ℕ) : RailCells w ≃ Fin (railWires w) :=
  finSumFinEquiv.trans (finCongr (by change w+(w+1) = w+w+1; omega))

def railOrigin (w : ℕ) (j : Fin (w+1)) : Option (Fin w) :=
  if h : j.val < w then some ⟨j.val,h⟩ else none

def railCopy (w : ℕ) : Program (RailCells w) :=
  [generatedLayer (railOrigin w)]

def railFlip (w : ℕ) : Program (RailCells w) :=
  parallel ([] : Program (Fin w)) (NativePauli.program (fun _ : Fin (w+1) => true) (fun _ => false))

def railPrep (w : ℕ) : Program (RailCells w) := railCopy w ++ railFlip w

def railClear (w : ℕ) : Program (RailCells w) := railFlip w ++ railCopy w

def railLoaded (w : ℕ) (x : Fin w → Bool) : RailCells w → Bool :=
  Sum.elim x (fun j => !(if h : j.val < w then x ⟨j.val,h⟩ else false))

private theorem railCopy_basis (w : ℕ) (x : RailCells w → Bool) :
    run (railCopy w) (basis x) = basis (Scatter.copyWord (railOrigin w) x) := by
  funext y
  rw [railCopy,generatedLayer_action,run_singleton,Scatter.layer_act]
  have inv := Scatter.copy_twice (railOrigin w)
  have eq : Scatter.copyWord (railOrigin w) y = x ↔ y = Scatter.copyWord (railOrigin w) x := by
    constructor
    · intro h; rw [← h,inv]
    · intro h; rw [h,inv]
  simp only [basis,eq]
  by_cases hit : y = Scatter.copyWord (railOrigin w) x <;> simp [hit]

private theorem railFlip_basis (w : ℕ) (x : Fin w → Bool) (y : Fin (w+1) → Bool) :
    run (railFlip w) (basis (Sum.elim x y)) = basis (Sum.elim x (fun j => !y j)) := by
  have flip : run (NativePauli.program (fun _ : Fin (w+1) => true) (fun _ => false)) (basis y) =
      basis (fun j => !y j) := by
    rw [NativePauli.exact_action]
    funext z
    have eq : PauliRigidity.shift (fun _ => true) z = y ↔ z = fun j => !y j := by
      constructor <;> intro h <;> funext j
      · have bit := congrFun h j
        change xor (z j) true = y j at bit
        cases ez : z j <;> cases ey : y j <;> simp_all
      · have bit := congrFun h j
        change xor (z j) true = y j
        cases ez : z j <;> cases ey : y j <;> simp_all
    simp [PauliRigidity.pauli,PauliRigidity.weight,Slots.phase,basis,eq]
  rw [railFlip,tensor_basis,parallel_run,run_nil,flip,← tensor_basis]

private theorem copy_blank (w : ℕ) (x : Fin w → Bool) :
    Scatter.copyWord (railOrigin w) (Sum.elim x (fun _ => false)) =
      Sum.elim x (fun j => if h : j.val < w then x ⟨j.val,h⟩ else false) := by
  funext j
  rcases j with i|i
  · rfl
  · change xor false ((railOrigin w i).map x |>.getD false) = _
    by_cases h : i.val < w <;> simp [railOrigin,h]

theorem railPrep_basis (w : ℕ) (x : Fin w → Bool) :
    run (railPrep w) (basis (Sum.elim x (fun _ => false))) = basis (railLoaded w x) := by
  rw [railPrep,run_append,railCopy_basis,copy_blank,railFlip_basis]
  rfl

theorem railClear_basis (w : ℕ) (x : Fin w → Bool) :
    run (railClear w) (basis (railLoaded w x)) = basis (Sum.elim x (fun _ => false)) := by
  rw [railClear,run_append,railLoaded,railFlip_basis,railCopy_basis]
  simp only [Bool.not_not]
  rw [← copy_blank,Scatter.copy_twice]

theorem railLoaded_chart (w : ℕ) (x : Fin w → Bool) :
    railLoaded w x ∘ (railCellsChart w).symm = rails x := by
  funext u
  obtain ⟨i,rfl⟩ := (railCellsChart w).surjective u
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    have h : (railCellsChart w (.inl i)).val < w := i.isLt
    simp only [rails,dite_eq_left h]
    rfl
  | inr i =>
    have val : (railCellsChart w (.inr i)).val = w+i.val := rfl
    have lo : ¬ (railCellsChart w (.inr i)).val < w := by omega
    rw [railLoaded,Sum.elim_inr,rails,dite_eq_right lo]
    by_cases h : i.val < w
    · have off : (railCellsChart w (.inr i)).val < w+w := by omega
      rw [dite_eq_left h,dite_eq_left off]
      congr 2
      exact Fin.ext (by change i.val = (railCellsChart w (.inr i)).val-w; omega)
    · have off : ¬ (railCellsChart w (.inr i)).val < w+w := by omega
      rw [dite_eq_right h,dite_eq_right off]
      rfl

end DepthReduction.Uniform.ShorIntervalSource
