module

public import DepthReduction.Efficient.TerminalBellPlacement

/-! # Coherent terminal signs with the catalyst factored -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank Catalyst.SignResource
open Efficient.Factory (SiteAmplitude ShiftEigen)
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

abbrev Copied (k : ℕ) := Fin (k+1) ⊕ Rows k
abbrev WithData (k : ℕ) := Fin (k+1) ⊕ Physical k

/-- The input ket including its supplied, coherently copied subset parities. -/
def copiedData (k : ℕ) (ψ : Ket (Fin (k+1))) : Ket (Copied k) := fun w =>
  if w ∘ Sum.inr = parityValues k (w ∘ Sum.inl) then ψ (w ∘ Sum.inl) else 0

def dataLayout (k : ℕ) : ((Copied k ⊕ HotWires k) ⊕ Scratch k) ≃ WithData k :=
  (Equiv.sumAssoc (Copied k) (HotWires k) (Scratch k)).trans
    ((Equiv.sumAssoc (Fin (k+1)) (Rows k) (HotWires k ⊕ Scratch k)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc (Rows k) (HotWires k) (Scratch k)).symm))

/-- Catalyst and input are tensor factors in the indicated physical layout. -/
def coherentInput (k : ℕ) (ψ : Ket (Fin (k+1))) (κ : SiteAmplitude k) : Ket (WithData k) :=
  relabel (dataLayout k) (cleanInput (tensor (copiedData k ψ) (hotState k κ)))

def branchInput (k : ℕ) (x : Fin (k+1) → Bool) (κ : SiteAmplitude k) : Ket (Physical k) :=
  cleanInput (tensor (basis (parityValues k x)) (hotState k κ))

private theorem coherent_columns (k : ℕ) (ψ : Ket (Fin (k+1))) (κ : SiteAmplitude k) :
    coherentInput k ψ κ =
      ∑ x : Fin (k+1) → Bool, ψ x • tensor (basis x) (branchInput k x κ) := by
  funext w
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have layout : w ∘ dataLayout k =
      Sum.elim (Sum.elim (Sum.elim x ((y ∘ Sum.inl) ∘ Sum.inl))
        ((y ∘ Sum.inl) ∘ Sum.inr)) (y ∘ Sum.inr) := by
    funext j
    rcases j with ((i|m)|p)|r <;> rfl
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor]
  rw [Finset.sum_eq_single x]
  · change coherentInput k ψ κ w = ψ x * (basis x x * branchInput k x κ y)
    simp only [coherentInput,relabel,layout,cleanInput,tensor,copiedData,Function.comp_def,
      Sum.elim_inl,Sum.elim_inr,branchInput,basis,ite_true]
    by_cases zero : ∀ j : Scratch k, y (.inr j) = false
    · simp only [ite_eq_left zero]
      split_ifs <;> simp_all
    · simp [zero]
  · intro u _ ne
    change ψ u * (basis u x * branchInput k u κ y) = 0
    simp [basis,Ne.symm ne]
  · simp

def signAction (k : ℕ) (ψ : Ket (Fin (k+1))) : Ket (Fin (k+1)) :=
  fun x => Slots.phase ((List.ofFn x).all id) * ψ x

/-- The terminal sign acts coherently on the live input. Both its parity
copies and the encoded catalyst retain their original tensor factors. -/
theorem coherent_exact (k : ℕ) (ψ : Ket (Fin (k+1))) (κ : SiteAmplitude k)
    (hκ : ShiftEigen κ) :
    run (parallel ([] : Program (Fin (k+1))) (groupedClocks k).program)
      (coherentInput k ψ κ) = coherentInput k (signAction k ψ) κ := by
  rw [coherent_columns,← linearRun_apply,map_sum,coherent_columns]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,linearRun_apply,parallel_run,run_nil]
  have h : run (groupedClocks k).program (branchInput k x κ) =
      Slots.phase ((List.ofFn x).all id) • branchInput k x κ :=
    grouped_eigen_word k x κ hκ
  rw [h]
  funext w
  simp [tensor,signAction,Pi.smul_apply]
  ring

theorem coherent_coded_exact (k : ℕ) (lo : 3 ≤ k+1) (ψ : Ket (Fin (k+1))) :
    let κ := Factory.codedAmplitude k (Factory.Encoded.normalization k)
    run (parallel ([] : Program (Fin (k+1))) (groupedClocks k).program) (coherentInput k ψ κ) =
      coherentInput k (signAction k ψ) κ :=
  coherent_exact k ψ _ (Factory.Coded.amplitude_shift_all k lo)

end

end DepthReduction.Efficient.TerminalBellBank
