module

public import DepthReduction.Exact.SubtractionWrite

/-! # Width and depth envelopes for the subtraction writes -/

@[expose] public section

namespace DepthReduction.Exact.SubtractionWrite

open Circuit SubtractionPreparation

private theorem bankWidth {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (ps : B → Bank.Poly A) (d terms : ℕ) (hd : ∀ j, Bank.degreeLE (ps j) d)
    (ht : ∀ j, (ps j).length ≤ terms) :
    Fintype.card (NativeBank.Work (CoherentWrite.polynomial ps CoherentWrite.controls)) ≤
      (terms * Fintype.card B) * (2 * (d + 1) + 1) := by
  have count (ls : List B) : (ls.map (fun j => (ps j).length)).sum ≤ terms * ls.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (ps j).length]
      exact Nat.add_le_add ih (ht j)
  have h := count CoherentWrite.controls
  simp only [CoherentWrite.controls, Finset.length_toList, Finset.card_univ] at h
  exact (CoherentWrite.resources ps d hd).2.trans (Nat.mul_le_mul_right _ h)

theorem flagsScratch_bound (k : ℕ) :
    Fintype.card (FlagsScratch k) ≤ 21 * (2 * k + 1) := by
  have h := bankWidth (rows k) 2 3 (rows_degree k) (by
    intro j
    rcases j with u | (i | i) <;> simp [rows])
  simp only [Flags, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h
  change Fintype.card (FlagsScratch k) ≤ _ at h
  omega

theorem resultScratch_bound (k : ℕ) :
    Fintype.card (ResultScratch k) ≤ ((k + 2) * (2 * k)) * (2 * (k + 2) + 1) := by
  have count (j : Words k) : (resultRows k j).length ≤ k + 2 := by
    cases j with
    | inl i => simp [resultRows]
    | inr i =>
      simp only [resultRows, List.length_append, List.length_singleton, List.length_map,
        (CarryLookahead.polynomial_bounds (generateWire k) (propagateWire k) (.inl ()) i.val).1]
      have hi := i.isLt
      omega
  have h := bankWidth (resultRows k) (k + 1) (k + 2) (result_degree k) count
  simp only [Words, Fintype.card_sum, Fintype.card_fin] at h
  change Fintype.card (ResultScratch k) ≤ _ at h
  rwa [show k + k = 2 * k by omega] at h

def scratchWidth (k : ℕ) : ℕ :=
  (2 * k + 1) + 21 * (2 * k + 1) + ((k + 2) * (2 * k)) * (2 * (k + 2) + 1)

theorem work_bound (k : ℕ) : Fintype.card (Work k) ≤ scratchWidth k := by
  have hf := flagsScratch_bound k
  have hr := resultScratch_bound k
  simp only [Work, Scratch, Flags, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  unfold scratchWidth
  omega

def writeDepth (k : ℕ) : ℕ :=
  100 * Nat.clog 2 (k + 2) + 12 * Nat.clog 2 (4 * k + scratchWidth k) + 607

theorem depthBudget_le (k : ℕ) : depthBudget k ≤ writeDepth k := by
  have hf := flagsScratch_bound k
  have hr := resultScratch_bound k
  have fw : Fintype.card (BoundedWrite.Wires (rows k)) ≤ 4 * k + scratchWidth k := by
    simp only [BoundedWrite.Wires, Words, Flags, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    unfold scratchWidth
    change Fintype.card (NativeBank.Work (CoherentWrite.polynomial (rows k)
      CoherentWrite.controls)) ≤ _ at hf
    omega
  have rw' : Fintype.card (BoundedWrite.Wires (resultRows k)) ≤ 4 * k + scratchWidth k := by
    simp only [BoundedWrite.Wires, Words, Flags, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    unfold scratchWidth
    change Fintype.card (NativeBank.Work (CoherentWrite.polynomial (resultRows k)
      CoherentWrite.controls)) ≤ _ at hr
    omega
  have f := Nat.clog_mono_right 2 fw
  have r := Nat.clog_mono_right 2 rw'
  unfold depthBudget writeDepth
  omega

end DepthReduction.Exact.SubtractionWrite
