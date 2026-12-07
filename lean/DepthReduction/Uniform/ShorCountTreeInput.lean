module

public import DepthReduction.Uniform.ShorCountTreeClean

/-! # Pad arbitrary input lengths without changing the count -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTree

open Circuit NativeBank Exact.WeightFlagDecoder
open scoped BigOperators

def assignment : (d : ℕ) → (Fin (size d) → Bool) → Assignment d
  | 0, x => x ⟨0,by change 0 < 1; decide⟩
  | d+1, x =>
    (assignment d (fun i => x (i.castAdd (size d))),
      assignment d (fun i => x (i.natAdd (size d))))

set_option backward.isDefEq.respectTransparency false in
theorem assignment_count (d : ℕ) (x : Fin (size d) → Bool) :
    (count d (assignment d x)).val = ∑ i, (x i).toNat := by
  induction d with
  | zero =>
    change (Fin 1 → Bool) at x
    change (x 0).toNat = ∑ i : Fin 1, (x i).toNat
    simp
  | succ d ih =>
    change (count d (assignment d fun i => x (i.castAdd (size d)))).val +
      (count d (assignment d fun i => x (i.natAdd (size d)))).val =
      ∑ i : Fin (size d+size d), (x i).toNat
    rw [ih,ih,Fin.sum_univ_add]

def zeroPad {n m : ℕ} (x : Fin n → Bool) (i : Fin m) : Bool :=
  if h : i.val < n then x ⟨i.val,h⟩ else false

theorem zeroPad_count {n m : ℕ} (h : n ≤ m) (x : Fin n → Bool) :
    (∑ i : Fin m, (zeroPad x i).toNat) = ∑ j, (x j).toNat := by
  let e : Fin n ↪ Fin m := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  let f := fun i : Fin m => (zeroPad x i).toNat
  have absent (i : Fin m) (_ : i ∈ Finset.univ) (iOut : i ∉ Finset.univ.map e) : f i = 0 := by
    have invalid : ¬i.val < n := by
      intro hi
      exact iOut (Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp [f,zeroPad,invalid]
  change (∑ i, f i) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) absent,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [f,zeroPad,e,j.isLt]

def paddedHeight (n : ℕ) : ℕ := Nat.clog 2 n

theorem paddedHeight_fits (n : ℕ) : n ≤ size (paddedHeight n) := by
  rw [size_pow]
  exact Nat.le_pow_clog (by decide : 1 < 2) n

theorem paddedHeight_size (n : ℕ) : size (paddedHeight n) ≤ 2 * max 1 n := by
  rw [size_pow,paddedHeight]
  by_cases small : n ≤ 1
  · rw [Nat.clog_of_right_le_one small,max_eq_left small]
    decide
  · have h := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    have positive := Nat.clog_pos (by decide : 1 < 2) (show 1 < n by omega)
    rw [← Nat.succ_pred_eq_of_pos positive,pow_succ,max_eq_right (by omega)]
    exact (Nat.mul_le_mul_right 2 h.le).trans_eq (Nat.mul_comm _ _)

def paddedAssignment {n : ℕ} (x : Fin n → Bool) : Assignment (paddedHeight n) :=
  assignment _ (zeroPad x)

theorem paddedAssignment_count {n : ℕ} (x : Fin n → Bool) :
    (count (paddedHeight n) (paddedAssignment x)).val = ∑ i, (x i).toNat := by
  rw [paddedAssignment,assignment_count,zeroPad_count (paddedHeight_fits n)]

theorem paddedCountWrite_basis {n : ℕ} (x : Fin n → Bool) (t : Output (paddedHeight n) → Bool) :
    run (countWrite (paddedHeight n))
      (basis (Sum.elim (startWord (paddedHeight n) (paddedAssignment x)) t)) =
      basis (Sum.elim (startWord (paddedHeight n) (paddedAssignment x))
        (fun j => xor (t j) (decide (j.val = ∑ i, (x i).toNat)))) := by
  rw [countWrite_basis]
  apply congrArg basis
  funext q
  cases q with
  | inl q => rfl
  | inr q =>
    simp only [Sum.elim_inr,oneHot,Fin.ext_iff,paddedAssignment_count]

/-- Exact on arbitrary joint kets of the unpadded data and output.
Every zero pad and internal workspace bit is restored by reversal. -/
theorem paddedCountWrite_action (n : ℕ)
    (ψ : (Fin n → Bool) × (Output (paddedHeight n) → Bool) → ℂ) :
    run (countWrite (paddedHeight n))
      (∑ x : (Fin n → Bool) × (Output (paddedHeight n) → Bool),
        ψ x • basis (Sum.elim (startWord (paddedHeight n) (paddedAssignment x.1)) x.2)) =
    ∑ x : (Fin n → Bool) × (Output (paddedHeight n) → Bool),
      ψ x • basis (Sum.elim (startWord (paddedHeight n) (paddedAssignment x.1))
        (fun j => xor (x.2 j) (decide (j.val = ∑ i, (x.1 i).toNat)))) := by
  simp only [← linearRun_apply,map_sum,map_smul]
  simp only [linearRun_apply,paddedCountWrite_basis]

end DepthReduction.Uniform.ShorCountTree
