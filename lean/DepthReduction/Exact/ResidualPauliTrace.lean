module

public import DepthReduction.Exact.OrdinarySelect

/-! # Real Pauli reconstruction of the physical residual matrix -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.ResidualPauli

open scoped BigOperators
open Circuit

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

def shift {n : ℕ} (a x : Word n) : Word n := fun i => xor (a i) (x i)

theorem shift_twice {n : ℕ} (a x : Word n) : shift a (shift a x) = x := by
  funext i
  simp only [shift]
  cases a i <;> cases x i <;> rfl

theorem shift_solve {n : ℕ} (a x y : Word n) : shift a x = y ↔ a = shift x y := by
  constructor <;> intro h <;> funext i
  · have hi := congrFun h i
    change xor (a i) (x i) = y i at hi
    change a i = xor (x i) (y i)
    cases ha : a i <;> cases hx : x i <;> cases hy : y i <;> simp_all
  · have hi := congrFun h i
    change a i = xor (x i) (y i) at hi
    change xor (a i) (x i) = y i
    cases ha : a i <;> cases hx : x i <;> cases hy : y i <;> simp_all

variable {F : Type} [Field F] [CharZero F]

def sign (b : Bool) : F := if b then -1 else 1

def character {n : ℕ} (z x : Word n) : F := ∏ i, sign (z i && x i)

theorem orthogonal {n : ℕ} (x y : Word n) :
    (∑ z : Word n, character z x * character z y : F) = if x=y then 2^n else 0 := by
  classical
  have bit (a b : Bool) :
      (∑ z : Bool, sign (z && a) * sign (z && b) : F) = if a=b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [sign,Fintype.sum_bool]
  simp only [character,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Bool) => (sign (z && x i) * sign (z && y i) : F))]
  simp only [bit,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  by_cases h : x = y
  · subst y
    simp
  · have hn : ¬ ∀ i, x i = y i := fun e => h (funext e)
    simp [h,hn]

/-- Matrix of the convention used by SELECT, with Z applied before X. -/
def matrix {n : ℕ} (a z : Word n) : Matrix (Word n) (Word n) F :=
  fun x y => if y = shift a x then character z y else 0

/-- The trace uses the transpose Pauli. This matters for real XZ,
which is skew-symmetric on a single overlapping mask. -/
theorem trace_formula {n : ℕ} (a z : Word n) (M : Matrix (Word n) (Word n) F) :
    Matrix.trace ((matrix a z).transpose * M) =
      ∑ y, character z y * M (shift a y) y := by
  classical
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_eq_single (shift a y)]
  · simp [matrix,shift_twice]
  · intro j _ hj
    have ne : y ≠ shift a j := by
      intro h
      apply hj
      rw [h,shift_twice]
    simp [matrix,ne]
  · simp

theorem reconstruct_entry {n : ℕ} (M : Matrix (Word n) (Word n) F) (x y : Word n) :
    (∑ a : Word n, ∑ z : Word n,
      (Matrix.trace ((matrix a z).transpose * M) / (2 : F)^n) * matrix a z x y) = M x y := by
  classical
  rw [Finset.sum_eq_single (shift x y)]
  · let a := shift x y
    have xy : shift a x = y := (shift_solve _ _ _).mpr rfl
    have yx : shift a y = x := by rw [← xy,shift_twice]
    change (∑ z : Word n, (Matrix.trace ((matrix a z).transpose * M) / (2 : F)^n) *
      matrix a z x y) = _
    simp only [trace_formula,matrix,xy,ite_true]
    have factor (z : Word n) :
        (∑ v, character z v * M (shift a v) v) / (2 : F)^n * character z y =
        ∑ v, (character z v * character z y) * (M (shift a v) v / (2 : F)^n) := by
      rw [Finset.sum_div,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      ring
    simp only [factor]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,orthogonal]
    rw [Finset.sum_eq_single y]
    · rw [if_pos rfl,yx]
      field_simp
    · intro v _ hv
      simp [hv]
    · simp
  · intro a _ h
    have ne : y ≠ shift a x := fun hy => h ((shift_solve _ _ _).mp hy.symm)
    simp [matrix,ne]
  · simp

def coefficient {n : ℕ} (M : Matrix (Word n) (Word n) K8) (a z : Word n) : K8 :=
  Matrix.trace ((matrix a z).transpose * M)/(2 : K8)^n

/-- The four real coordinates reconstruct every trace coefficient in the
physical embedding. Applying the same identity to the sign-conjugate
embedding changes the sign of the eighth-root component. -/
theorem coefficient_embeddings (c : K8) :
    let a := complexEmbedding ((c+sigma c)/2)
    let b := complexEmbedding (ζ⁻¹*((c-sigma c)/2))
    complexEmbedding c = (a.re : ℂ) + (a.im : ℂ)*Complex.I +
      eighthRoot * ((b.re : ℂ) + (b.im : ℂ)*Complex.I) ∧
    complexEmbedding (sigma c) = (a.re : ℂ) + (a.im : ℂ)*Complex.I -
      eighthRoot * ((b.re : ℂ) + (b.im : ℂ)*Complex.I) := by
  obtain ⟨eq,ha,hb⟩ := split_coefficient c
  simp only [Complex.re_add_im]
  constructor
  · have h := congrArg complexEmbedding eq
    simpa only [map_add,map_mul,complexEmbedding_zeta] using h
  · have h := congrArg (fun x => complexEmbedding (sigma x)) eq
    change complexEmbedding (sigma c) =
      complexEmbedding (sigma ((c+sigma c)/2 + ζ*(ζ⁻¹*((c-sigma c)/2)))) at h
    rw [map_add sigma, map_mul sigma,ha,hb,sigma_zeta] at h
    rw [map_add,map_mul,map_neg,complexEmbedding_zeta,neg_mul,← sub_eq_add_neg] at h
    exact h

/-- Entries of a transpose Pauli are integral in the physical field. -/
theorem matrix_integral {n : ℕ} (a z x y : Word n) :
    (matrix (F := K8) a z).transpose x y ∈ eighthIntegers := by
  change (if x = shift a y then character z x else 0) ∈ _
  split_ifs
  · exact Subring.prod_mem _ (fun i _ => by
      unfold sign
      split_ifs <;> simp)
  · exact zero_mem _

/-- Apply the concrete transpose trace to the native candidate matrix
with its original phase and obtain the shared dyadic denominator. -/
theorem native_pauli_denominator {R : Type} [Fintype R] [DecidableEq R]
    (m b : ℕ) (p : Program (Fin m ⊕ R))
    (U : Matrix (Word m) (Word m) K8) (target : ∀ i j, HasDenominator b (U i j))
    (a z : Word m) :
    let L := max b (p.flatMap Layer.gates).length + m
    let x := coefficient (U-nativeZeroMatrix p) a z
    let g := complexEmbedding ((x+sigma x)/2)
    let h := complexEmbedding (ζ⁻¹*((x-sigma x)/2))
    ∃ i j k l : ℤ, (2 : ℝ)^L*g.re = i ∧ (2 : ℝ)^L*g.im = j ∧
      (2 : ℝ)^L*h.re = k ∧ (2 : ℝ)^L*h.im = l :=
  native_residual_common_denominator m b p _ U (matrix_integral a z) target

/-- Real signed Pauli used by the physical SELECT. -/
def realPauli {n : ℕ} (a z : Word n) : FlagDispatch.RealPauli (Fin n) :=
  ⟨false,a,z⟩

private theorem phase_row {n : ℕ} (z y : Word n) :
    Slots.phase (Bank.eval ((realPauli z z).signRow id) y) = character (F := ℂ) z y := by
  let ls := (Finset.univ.toList : List (Fin n)).filter z
  have row (l : List (Fin n)) :
      Slots.phase (Bank.eval (l.map fun i => [i]) y) = (l.map fun i => Slots.phase (y i)).prod := by
    induction l with
    | nil => simp [Bank.eval,Slots.phase]
    | cons i l ih =>
      change Slots.phase (xor (y i && true) (Bank.eval (l.map fun i => [i]) y)) =
        Slots.phase (y i) * (l.map fun i => Slots.phase (y i)).prod
      rw [← ih]
      cases y i <;> cases Bank.eval (l.map fun i => [i]) y <;> norm_num [Slots.phase]
  change Slots.phase (Bank.eval (ls.map fun i => [i]) y) = _
  rw [row]
  have nd : ls.Nodup := (Finset.nodup_toList _).filter _
  rw [← List.prod_toFinset _ nd]
  have set : ls.toFinset = Finset.univ.filter (fun i => z i = true) := by
    ext i
    simp [ls]
  rw [set,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases z i <;> rfl

theorem physical_matrix {n : ℕ} (a z x y : Word n) :
    OrdinarySelect.pauliMap (realPauli a z) (NativeBank.basis y) x =
      complexEmbedding (matrix (F := K8) a z x y) := by
  have sh : (fun i => xor (x i) (a i)) = shift a x := by
    funext i
    exact Bool.xor_comm _ _
  change Slots.phase (Bank.eval ((realPauli a z).signRow id) (fun i => xor (x i) (a i))) *
    NativeBank.basis y (fun i => xor (x i) (a i)) = _
  rw [sh]
  have ph : (realPauli a z).signRow id = (realPauli z z).signRow id := rfl
  rw [ph,phase_row]
  by_cases h : y = shift a x
  · rw [← h]
    simp only [matrix,← h,ite_true,NativeBank.basis,mul_one]
    rw [character,character,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases z i <;> cases y i <;> simp [sign]
  · have hn := Ne.symm h
    simp [matrix,h,hn,NativeBank.basis]

/-- Reconstruct the physical residual on every input column using the
exact Pauli convention of the native SELECT. This applies to the actual
HTH candidate once its raw circuit is supplied as `p`. -/
theorem native_residual_reconstruct {R : Type} [Fintype R] [DecidableEq R]
    (m : ℕ) (p : Program (Fin m ⊕ R))
    (U : Matrix (Word m) (Word m) K8) (x y : Word m) :
    (∑ a : Word m, ∑ z : Word m,
      complexEmbedding (coefficient (U-nativeZeroMatrix p) a z) *
        OrdinarySelect.pauliMap (realPauli a z) (NativeBank.basis y) x) =
    complexEmbedding (U x y) -
      run p (NativeBank.basis (Sum.elim y (fun _ => false))) (Sum.elim x (fun _ => false)) := by
  have h := congrArg complexEmbedding (reconstruct_entry (U-nativeZeroMatrix p) x y)
  simp only [map_sum,map_mul,Matrix.sub_apply,map_sub] at h
  simpa only [physical_matrix,nativeZeroMatrix_embedding,coefficient] using h

end
end DepthReduction.Exact.SmallRegister.ResidualPauli
