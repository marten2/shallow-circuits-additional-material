module

public import DepthReduction.CliffordFactor
public import DepthReduction.Seed

/-! # Symplectic tableau of the actual physical Clifford rows

Coordinates are ordered as the X block followed by the Z block. Each entry
is the parity of the occurrences of that input coordinate in an emitted row.
-/

@[expose] public section

namespace DepthReduction.CliffordFactor
open Matrix Seed Circuit

abbrev Q (n : ℕ) := Fin n ⊕ Fin n

def coord : Q n → Coord n
  | .inl q => (q,.X)
  | .inr q => (q,.Z)

def entry (xs : List (Coord n)) (j : Q n) : K :=
  (xs.map fun a => if a = coord j then (1:K) else 0).sum

def matrix (r : Coord n → List (Coord n)) : Tableau (Fin n) := fun i j => entry (r (coord i)) j

private theorem entry_append (p q : List (Coord n)) (j : Q n) :
    entry (p++q) j = entry p j + entry q j := by simp [entry]

private theorem entry_list (r : Coord n → List (Coord n)) (qs : Finset (Fin n)) (j : Q n) :
    entry ((List.finRange n).flatMap (fun q => if q ∈ qs then r (q,.Z) else [])) j =
      ∑ q ∈ qs, entry (r (q,.Z)) j := by
  have aux (xs : List (Fin n)) :
      entry (xs.flatMap (fun q => if q ∈ qs then r (q,.Z) else [])) j =
      (xs.map (fun q => if q ∈ qs then entry (r (q,.Z)) j else 0)).sum := by
    induction xs with
    | nil => simp [entry]
    | cons a xs ih => by_cases ha : a ∈ qs <;> simp [ha,entry_append,ih]
  rw [aux,← List.ofFn_eq_map,List.sum_ofFn]
  simp

/-- Binary matrix of a native fanout in the X half of the tableau. -/
def fan (c : Fin n) (qs : Finset (Fin n)) : Block (Fin n) :=
  (1 : Block (Fin n)) + Matrix.of (fun i j => if i ∈ qs ∧ j=c then 1 else 0)

private theorem fan_row {κ : Type*} (c : Fin n) (qs : Finset (Fin n)) (P : Matrix (Fin n) κ K)
    (i : Fin n) (j : κ) : (fan c qs * P) i j = P i j + if i ∈ qs then P c j else 0 := by
  rw [fan,Matrix.add_mul,Matrix.add_apply,Matrix.one_mul]
  change P i j + (∑ k, (if i ∈ qs ∧ k=c then (1:K) else 0)*P k j) = _
  by_cases hi : i ∈ qs <;> simp [hi,ite_mul]

private theorem fan_col {κ : Type*} (c : Fin n) (qs : Finset (Fin n)) (P : Matrix (Fin n) κ K)
    (i : Fin n) (j : κ) : ((fan c qs)ᵀ * P) i j = P i j + if i=c then ∑ q ∈ qs, P q j else 0 := by
  rw [fan,transpose_add,transpose_one,Matrix.add_mul,Matrix.add_apply,Matrix.one_mul]
  change P i j + (∑ k, (if k ∈ qs ∧ i=c then (1:K) else 0)*P k j) = _
  by_cases hi : i=c <;> simp [hi,ite_mul]

theorem fan_twice (c : Fin n) (qs : Finset (Fin n)) (hc : c ∉ qs) :
    fan c qs * fan c qs = 1 := by
  ext i j
  rw [fan_row]
  by_cases h : i ∈ qs <;> by_cases e : j=c <;> simp [fan,h,e,hc,Matrix.one_apply,Matrix.add_apply] <;> grind

noncomputable def gateTableau : Gate (Fin n) → Tableau (Fin n)
  | .H q => hadamard (fun i => decide (i=q))
  | .S q => lower (selected (fun i => decide (i=q)) true)
  | .T _ => 1
  | .cnot c t _ => fromBlocks (fan c {t}) 0 0 (fan c {t})ᵀ
  | .fanout c qs _ => fromBlocks (fan c qs) 0 0 (fan c qs)ᵀ

theorem gate_symplectic (g : Gate (Fin n)) : gateTableau g ∈ symplecticGroup (Fin n) K := by
  have f (c : Fin n) (qs : Finset (Fin n)) (hc : c ∉ qs) :
      fromBlocks (fan c qs) 0 0 (fan c qs)ᵀ ∈ symplecticGroup (Fin n) K := by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    have e := congrArg Matrix.transpose (fan_twice c qs hc)
    simpa [transpose_mul] using e
  cases g with
  | H q => exact hadamard_symplectic _
  | S q => simp [gateTableau,lower,selected,SymplecticGroup.fromBlocks_mem_iff]
  | T q => exact Submonoid.one_mem _
  | cnot c t h => exact f c {t} (by simpa using h)
  | fanout c qs h => exact f c qs h

private theorem xblock (A B : Block (Fin n)) (M : Tableau (Fin n)) (i : Fin n) (j : Q n)
    (C D : Block (Fin n)) :
    (fromBlocks A B C D * M) (.inl i) j = (A * (Matrix.of (fun q k => M (.inl q) k) : Matrix (Fin n) (Q n) K)) i j +
        (B * (Matrix.of (fun q k => M (.inr q) k) : Matrix (Fin n) (Q n) K)) i j := by
  change (∑ k : Q n, _ * _) = (∑ k : Fin n, _ * _) + (∑ k : Fin n, _ * _)
  rw [Fintype.sum_sum_type]
  rfl
private theorem zblock (A B : Block (Fin n)) (M : Tableau (Fin n)) (i : Fin n) (j : Q n)
    (C D : Block (Fin n)) :
    (fromBlocks A B C D * M) (.inr i) j = (C * (Matrix.of (fun q k => M (.inl q) k) : Matrix (Fin n) (Q n) K)) i j +
        (D * (Matrix.of (fun q k => M (.inr q) k) : Matrix (Fin n) (Q n) K)) i j := by
  change (∑ k : Q n, _ * _) = (∑ k : Fin n, _ * _) + (∑ k : Fin n, _ * _)
  rw [Fintype.sum_sum_type]
  rfl

theorem transfer_matrix (g : Gate (Fin n)) (rs : Coord n → List (Coord n)) :
    matrix (transferGate g rs) = gateTableau g * matrix rs := by
  ext i j
  rcases i with i|i <;> cases g with
  | H q => by_cases hi : i=q <;> simp [gateTableau,hadamard,xblock,zblock,selected,diagonal_mul,
      matrix,coord,transferGate,hi]
  | S q => by_cases hi : i=q <;> simp [gateTableau,lower,xblock,zblock,selected,diagonal_mul,
      matrix,coord,transferGate,hi,entry_append,add_comm]
  | T q => simp [gateTableau,matrix,coord,transferGate]
  | cnot c t h => by_cases ht : i=t <;> by_cases hc : i=c <;>
      simp_all [gateTableau,xblock,zblock,fan_row,fan_col,matrix,coord,transferGate,entry_append]
  | fanout c qs h => by_cases hi : i ∈ qs <;> by_cases hc : i=c <;>
      simp_all [gateTableau,xblock,zblock,fan_row,fan_col,matrix,coord,transferGate,entry_append,entry_list]

private theorem identity_matrix :
    matrix (n := n) (fun i => [i]) = 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [matrix,entry,coord,Matrix.one_apply]

theorem folded_symplectic (gs : List (Gate (Fin n))) (rs : Coord n → List (Coord n))
    (h : matrix rs ∈ symplecticGroup (Fin n) K) :
    matrix (gs.foldl (fun r g => transferGate g r) rs) ∈ symplecticGroup (Fin n) K := by
  induction gs generalizing rs with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    rw [transfer_matrix]
    exact Submonoid.mul_mem _ (gate_symplectic g) h

/-- The actual row compiler yields the stated shear, linear and Hadamard
decomposition for an arbitrary list of native gates, omitting T from the
Clifford part just as the seed does. -/
theorem source_decomposition (gs : List (Gate (Fin n))) :
    let T := matrix (gs.foldl (fun r g => transferGate g r) (fun i => [i]))
    ∃ (mask : Fin n → Bool) (G L U : Block (Fin n)), G.det ≠ 0 ∧ L.IsSymm ∧ U.IsSymm ∧
      T = lower L * linear G * upper U * hadamard mask :=
  decompose _ (folded_symplectic gs _ (by rw [identity_matrix]; exact Submonoid.one_mem _))

end DepthReduction.CliffordFactor
