module

public import DepthReduction.CliffordFactorNative
public import DepthReduction.SeedSemantics

/-! # Joining the compiled exterior tableau to the Pauli transport theorem -/

@[expose] public section

namespace DepthReduction.CliffordFactor
open Matrix Seed Circuit

private def index : Coord n → Q n
  | (q,.X) => .inl q
  | (q,.Z) => .inr q

private theorem coord_index (a : Coord n) : coord (index a) = a := by
  cases a with | mk i t => cases t <;> rfl

private theorem coord_eq_index (a : Coord n) (j : Q n) : a = coord j ↔ j = index a := by
  rcases a with ⟨i,t⟩
  cases t <;> cases j <;> simp [coord,index,eq_comm]

private def bit (b : Bool) : K := if b then 1 else 0

private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by decide +revert

private theorem parity_dot (r : List (Coord n)) (v : Coord n → Bool) :
    bit (Junction.parity (r.map v)) = ∑ j, entry r j * bit (v (coord j)) := by
  induction r with
  | nil => simp [Junction.parity,entry,bit]
  | cons a r ih =>
    change bit (xor (v a) (Junction.parity (r.map v))) = _
    rw [bit_xor,ih]
    simp only [entry,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,coord_eq_index,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,coord_index]

/-- Equality of binary matrices suffices even when the emitted row lists
have different lengths and contain duplicate coordinates. -/
theorem readout_eq (rs ss : Coord n → List (Coord n)) (h : matrix rs = matrix ss) (v : PauliBits n) :
    rowBits rs v = rowBits ss v := by
  funext i
  have dot := congrFun (congrArg (fun M : Tableau (Fin n) => M *ᵥ (fun j => bit (v (coord j)))) h) (index i)
  change (∑ j, entry (rs (coord (index i))) j * bit (v (coord j))) =
      (∑ j, entry (ss (coord (index i))) j * bit (v (coord j))) at dot
  rw [coord_index,←parity_dot,←parity_dot] at dot
  exact (show Function.Injective bit by decide) dot

private theorem identity_rows :
    matrix (fun i : Coord n => [i]) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [matrix,entry,coord,Matrix.one_apply]

theorem product_eq_rows (gs : List (Gate (Fin n))) :
    matrix (gs.foldl (fun r g => transferGate g r) (fun i => [i])) = gateProduct gs := by
  rw [product_rows,identity_rows,Matrix.mul_one]

theorem choose_factors (gs : List (Gate (Fin n))) : ∃ F : Factors n, gateProduct F.gates = gateProduct gs := by
  apply native_factorization
  rw [← product_eq_rows]
  apply folded_symplectic
  rw [identity_rows]
  exact Submonoid.one_mem _

end DepthReduction.CliffordFactor
