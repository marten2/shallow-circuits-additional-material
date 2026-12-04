module

public import DepthReduction.Efficient.Midpoint
public import DepthReduction.Circuit

/-! # The optimized forward and reverse bank sequence around the flag flip -/

@[expose] public section

namespace DepthReduction.Efficient.Turn
open Bank Circuit Slots

inductive Step (α : Type*) where
  | bank (p : Poly α)
  | other (op : Ket α → Ket α)

def Step.isBank : Step α → Bool
  | .bank _ => true
  | .other _ => false

def Step.act : Step α → Ket α → Ket α
  | .bank p, ψ => fun x => phase (eval p x) * ψ x
  | .other op, ψ => op ψ

def run (ss : List (Step α)) (ψ : Ket α) := ss.foldl (fun χ s => s.act χ) ψ

structure Boundary (α : Type*) where
  forward : Ket α → Ket α
  backward : Ket α → Ket α

variable (cut : ℕ → Boundary α) (mask : α → Bool) (weight : (α → Bool) → ℂ)

def pauli (ψ : Ket α) : Ket α := fun x => weight x * ψ (fun w => xor (x w) (mask w))

/-- The mask and diagonal weight describe the Pauli after the final
Hadamards have been absorbed. All other intervening operations are retained. -/
def schedule (fused : Bool) (j : ℕ) : List (Poly α) → List (Step α)
  | [] => [.other (pauli mask weight)]
  | [p] => if fused then [.other (pauli mask weight),.bank (midpoint mask p)]
    else [.bank p,.other (pauli mask weight),.bank p]
  | p::q::qs => [.bank p,.other (cut j).forward] ++ schedule fused (j+1) (q::qs) ++
    [.other (cut j).backward,.bank p]

theorem fuse_exact (j : ℕ) (ps : List (Poly α)) (ψ : Ket α) :
    run (schedule cut mask weight true j ps) ψ = run (schedule cut mask weight false j ps) ψ := by
  induction ps generalizing j ψ with
  | nil => rfl
  | cons p tail ih =>
    cases tail with
    | nil =>
      funext v
      change phase (eval (midpoint mask p) v) * (weight v * _) = phase (eval p v) * (weight v * (_ * _))
      rw [← mul_assoc, mul_comm (phase (eval (midpoint mask p) v)), ← turn]
      ring
    | cons q qs =>
      change run (_ ++ schedule cut mask weight true (j+1) (q::qs) ++ _) ψ = _
      simp only [schedule,run,List.foldl_append]
      rw [show ∀ v, List.foldl (fun χ (s : Step α) => s.act χ) v (schedule cut mask weight true (j+1) (q::qs)) =
        List.foldl (fun χ (s : Step α) => s.act χ) v (schedule cut mask weight false (j+1) (q::qs)) from ih (j+1)]

theorem bank_count (j : ℕ) (ps : List (Poly α)) :
    ((schedule cut mask weight true j ps).filter Step.isBank).length = 2*ps.length-1 := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs =>
      simp only [schedule,List.filter_append,List.length_append]
      change 1+((schedule cut mask weight true (j+1) (q::qs)).filter Step.isBank).length+1 = _
      rw [ih]
      simp only [List.length_cons]; omega

theorem five_banks (j : ℕ) (ps : List (Poly α)) (h : ps.length ≤ 3) :
    ((schedule cut mask weight true j ps).filter Step.isBank).length ≤ 5 := by
  rw [bank_count]; omega

end DepthReduction.Efficient.Turn
