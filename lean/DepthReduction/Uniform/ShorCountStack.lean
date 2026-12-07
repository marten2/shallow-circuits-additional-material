module

public import DepthReduction.Uniform.Recursion
public import DepthReduction.Uniform.ShorCountScale

/-! # Live workspace along the signed-coset radix recursion -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountScale

def childScale (F n : ℕ) : ℕ := (2^(n.log2/cutoffExponent F))^2

theorem childScale_at_root (F n : ℕ) :
    childScale F n = levelScale F n 1 := by
  change (2^(n.log2/cutoffExponent F))^2 = 2^(2*(n.log2/cutoffExponent F))
  rw [← pow_mul,Nat.mul_comm]

theorem levelExponent_restart (F n i : ℕ) :
    levelExponent F (childScale F n) i = levelExponent F n (i+1) := by
  rw [childScale_at_root,levelExponent,levelScale_log]
  change (nextExponent F)^[i] ((nextExponent F)^[1] n.log2) = _
  rw [← Function.iterate_add_apply]
  rfl

theorem levelScale_restart (F n i : ℕ) :
    levelScale F (childScale F n) i = levelScale F n (i+1) := by
  cases i with
  | zero => exact childScale_at_root F n
  | succ i =>
    simp only [levelScale,radixDigits,levelExponent_restart]

/-- The exact scales visited by a child query that descends as far as
the finite base case. Other queries can stop earlier. -/
def radixPath (F : ℕ) (positive : 0 < F) (n : ℕ) : List ℕ :=
  if _active : cutoffExponent F ≤ n.log2 then
    n :: radixPath F positive (childScale F n)
  else [n]
termination_by n
decreasing_by exact (Exact.SumCosetPrep.safe_radix F n positive _active).2.2.1

theorem radixPath_getElem?_eq {F n i w : ℕ} (positive : 0 < F)
    (hit : (radixPath F positive n)[i]? = some w) : w = levelScale F n i := by
  induction n using Nat.strong_induction_on generalizing i w with
  | ind n ih =>
    rw [radixPath] at hit
    by_cases active : cutoffExponent F ≤ n.log2
    · rw [dite_eq_left active] at hit
      cases i with
      | zero => simpa [levelScale] using hit.symm
      | succ i =>
        change (radixPath F positive (childScale F n))[i]? = some w at hit
        have lt : childScale F n < n := (Exact.SumCosetPrep.safe_radix F n positive active).2.2.1
        exact (ih (childScale F n) lt hit).trans (levelScale_restart F n i)
    · rw [dite_eq_right active] at hit
      cases i with
      | zero => simpa [levelScale] using hit.symm
      | succ i => simp at hit

theorem radixPath_ne_nil (F n : ℕ) (positive : 0 < F) : radixPath F positive n ≠ [] := by
  rw [radixPath]
  split <;> simp

theorem radixPath_terminal {F n w : ℕ} (positive : 0 < F)
    (last : (radixPath F positive n).getLast? = some w) : w < 2^(cutoffExponent F) := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rw [radixPath] at last
    by_cases active : cutoffExponent F ≤ n.log2
    · rw [dite_eq_left active,List.getLast?_cons_of_ne_nil (radixPath_ne_nil F _ positive)] at last
      exact ih (childScale F n) (Exact.SumCosetPrep.safe_radix F n positive active).2.2.1 last
    · rw [dite_eq_right active] at last
      have same : n = w := by simpa using last
      subst w
      by_cases nz : n = 0
      · simp [nz]
      · exact (Nat.log2_lt nz).mp (Nat.lt_of_not_ge active)

theorem radixPath_padded (F n : ℕ) (minimum : 3 ≤ F) :
    PaddedPath (2*F) n (radixPath F (by omega) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [radixPath]
    by_cases active : cutoffExponent F ≤ n.log2
    · have c := Exact.SumCosetPrep.safe_radix F n (by omega) active
      have hlog : 11 ≤ n.log2 := by unfold cutoffExponent at active; omega
      have n0 : n ≠ 0 := by intro h; subst n; simp at hlog
      have larg : 12 ≤ scaleBits n := by
        apply (show 11 < Nat.clog 2 (n+2) → 12 ≤ scaleBits n from id)
        exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr
          (((Nat.le_log2 n0).mp hlog).trans_lt (by omega))
      rw [dite_eq_left active]
      exact .child larg c.2.1 (ih (childScale F n) c.2.2.1)
    · rw [dite_eq_right active]
      exact .terminal _

theorem radixPath_stack_bits (F n C : ℕ) (minimum : 3 ≤ F) (frameBits : ℕ → ℕ)
    (localBound : ∀ s, frameBits s ≤ C*scaleBits s) :
    ((radixPath F (by omega) n).map frameBits).sum ≤ 4*(C*scaleBits n) :=
  (radixPath_padded F n minimum).stack_bits_le (by omega) frameBits C localBound

end DepthReduction.Uniform.ShorCountScale
