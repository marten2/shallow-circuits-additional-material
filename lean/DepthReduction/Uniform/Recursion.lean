module

public import DepthReduction.Uniform.Logspace

/-! # Workspace for padded recursive gate queries

A frame holds only local indices at its own scale. The recursive caller
retains its frame while the query descends. The child-size condition is
stated using natural powers, so it includes the rounding at the integer
root and does not rely on an asymptotic approximation.
-/

@[expose] public section

namespace DepthReduction.Uniform

def scaleBits (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

/-- A padded block index at scale `n`, with any fixed polynomial
degree, fits in the corresponding number of local bits. -/
theorem padded_index_lt_pow (n d : ℕ) (i : Fin ((n + 2) ^ d)) :
    i.val < 2 ^ (d * scaleBits n) := by
  apply i.isLt.trans_le
  rw [Nat.mul_comm d, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

/-- Encode a fixed collection of local frame fields independently.
All fields use the same polynomial range for padding. -/
def encodeFrame (n d fields : ℕ) (frame : Fin fields → Fin ((n + 2) ^ d)) :
    Fin fields → BitVec (d * scaleBits n) :=
  fun i => BitVec.ofNat _ (frame i).val

@[simp] theorem encodeFrame_toNat (n d fields : ℕ) (frame : Fin fields → Fin ((n + 2) ^ d))
    (i : Fin fields) : (encodeFrame n d fields frame i).toNat = (frame i).val :=
  Nat.mod_eq_of_lt (padded_index_lt_pow n d (frame i))

theorem encodeFrame_injective (n d fields : ℕ) :
    Function.Injective (encodeFrame n d fields) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [encodeFrame_toNat] using congrArg (fun f => (f i).toNat) h

/-- Exact ceiling bound on the child scale. The additive two bits account
for the `+2` in the definition of `scaleBits`, including zero-sized
children. -/
theorem child_scaleBits_le {n m r : ℕ} (hr : 0 < r) (h : m ^ r ≤ n) :
    scaleBits m ≤ (scaleBits n + r - 1) / r + 2 := by
  let L := scaleBits n
  let k := (L + r - 1) / r
  have hceil : L ≤ r * k := by
    have hs := Nat.mod_add_div (L + r - 1) r
    have hh := Nat.mod_lt (L + r - 1) hr
    change L ≤ r * ((L + r - 1) / r)
    omega
  have hm : m ^ r ≤ (2 ^ k) ^ r := by
    calc
      _ ≤ n := h
      _ ≤ n + 2 := by omega
      _ ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ (r * k) := Nat.pow_le_pow_right (by decide) hceil
      _ = _ := by rw [Nat.mul_comm r, Nat.pow_mul]
  have hw : m ≤ 2 ^ k := (Nat.pow_le_pow_iff_left hr.ne').mp hm
  apply Nat.clog_le_of_le_pow
  change m + 2 ≤ 2 ^ (k + 2)
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

/-- For a sufficiently large nonterminal frame, a child that is at
most the square root consumes at most three quarters of the local
index width. The constant cutoff absorbs integer rounding. -/
theorem child_scaleBits_contract {n m r : ℕ} (hr : 2 ≤ r) (h : m ^ r ≤ n)
    (hn : 12 ≤ scaleBits n) : 4 * scaleBits m ≤ 3 * scaleBits n := by
  have hs : m ^ 2 ≤ n := by
    by_cases hm : m = 0
    · subst m
      simp
    · exact (Nat.pow_le_pow_right (by omega) hr).trans h
  have bound := child_scaleBits_le (r := 2) (by decide) hs
  omega

/-- Scales on one live recursive path. Small terminal frames are allowed
at every scale. Further descent requires both geometric shrinkage and a
parent above the rounding cutoff. -/
inductive PaddedPath (r : ℕ) : ℕ → List ℕ → Prop where
  | terminal (n : ℕ) : PaddedPath r n [n]
  | child {n m : ℕ} {tail : List ℕ}
      (cutoff : 12 ≤ scaleBits n) (shrink : m ^ r ≤ n) (next : PaddedPath r m tail) :
      PaddedPath r n (n :: tail)

/-- The live stack uses at most four times the root's local logarithmic
allowance when every frame uses only its own local indices. This sums
saved caller frames rather than multiplying root bit width by call depth. -/
theorem PaddedPath.stack_bits_le {r n : ℕ} {scales : List ℕ} (hr : 2 ≤ r)
    (path : PaddedPath r n scales) (frameBits : ℕ → ℕ) (c : ℕ)
    (hf : ∀ s, frameBits s ≤ c * scaleBits s) :
    (scales.map frameBits).sum ≤ 4 * (c * scaleBits n) := by
  induction path with
  | terminal n =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact (hf n).trans (Nat.le_mul_of_pos_left _ (by decide))
  | @child n m rest hc hs _ ih =>
    have hcontract := child_scaleBits_contract hr hs hc
    have hscaled : 4 * (c * scaleBits m) ≤ 3 * (c * scaleBits n) := by
      calc
        _ = c * (4 * scaleBits m) := Nat.mul_left_comm ..
        _ ≤ c * (3 * scaleBits n) := Nat.mul_le_mul_left c hcontract
        _ = _ := Nat.mul_left_comm ..
    change frameBits n + (rest.map frameBits).sum ≤ 4 * (c * scaleBits n)
    have hlocal := hf n
    omega

end DepthReduction.Uniform
