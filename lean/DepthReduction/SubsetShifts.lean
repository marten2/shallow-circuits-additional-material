module

public import DepthReduction.Catalyst
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # From input bits to translations of the actual catalyst registers -/

@[expose] public section

namespace DepthReduction.Catalyst

/-- One mask for each subset of input positions (the empty mask never fires). -/
def BitMask : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × BitMask k

/-- The physical layout depends only on the arity. -/
abbrev Mask (xs : List Bool) := BitMask xs.length

instance maskFintype : (k : ℕ) → Fintype (BitMask k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := maskFintype k
    inferInstanceAs (Fintype (Bool × BitMask k))

instance maskDecidableEq : (k : ℕ) → DecidableEq (BitMask k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := maskDecidableEq k
    inferInstanceAs (DecidableEq (Bool × BitMask k))

/-- The initial sign is negative. It changes on each selected position,
so odd-size subsets shift forward and even-size subsets shift backwards. -/
def weight : (xs : List Bool) → Bool → Mask xs → ℤ
  | [], b, _ => if b then -1 else 0
  | x :: xs, b, (pick, rest) =>
    if pick then -weight xs (xor b x) rest else weight xs b rest

theorem sum_weight (xs : List Bool) (b : Bool) :
    ∑ m, weight xs b m = -alternating xs b := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    change (∑ m : Bool × Mask xs, if m.1 then -weight xs (xor b x) m.2 else weight xs b m.2) = _
    rw [Fintype.sum_prod_type]
    simp [ih, alternating]
    ring

/-- Which involution is used, and whether the corresponding register is shifted. -/
def controls : (xs : List Bool) → Bool → Bool → Mask xs → Bool × Bool
  | [], odd, b, _ => (odd,b)
  | x :: xs, odd, b, (pick,rest) =>
    if pick then controls xs (!odd) (xor b x) rest else controls xs odd b rest

private theorem control_weight (xs : List Bool) (odd b : Bool) (m : Mask xs) :
    let (positive, fire) := controls xs odd b m
    (if fire then (if positive then (1 : ℤ) else -1) else 0) =
      if odd then -weight xs b m else weight xs b m := by
  induction xs generalizing odd b with
  | nil => cases odd <;> cases b <;> rfl
  | cons x xs ih =>
    obtain ⟨p,m⟩ := m
    cases p <;> simp only [controls, weight, Bool.false_eq_true, ↓reduceIte]
    · exact ih odd b m
    · cases odd
      · simpa using ih true (xor b x) m
      · simpa using ih false (xor b x) m

def registerStep {N : ℕ} (xs : List Bool) (m : Mask xs) (r : ZMod N) : ZMod N :=
  let (positive, fire) := controls xs false false m
  if fire then B (A positive r) else r

theorem registerStep_eq {N : ℕ} (xs : List Bool) (m : Mask xs) (r : ZMod N) :
    registerStep xs m r = r + (weight xs false m : ZMod N) := by
  have h := control_weight xs false false m
  unfold registerStep
  rcases hc : controls xs false false m with ⟨p,b⟩
  simp only [hc] at h
  cases b <;> cases p <;> simp [shift] at h ⊢ <;> simp [← h]

/-- Concrete action of all subset-controlled involutions on the one-hot catalyst
for an arbitrary positive arity. Normalization cancels on both sides. -/
theorem subset_catalyst (x : Bool) (xs : List Bool)
    (r : Mask (x :: xs) → ZMod (2 ^ (xs.length + 1))) :
    let half : ZMod (2 ^ (xs.length + 1)) := 2 ^ xs.length
    amplitude half (∑ m, registerStep (x :: xs) m (r m)) =
      (if (x :: xs).all id then -1 else 1) * amplitude half (∑ m, r m) := by
  dsimp only
  simp only [registerStep_eq]
  apply catalyst_action
  · rw [← mul_two, ← pow_succ]
    exact_mod_cast ZMod.natCast_self (2 ^ (xs.length + 1))
  · rw [← Int.cast_sum, sum_weight, signed_shifts]
    split <;> simp

end DepthReduction.Catalyst
