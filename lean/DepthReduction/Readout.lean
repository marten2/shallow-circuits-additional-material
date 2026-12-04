module

public import DepthReduction.FourierSlots
public import Mathlib.Data.ZMod.Basic

/-! # Seed, switched matching and routed probe identities -/

@[expose] public section

namespace DepthReduction.Readout
open Slots

/-- Bit value in the eighth-root phase exponent. -/
def bit (b : Bool) : ZMod 8 := if b then 1 else 0

/-- Exponent left by the conditional S correction in the T teleportation.
The difference -εx is a scalar independent of the input basis bit. -/
theorem seed_phase (ε : ZMod 8) (x z data : Bool) :
    4 * bit z * bit data + ε * bit (xor data x) -
      2 * ε * bit x * bit (xor data x) =
      ε * bit data + 4 * bit z * bit data - ε * bit x := by
  cases x <;> cases data <;> simp [bit] <;> ring

/-- Bell graph kernel for a two-rail station with its common endpoint basis. -/
def graph (swap : Bool) (a b : Bool → Bool) :=
  xor (a false && b swap) (a true && b (!swap))

theorem switch_phase (h : Bool) (a b : Bool → Bool) :
    graph h a b = xor (graph false a b) (h && xor (graph false a b) (graph true a b)) := by
  cases h <;> simp

/-- Full left singlet parity, including the default matching when h is zero. -/
theorem left_readout (h μ ν μ' ν' : Bool) :
    (if h then μ' && ν' else μ && ν) =
      xor (μ && ν) (h && xor (μ && ν) (μ' && ν')) := by
  cases h <;> simp

/-- Fredkin/CZ replacement: factor the two-eigenbit phase into the ideal
controlled swap sign, two Pauli frame corrections, and a record-only scalar. -/
theorem routed_probe (b α β uA uB vA vB eA eB : Bool) :
    xor (b && xor α uA && xor β uB)
      (xor (α && vA) (xor (β && vB) (xor (xor α uA && eA) (xor β uB && eB)))) =
    xor (b && α && β)
      (xor (α && xor eA (xor vA (b && uB)))
        (xor (β && xor eB (xor vB (b && uA)))
          (xor (b && uA && uB) (xor (uA && eA) (uB && eB))))) := by
  decide +revert

/-- The X-readout phase of an eigenbit shifted by a probe correction d. -/
theorem extracted_sign (g : Bool → Bool) (axis d m : Bool) :
    phase (m && xor axis d) * phase (g (xor axis d)) =
    phase (m && d) * phase (m && axis) * phase (g (xor axis d)) := by
  cases axis <;> cases m <;> cases d <;> simp [phase]

/-- Reindexing a resource by the triangular permutation separates the remaining
external quadratic phase from the now ordinary Fourier readout kernel. -/
theorem reindex_kernel {Z : Type*} (F : Z → Z) (invol : Function.Involutive F)
    (default external read : Z → Bool) (resource : Z → ℂ) (z : Z) :
    let prepared := fun w => phase (default (F w)) * resource (F w)
    (phase (read (F z)) * phase ((external ∘ F) (F z))) * prepared (F z) =
      (phase (read (F z)) * phase (external z)) * (phase (default z) * resource z) := by
  simp [Function.comp_apply, invol z]

/-- A program with t+1 paths, starting at path zero and taking a unit cyclic
shift for each true literal, reaches exit t precisely on the AND of all literals. -/
def exitPath (bits : List Bool) := bits.count true % (bits.length + 1)

theorem accepts (bits : List Bool) : exitPath bits = bits.length ↔ bits.all id = true := by
  have bound := List.count_le_length (a := true) (l := bits)
  rw [exitPath, Nat.mod_eq_of_lt (by omega)]
  clear bound
  induction bits with
  | nil => decide
  | cons x xs ih =>
    cases x
    · have := List.count_le_length (a := true) (l := xs)
      simp; omega
    · simpa only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_left_inj, List.all_cons, id_eq, Bool.true_and] using ih

end DepthReduction.Readout
