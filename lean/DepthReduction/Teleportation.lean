module

public import DepthReduction.FourierSlots
public import DepthReduction.Banks
public import Mathlib.Data.ZMod.Basic

/-! # Bell kernels and the complete two-rail seed

The finite amplitude sum gives the label convention for gate teleportation.
The seed simulation then tracks both output rails and the phase exponent
modulo eight, including the contribution of the dummy rail.
-/

@[expose] public section

namespace DepthReduction.Teleportation

open Slots

/-- Coefficient of a normalized Bell bra in the computational basis. -/
noncomputable def bra (μ ν a b : Bool) : ℂ :=
  if xor a b = μ then scale * phase (ν && a) else 0

/-- Swapping the endpoints gives the full singlet parity. -/
theorem swap_bra (μ ν a b : Bool) :
    bra μ ν b a = phase (μ && ν) * bra μ ν a b := by
  cases μ <;> cases ν <;> cases a <;> cases b <;> simp [bra, phase]

/-- Bell-connecting a normalized Choi state implements U X^μ Z^ν / 2 on
every branch. This kernel also applies to amplitude slices of entangled inputs. -/
theorem choi_branch (U : Bool → Bool → ℂ) (μ ν o i : Bool) :
    ∑ j : Bool, bra μ ν i j * (scale * U o j) =
      (1 / 2 : ℂ) * phase (ν && i) * U o (xor i μ) := by
  cases μ <;> cases i <;> cases ν <;> simp [bra, phase]
  all_goals first
    | linear_combination (U o false) * scale_sq
    | linear_combination (U o true) * scale_sq

/-- Bit phase unit and eighth-root exponent on both rails. -/
abbrev Exponent := BitVec 3

def bit (b : Bool) : Exponent := if b then 1 else 0

structure Rails where
  top : Bool
  bottom : Bool
  exp : Exponent
  deriving DecidableEq

structure Record where
  a₀ : Bool
  a₁ : Bool
  b₀ : Bool
  b₁ : Bool
  deriving DecidableEq

/-- Input endpoints supply Z labels, output endpoints supply X labels. -/
def station (swap : Bool) (r : Record) (s : Rails) : Rails :=
  ⟨xor r.b₀ (if swap then s.bottom else s.top),
   xor r.b₁ (if swap then s.top else s.bottom),
   s.exp + 4 * bit (r.a₀ && s.top) + 4 * bit (r.a₁ && s.bottom)⟩

/-- T on the teleported rail, followed by the two matchings around S⁻ᵋ. -/
def seed (ε : Exponent) (x z : Bool) (f l : Record) (input : Bool) : Rails :=
  let t := xor x input
  let mid := station x f ⟨t, false, 4 * bit (z && input) + ε * bit t⟩
  station x l { mid with exp := mid.exp - 2 * ε * bit mid.bottom }

def frameX (x : Bool) (f l : Record) :=
  xor (xor x (if x then f.b₁ else f.b₀)) l.b₀

def frameZ (x z : Bool) (f l : Record) :=
  xor (xor (xor z f.a₀) (x && f.b₁)) (if x then l.a₁ else l.a₀)

/-- The full fine-grained seed action. The scalar and the dummy output are
obtained by running the very same branch on input zero. Neither varies with
the live input. Taking ε = 1 or -1 specializes to T or its inverse. -/
theorem seed_branch (ε : Exponent) (x z : Bool) (f l : Record) (input : Bool)
    (sign : ε = 1 ∨ ε = -1) :
    seed ε x z f l input =
      ⟨xor (frameX x f l) input, (seed ε x z f l false).bottom,
       (seed ε x z f l false).exp + ε * bit input + 4 * bit (frameZ x z f l && input)⟩ := by
  obtain ⟨a,b,c,d⟩ := f
  obtain ⟨e,g,h,j⟩ := l
  simp only [seed, station, frameX, frameZ, Rails.mk.injEq]
  rcases sign with rfl | rfl <;> cases input <;> cases x <;> simp [bit]
  all_goals decide +revert

end DepthReduction.Teleportation
