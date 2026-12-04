module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

/-! # All-rail amplitude of a routed pair probe

The reference calculation in `physical_rewrite.py` propagates every dummy
and live rail and includes the final CZ and all X measurements. Here the
same calculation is symbolic in the matching permutations and all records.
-/

@[expose] public section

namespace DepthReduction.ProbeAmplitude

abbrev Bit := ZMod 2

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- Computational word and binary phase exponent on a bundle of paths. -/
structure State (ρ : Type*) where
  word : ρ → Bit
  sign : Bit

structure Hop (ρ : Type*) where
  matchRail : ρ ≃ ρ
  x : ρ → Bit
  z : ρ → Bit

def pair (u v : ρ → Bit) := ∑ j, u j * v j

def hop (h : Hop ρ) (s : State ρ) : State ρ :=
  ⟨fun j => s.word (h.matchRail.symm j) + h.x j, s.sign + pair h.z s.word⟩

def run (hs : List (Hop ρ)) (s : State ρ) := hs.foldl (fun v h => hop h v) s

/-- Add one logical input at a distinguished live path. -/
def insertBit (s : State ρ) (path : ρ) (b phase : Bit) : State ρ :=
  ⟨fun j => s.word j + if j = path then b else 0, s.sign + phase⟩

theorem hop_insert (h : Hop ρ) (s : State ρ) (p : ρ) (b c : Bit) :
    hop h (insertBit s p b c) = insertBit (hop h s) (h.matchRail p) b (c + b * h.z p) := by
  unfold hop insertBit pair
  congr 1
  · funext j
    by_cases e : j = h.matchRail p
    · subst j; simp; ring
    · have ne : h.matchRail.symm j ≠ p := fun t => e (h.matchRail.symm_apply_eq.mp t)
      simp [e, ne]
  · simp [mul_add, Finset.sum_add_distrib, mul_ite]; ring

def livePath (hs : List (Hop ρ)) (p : ρ) := hs.foldl (fun j h => h.matchRail j) p

def zFrame : List (Hop ρ) → ρ → Bit
  | [], _ => 0
  | h :: hs, p => h.z p + zFrame hs (h.matchRail p)

theorem run_insert (hs : List (Hop ρ)) (s : State ρ) (p : ρ) (b c : Bit) :
    run hs (insertBit s p b c) =
      insertBit (run hs s) (livePath hs p) b (c + b * zFrame hs p) := by
  induction hs generalizing s p c with
  | nil => simp [run, livePath, zFrame]
  | cons h hs ih =>
    change run hs (hop h (insertBit s p b c)) = _
    rw [hop_insert, ih]
    simp only [run, livePath, List.foldl_cons, zFrame]
    congr 1; ring

/-- CZ on the accepting exits, then Fourier readout of every path, including idle ones. -/
def read (accept : ρ) (eA eB : ρ → Bit) (a b : State ρ) :=
  a.sign + b.sign + a.word accept * b.word accept + pair eA a.word + pair eB b.word

/-- Exact branch scalar of the all-rail simulation is its value on (0,0).
The coefficients of α and β are the two physical frame corrections. -/
theorem read_insert (p accept : ρ) (a b : State ρ) (eA eB : ρ → Bit)
    (α β vA vB : Bit) :
    let hit : Bit := if p = accept then 1 else 0
    read accept eA eB (insertBit a p α (α*vA)) (insertBit b p β (β*vB)) =
      read accept eA eB a b + hit * α * β +
      α * (eA p + vA + hit * b.word p) + β * (eB p + vB + hit * a.word p) := by
  by_cases h : p = accept
  · subst accept; simp [read, insertBit, pair, mul_add, Finset.sum_add_distrib, mul_ite]; ring
  · simp [read, insertBit, pair, h, Ne.symm h, mul_add, Finset.sum_add_distrib, mul_ite]; ring

/-- Independently recorded teleportations on two rails with the same live
exit. This holds for any number of stations and all fine-grained records. -/
theorem routed_branch (as bs : List (Hop ρ)) (p accept : ρ) (eA eB : ρ → Bit)
    (shared : livePath as p = livePath bs p) (α β : Bit) :
    let zero : State ρ := ⟨fun _ => 0, 0⟩
    let a := run as zero
    let b := run bs zero
    let out := livePath as p
    let hit : Bit := if out = accept then 1 else 0
    read accept eA eB (run as (insertBit zero p α 0)) (run bs (insertBit zero p β 0)) =
      read accept eA eB a b + hit * α * β +
      α * (eA out + zFrame as p + hit * b.word out) +
      β * (eB out + zFrame bs p + hit * a.word out) := by
  dsimp only
  rw [run_insert, run_insert, ← shared, zero_add, zero_add, read_insert]

end DepthReduction.ProbeAmplitude
