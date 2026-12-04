module

public import DepthReduction.CoherentWrite
public import Mathlib.Data.Nat.Log

/-! # Linear decoders for a coherent one-hot weight register -/

@[expose] public section

namespace DepthReduction.Exact.WeightFlagDecoder

open Circuit

/-- Exactly the flag indexed by the weight is set. -/
def oneHot (w : Fin (u + 1)) (j : Fin (u + 1)) : Bool := decide (j = w)

/-- Each output XORs the flags whose table entries are set. -/
def rows {B : Type} (f : Fin (u + 1) → B → Bool) (q : B) : Bank.Poly (Fin (u + 1)) :=
  ((List.finRange (u + 1)).filter (fun j => f j q)).map fun j => [j]

theorem rows_degree {B : Type} (f : Fin (u + 1) → B → Bool) (q : B) :
    Bank.degreeLE (rows f q) 1 := by
  intro t ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  simp

private theorem singleton_eval {A : Type} [DecidableEq A] (ls : List A)
    (nd : ls.Nodup) (w : A) :
    Bank.eval (ls.map fun j => [j]) (fun j => decide (j = w)) = decide (w ∈ ls) := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    have h := List.nodup_cons.mp nd
    change xor (decide (j = w) && true) (Bank.eval (ls.map fun j => [j]) _) =
      decide (w ∈ j :: ls)
    rw [ih h.2]
    by_cases same : j = w
    · subst j
      simp [h.1]
    · simp [same, Ne.symm same]

theorem decoder_correct {B : Type} [DecidableEq B] [Fintype B]
    (f : Fin (u + 1) → B → Bool) (w : Fin (u + 1)) :
    CoherentWrite.values (rows f) (oneHot w) = f w := by
  funext q
  unfold CoherentWrite.values rows oneHot
  rw [singleton_eval _ ((List.nodup_finRange _).filter _)]
  simp

/-- Decode a weight table into arbitrary quantum targets in seven native
clocks. The one-hot register is preserved and all polynomial scratch
is reset. -/
theorem decode {B : Type} [DecidableEq B] [Fintype B]
    (f : Fin (u + 1) → B → Bool) :
    depth (CoherentWrite.compile (rows f)) ≤ 7 ∧
      ∀ ψ, run (CoherentWrite.compile (rows f)) (cleanInput ψ) =
        cleanInput (ψ ∘ CoherentWrite.move (CoherentWrite.values (rows f)) CoherentWrite.controls) := by
  constructor
  · exact (CoherentWrite.depth_tree (rows f) 1 (rows_degree f)).trans (by decide)
  · intro ψ
    exact CoherentWrite.write_exact (rows f) ψ

/-- Set one output according to an arbitrary symmetric Boolean table. -/
def symmetricTable (f : Fin (u + 1) → Bool) (w : Fin (u + 1)) (_ : Unit) : Bool := f w

/-- Decode the one-hot register into the little-endian binary weight. -/
def binaryTable (w : Fin (u + 1)) (q : Fin (Nat.clog 2 (u + 1))) : Bool :=
  w.val.testBit q.val

end DepthReduction.Exact.WeightFlagDecoder
