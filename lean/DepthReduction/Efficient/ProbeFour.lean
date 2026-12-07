module

public import DepthReduction.Pairing

/-! # The four-qubit path probe for degree-two predicates

Two endpoint eigenbits are connected through two internal qubits (`f false` and
`f true`) by three edges: the two switched outer edges and one fixed central
edge. Absent selectors are ones. Every rail correction has degree at most two.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Bank

structure ProbeFour (α : Type*) where
  e : Bool → α
  f : Bool → α

namespace ProbeFour

/-- All default and switched CZ edges on the four-qubit path, with an absent
control denoting a fixed edge. -/
def edges (p : ProbeFour α) (t : List α) : List (Option α × (α × α)) :=
  [(t[0]?, p.e false, p.f false),
   (none,  p.f false, p.f true),
   (t[1]?, p.f true,  p.e true)]

def gate (c : Option α) (q : Poly α) := c.elim q (fun w => mul (lit w) q)

def correction (p : ProbeFour α) (t : List α) (rail : Bool) : Poly α :=
  lit (p.e rail) ++ gate t[rail.toNat]? (lit (p.f (!rail)))

theorem gate_degree (c : Option α) (q : Poly α) (hq : degreeLE q d) :
    degreeLE (gate c q) (1 + d) := by
  cases c with
  | none => exact degree_mono hq (by omega)
  | some w => exact degree_mul (degree_lit w) hq

theorem correction_degree (p : ProbeFour α) (t : List α) (b : Bool) :
    degreeLE (p.correction t b) 2 :=
  degree_add (degree_mono (degree_lit _) (by decide)) (gate_degree _ _ (degree_lit _))

def err (e far c : Bool) := xor e (c && far)
def scalar (f g : Bool) := f && g

private theorem eval_gate (c : Option α) (q : Poly α) (v : α → Bool) :
    eval (gate c q) v = ((c.map v).getD true && eval q v) := by
  cases c <;> simp [gate, eval_mul, eval_lit]

theorem correction_eval (p : ProbeFour α) (t : List α) (v : α → Bool) (b : Bool) :
    eval (p.correction t b) v =
      err (v (p.e b)) (v (p.f (!b))) ((t[b.toNat]?.map v).getD true) := by
  simp [correction, err, eval_add, eval_gate, eval_lit]

def sumBit {R : Type*} [Add R] (f : Bool → R) := f false + f true
def phase (b : Bool) : ℚ := if b then -1 else 1

/-- Computational-basis expansion of the three CZ edges and all four X reads. -/
def exponent (α β c d e h f g n₁ n₂ : Bool) :=
  xor (n₁ && xor n₂ (xor (c && α) f))
    (xor (n₂ && xor (d && β) g) (xor (e && α) (h && β)))

def graphBit (p : ProbeFour α) (t : List α) (v : α → Bool) :=
  Junction.parity ((p.edges t).map fun (c, x, y) => ((c.map v).getD true) && v x && v y)

/-- Contracting the actual edge list uses precisely the three-edge phase
appearing in the path sum. Each selector is evaluated in the same assignment. -/
theorem graph_exponent (p : ProbeFour α) (t : List α) (v : α → Bool)
    (e h f g : Bool) :
    xor (p.graphBit t v) (xor (e && v (p.e false)) (xor (h && v (p.e true))
      (xor (f && v (p.f false)) (g && v (p.f true))))) =
    exponent (v (p.e false)) (v (p.e true)) ((t[0]?.map v).getD true)
      ((t[1]?.map v).getD true)
      e h f g (v (p.f false)) (v (p.f true)) := by
  simp only [graphBit, edges, Junction.parity, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Option.map_none, Option.getD_none, Bool.true_and, Bool.xor_false, exponent]
  generalize (v (p.e false)) = a, (v (p.e true)) = b, (v (p.f false)) = n,
    (v (p.f true)) = l, ((t[0]?.map v).getD true) = c, ((t[1]?.map v).getD true) = d
  have distrib (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by decide +revert
  simp only [distrib]
  simp only [Bool.and_left_comm, Bool.and_comm,
    Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

def branch (α β c d e h f g : Bool) : ℚ :=
  (sumBit fun n₂ => sumBit fun n₁ => phase (exponent α β c d e h f g n₁ n₂)) / 8

private theorem contract (x y : Bool) :
    (sumBit fun a => phase (xor (a && x) y)) = if x then 0 else 2 * phase y := by
  cases x <;> cases y <;> norm_num [sumBit, phase]

private theorem pick (x : Bool) (u : Bool → ℚ) :
    (sumBit fun a => if xor a x then 0 else u a) = u x := by
  cases x <;> simp [sumBit]

private theorem residual (α β c d e h f g : Bool) :
    let x := xor (c && α) f
    xor (x && xor (d && β) g) (xor (e && α) (h && β)) =
      xor (c && d && α && β)
        (xor (err e g c && α) (xor (err h f d && β) (scalar f g))) := by
  decide +revert

/-- Normalized branch for every choice of selectors, eigenbits, and records.
The independent scalar `f && g` is retained for coherent use of the outcomes. -/
theorem branch_exact (α β c d e h f g : Bool) :
    branch α β c d e h f g =
      (if xor (c && d && α && β)
        (xor (err e g c && α) (xor (err h f d && β) (scalar f g)))
       then -1 else 1) / 4 := by
  simp only [branch, exponent, contract, pick, residual]
  unfold phase
  split <;> norm_num

end ProbeFour
end DepthReduction.Efficient
