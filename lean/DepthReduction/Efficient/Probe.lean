module

public import DepthReduction.Pairing

/-! # The six-qubit path in the optimized construction

The two eigenbits are copied to the ends of the path. Near each end the
three X outcomes are e, f and s in that order. Absent selectors are ones.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Bank

structure Probe (α : Type*) where
  e : Bool → α
  f : Bool → α
  s : Bool → α

namespace Probe

/-- All default and switched CZ edges, with an absent control denoting a fixed edge. -/
def edges (p : Probe α) (t : List α) : List (Option α × (α × α)) :=
  [(t[0]?,p.e false,p.f false),(none,p.f false,p.s false),
   (t[2]?,p.s false,p.s true),(none,p.s true,p.f true),(t[1]?,p.f true,p.e true)]

def gate (c : Option α) (q : Poly α) := c.elim q (fun w => mul (lit w) q)

def correction (p : Probe α) (t : List α) (rail : Bool) : Poly α :=
  lit (p.e rail) ++ gate t[rail.toNat]? (lit (p.s rail) ++ gate t[2]? (lit (p.f (!rail))))

theorem gate_degree (c : Option α) (q : Poly α) (hq : degreeLE q d) : degreeLE (gate c q) (1+d) := by
  cases c with
  | none => exact degree_mono hq (by omega)
  | some w => exact degree_mul (degree_lit w) hq

theorem correction_degree (p : Probe α) (t : List α) (b : Bool) : degreeLE (p.correction t b) 3 :=
  degree_add (degree_mono (degree_lit _) (by decide))
    (gate_degree _ _ (degree_add (degree_mono (degree_lit _) (by decide)) (gate_degree _ _ (degree_lit _))))

def err (e s far c mid : Bool) := xor e (c && xor s (mid && far))
def scalar (m f g s t : Bool) := xor (m && f && g) (xor (s && f) (t && g))

private theorem eval_gate (c : Option α) (q : Poly α) (v : α → Bool) :
    eval (gate c q) v = ((c.map v).getD true && eval q v) := by
  cases c <;> simp [gate,eval_mul,eval_lit]

theorem correction_eval (p : Probe α) (t : List α) (v : α → Bool) (b : Bool) :
    eval (p.correction t b) v = err (v (p.e b)) (v (p.s b)) (v (p.f (!b)))
      ((t[b.toNat]?.map v).getD true) ((t[2]?.map v).getD true) := by
  simp [correction,err,eval_add,eval_gate,eval_lit]

def sumBit {R : Type*} [Add R] (f : Bool → R) := f false + f true
def phase (b : Bool) : ℚ := if b then -1 else 1

/-- Computational-basis expansion of the five CZ edges and all six X reads. -/
def exponent (α β c d m e h f g s t n₁ n₂ o₁ o₂ : Bool) :=
  xor (n₁ && xor o₁ (xor (c && α) f)) (xor (n₂ && xor o₂ (xor (d && β) g))
    (xor (m && o₁ && o₂) (xor (e && α) (xor (h && β) (xor (s && o₁) (t && o₂))))))

def graphBit (p : Probe α) (t : List α) (v : α → Bool) :=
  Junction.parity ((p.edges t).map fun (c,x,y) => ((c.map v).getD true) && v x && v y)

/-- Contracting the actual edge list uses precisely the five-edge phase
appearing in the path sum. Each selector is evaluated in the same assignment. -/
theorem graph_exponent (p : Probe α) (t : List α) (v : α → Bool)
    (e h f g s u : Bool) :
    xor (p.graphBit t v) (xor (e && v (p.e false)) (xor (h && v (p.e true))
      (xor (f && v (p.f false)) (xor (g && v (p.f true))
      (xor (s && v (p.s false)) (u && v (p.s true))))))) =
    exponent (v (p.e false)) (v (p.e true)) ((t[0]?.map v).getD true)
      ((t[1]?.map v).getD true) ((t[2]?.map v).getD true)
      e h f g s u (v (p.f false)) (v (p.f true)) (v (p.s false)) (v (p.s true)) := by
  simp only [graphBit,edges,Junction.parity,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
    Option.map_none,Option.getD_none,Bool.true_and,Bool.xor_false,exponent]
  generalize (v (p.e false)) = a, (v (p.e true)) = b, (v (p.f false)) = n,
    (v (p.f true)) = l, (v (p.s false)) = x, (v (p.s true)) = y,
    ((t[0]?.map v).getD true) = c, ((t[1]?.map v).getD true) = d, ((t[2]?.map v).getD true) = m
  have distrib (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by decide +revert
  simp only [distrib]
  simp only [Bool.and_left_comm,Bool.and_comm,
    Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

def branch (α β c d m e h f g s t : Bool) : ℚ :=
  (sumBit fun o₁ => sumBit fun o₂ => sumBit fun n₁ => sumBit fun n₂ =>
    phase (exponent α β c d m e h f g s t n₁ n₂ o₁ o₂)) / 32

private theorem contract (x y z : Bool) :
    (sumBit fun a => sumBit fun b => phase (xor (a && x) (xor (b && y) z))) =
      if x || y then 0 else 4*phase z := by
  cases x <;> cases y <;> cases z <;> norm_num [sumBit,phase]

private theorem pick (x y : Bool) (u : Bool → Bool → ℚ) :
    (sumBit fun a => sumBit fun b => if xor a x || xor b y then 0 else u a b) = u x y := by
  cases x <;> cases y <;> simp [sumBit]

private theorem residual (α β c d m e h f g s t : Bool) :
    let x := xor (c && α) f
    let y := xor (d && β) g
    xor (m && x && y) (xor (e && α) (xor (h && β) (xor (s && x) (t && y)))) =
      xor (c && d && m && α && β)
        (xor (err e s g c m && α) (xor (err h t f d m && β) (scalar m f g s t))) := by
  decide +revert

/-- Normalized branch for every choice of selectors, eigenbits and records.
The independent scalar is retained for coherent use of the outcomes. -/
theorem branch_exact (α β c d m e h f g s t : Bool) :
    branch α β c d m e h f g s t =
      (if xor (c && d && m && α && β)
        (xor (err e s g c m && α) (xor (err h t f d m && β) (scalar m f g s t)))
       then -1 else 1) / 8 := by
  simp only [branch,exponent,contract,pick,residual]
  unfold phase
  split <;> norm_num

end Probe
end DepthReduction.Efficient
