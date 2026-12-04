module

public import Mathlib.Tactic

/-! # Binary phases in the seed and paired banks

A polynomial is an XOR of explicit lists of variable occurrences. Repetition
and cancellation are allowed. Thus bounding the length of each generated
monomial suffices even before Boolean simplification.
-/

@[expose] public section

namespace DepthReduction
namespace Bank

abbrev Poly (α : Type*) := List (List α)

def eval (p : Poly α) (x : α → Bool) : Bool :=
  p.foldr (fun t acc => xor (t.all x) acc) false

def degreeLE (p : Poly α) (d : ℕ) := ∀ t ∈ p, t.length ≤ d

def lit (a : α) : Poly α := [[a]]

def mul (p q : Poly α) : Poly α := p.flatMap (fun t => q.map (t ++ ·))

theorem eval_add (p q : Poly α) (x : α → Bool) :
    eval (p ++ q) x = xor (eval p x) (eval q x) := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => simpa [eval, Bool.xor_assoc] using congrArg (xor (t.all x)) ih

theorem eval_mul (p q : Poly α) (x : α → Bool) :
    eval (mul p q) x = (eval p x && eval q x) := by
  have row (t : List α) : eval (q.map (t ++ ·)) x = (t.all x && eval q x) := by
    induction q with
    | nil => simp [eval]
    | cons s q ih =>
      simp only [List.map_cons, eval, List.foldr_cons, List.all_append] at *
      rw [ih]; cases t.all x <;> simp
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
    change eval (q.map (t ++ ·) ++ mul p q) x = _
    rw [eval_add, row, ih]
    change _ = (xor (t.all x) (eval p x) && eval q x)
    cases eval q x <;> simp

theorem eval_lit (a : α) (x : α → Bool) : eval (lit a) x = x a := by simp [lit, eval]

theorem degree_mono {p : Poly α} {a b : ℕ} (h : degreeLE p a) (le : a ≤ b) :
    degreeLE p b := fun t ht => (h t ht).trans le

theorem degree_add {p q : Poly α} {d : ℕ} (hp : degreeLE p d) (hq : degreeLE q d) :
    degreeLE (p ++ q) d := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

theorem degree_mul {p q : Poly α} {a b : ℕ} (hp : degreeLE p a) (hq : degreeLE q b) :
    degreeLE (mul p q) (a+b) := by
  intro t ht
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  simpa using Nat.add_le_add (hp u hu) (hq v hv)

theorem degree_lit (a : α) : degreeLE (lit a) 1 := by simp [degreeLE, lit]

/-- Expand an arbitrary parity of frame contributions into one bank. -/
def sum (ps : List (Poly α)) : Poly α := ps.flatten

theorem degree_sum (ps : List (Poly α)) (d : ℕ) (h : ∀ p ∈ ps, degreeLE p d) :
    degreeLE (sum ps) d := by
  intro t ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
  exact h p hp t ht

/-- The sign selecting between two matchings. -/
def select (h p q : Poly α) := p ++ mul h (p ++ q)

theorem eval_select (h p q : Poly α) (x : α → Bool) :
    eval (select h p q) x = if eval h x then eval q x else eval p x := by
  simp only [select, eval_add, eval_mul]
  cases eval h x <;> cases eval p x <;> cases eval q x <;> decide

theorem degree_select {h p q : Poly α} {a b : ℕ} (hh : degreeLE h a)
    (hp : degreeLE p b) (hq : degreeLE q b) : degreeLE (select h p q) (a+b) :=
  degree_add (degree_mono hp (by omega)) (degree_mul hh (degree_add hp hq))

/-- The two-rail seed returns to rail zero. The term x * B[x] reduces to x * B[1]. -/
def seedFrame (x z fA0 fB0 fB1 lA0 lA1 lB0 : α) : Poly α × Poly α :=
  (lit x ++ select (lit x) (lit fB0) (lit fB1) ++ lit lB0,
   lit z ++ lit fA0 ++ mul (lit x) (lit fB1) ++ select (lit x) (lit lA0) (lit lA1))

theorem seed_correct (x z a b c d e l : α) (v : α → Bool) :
    let f := seedFrame x z a b c d e l
    let bx := if v x then v c else v b
    let ax := if v x then v e else v d
    (eval f.1 v, eval f.2 v) =
      (xor (xor (v x) bx) (v l), xor (xor (xor (v z) (v a)) (v x && bx)) ax) := by
  simp only [seedFrame, eval_add, eval_select, eval_lit, eval_mul]
  cases v x <;> simp

theorem seed_degree (x z a b c d e l : α) :
    degreeLE (seedFrame x z a b c d e l).1 2 ∧ degreeLE (seedFrame x z a b c d e l).2 2 := by
  simp [seedFrame, degreeLE, select, mul, lit]

/-- Truth table on the tested literals. Shannon expansion shares its tail
variables, including when the accepting bit multiplies another path selector. -/
def table : (bits : List α) → (List Bool → Bool) → Poly α
  | [], f => if f [] then [[]] else []
  | b::bs, f => select (lit b) (table bs (fun s => f (false :: s)))
      (table bs (fun s => f (true :: s)))

theorem eval_table (bs : List α) (f : List Bool → Bool) (v : α → Bool) :
    eval (table bs f) v = f (bs.map v) := by
  induction bs generalizing f with
  | nil => cases h : f [] <;> simp [table, h, eval]
  | cons b bs ih => simp [table, eval_select, eval_lit, ih]; cases v b <;> simp

theorem degree_table (bs : List α) (f : List Bool → Bool) :
    degreeLE (table bs f) bs.length := by
  induction bs generalizing f with
  | nil => cases h : f [] <;> simp [table, h, degreeLE]
  | cons b bs ih =>
    simpa [table, Nat.add_comm] using degree_select (degree_lit b)
      (ih (fun s => f (false :: s))) (ih (fun s => f (true :: s)))

/-- A quadratic graph-basis phase, allowing each endpoint to be a polynomial.
This handles both a matching and an XOR of matching differences. -/
def quadratic (edges : List (Poly α × Poly α)) := sum (edges.map fun (a,b) => mul a b)

theorem degree_quadratic {d : ℕ} (edges : List (Poly α × Poly α))
    (h : ∀ e ∈ edges, degreeLE e.1 d ∧ degreeLE e.2 d) :
    degreeLE (quadratic edges) (d+d) := by
  apply degree_sum
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact degree_mul (h e he).1 (h e he).2

variable {L R : Type*}

/-- F(z_L,z_R) = (z_L + Φ(z_R),z_R) absorbs the early adaptive selectors. -/
def shear (φ : R → L → Bool) (z : (L → Bool) × R) : (L → Bool) × R :=
  (fun i => xor (z.1 i) (φ z.2 i), z.2)

theorem shear_involutive (φ : R → L → Bool) : Function.Involutive (shear φ) := by
  rintro ⟨l,r⟩
  simp [shear]

/-- Every routed exit contribution uses one fresh record and at most three
tested literals. The truth table may include the accepting predicate. -/
structure Exit (α : Type*) where
  record : α
  bits : List α
  short : bits.length ≤ 3
  coefficient : List Bool → Bool

def Exit.term (e : Exit α) := mul (lit e.record) (table e.bits e.coefficient)

theorem Exit.degree (e : Exit α) : degreeLE e.term 4 :=
  degree_mono (degree_mul (degree_lit _) (degree_table _ _)) (by have := e.short; omega)

def shifted (es : List (Exit α)) := sum (es.map Exit.term)

theorem degree_shifted (es : List (Exit α)) : degreeLE (shifted es) 4 := by
  apply degree_sum
  simpa using fun (e : Exit α) (_ : e ∈ es) => e.degree

/-- A right readout is the XOR of products of the two shifted Bell labels. -/
def readout (pairs : List (List (Exit α) × List (Exit α))) :=
  quadratic (pairs.map fun (a,b) => (shifted a, shifted b))

theorem degree_readout (pairs : List (List (Exit α) × List (Exit α))) :
    degreeLE (readout pairs) 8 := by
  apply degree_quadratic (d := 4)
  intro e he
  obtain ⟨⟨a,b⟩, _, rfl⟩ := List.mem_map.mp he
  exact ⟨degree_shifted a, degree_shifted b⟩

/-- One junction summand of (s+Mf)·(G+t), after distributing its outer XOR.
The phase endpoints are coordinates of the inverse shear (degree at most two).
Native labels and Fourier write targets can also occur as linear summands. -/
theorem junction_degree (pairs : List (List (Exit α) × List (Exit α)))
    (edges : List (Poly α × Poly α))
    (ends : ∀ e ∈ edges, degreeLE e.1 2 ∧ degreeLE e.2 2) :
    degreeLE (mul (readout pairs) (quadratic edges)) 12 :=
  degree_mul (degree_readout pairs) (degree_quadratic edges ends)

end Bank
end DepthReduction
