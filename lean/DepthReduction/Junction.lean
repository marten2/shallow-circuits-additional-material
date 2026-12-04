module

public import DepthReduction.Banks
public import DepthReduction.FourierSlots

/-! # Compiling the junction between two blocks

Each row specifies a native Bell bit, the incoming summands selected by one
row of the boundary transfer, the switch terms and any destination targets.
The generated bank is an explicit list of monomials. The Fourier readout
theorem interprets its target dependence as coherent writing of the row bit.
-/

@[expose] public section

namespace DepthReduction.Junction

open Bank Slots

def parity (xs : List Bool) := xs.foldr xor false

theorem eval_sum (ps : List (Poly α)) (v : α → Bool) :
    eval (sum ps) v = parity (ps.map (eval · v)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [sum, parity, eval_add] using congrArg (xor (eval p v)) ih

/-- Quadratic matching difference after substitution of a shear coordinate.
An endpoint is a parity of literals and products of two literals. -/
structure Endpoint (α : Type*) where
  literals : List α
  products : List (α × α)

def Endpoint.expand (e : Endpoint α) : Poly α :=
  sum (e.literals.map lit) ++ quadratic (e.products.map fun (a,b) => (lit a, lit b))

theorem Endpoint.degree (e : Endpoint α) : degreeLE e.expand 2 := by
  apply degree_add
  · apply degree_sum
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact degree_mono (degree_lit a) (by decide)
  · apply degree_quadratic (d := 1)
    intro p hp
    obtain ⟨⟨a,b⟩, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨degree_lit a, degree_lit b⟩

abbrev BellPairs (α : Type*) := List (List (Exit α) × List (Exit α))

/-- A frame summand, after local physical readout has been expanded. -/
structure FrameTerm (α : Type*) where
  expand : Poly α
  degree : degreeLE expand 8

def FrameTerm.native (a : α) : FrameTerm α :=
  ⟨lit a, degree_mono (degree_lit a) (by decide)⟩

def FrameTerm.left (flip p q : Poly α) (hf : degreeLE flip 1)
    (hp : degreeLE p 2) (hq : degreeLE q 2) : FrameTerm α :=
  ⟨select flip p q, degree_mono (degree_select hf hp hq) (by decide)⟩

def FrameTerm.right (pairs : BellPairs α) : FrameTerm α :=
  ⟨readout pairs, degree_readout pairs⟩

structure Row (α : Type*) where
  native : α
  incoming : List (FrameTerm α)
  switches : List (Endpoint α × Endpoint α)
  targets : List α

def Row.label (r : Row α) := lit r.native ++ sum (r.incoming.map FrameTerm.expand)

def Row.graphPhase (r : Row α) :=
  quadratic (r.switches.map fun (a,b) => (a.expand, b.expand))

def Row.compile (r : Row α) :=
  mul r.label (r.graphPhase ++ sum (r.targets.map lit))

/-- The explicit expanded polynomial computes (s + Mf) (G + Σ targets). -/
theorem Row.correct (r : Row α) (v : α → Bool) :
    eval r.compile v =
      (xor (v r.native) (parity (r.incoming.map (fun f => eval f.expand v))) &&
        xor (eval r.graphPhase v) (parity (r.targets.map v))) := by
  simp [Row.compile, Row.label, eval_mul, eval_add, eval_lit, eval_sum, Function.comp_def]

theorem Row.degree (r : Row α) : degreeLE r.compile 12 := by
  apply degree_mul (a := 8) (b := 4)
  · apply degree_add (degree_mono (degree_lit _) (by decide))
    apply degree_sum
    intro p hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    exact f.degree
  · apply degree_add
    · apply degree_quadratic (d := 2)
      intro p hp
      obtain ⟨⟨a,b⟩, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨a.degree, b.degree⟩
    · apply degree_sum
      intro p hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact degree_mono (degree_lit a) (by decide)

def compile (rows : List (Row α)) := sum (rows.map Row.compile)

theorem compile_degree (rows : List (Row α)) : degreeLE (compile rows) 12 := by
  apply degree_sum
  intro p hp
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
  exact r.degree

theorem compile_correct (rows : List (Row α)) (v : α → Bool) :
    eval (compile rows) v = parity (rows.map fun r =>
      xor (v r.native) (parity (r.incoming.map (fun f => eval f.expand v))) &&
        xor (eval r.graphPhase v) (parity (r.targets.map v))) := by
  simp [compile, eval_sum, Row.correct, Function.comp_def]

/-- Interference writes a corrected label to a fresh target initialized to |+⟩.
Both amplitudes use the exact normalized H. The retained phase controls G. -/
theorem write_label (v G out : Bool) :
    H (fun t => scale * phase (v && xor G t)) out =
      if out = v then phase (v && G) else 0 := by
  cases v <;> cases G <;> cases out <;> simp [H, phase]
  all_goals first | linear_combination 2 * scale_sq | linear_combination -2 * scale_sq

end DepthReduction.Junction
