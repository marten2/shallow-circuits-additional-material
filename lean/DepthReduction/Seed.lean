module

public import DepthReduction.Pairing
public import DepthReduction.Circuit

/-! # Entrance to the bank reduction

A source stage consists of Clifford frame transport and a parallel rotation
layer. Missing rotations are identity teleportations. The same sign banks
work for both signs of T; the sign affects the prepared Choi state.
-/

@[expose] public section

namespace DepthReduction.Seed
open Bank

inductive Axis where | X | Z deriving DecidableEq, Repr

abbrev Coord (n : ℕ) := Fin n × Axis

inductive Rotation where | identity | T | invT deriving DecidableEq, Repr

structure Layer (n : ℕ) where
  rotation : Fin n → Rotation
  /-- Nonzero columns in each row of the boundary Clifford's symplectic map. -/
  transfer : Coord n → List (Coord n)

inductive Wire (n : ℕ) where
  | source (stage : ℕ) (i : Coord n)
  | write (stage : ℕ) (i : Coord n)
  | bell (stage : ℕ) (i : Fin n) (returning inputSide rail : Bool)
  | output (i : Coord n)
  deriving DecidableEq, Repr

def cut (boundary : ℕ) : Wire n → Bool
  | .write j _ | .bell j .. => boundary == j + 1
  | _ => false

def frame (l : Layer n) (j : ℕ) (i : Coord n) : Poly (Wire n) :=
  let x := Wire.write j (i.1, Axis.X)
  let z := Wire.write j (i.1, Axis.Z)
  let b := Wire.bell j i.1
  let f := seedFrame x z (b false true false) (b false false false) (b false false true)
    (b true true false) (b true true true) (b true false false)
  match l.rotation i.1, i.2 with
  | .identity, _ => lit (.write j i)
  | _, .X => f.1
  | _, .Z => f.2

theorem frame_degree (l : Layer n) (j : ℕ) (i : Coord n) : degreeLE (frame l j i) 2 := by
  obtain ⟨q, axis⟩ := i
  cases h : l.rotation q <;> cases axis <;> simp only [frame, h]
  all_goals first | exact degree_mono (degree_lit _) (by decide)
                  | exact (seed_degree ..).1 | exact (seed_degree ..).2

/-- Four graph products are the XOR of identity and swap matching phases in
one station. Both stations use the same external X selector. -/
def switchPhase (j : ℕ) (i : Fin n) : Poly (Wire n) :=
  quadratic ([false,true].flatMap fun returning =>
    [false,true].flatMap fun a =>
      [false,true].map fun b =>
        (lit (Wire.bell j i returning true a), lit (Wire.bell j i returning false b)))

theorem switch_degree (j : ℕ) (i : Fin n) : degreeLE (switchPhase j i) 2 := by
  apply degree_quadratic (d := 1)
  intro e he
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp he
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact ⟨degree_lit _, degree_lit _⟩

def coords (n : ℕ) := (List.finRange n).flatMap fun q => [(q,Axis.X),(q,Axis.Z)]

def phase (l : Layer n) (j : ℕ) (i : Coord n) :=
  lit (.write j i) ++
    (if i.2 = .X ∧ l.rotation i.1 ≠ .identity then switchPhase j i.1 else [])

def bank (l : Layer n) (j : ℕ) (prev : Coord n → Poly (Wire n)) :=
  sum ((coords n).map fun i =>
    mul (lit (.source j i) ++ sum ((l.transfer i).map prev)) (phase l j i))

theorem bank_degree (l : Layer n) (j : ℕ) {prev : Coord n → Poly (Wire n)}
    (hprev : ∀ i, degreeLE (prev i) 2) : degreeLE (bank l j prev) 4 := by
  apply degree_sum
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  apply degree_mul (a := 2) (b := 2)
  · apply degree_add (degree_mono (degree_lit _) (by decide))
    apply degree_sum
    intro q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    exact hprev a
  · apply degree_add (degree_mono (degree_lit _) (by decide))
    split
    · exact switch_degree _ _
    · simp [degreeLE]

def emit (j : ℕ) (prev : Coord n → Poly (Wire n)) : List (Layer n) → List (Poly (Wire n))
  | [] => [sum ((coords n).map fun i => mul (prev i) (lit (.output i)))]
  | l :: ls => bank l j prev :: emit (j+1) (frame l j) ls

theorem emit_degree (j : ℕ) (prev : Coord n → Poly (Wire n)) (ls : List (Layer n))
    (hp : ∀ i, degreeLE (prev i) 2) : ∀ p ∈ emit j prev ls, degreeLE p 4 := by
  induction ls generalizing j prev with
  | nil =>
    simp only [emit, List.mem_singleton]
    rintro _ rfl
    apply degree_sum
    intro p h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact degree_mono (degree_mul (hp _) (degree_lit _)) (by decide)
  | cons l ls ih =>
    simp only [emit, List.mem_cons]
    rintro _ (rfl | h)
    · exact bank_degree _ _ hp
    · exact ih (j+1) (frame l j) (frame_degree l j) _ h

theorem emit_length (j : ℕ) (prev : Coord n → Poly (Wire n)) (ls : List (Layer n)) :
    (emit j prev ls).length = ls.length + 1 := by
  induction ls generalizing j prev with
  | nil => rfl
  | cons l ls ih => simp [emit, ih]

/-- Short seed chains are already terminal. For longer ones apply the first
rewrite on seed wire names and all later rewrites on paired-block names. -/
def reduce (ls : List (Layer n)) : List (Poly (Wire n)) ⊕ List (Poly Pairing.Wire) :=
  let initial := emit 0 (fun _ => []) ls
  if initial.length ≤ 4 then .inl initial else
    let next := Pairing.rewrite cut initial
    .inr (Pairing.rounds (passes next.length) next)

theorem reduction (ls : List (Layer n)) :
    match reduce ls with
    | .inl p => p.length ≤ 4 ∧ ∀ t ∈ p, degreeLE t 4
    | .inr p => p.length ≤ 4 ∧ ∀ t ∈ p, degreeLE t 12 := by
  by_cases h : (emit 0 (fun _ => []) ls).length ≤ 4
  · simp only [reduce, ite_eq_left h]
    exact ⟨h, emit_degree 0 (fun _ => []) ls (by simp [degreeLE])⟩
  · simp only [reduce, ite_eq_right h]
    exact Pairing.reduced _ (Pairing.emit_arity _ _ _ _)

/-- Pull a row of a binary Pauli frame through a native Clifford gate.
The row lists are combined by XOR when evaluated. The rotation part of the
stage is handled by the seed and is omitted from its Clifford transfer. -/
def transferGate (gate : Circuit.Gate (Fin n)) (rows : Coord n → List (Coord n))
    (i : Coord n) : List (Coord n) :=
  match gate with
  | .H q => if i.1 = q then rows (q, if i.2 = .X then .Z else .X) else rows i
  | .S q => if i = (q, .Z) then rows i ++ rows (q, .X) else rows i
  | .T _ => rows i
  | .cnot c q _ =>
    if i = (q, .X) then rows i ++ rows (c, .X)
    else if i = (c, .Z) then rows i ++ rows (q, .Z) else rows i
  | .fanout c qs _ =>
    if i.1 ∈ qs ∧ i.2 = .X then rows i ++ rows (c, .X)
    else if i = (c, .Z) then rows i ++ (List.finRange n).flatMap
      (fun q => if q ∈ qs then rows (q, .Z) else []) else rows i

/-- Disjointness in the supplied physical layer lets its Clifford gates
precede the parallel T sites. Each source clock tick gets a teleportation
boundary, including ticks consisting entirely of Cliffords. -/
def ofPhysical (l : Circuit.Layer (Fin n)) : Layer n where
  rotation q := if l.gates.any (fun | .T w => q == w | _ => false) then .T else .identity
  transfer := l.gates.foldl (fun rows g => transferGate g rows) (fun i => [i])

def fromCircuit (p : Circuit.Program (Fin n)) := reduce (p.map ofPhysical)

theorem fromCircuit_bounds (source : Circuit.Program (Fin n)) :
    match fromCircuit source with
    | .inl p => p.length ≤ 4 ∧ ∀ t ∈ p, degreeLE t 4
    | .inr p => p.length ≤ 4 ∧ ∀ t ∈ p, degreeLE t 12 :=
  reduction (source.map ofPhysical)


end DepthReduction.Seed
