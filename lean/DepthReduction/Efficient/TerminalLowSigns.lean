module

public import DepthReduction.Efficient.TerminalTermSplit

/-! # Exact Clifford circuits for constant, linear, and quadratic terminal signs

Private literal copies remain in the computational basis. A constant
uses a zero scratch wire, applies a minus sign, and returns that wire to
zero. This keeps the polynomial's constant term in the exact action.
-/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank Circuit.FamilyPreparation GeneralClifford

noncomputable section

variable {A : Type}

namespace LowTerm

/-- The two quadratic ports remain distinct when both literals have the
same source. -/
abbrev Wires : LowTerm A → Type
  | .constant | .linear _ => Unit
  | .quadratic _ _ => Fin 2

instance wireEq : (t : LowTerm A) → DecidableEq (Wires t)
  | .constant | .linear _ => inferInstanceAs (DecidableEq Unit)
  | .quadratic _ _ => inferInstanceAs (DecidableEq (Fin 2))

instance wireFinite : (t : LowTerm A) → Fintype (Wires t)
  | .constant | .linear _ => inferInstanceAs (Fintype Unit)
  | .quadratic _ _ => inferInstanceAs (Fintype (Fin 2))

/-- A missing source leaves the constant-sign scratch at zero. -/
def origin : (t : LowTerm A) → Wires t → Option A
  | .constant, _ => none
  | .linear a, _ => some a
  | .quadratic a b, i => some (if (show Fin 2 from i) = 0 then a else b)

def state (t : LowTerm A) (x : A → Bool) : Ket (Wires t) :=
  basis (fun w => ((origin t w).map x).getD false)

private theorem zero_ne_one : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

def program : (t : LowTerm A) → Program (Wires t)
  | .constant => (MonomialCircuit.constant (α := A)).program
  | .linear _ => serial (zGate ())
  | .quadratic _ _ => czLayers (0 : Fin 2) (1 : Fin 2) zero_ne_one

private theorem serial_clifford {W : Type} [DecidableEq W] (gs : List (Gate W))
    (h : ∀ g ∈ gs, ∀ i, g ≠ .T i) : IsClifford (serial gs) := by
  intro l hl g hg i
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
  obtain rfl := List.mem_singleton.mp hg
  exact h _ hf i

private theorem x_clifford {W : Type} [DecidableEq W] (q : W) :
    ∀ g ∈ xGate q, ∀ i, g ≠ .T i := by
  intro g hg i
  simp only [xGate, zGate, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl <;> simp

private theorem z_clifford {W : Type} [DecidableEq W] (q : W) :
    ∀ g ∈ zGate q, ∀ i, g ≠ .T i := by
  intro g hg i
  have e : g = .S q := by simpa [zGate] using hg
  subst g
  simp

theorem program_clifford (t : LowTerm A) : IsClifford (program t) := by
  cases t with
  | constant =>
    change IsClifford (serial (xGate () ++ zGate () ++ xGate ()))
    apply serial_clifford
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · rcases List.mem_append.mp h with hx|hz
      · exact x_clifford () g hx
      · exact z_clifford () g hz
    · exact x_clifford () g h
  | linear a => exact serial_clifford _ (z_clifford ())
  | quadratic a b =>
    change IsClifford (czLayers (0 : Fin 2) (1 : Fin 2) zero_ne_one)
    unfold czLayers
    apply serial_clifford
    intro g hg i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl <;> simp

theorem program_exact (t : LowTerm A) (x : A → Bool) :
    run (program t) (state t x) = Slots.phase ((t.literals).all x) • state t x := by
  cases t with
  | constant => exact (MonomialCircuit.constant (α := A)).action x
  | linear a =>
    change run (serial (zGate ())) (basis (fun _ : Unit => x a)) =
      Slots.phase (x a && true) • basis (fun _ : Unit => x a)
    rw [run_serial, zGate_basis, Bool.and_true]
  | quadratic a b =>
    let v : Fin 2 → Bool := fun i => if i = 0 then x a else x b
    have e : state (LowTerm.quadratic a b) x = basis v := by
      change basis (fun w : Fin 2 => ((origin (.quadratic a b) w).map x).getD false) = basis v
      apply congrArg basis
      funext i
      by_cases h : i = 0 <;> simp [origin, v, h]
    rw [e]
    change run (czLayers (0 : Fin 2) (1 : Fin 2) zero_ne_one) (basis v) =
      Slots.phase (x a && (x b && true)) • basis v
    rw [czLayers_basis]
    simp [v]

theorem depth_le (t : LowTerm A) : depth (program t) ≤ 10 := by
  cases t with
  | constant => exact Nat.le_refl 10
  | linear a => exact (by decide : 2 ≤ 10)
  | quadratic a b => exact (by decide : 3 ≤ 10)

theorem wires_le (t : LowTerm A) : Fintype.card (Wires t) ≤ 2 := by
  cases t with
  | constant => change Fintype.card Unit ≤ 2; simp
  | linear a => change Fintype.card Unit ≤ 2; simp
  | quadratic a b => change Fintype.card (Fin 2) ≤ 2; simp

end LowTerm

abbrev LowWire (ts : List (LowTerm A)) := Bundle LowTerm.Wires ts

instance lowFinite : (ts : List (LowTerm A)) → Fintype (LowWire ts)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ts => by
    letI := lowFinite ts
    exact inferInstanceAs (Fintype (LowTerm.Wires t ⊕ LowWire ts))

noncomputable def lowProgram (ts : List (LowTerm A)) : Program (LowWire ts) :=
  runTogether LowTerm.Wires LowTerm.program ts

def lowState (ts : List (LowTerm A)) (x : A → Bool) : Ket (LowWire ts) :=
  product LowTerm.Wires (fun t => t.state x) ts

/-- Load sources of only the low-term literal occurrences. Constant
scratch has no source. -/
def lowOrigin (ts : List (LowTerm A)) (w : LowWire ts) : Option A :=
  let p := index LowTerm.Wires ts w
  p.1.origin p.2

theorem low_state_basis (ts : List (LowTerm A)) (x : A → Bool) :
    lowState ts x = basis (fun w => ((lowOrigin ts w).map x).getD false) :=
  product_basis LowTerm.Wires (fun j => ((j.1.origin j.2).map x).getD false) ts

theorem low_clifford (ts : List (LowTerm A)) : IsClifford (lowProgram ts) :=
  FamilyClocks.together_clifford _ _ _ (fun t => t.program_clifford)

theorem low_depth (ts : List (LowTerm A)) : depth (lowProgram ts) ≤ 10 :=
  runTogether_depth _ _ _ _ (fun t _ => t.depth_le)

theorem low_width (ts : List (LowTerm A)) : Fintype.card (LowWire ts) ≤ 2 * ts.length := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    change Fintype.card (t.Wires ⊕ LowWire ts) ≤ 2 * (ts.length + 1)
    rw [Fintype.card_sum, Nat.mul_succ, Nat.add_comm (2 * ts.length)]
    exact Nat.add_le_add t.wires_le ih

theorem tensor_signs {U V : Type} (a b : Bool) (f : Ket U) (g : Ket V) :
    tensor (Slots.phase a • f) (Slots.phase b • g) = Slots.phase (xor a b) • tensor f g := by
  funext x
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  cases a <;> cases b <;> simp [Slots.phase]

theorem low_exact (ts : List (LowTerm A)) (x : A → Bool) :
    run (lowProgram ts) (lowState ts x) = Slots.phase (Bank.eval (ts.map LowTerm.literals) x) • lowState ts x := by
  change run (runTogether _ LowTerm.program ts) (product _ (fun t => t.state x) ts) = _
  rw [runTogether_exact]
  induction ts with
  | nil => simp [product, lowState, Bank.eval, Slots.phase]
  | cons t ts ih =>
    change tensor (run t.program (t.state x)) (product _ (fun t => run t.program (t.state x)) ts) =
      Slots.phase (xor (t.literals.all x) (Bank.eval (ts.map LowTerm.literals) x)) • tensor (t.state x) (lowState ts x)
    rw [t.program_exact, ih, tensor_signs]

end
end DepthReduction.Efficient.TerminalBellBank
