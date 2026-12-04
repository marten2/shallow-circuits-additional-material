module

public import DepthReduction.PassComposition

/-! # Clean circuit implementations with a depth and total-width bound -/

@[expose] public section

namespace DepthReduction.Paper

open Circuit DepthReduction.Paper.Composition

/-- A clean implementation with a bound on native clock layers and on the
total number of wires, including the logical output register. -/
def implementsWithin (p : Program (Fin n)) (layers wires : ℕ) : Prop :=
  ∃ (a : Register) (c : Program (Fin n ⊕ a.Wire)), Clean c (run p) ∧
    depth c ≤ layers ∧ Fintype.card (Fin n ⊕ a.Wire) ≤ wires

end DepthReduction.Paper
