module

public import DepthReduction.Exact.FanoutExpansion
public import DepthReduction.Manuscript.Consequences

/-! # The bounded-arity part of constant T-depth collapse -/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Assembly Exact.FanoutExpansion

/-- A fixed upper bound on the source T-depth gives a polynomial wire bound.
Eliminating fanout costs logarithmic depth in that wire bound, with at most
one T clock for each clock of the constant-depth fanout implementation. -/
theorem const_t_bounded_arity {n d : ℕ} (S : Source n) (hd : S.tDepth ≤ d) :
    let width := mainPolynomial n d * (2 * n + 2) ^ (mainExponent * (d + 1) ^ 2)
    ∃ (a : Paper.Composition.Register) (c : Program (Fin n ⊕ a.Wire)),
      Clean c (run S.program) ∧ depth c ≤ depthBound * (2 * Nat.clog 2 width + 1) ∧
      tClocks c ≤ depthBound ∧ Fintype.card (Fin n ⊕ a.Wire) ≤ width ∧
      ∀ l ∈ c, ∀ g ∈ l.gates, IsOrdinary g := by
  let width := mainPolynomial n d * (2 * n + 2) ^ (mainExponent * (d + 1) ^ 2)
  obtain ⟨a, p, clean, dep, wires⟩ := const_t_fanout S hd
  obtain ⟨q, hq, tq, ordinary, action⟩ := expand_program p width
    (fun _ _ g _ => (Finset.card_le_univ g.support).trans wires)
  refine ⟨a, q, ?_, hq.trans (Nat.mul_le_mul_right _ dep), tq.trans dep, wires, ordinary⟩
  obtain ⟨z, hz, h⟩ := clean
  exact ⟨z, hz, fun ψ => (action _).trans (h ψ)⟩

end DepthReduction.Manuscript
