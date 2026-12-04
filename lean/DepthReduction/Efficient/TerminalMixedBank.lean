module

public import DepthReduction.Efficient.TerminalLowSigns
public import DepthReduction.Efficient.AdjoinClifford

/-! # All terminal signs on the same two named T clocks -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit NativeBank FamilyPreparation

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type}

abbrev MixedWire (ls : List (LowTerm A)) (ts : List (Monomial A)) :=
  LowWire ls ⊕ Bundle MonomialWire ts

/-- The degree-at-most-two terms run only in the final Clifford block.
Both designated T clocks are exactly those of the coded bank. -/
def mixedClocks (ls : List (LowTerm A)) (ts : List (Monomial A)) : Pivots.NamedClocks (MixedWire ls ts) 2 :=
  (bankClocks ts).adjoinClifford (lowProgram ls) (low_clifford ls)

def mixedState (ls : List (LowTerm A)) (ts : List (Monomial A)) (x : A → Bool) : Ket (MixedWire ls ts) :=
  tensor (lowState ls x) (bankState ts x)

theorem mixed_clock (ls : List (LowTerm A)) (ts : List (Monomial A)) (s : ℕ) :
    (mixedClocks ls ts).clock s = parallelLayer idle ((bankClocks ts).clock s) := rfl

theorem mixed_after_depth (ls : List (LowTerm A)) (ts : List (Monomial A)) :
    depth (mixedClocks ls ts).after ≤ max 10 (depth (bankClocks ts).after) := by
  rw [mixedClocks, Pivots.NamedClocks.adjoinClifford_after_depth]
  exact max_le_max (low_depth ls) (Nat.le_refl _)

theorem mixed_exact (ls : List (LowTerm A)) (ts : List (Monomial A)) (x : A → Bool)
    (arity : ∀ t ∈ ts, 3 ≤ t.2.length+1) :
    run (mixedClocks ls ts).program (mixedState ls ts x) =
      Slots.phase (Bank.eval (ls.map LowTerm.literals ++ ts.map literals) x) • mixedState ls ts x := by
  rw [mixedClocks, mixedState, Pivots.NamedClocks.adjoinClifford_exact, low_exact,
    bank_exact _ _ arity, tensor_signs, Bank.eval_add]

abbrev PolynomialWire (p : Bank.Poly A) := MixedWire (splitTerms p).1 (splitTerms p).2

def polynomialClocks (p : Bank.Poly A) : Pivots.NamedClocks (PolynomialWire p) 2 :=
  mixedClocks (splitTerms p).1 (splitTerms p).2

def polynomialState (p : Bank.Poly A) (x : A → Bool) : Ket (PolynomialWire p) :=
  mixedState (splitTerms p).1 (splitTerms p).2 x

theorem polynomial_exact (p : Bank.Poly A) (x : A → Bool) :
    run (polynomialClocks p).program (polynomialState p x) = Slots.phase (Bank.eval p x) • polynomialState p x := by
  rw [polynomialClocks, polynomialState, mixed_exact _ _ _ (split_high_arity p), Bank.eval_add, split_eval]

theorem polynomial_middle_depth (p : Bank.Poly A) : depth (polynomialClocks p).middlePivot = 7 :=
  (polynomialClocks p).middlePivot_depth

/-- All branches retain their supplied parities, catalysts, and low literal
copies, including the zero wires for any constant terms. -/
theorem polynomial_pivot_exact (p : Bank.Poly A) (x : A → Bool) :
    let c := polynomialClocks p
    run (c.firstPivot ++ c.middlePivot ++ c.lastPivot) (cleanInput (polynomialState p x)) =
      cleanInput (Slots.phase (Bank.eval p x) • polynomialState p x) := by
  dsimp only
  rw [Pivots.NamedClocks.pivot_exact, polynomial_exact]

end
end DepthReduction.Efficient.TerminalBellBank
