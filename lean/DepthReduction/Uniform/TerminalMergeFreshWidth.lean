module

public import DepthReduction.Manuscript.PairPrograms
public import DepthReduction.Uniform.Logspace

/-! # Fresh pair allocation and bounded catalyst width

The selected catalyst preparation only depends on the register arity.
For a fixed arity bound its exact ancilla counts form a finite
compiler-constant table, independent of the source input.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit Bank Manuscript Manuscript.Pair Manuscript.Pair.PairData

noncomputable section

/-- The seven kinds of fresh pair wire, grouping all catalysts by
their actual prep indices. -/
def pairResChart (P : PairData) : P.Res ≃
    P.Y ⊕ P.Y ⊕ {a : P.Y // P.side a = .y1} ⊕ {a : P.Y // P.side a = .y0} ⊕
      (Σ ρ : P.CatIdx, CatalystSplitting.Reg (P.catArity ρ)) where
  toFun
    | ⟨.data a, h⟩ => False.elim (by simp [PairWire.isData, PairWire.dataY] at h)
    | ⟨.port a, _⟩ => .inl a
    | ⟨.work a, _⟩ => .inr (.inl a)
    | ⟨.pre a, _⟩ => .inr (.inr (.inl a))
    | ⟨.lab a, _⟩ => .inr (.inr (.inr (.inl a)))
    | ⟨.outer1 i w, _⟩ => .inr (.inr (.inr (.inr ⟨.inl i,w⟩)))
    | ⟨.outer2 i w, _⟩ => .inr (.inr (.inr (.inr ⟨.inr (.inl i),w⟩)))
    | ⟨.inner i S τ r w, _⟩ => .inr (.inr (.inr (.inr ⟨.inr (.inr ⟨i,S,τ,r⟩),w⟩)))
  invFun
    | .inl a => ⟨.port a, rfl⟩
    | .inr (.inl a) => ⟨.work a, rfl⟩
    | .inr (.inr (.inl a)) => ⟨.pre a, rfl⟩
    | .inr (.inr (.inr (.inl a))) => ⟨.lab a, rfl⟩
    | .inr (.inr (.inr (.inr ⟨ρ,w⟩))) => P.catRes ρ w
  left_inv := by
    rintro ⟨x,h⟩
    cases x <;> try rfl
    case data => simp [PairWire.isData, PairWire.dataY] at h
  right_inv := by
    rintro (a | a | a | a | ⟨ρ,w⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases ρ with i | i | ⟨i,S,τ,r⟩ <;> rfl

theorem pairResWidth_eq (P : PairData) :
    Fintype.card P.Res =
      Fintype.card P.Y + (Fintype.card P.Y +
        (Fintype.card {a : P.Y // P.side a = .y1} +
          (Fintype.card {a : P.Y // P.side a = .y0} +
            ∑ ρ : P.CatIdx, Fintype.card (CatalystSplitting.Reg (P.catArity ρ))))) := by
  exact (Fintype.card_congr (pairResChart P)).trans (by
    simp only [Fintype.card_sum, Fintype.card_sigma])

/-- Ancilla width of the actual selected catalyst preparation, with a zero
padding entry for the unused arity zero. -/
def chosenCatalystAncWidth (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then Fintype.card (kappaPrep hk).Anc else 0

theorem chosenCatalystAncWidth_exact {k : ℕ} (hk : 1 ≤ k) :
    chosenCatalystAncWidth k = Fintype.card (kappaPrep hk).Anc := by
  rw [chosenCatalystAncWidth, dite_eq_left hk]

private def widthLiteral (n : ℕ) : Query :=
  .counter ⟨0,n,.set 0 (.const n)⟩

private theorem widthLiteral_eval (n : ℕ) (t : Input) (i : ℕ) :
    (widthLiteral n).eval t i = n := by
  change n % (t.length+2)^(n+1) = n
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n+1)) |>.trans_le
    (Nat.pow_le_pow_left (by omega : 2 ≤ t.length+2) _))

private def arityMatch (arity : Query) (n : ℕ) : Query :=
  .arithAt .sub (widthLiteral 1)
    (.arithAt .add (.arithAt .less arity (widthLiteral n)) (.arithAt .less (widthLiteral n) arity))

private theorem arityMatch_eval (arity : Query) (n : ℕ) (t : Input) (i : ℕ) :
    (arityMatch arity n).eval t i = (decide (arity.eval t i = n)).toNat := by
  simp only [arityMatch, Query.eval, Arith.eval, widthLiteral_eval]
  by_cases equal : arity.eval t i = n
  · simp [equal]
  · rcases lt_trichotomy (arity.eval t i) n with lt | eq | gt
    · simp [lt, Nat.not_lt_of_ge lt.le, equal]
    · exact (equal eq).elim
    · simp [gt, Nat.not_lt_of_ge gt.le, equal]

/-- Compile a finite literal dispatcher for the positive arities up to
the fixed bound. The source supplies only an arity. -/
@[no_expose] def catalystAncWidthQuery (arity : Query) : ℕ → Query
  | 0 => widthLiteral 0
  | k+1 =>
      let matchK := arityMatch arity (k+1)
      .arithAt .add (.arithAt .mul matchK (widthLiteral (chosenCatalystAncWidth (k+1))))
        (.arithAt .mul (.arithAt .sub (widthLiteral 1) matchK) (catalystAncWidthQuery arity k))

theorem catalystAncWidthQuery_eval (arity : Query) (bound : ℕ) (t : Input) (i : ℕ)
    (small : arity.eval t i ≤ bound) :
    (catalystAncWidthQuery arity bound).eval t i = chosenCatalystAncWidth (arity.eval t i) := by
  induction bound with
  | zero =>
      have zero : arity.eval t i = 0 := by omega
      simp [catalystAncWidthQuery, widthLiteral_eval, chosenCatalystAncWidth, zero]
  | succ k ih =>
      rw [catalystAncWidthQuery]
      simp only [Query.eval, Arith.eval, widthLiteral_eval, arityMatch_eval]
      by_cases equal : arity.eval t i = k+1
      · simp [equal]
      · simp [equal, ih (by omega)]

theorem catalystAncWidthQuery_catalyst (P : PairData) (ρ : P.CatIdx) (arity : Query)
    (K : ℕ) (t : Input) (i : ℕ) (maxArity : P.maxArity ≤ K)
    (exactArity : arity.eval t i = P.catArity ρ) :
    (catalystAncWidthQuery arity (max K 5)).eval t i = Fintype.card (P.kp ρ).Anc := by
  have small : arity.eval t i ≤ max K 5 := by
    rw [exactArity]
    exact (P.catArity_le ρ).trans (max_le_max maxArity le_rfl)
  rw [catalystAncWidthQuery_eval arity _ t i small, exactArity]
  exact chosenCatalystAncWidth_exact (P.catArity_pos ρ)

theorem catalystAncWidthQuery_workspace (arity : Query) (bound : ℕ) :
    ∃ C, ∀ n, (catalystAncWidthQuery arity bound).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (catalystAncWidthQuery arity bound).workspaceBits_le⟩

/-- One summand of the complete pair scratch allocation comes from the
finite arity table. The other summands count the actual swap, write and
phase-edge work types. -/
theorem pairScratchWidth_eq (P : PairData) :
    Fintype.card P.Scratch =
      (∑ ρ : P.CatIdx, chosenCatalystAncWidth (P.catArity ρ)) +
        (Fintype.card P.OuterWork + (Fintype.card P.InnerWork +
          (Fintype.card P.WriteWork + Fintype.card P.QEdge))) := by
  have hAnc : Fintype.card P.KappaAnc = ∑ ρ : P.CatIdx, chosenCatalystAncWidth (P.catArity ρ) := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun ρ _ => (chosenCatalystAncWidth_exact (P.catArity_pos ρ)).symm)
  rw [show Fintype.card P.Scratch =
    Fintype.card P.KappaAnc + (Fintype.card P.OuterWork + (Fintype.card P.InnerWork +
      (Fintype.card P.WriteWork + Fintype.card P.QEdge))) by
      simp only [PairData.Scratch, Fintype.card_sum], hAnc]

end

end DepthReduction.Uniform.TerminalMergeReceiver
