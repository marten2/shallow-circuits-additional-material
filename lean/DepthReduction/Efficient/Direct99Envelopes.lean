module

public import DepthReduction.Efficient.Direct99Theorem

/-! # Closed-form ordinary, bounded-spread, and manuscript envelopes at depth 99

Packages the certified two-stage depth-99 compiler (`Direct99Theorem.stage2Compiler99`)
into closed-form width envelopes for:
1. bounded-arity ordinary native circuits (`direct_99_envelopes.1`),
2. bounded-spread native Clifford+T circuits (`direct_99_envelopes.2`),
3. full manuscript sources including inverse `T` rotations (`direct_99_manuscript`), and
4. a `TwoStage.PolyDepthCompiler` instance (`direct_99_polyDepthCompiler`) with `hStar = 99`.
-/

@[expose] public section

namespace DepthReduction.Efficient

open Circuit Paper TwoStage

noncomputable section

/-- Closed-form quadratic exponent factor for legacy bounded-spread sources at depth 99. -/
def spreadExp99 : ℕ := twoStageSpreadExp stage2Compiler99

/-- Closed-form polynomial prefactor constant for manuscript sources at depth 99. -/
def manuscriptPoly99Const : ℕ := twoStageManuscriptPolyConst stage2Compiler99

/-- Closed-form quadratic exponent factor for manuscript sources at depth 99. -/
def manuscriptExp99 : ℕ := twoStageManuscriptExp stage2Compiler99

/-- Closed-form depth-99 envelopes for both bounded-arity ordinary circuits and
bounded-spread native Clifford+T sources. -/
theorem direct_99_envelopes :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p (min p.length 99)
        (poly99Const * ((n + 1) * (p.length + 1)) ^ poly99Exp *
          2 ^ (ordExp99 * (p.length + 1) ^ 2))) ∧
    (∀ (n b : ℕ) (s : Seed.Native.Spread.Source n b),
      Paper.implementsWithin s.flatten (min s.flatten.length 99)
        (poly99Const * ((n + 1) * (s.tDepth + 1)) ^ poly99Exp *
          (b + 2) ^ (spreadExp99 * (s.tDepth + 1) ^ 2))) :=
  trackC2Engine99.direct_99_envelopes

/-- Closed-form depth-99 envelope for full manuscript sources (including inverse `T`
rotations) with symplectic spread `b`. -/
theorem direct_99_manuscript {n b : ℕ} (s : Manuscript.Source n) (sparse : s.Sparse b) :
    Paper.implementsWithin s.program (min s.program.length 99)
      (manuscriptPoly99Const * ((n + 1) * (s.tDepth + 1)) ^ poly99Exp *
        (b + 2) ^ (manuscriptExp99 * (s.tDepth + 1) ^ 2)) :=
  trackC2Engine99.direct_99_manuscript s sparse

/-- Depth-99 `TwoStage.PolyDepthCompiler` bundle. -/
def direct_99_polyDepthCompiler : PolyDepthCompiler :=
  trackC2Engine99.direct_99_polyDepthCompiler

theorem direct_99_polyDepthCompiler_hStar : direct_99_polyDepthCompiler.hStar = 99 :=
  rfl

end
end DepthReduction.Efficient
