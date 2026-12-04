module

public import DepthReduction.Manuscript.WeightedRetime
public import DepthReduction.Exact.FanoutExpansion

/-! # One-T inversion and the path budget under gate lowering -/

@[expose] public section

namespace DepthReduction.Manuscript.WeightedRetime

open Circuit
open Exact

/-- Invert a T gate with one T and three Clifford phase gates. -/
def daggerT {W : Type} [DecidableEq W] (q : W) : Program W :=
  serial [.T q,.S q,.S q,.S q]

theorem daggerT_cancel {W : Type} [DecidableEq W] (q : W) (ψ : Ket W) :
    run (daggerT q) ((Gate.T q).act ψ) = ψ := by
  rw [daggerT,run_serial]
  funext x
  cases h : x q
  · simp [sweep_cons,Gate.act,h]
  · simp [sweep_cons,Gate.act,h]
    have i4 : Complex.I^4 = 1 := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Complex.I_sq]
      norm_num
    calc
      _ = (Complex.I^3*eighthRoot^2)*ψ x := by ring
      _ = _ := by rw [root_sq,← pow_succ,i4,one_mul]

theorem daggerT_resources {W : Type} [DecidableEq W] (q : W) :
    depth (daggerT q) = 4 ∧ FanoutExpansion.tClocks (daggerT q) = 1 ∧
      ∀ l ∈ daggerT q, ∀ g ∈ l.gates, g.support = {q} := by
  constructor
  · rfl
  constructor
  · simp [daggerT,serial,FanoutExpansion.tClocks,FanoutExpansion.NoT]
  · simp [daggerT,serial,Gate.support]

/-- Contract the segments internal to a source site. A marked native site
must come first within its segment. Its source site must also be marked.
This is the path-count argument for one-T lowerings of both T and T†. -/
theorem project_path_budget (nativeEdge sourceEdge : ℕ → ℕ → Bool)
    (nativeT signedT : ℕ → Bool) (origin : ℕ → ℕ)
    (edge : ∀ i j, i < j → nativeEdge i j = true →
      (origin i = origin j ∧ nativeT j = false) ∨
        (origin i < origin j ∧ sourceEdge (origin i) (origin j) = true))
    (marked : ∀ i, nativeT i = true → signedT (origin i) = true)
    {i : ℕ} {xs : List ℕ} (path : Path nativeEdge i xs) :
    ∃ ys, Path sourceEdge (origin i) ys ∧ xs.countP nativeT ≤ ys.countP signedT := by
  induction path with
  | start i =>
    refine ⟨[origin i],.start _,?_⟩
    cases h : nativeT i <;> simp [h,marked i]
  | @step i j xs _ lt adj ih =>
    obtain ⟨ys,hy,counts⟩ := ih
    rcases edge i j lt adj with ⟨same,off⟩|⟨next,link⟩
    · exact ⟨ys,same ▸ hy,by simpa [off] using counts⟩
    · refine ⟨origin j :: ys,.step hy next link,?_⟩
      cases h : nativeT j
      · cases hs : signedT (origin j) <;> simp [h,hs] <;> omega
      · simpa [h,marked j h] using counts

end DepthReduction.Manuscript.WeightedRetime
