module

public import DepthReduction.Manuscript.Assembly
public import DepthReduction.Implements

/-! # `thm:main` of the manuscript

`thm:main` (`introduction.tex`): every Clifford+`T` circuit has a clean
implementation with **fanout** of absolute constant depth, of width

* `poly(n) 2^{O(D²)}` for an ordinary bounded-arity circuit of depth `D`
  (`H, S, T, CNOT`), and
* `poly(n) ℓ^{O(d²)}` for a circuit of `T`-depth `d` whose Clifford stages
  have symplectic spread at most `ℓ` (`def:spread`), with `T` and `T†` layers.

The construction is the manuscript's (`cor:main-from-hd`): flag pass,
relayed seed pass (`lem:relayed`), `thm:hd-compression` (elimination and merge
rounds) and the terminal compiler `PaperCompiled.certified_retained_banks`
(`Assembly.lean`). The statement has the shape of `Paper.main`: an absolute
depth `depthBound` (`depthBound_eq : depthBound = 782753985`, not the
paper's `h* ≤ 5042`) and explicit envelopes whose prefactors depend only on
`n` and the depth.

* `source_reduction`: the `T`-depth clause for a `Source` (with `T†`), for
  its native program `S.program` (`T† = T^7`).
* `main`: the two clauses in the shape of `Paper.main`; `main_spreadSource`:
  the second clause literally for `Seed.Native.Spread.Source` (as in
  `Paper.main`).
* `main_of_incidence`: `main` from the incidence half of `lem:count` along
  the runs (`Assembly.IncidenceHyp`); the hypothesis is now a theorem
  (`Assembly.incidenceHyp`), so this is kept only for reference.
* `main_weak`: constant depth with the weaker width `poly(n, D)^{O(D³)}`
  (`Assembly.weakWidth`), which does not use the incidence half of `lem:count`.
* `source_reduction_of_tDepth_le_one`: the `T`-depth clause for sources of
  `T`-depth `≤ 1`, where no compression round runs.

**Status.** `main`, `source_reduction` and `main_spreadSource` are proved
with no hypothesis and no `sorry`. The incidence half of `lem:count`
(`a' ≤ K a^4`) that the paper-shape widths need is
`Merge.Inc.merge_incidence_le` (`Manuscript.MainAuxIncidence`), for the
per-(terminal target, sending monomial) receivers of `Manuscript.MergeChain`
(`Receiver.retM`).
-/

@[expose] public section

namespace DepthReduction.Manuscript

open Circuit Paper.Composition Assembly

noncomputable section

/-- The absolute depth of `thm:main`. -/
def depthBound : ℕ := Assembly.depthBound

theorem depthBound_eq : depthBound = 782753985 := Assembly.depthBound_eq

theorem depthBound_le : depthBound ≤ 782753985 := depthBound_eq.le

/-- **`thm:main`, `T`-depth clause for a source with `T` and `T†` layers**:
the native program `S.program` (`T† = T^7`) of a source of `T`-depth `d`
whose Cliffords have spread at most `ℓ` has a clean implementation of depth
`≤ depthBound` and width `≤ mainPolynomial n d · (ℓ+2)^{mainExponent (d+1)^2}`. -/
theorem source_reduction {n : ℕ} (S : Source n) (ℓ : ℕ) (hℓ : S.Sparse ℓ) :
    Paper.implementsWithin S.program depthBound
      (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2)) :=
  Assembly.reduction S S.program (fun ψ => (S.program_run ψ).symm)
    (fun ψ => (S.program_clifford0 ψ).symm) ℓ hℓ

/-- **`thm:main`, `T`-depth clause for `T`-depth `≤ 1`**, through
`Assembly.incidenceHyp_of_tDepth_le_one` (no compression round runs). -/
theorem source_reduction_of_tDepth_le_one {n : ℕ} (S : Source n) (hd : S.tDepth ≤ 1) (ℓ : ℕ)
    (hℓ : S.Sparse ℓ) :
    Paper.implementsWithin S.program depthBound
      (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2)) :=
  reduction_of_incidence S S.program (fun ψ => (S.program_run ψ).symm)
    (fun ψ => (S.program_clifford0 ψ).symm) ℓ hℓ (incidenceHyp_of_tDepth_le_one S hd)

/-- The ordinary clause from the `T`-depth clause of a reduction at spread `4`. -/
theorem ordinary_of {n : ℕ} (p : Program (Fin n)) (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (red : ∀ (S : Source n) (p : Program (Fin n)), (∀ ψ, S.run ψ = run p ψ) →
      (∀ ψ, S.clifford0 ψ = run (Paper.Restoration.cliffordPart p) ψ) → ∀ ℓ, S.Sparse ℓ →
      Paper.implementsWithin p depthBound
        (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2))) :
    Paper.implementsWithin p depthBound
      (ordinaryPolynomial n p.length * 2 ^ (ordinaryExponent * (p.length + 1) ^ 2)) := by
  obtain ⟨a, c, hc, hd, hw⟩ := red (ofOrdinary p) p (ofOrdinary_run p) (ofOrdinary_clifford0 p) 4
    (ofOrdinary_sparse p h)
  refine ⟨a, c, hc, hd, hw.trans ?_⟩
  rw [ofOrdinary_tDepth, ordinaryPolynomial]
  apply Nat.mul_le_mul_left
  have e : 2 ^ (ordinaryExponent * (p.length + 1) ^ 2) =
      (2 ^ 3) ^ (mainExponent * (p.length + 1) ^ 2) := by
    rw [← pow_mul, ordinaryExponent, mul_assoc]
  rw [e]
  exact Nat.pow_le_pow_left (by norm_num) _

/-- **`thm:main`** (`introduction.tex`), in the shape of `Paper.main`, with
the manuscript's construction:
* an ordinary bounded-arity circuit `p` on `n` wires of depth `D = |p|` has a
  clean implementation of depth `≤ depthBound` and width
  `≤ ordinaryPolynomial n D · 2^{ordinaryExponent (D+1)^2}` (`poly(n) 2^{O(D²)}`);
* a source of `T`-depth `d` (with `T` and `T†` layers) whose Cliffords have
  spread at most `ℓ` has one of depth `≤ depthBound` and width
  `≤ mainPolynomial n d · (ℓ+2)^{mainExponent (d+1)^2}` (`poly(n) ℓ^{O(d²)}`). -/
theorem main :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p depthBound
        (ordinaryPolynomial n p.length * 2 ^ (ordinaryExponent * (p.length + 1) ^ 2))) ∧
    (∀ (n ℓ : ℕ) (S : Source n), S.Sparse ℓ →
      Paper.implementsWithin S.program depthBound
        (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2))) :=
  ⟨fun _ p h => ordinary_of p h fun S p hrun hcl ℓ hℓ => Assembly.reduction S p hrun hcl ℓ hℓ,
    fun _ ℓ S hℓ => source_reduction S ℓ hℓ⟩

/-- `thm:main`'s second clause literally as in `Paper.main`, for the existing
bounded-spread sources `Seed.Native.Spread.Source` (only `T` layers). -/
theorem main_spreadSource {n b : ℕ} (s : Seed.Native.Spread.Source n b) :
    Paper.implementsWithin s.flatten depthBound
      (mainPolynomial n s.tDepth * (b + 2) ^ (mainExponent * (s.tDepth + 1) ^ 2)) := by
  have h := Assembly.reduction (ofSpread s) s.flatten (ofSpread_run s) (ofSpread_clifford0 s) b
    (ofSpread_sparse s)
  rwa [ofSpread_tDepth] at h

/-- **`thm:main` from the incidence half of `lem:count`**: the statement of
`main`, assuming only `Assembly.IncidenceHyp` (`a' ≤ K a^4` along the rounds
of `thm:hd-compression`) for the flagged relayed seed of every source. The
hypothesis holds (`Assembly.incidenceHyp`); see `main`. -/
theorem main_of_incidence (hinc : ∀ (n : ℕ) (S : Source n), IncidenceHyp S) :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p depthBound
        (ordinaryPolynomial n p.length * 2 ^ (ordinaryExponent * (p.length + 1) ^ 2))) ∧
    (∀ (n ℓ : ℕ) (S : Source n), S.Sparse ℓ →
      Paper.implementsWithin S.program depthBound
        (mainPolynomial n S.tDepth * (ℓ + 2) ^ (mainExponent * (S.tDepth + 1) ^ 2))) :=
  ⟨fun n p h => ordinary_of p h fun S p hrun hcl ℓ hℓ =>
      reduction_of_incidence S p hrun hcl ℓ hℓ (hinc n S),
    fun n ℓ S hℓ => reduction_of_incidence S S.program (fun ψ => (S.program_run ψ).symm)
      (fun ψ => (S.program_clifford0 ψ).symm) ℓ hℓ (hinc n S)⟩

/-- **`thm:main`, unconditional with a weaker width**: constant depth
`≤ depthBound` and width `≤ weakWidth n d ℓ = poly(n, d, ℓ)^{O(d³)}` (the
ordinary clause at `ℓ = 4`, `d = D`). -/
theorem main_weak :
    (∀ (n : ℕ) (p : Program (Fin n)), (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      Paper.implementsWithin p depthBound (weakWidth n p.length 4)) ∧
    (∀ (n ℓ : ℕ) (S : Source n), S.Sparse ℓ →
      Paper.implementsWithin S.program depthBound (weakWidth n S.tDepth ℓ)) := by
  refine ⟨fun n p h => ?_, fun n ℓ S hℓ => ?_⟩
  · have := reduction_weak (ofOrdinary p) p (ofOrdinary_run p) (ofOrdinary_clifford0 p) 4
      (ofOrdinary_sparse p h)
    rwa [ofOrdinary_tDepth] at this
  · exact reduction_weak S S.program (fun ψ => (S.program_run ψ).symm)
      (fun ψ => (S.program_clifford0 ψ).symm) ℓ hℓ

end

end DepthReduction.Manuscript
