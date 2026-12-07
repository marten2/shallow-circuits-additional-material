module

public import DepthReduction.Exact.LocalParallel
public import DepthReduction.Manuscript.ClassicalReadout
public import DepthReduction.Manuscript.Vasconcelos

/-! # Exact wide comparison on a one-bit block -/

@[expose] public section

namespace DepthReduction.Exact.VasconcelosWideLeaf

open Circuit Manuscript Manuscript.Classical

noncomputable section

abbrev Wire := Fin 1 ⊕ Bool

/-- Equality is stored at target `true` and less-than at target `false`. -/
def leafValue (z x : Fin 1 → Bool) (flag : Bool) : Bool :=
  if flag then decide (x 0 = z 0) else decide (x 0 < z 0)

/-- Use one CNOT for equality, then an X for the relevant negation.
For a one-valued cutoff the less-than target also receives a CNOT. -/
def program (z : Fin 1 → Bool) : CProgram Wire :=
  let copy (flag : Bool) : CLayer Wire :=
    ⟨[.native (.cnot (.inl 0) (.inr flag) (by simp))], by simp⟩
  let flip (flag : Bool) : CLayer Wire :=
    ⟨[.mcx ∅ (.inr flag) (by simp)], by simp⟩
  if z 0 then [copy true, copy false, flip false] else [copy true, flip true]

/-- The comparison leaf acts on the full data-and-target space. It
requires neither clean target bits nor auxiliary workspace. -/
theorem program_action (z : Fin 1 → Bool) (ψ : Ket Wire) :
    crun (program z) ψ = ψ ∘ xorWrite (leafValue z) := by
  funext x
  by_cases hz : z 0 = true
  · simp only [program, hz, ite_true, crun, csweep, List.foldl_cons, List.foldl_nil,
      CGate.act, Gate.act, Finset.notMem_empty,
      false_implies, implies_true, decide_true, Function.comp_apply]
    congr 1
    funext j
    rcases j with j | f
    · simp [flipTargets, xorWrite]
    · cases f <;> cases hx : x (.inl 0) <;> simp [flipTargets, xorWrite, leafValue, hz, hx]
  · have hz0 : z 0 = false := Bool.eq_false_iff.mpr hz
    simp only [program, hz0, Bool.false_eq_true, ite_false, crun, csweep, List.foldl_cons,
      List.foldl_nil, CGate.act, Gate.act,
      Finset.notMem_empty, false_implies, implies_true, decide_true, Function.comp_apply]
    congr 1
    funext j
    rcases j with j | f
    · simp [flipTargets, xorWrite]
    · cases f <;> cases hx : x (.inl 0) <;>
        simp [flipTargets, xorWrite, leafValue, hz0, hx,
          show decide (true < false) = false by decide]

/-- The leaf uses at most three clocks and three gates, with only CNOT
and empty-control X. -/
theorem program_spec (z : Fin 1 → Bool) {fan cap : ℝ} (hc : 1 ≤ cap) :
    cdepth (program z) ≤ 3 ∧ LocalParallel.cgateCount (program z) ≤ 3 ∧
    ∀ l ∈ program z, ∀ g ∈ l.gates, WideAllowed fan cap g := by
  cases h : z 0 <;>
    simp [program, h, cdepth, LocalParallel.cgateCount, WideAllowed, hc]

/-- The base leaf for the wide recursive comparison tree. -/
theorem leaf (z : Fin 1 → Bool) {fan cap : ℝ} (_hf : 0 ≤ fan) (hc : 1 ≤ cap) :
    ∃ p : CProgram Wire,
      cdepth p ≤ 4 ∧ LocalParallel.cgateCount p ≤ 4 ∧
      (∀ l ∈ p, ∀ g ∈ l.gates, WideAllowed fan cap g) ∧
      ∀ ψ, crun p ψ = ψ ∘ xorWrite
        (fun x flag => if flag then decide (x 0 = z 0) else decide (x 0 < z 0)) := by
  obtain ⟨d, c, h⟩ := program_spec z (fan := fan) hc
  exact ⟨program z, d.trans (by decide), c.trans (by decide), h, program_action z⟩

end
end DepthReduction.Exact.VasconcelosWideLeaf
