module

public import DepthReduction.Efficient.TerminalTurn
public import DepthReduction.Efficient.ClockSequence

/-! # Named T clocks for an implemented terminal turn -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Circuit Pivots

variable {W A : Type} [DecidableEq A]

def Step.stages (s : Step W) : ℕ := if s.isBank then 2 else 0

def stageCount : List (Step W) → ℕ
  | [] => 0
  | st :: ss => st.stages + stageCount ss

theorem stage_count (ss : List (Step W)) : stageCount ss = 2 * (ss.filter Step.isBank).length := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    rw [stageCount, ih, List.filter_cons]
    cases st with
    | bank p => simp [Step.stages, Step.isBank]; omega
    | other op => simp [Step.stages, Step.isBank]

/-- An implementation on the common physical register, including the
resource state expected at the input and returned at the output. -/
structure StageRealization (present : Ket W → Ket A) (st : Step W) where
  circuit : NamedClocks A st.stages
  scalar : ℂ
  unit : ‖scalar‖ = 1
  exact_action : ∀ ψ, Circuit.run circuit.program (present ψ) = scalar • present (st.act ψ)

/-- A bank has two T clocks and a boundary has none. Every clock keeps the
physical names from its supplied implementation. -/
def compileClocks (present : Ket W → Ket A) : (ss : List (Step W)) →
    (∀ st ∈ ss, StageRealization present st) → NamedClocks A (stageCount ss)
  | [], _ => NamedClocks.ofClifford [] (by intro _ mem; simp at mem)
  | st :: ss, realized =>
    (realized st (by simp)).circuit.append
      (compileClocks present ss (fun t ht => realized t (List.mem_cons_of_mem _ ht)))

theorem compile_clocks_exact (present : Ket W → Ket A) (ss : List (Step W))
    (realized : ∀ st ∈ ss, StageRealization present st) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ,
      Circuit.run (compileClocks present ss realized).program (present ψ) = z • present (Turn.run ss ψ) := by
  induction ss with
  | nil => exact ⟨1, norm_one, fun ψ => (one_smul ℂ (present ψ)).symm⟩
  | cons st ss ih =>
    let head := realized st (by simp)
    let tail : ∀ t ∈ ss, StageRealization present t := fun t ht => realized t (List.mem_cons_of_mem _ ht)
    obtain ⟨scalar, unit, recAction⟩ := ih tail
    refine ⟨head.scalar * scalar, by rw [norm_mul, head.unit, unit, one_mul], fun ψ => ?_⟩
    change Circuit.run (head.circuit.append (compileClocks present ss tail)).program (present ψ) =
      (head.scalar * scalar) • present (Turn.run ss (st.act ψ))
    rw [NamedClocks.append_program, run_append, head.exact_action, ← linearRun_apply, map_smul,
      linearRun_apply, recAction, smul_smul]

/-- Fit the implemented folded turn into a ten-stage clock budget. -/
theorem compile_ten (present : Ket W → Ket A) (ss : List (Step W))
    (realized : ∀ st ∈ ss, StageRealization present st) (small : (ss.filter Step.isBank).length ≤ 5) :
    ∃ (c : NamedClocks A 10) (scalar : ℂ), ‖scalar‖ = 1 ∧ ∀ ψ,
      Circuit.run c.program (present ψ) = scalar • present (Turn.run ss ψ) := by
  have budget : stageCount ss ≤ 10 := by rw [stage_count]; omega
  obtain ⟨scalar, unit, act⟩ := compile_clocks_exact present ss realized
  exact ⟨(compileClocks present ss realized).pad budget, scalar, unit, fun ψ =>
    ((compileClocks present ss realized).pad_exact budget (present ψ)).trans (act ψ)⟩

end DepthReduction.Efficient.Turn
