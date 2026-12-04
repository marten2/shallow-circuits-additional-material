module

public import DepthReduction.Efficient.BellInvolutionClock
public import DepthReduction.Efficient.PivotNumbered

/-! # The two Bell clocks as a named pivot input -/

@[expose] public section

namespace DepthReduction.Efficient.BellInvolution

open Circuit

set_option synthInstance.maxSize 4096

variable {C : Type} [DecidableEq C] [Fintype C] (n : ℕ) [NeZero n]

noncomputable def namedClocks (positive : Bool) (xs : List C) :
    Pivots.NamedClocks (ClockWire n positive xs) 2 where
  before s := if s = 0 then before n positive xs else between n positive xs
  before_clifford s := by
    split
    · exact before_clifford n positive xs
    · exact between_clifford n positive xs
  clock s := if s = 0 then firstClock n positive xs else secondClock n positive xs
  clock_only_T s g hg := by
    by_cases h : s = 0
    · exact firstClock_only_T n positive xs g (by simpa only [ite_eq_left h] using hg)
    · exact secondClock_only_T n positive xs g (by simpa only [ite_eq_right h] using hg)
  after := after n positive xs
  after_clifford := after_clifford n positive xs

theorem namedClocks_program (positive : Bool) (xs : List C) :
    (namedClocks n positive xs).program = program n positive xs := by
  rw [Pivots.NamedClocks.program, program_split, show List.range 2 = [0, 1] by decide]
  simp [namedClocks, List.append_assoc]

theorem pivot_middle_depth (positive : Bool) (xs : List C) :
    depth (namedClocks n positive xs).middlePivot = 7 :=
  (namedClocks n positive xs).middlePivot_depth

theorem pivot_exact (positive : Bool) (xs : List C) (ψ : Ket (ClockWire n positive xs)) :
    run ((namedClocks n positive xs).firstPivot ++ (namedClocks n positive xs).middlePivot ++
      (namedClocks n positive xs).lastPivot) (cleanInput ψ) =
      cleanInput (run (program n positive xs) ψ) := by
  rw [← namedClocks_program, Pivots.NamedClocks.pivot_exact]

end DepthReduction.Efficient.BellInvolution
