module

public import DepthReduction.Uniform.TerminalMergeSecondFactorChart

/-! # Agreement of the source descriptor chart away from κ_in wires -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeSchedule

open Manuscript Merge Pair PairData TerminalMergeBanks TerminalMergeReceiver

noncomputable def innerNamedWire {c : ActiveChain} : Sym c → Bool
  | .wire w | .all w | .recv w _ => w.2.val.isInner
  | _ => false

private theorem factorWireName_eq_of_not_inner {P : PairData}
    (code : P.Y → ℕ) (w : PairWire P) (h : w.isInner = false) :
    factorWireName code w = pairWireName code w := by
  cases w <;> simp [PairWire.isInner] at h
  all_goals rfl

theorem factorSymbolicName_eq_of_not_inner {c : ActiveChain}
    (old : c.Register → ℕ) (w : Sym c) (h : innerNamedWire w = false) :
    factorSymbolicName old w = symbolicName old w := by
  cases w with
  | old _ | ret _ => rfl
  | wire w | all w | recv w _ =>
    simp only [factorSymbolicName,symbolicName,factorPairName,pairName]
    rw [factorWireName_eq_of_not_inner _ _ h]

theorem factorSymbolicName_map_of_not_inner {c : ActiveChain}
    (old : c.Register → ℕ) (row : List (Sym c)) (h : ∀ w ∈ row, innerNamedWire w = false) :
    row.map (factorSymbolicName old) = row.map (symbolicName old) := by
  apply List.map_congr_left
  intro w mem
  exact factorSymbolicName_eq_of_not_inner old w (h w mem)

end DepthReduction.Uniform.TerminalMergeSchedule
