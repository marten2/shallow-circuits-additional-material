module

public import DepthReduction.Efficient.NamedFactoryStages

/-! # Cubic terminal banks on one named T clock -/

@[expose] public section

namespace DepthReduction.Efficient.Pivots

open Circuit NativeBank

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The parity compute, phase clock and parity uncompute for a cubic bank. -/
def cubicBankClocks (p : Bank.Poly A) : NamedClocks (A ⊕ CubicStage.Work p) 1 where
  before _ := CubicStage.exterior p
  before_clifford _ := CubicStage.exterior_clifford p
  clock _ := CubicStage.clock p
  clock_only_T _ := CubicStage.clock_only_T p
  after := CubicStage.exterior p
  after_clifford := CubicStage.exterior_clifford p

theorem cubic_bank_clocks_program (p : Bank.Poly A) :
    (cubicBankClocks p).program = CubicStage.compile p := by
  simp [NamedClocks.program, cubicBankClocks, CubicStage.compile_split, List.append_assoc]

/-- Run a cubic sign bank with one T clock and clean scratch. -/
def cubicBankStage (p : Bank.Poly A) (h : Bank.degreeLE p 3) : FactoryStage A 1 (NativeBank.action p) where
  Work := CubicStage.Work p
  finite := inferInstance
  eq := inferInstance
  prep := []
  activate := []
  deactivate := []
  suffix := []
  clocks := cubicBankClocks p
  ready := basis fun _ => false
  prep_depth := Nat.zero_le _
  suffix_depth := Nat.zero_le _
  activate_clifford := by simp [GeneralClifford.IsClifford]
  deactivate_clifford := by simp [GeneralClifford.IsClifford]
  prepared := rfl
  exact_action ψ := by
    rw [cubic_bank_clocks_program, ← clean_tensor, ← clean_tensor]
    exact CubicStage.exact_action p h ψ
  clear := rfl

theorem cubic_bank_stage_width (p : Bank.Poly A) (h : Bank.degreeLE p 3) :
    Fintype.card (cubicBankStage p h).Work ≤ 784 * p.length :=
  CubicStage.width_bound p

end
end DepthReduction.Efficient.Pivots
