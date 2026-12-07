module

public import DepthReduction.Manuscript.PairPrograms

/-! # The manuscript one-pair writer on an arbitrary basis column -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Manuscript.Pair PairData

noncomputable section

variable (P : PairData)

/-- The manuscript write's permutation restricted to a pair's retained resources. -/
def pairUFLocalMove (x : P.Res → Bool) : P.Res → Bool :=
  fun r => P.uFMap (P.withZeroData x) r.val

theorem pairUFLocalMove_involutive : Function.Involutive (pairUFLocalMove P) := by
  have extend (x : P.Res → Bool) : P.withZeroData (pairUFLocalMove P x) = P.uFMap (P.withZeroData x) := by
    funext w
    by_cases hw : w.isData = false
    · exact P.wzd_val _ ⟨w,hw⟩
    · have data : w.isData = true := Bool.eq_true_of_not_eq_false hw
      cases w <;> simp_all [PairWire.isData,PairWire.dataY,PairWire.isRecTarget,PairData.uFMap,shiftMap,PairData.withZeroData]
  intro x
  funext r
  change P.uFMap (P.withZeroData (pairUFLocalMove P x)) r.1 = x r
  rw [extend,P.uFMap_involutive]
  exact P.wzd_val _ r

/-- A clean manuscript pair write is phase-exact on every resource assignment. -/
theorem pairUFLocal_basis (x : P.Res → Bool) :
    run P.uFProg (NativeBank.basis (Sum.elim x (fun _ : P.Scratch => false))) =
      NativeBank.basis (Sum.elim (pairUFLocalMove P x) (fun _ : P.Scratch => false)) := by
  classical
  have cleanBasis (v : P.Res → Bool) : cleanInput (NativeBank.basis v) =
      NativeBank.basis (Sum.elim v (fun _ : P.Scratch => false)) := by
    rw [cleanInput_eq_tensor,← NativeBank.tensor_basis]
  rw [← cleanBasis,← cleanBasis,P.uF_exact]
  change _ = _
  rw [show P.uFOp = (fun ψ y => ψ (P.uFMap y)) from rfl,
    P.onRes_perm P.uFMap (fun y a => by simp [uFMap,shiftMap,PairWire.isRecTarget])]
  congr 1
  funext y
  change NativeBank.basis x (pairUFLocalMove P y) = NativeBank.basis (pairUFLocalMove P x) y
  have eq : pairUFLocalMove P y = x ↔ y = pairUFLocalMove P x :=
    (pairUFLocalMove_involutive P).eq_iff
  by_cases h : y = pairUFLocalMove P x
  · rw [NativeBank.basis,NativeBank.basis,if_pos (eq.mpr h),if_pos h]
  · rw [NativeBank.basis,NativeBank.basis,if_neg (mt eq.mp h),if_neg h]

end

end DepthReduction.Uniform.TerminalMergeReceiver
