module

public import DepthReduction.Exact.SumCosetPrep
public import DepthReduction.Uniform.ShorCRTBankQuery
public import DepthReduction.Uniform.ShorCountPrepRadixEmit
public import DepthReduction.Uniform.ShorProductCandidateTape
public import DepthReduction.Uniform.ShorWideCorrectionTape

/-! # Fixed recursion coordinates for the count radix

A child scale is a power of two. Track the scale's logarithm instead
of keeping a stack of scale values. The original unary length gives
the initial exponent. -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountScale

open Exact.SumCosetPrep

def cutoffExponent (F : ℕ) : ℕ := 4*F+1

def nextExponent (F e : ℕ) : ℕ := 2*(e/cutoffExponent F)

/-- The level is zero-based. It is determined from the input length
and the outer compiler's fixed width exponent. -/
def levelExponent (F N : ℕ) (level : ℕ) : ℕ :=
  (nextExponent F)^[level] N.log2

def radixDigits (F N level : ℕ) : ℕ :=
  levelExponent F N level / cutoffExponent F

def levelScale (F N : ℕ) : ℕ → ℕ
  | 0 => N
  | level+1 => 2^(2*radixDigits F N level)

theorem nextExponent_le (F e : ℕ) (positive : 0 < F) :
    nextExponent F e ≤ e/2 := by
  have mul := Nat.div_mul_le_self e (cutoffExponent F)
  have h := Nat.mul_le_mul_left (e/cutoffExponent F)
    (show 4 ≤ cutoffExponent F by unfold cutoffExponent; omega)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  unfold nextExponent
  omega

theorem levelExponent_le (F N level : ℕ) (positive : 0 < F) :
    levelExponent F N level ≤ N.log2 := by
  induction level with
  | zero => exact le_rfl
  | succ i ih =>
    rw [levelExponent, Function.iterate_succ_apply']
    exact ((nextExponent_le F _ positive).trans (Nat.div_le_self ..)).trans ih

theorem levelScale_log (F N level : ℕ) :
    (levelScale F N level).log2 = levelExponent F N level := by
  cases level with
  | zero => rfl
  | succ i =>
    rw [levelScale, Nat.log2_two_pow, levelExponent, Function.iterate_succ_apply']
    rfl

theorem levelScale_step {F N level : ℕ} (positive : 0 < F)
    (active : cutoffExponent F ≤ levelExponent F N level) :
    let B := 2^(radixDigits F N level)
    2 ≤ B ∧ levelScale F N (level+1) = B^2 ∧
      (levelScale F N (level+1))^(2*F) ≤ levelScale F N level ∧
      levelScale F N (level+1) < levelScale F N level ∧
      levelScale F N level ≤ B^(2*cutoffExponent F) := by
  have h := safe_radix F (levelScale F N level) positive (levelScale_log F N level ▸ active)
  change 2 ≤ 2^((levelScale F N level).log2 / (4*F+1)) ∧ _ at h
  rw [levelScale_log] at h
  have step : levelScale F N (level+1) = (2^(radixDigits F N level))^2 := by
    rw [levelScale, ← pow_mul, Nat.mul_comm]
  exact ⟨h.1,step,step.symm ▸ h.2.1,step.symm ▸ h.2.2.1,h.2.2.2⟩

theorem levelExponent_shrink (F N level : ℕ) (positive : 0 < F) :
    2^level * levelExponent F N level ≤ N.log2 := by
  induction level with
  | zero => simp [levelExponent]
  | succ i ih =>
    rw [levelExponent,Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
    apply le_trans _ ih
    apply Nat.mul_le_mul_left
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
      (nextExponent_le F (levelExponent F N i) positive)
    simpa only [levelExponent,Nat.mul_comm 2] using h

theorem levelExponent_zero (F N level : ℕ) (positive : 0 < F)
    (stop : Nat.clog 2 (N.log2+1) ≤ level) :
    levelExponent F N level = 0 := by
  have fit := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp stop
  have small := levelExponent_shrink F N level positive
  by_contra h
  have lower : 2^level ≤ 2^level * levelExponent F N level := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^level) (show 1 ≤ levelExponent F N level by omega)
  omega

private def radixStep (F : ℕ) : Code 1 :=
  .set 0 (.arith .mul (.const 2) (.arith .div (.reg 0) (.const (cutoffExponent F))))

private def reserve (F : ℕ) : ℕ := Nat.clog 2 (cutoffExponent F+1)+1

private def levelCounter (F : ℕ) : CounterMachine :=
  ⟨0,reserve F,.seq (.set 0 .length) (.repeat .position (radixStep F))⟩

private theorem levelCounter_eval (F : ℕ) (positive : 0 < F) (t : Input) (i : ℕ)
    (fit : i ≤ t.length) :
    (levelCounter F).eval t i = (nextExponent F)^[i] t.length := by
  let m := levelCounter F
  let cap := m.capacity t.length
  have lg : cutoffExponent F + 1 ≤ 2^(Nat.clog 2 (cutoffExponent F+1)) :=
    Nat.le_pow_clog (by decide) _
  have cb : cutoffExponent F < cap :=
    lt_of_lt_of_le (Nat.lt_of_succ_le lg) (by
      change _ ≤ (t.length+2)^(reserve F+1)
      exact (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by unfold reserve; omega)))
  have len : t.length < cap := by
    change t.length < (t.length+2)^(reserve F+1)
    have h := Nat.pow_le_pow_right (show 0 < t.length+2 by omega)
      (show 1 ≤ reserve F+1 by omega)
    rw [pow_one] at h
    omega
  have pos : i < cap := fit.trans_lt len
  let hp := m.capacity_pos t.length
  let init : Fin 1 → Fin cap := fun _ => ⟨t.length,len⟩
  let tick := (radixStep F).run hp t i
  have step (r : Fin 1 → Fin cap) :
      (tick r 0).val = nextExponent F (r 0).val := by
    change ((2 % cap) * (((r 0).val / (cutoffExponent F % cap)) % cap)) % cap = _
    rw [Nat.mod_eq_of_lt (show 2 < cap by unfold cutoffExponent at cb; omega),Nat.mod_eq_of_lt cb]
    have each := (r 0).isLt
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt each)]
    exact Nat.mod_eq_of_lt (((nextExponent_le F _ positive).trans (Nat.div_le_self ..)).trans_lt each)
  have loop (j : ℕ) : ((tick^[j] init) 0).val = (nextExponent F)^[j] t.length := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,ih]
  have initialized : (Code.set 0 Expr.length : Code 1).run hp t i (fun _ => ⟨0,hp⟩) = init := by
    funext j
    have : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply Fin.ext
    change t.length % cap = t.length
    exact Nat.mod_eq_of_lt len
  unfold CounterMachine.eval
  change ((tick^[i % cap] ((Code.set 0 Expr.length : Code 1).run hp t i (fun _ => ⟨0,hp⟩))) 0).val = _
  rw [Nat.mod_eq_of_lt pos,initialized,loop]

private def floorLog : Query := .reindex ShorCRTBankQuery.maximalExponentQuery
  (ShorProductCandidateTape.smallConstant 2)

/-- Reads the level's logarithm from the original input size by
recomputation. The intermediate blank tape has logarithmic length
and is supplied by a length query. -/
@[no_expose] def levelExponentQuery (F : ℕ) : Query :=
  let blank := ShorWideCorrectionTape.blankLength floorLog
  .pullback (.counter (levelCounter F)) blank.lengthQuery blank.bitQuery

theorem levelExponentQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (levelExponentQuery F).eval t i = levelExponent F t.length i := by
  let blank := ShorWideCorrectionTape.blankLength floorLog
  have log : (blank.output t).length = t.length.log2 := by
    change ShorCRTBankQuery.maximalExponentQuery.eval t
      ((ShorProductCandidateTape.smallConstant 2).eval t 0) = _
    rw [ShorProductCandidateTape.smallConstant_eval _ _ _ (by decide),
      ShorCRTBankQuery.maximalExponentQuery_eval t 2 le_rfl large,Nat.log2_eq_log_two]
  change (levelCounter F).eval (blank.output t) i = _
  rw [levelCounter_eval F positive _ _ (by rw [log]; exact fit), log]
  rfl

theorem levelExponentQuery_workspace (F : ℕ) :
    ∃ C, ∀ n, (levelExponentQuery F).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(levelExponentQuery F).workspaceBits_le⟩

private def cutoffQuery (F : ℕ) : Query := .counter ⟨0,reserve F,.set 0 (.const (cutoffExponent F))⟩

private theorem cutoffQuery_eval (F : ℕ) (t : Input) (i : ℕ) :
    (cutoffQuery F).eval t i = cutoffExponent F := by
  change cutoffExponent F % (t.length+2)^(reserve F+1) = cutoffExponent F
  have h := Nat.le_pow_clog (by decide : 1 < 2) (cutoffExponent F+1)
  refine Nat.mod_eq_of_lt ((Nat.lt_of_succ_le h).trans_le ?_)
  exact (Nat.pow_le_pow_left (show 2 ≤ t.length+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by unfold reserve; omega))

@[no_expose] def radixDigitsQuery (F : ℕ) : Query :=
  .arithAt .div (levelExponentQuery F) (cutoffQuery F)

theorem radixDigitsQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (radixDigitsQuery F).eval t i = radixDigits F t.length i := by
  change (levelExponentQuery F).eval t i / (cutoffQuery F).eval t i = _
  rw [levelExponentQuery_eval F positive t large i fit,cutoffQuery_eval]
  rfl

/-- The column's physical radix is recomputed from its level. -/
@[no_expose] def radixQuery (F : ℕ) : Query :=
  .reindex ShorCountPrepRadix.twoPowAt (radixDigitsQuery F)

theorem radixQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (radixQuery F).eval t i = 2^(radixDigits F t.length i) := by
  change ShorCountPrepRadix.twoPowAt.eval t ((radixDigitsQuery F).eval t i) = _
  rw [radixDigitsQuery_eval F positive t large i fit]
  apply ShorCountPrepRadix.twoPowAt_eval
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.div_le_self ..).trans (levelExponent_le F _ _ positive))).trans
      (Nat.log2_self_le (by omega))).trans (by omega)

def childScaleQuery (F : ℕ) : Query := .arithAt .mul (radixQuery F) (radixQuery F)

theorem childScaleQuery_eval (F : ℕ) (positive : 0 < F) (t : Input)
    (large : 2 ≤ t.length) (i : ℕ) (fit : i ≤ t.length.log2) :
    (childScaleQuery F).eval t i = levelScale F t.length (i+1) := by
  change (radixQuery F).eval t i * (radixQuery F).eval t i = _
  rw [radixQuery_eval F positive t large i fit,levelScale,← pow_add]
  congr 1
  omega

theorem childScaleQuery_workspace (F : ℕ) :
    ∃ C, ∀ n, (childScaleQuery F).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(childScaleQuery F).workspaceBits_le⟩

end DepthReduction.Uniform.ShorCountScale
