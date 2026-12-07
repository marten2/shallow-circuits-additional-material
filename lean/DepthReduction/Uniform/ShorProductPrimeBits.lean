module

public import DepthReduction.Uniform.ShorProductPrimeQuery

/-! # Bit requests for the short CRT primes

The selector locates the requested eligible prime and shifts that
short value in its register. This lets a downstream factor matrix
recompute its rows bitwise from the compact prime-pool header.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductPrimeBits

open ShorProductPrimePool ShorProductPrimeQuery ShorCRTBankRank ShorArithmeticTape

def maskRadix : Expr 3 := .length

def primeOrdinal : Expr 3 := .arith .div .position maskRadix

def primeBitIndex : Expr 3 := .arith .mod .position maskRadix

def primeShift : Code 3 := .set 0 (.arith .div (.reg 0) (.const 2))

def primeBitOuter : Query :=
  .counter ⟨2,1,.seq (redirectCode primeOrdinal maskScan) (.repeat primeBitIndex primeShift)⟩

private theorem shiftRepeat {cap : ℕ} (h : 0 < cap) (two : 2 < cap)
    (t : Input) (pos steps : ℕ) (u : Fin 3 → Fin cap) :
    ((primeShift.run h t pos)^[steps] u 0).val = (u 0).val >>> steps := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply']
    let a := (primeShift.run h t pos)^[steps] u
    change (((a 0).val / (2%cap))%cap) = _
    rw [Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (a 0).isLt)]
    rw [show (a 0).val = _ from ih, Nat.shiftRight_succ]

theorem primeBitOuter_eval (t : Input) (i j : ℕ) (iFit : i ≤ t.length) (jFit : j < t.length) :
    (primeBitOuter.eval t (i*(t.length)+j)).testBit 0 = (selectOuter.eval t i).testBit j := by
  let cap := (t.length+2)^2
  let key := i*(t.length)+j
  have space : t.length+2 < cap := by dsimp [cap]; nlinarith
  have two : 2 < cap := by omega
  let pos : 0 < cap := by omega
  have fit : key < cap := calc
    _ < (i+1)*(t.length) := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left jFit _
    _ ≤ (t.length+1)*t.length := Nat.mul_le_mul_right _ (by omega)
    _ < cap := by dsimp [cap]; nlinarith
  have divEq : key/(t.length) = i := by
    dsimp [key]
    rw [Nat.mul_comm i _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt jFit, Nat.add_zero]
  have modEq : key%(t.length) = j := by
    dsimp [key]
    rw [Nat.mul_comm i _, Nat.mul_add_mod, Nat.mod_eq_of_lt jFit]
  have row (u : Fin 3 → Fin cap) : (primeOrdinal.eval pos t key u).val = i %cap := by
    simp [primeOrdinal, maskRadix, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (show t.length < cap by omega),
      Nat.mod_eq_of_lt (show 1 < cap by omega), divEq]
  have column (u : Fin 3 → Fin cap) : (primeBitIndex.eval pos t key u).val = j := by
    simp [primeBitIndex, maskRadix, Expr.eval, Arith.eval, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (show t.length < cap by omega),
      Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show j < cap by omega), modEq]
  let z : Fin 3 → Fin cap := fun _ => ⟨0,pos⟩
  let u := (redirectCode primeOrdinal maskScan).run pos t key z
  have selected : (u 0).val = selectOuter.eval t i := by
    change ((redirectCode primeOrdinal maskScan).run pos t key z 0).val = _
    rw [redirectCode_run _ _ pos t key i z row]
    rfl
  change (((primeShift.run pos t key)^[(primeBitIndex.eval pos t key u).val] u) 0).val.testBit 0 = _
  rw [column,shiftRepeat pos two,selected,Nat.testBit_shiftRight,Nat.add_zero]

def auxiliaryPrimeBits : Query := .pullback
  (.pullback primeBitOuter maskLength tailMaskQuery) poolPadding.lengthQuery poolPadding.bitQuery

theorem auxiliaryPrimeBits_eval (lower count : ℕ) (i : Fin count) (j : ℕ)
    (fits : j ≤ primePoolBound lower count) :
    (auxiliaryPrimeBits.eval (poolHeader lower count)
      (i.val*(primePoolBound lower count+1)+j)).testBit 0 = (auxiliaryPrime lower count i).testBit j := by
  let t := tailMask (poolTape lower count)
  change (primeBitOuter.eval (tailMask (poolPadding.output (poolHeader lower count))) _).testBit 0 = _
  rw [poolPadding_output]
  have length : t.length = primePoolBound lower count+1 := by
    change maskLength.eval (poolTape lower count) 0 = _
    rw [maskLength_eval,poolTape_length]
  have index : i.val ≤ t.length := by
    rw [length]
    have limit : count ≤ primePoolBound lower count := by
      unfold primePoolBound
      nlinarith [Nat.le_mul_self (lower+count+2)]
    omega
  have place : i.val*(primePoolBound lower count+1)+j = i.val*t.length+j := by rw [length]
  change (primeBitOuter.eval t _).testBit 0 = _
  rw [place,primeBitOuter_eval _ _ _ index (by omega)]
  exact congrArg (fun n => n.testBit j) (auxiliaryPrimeQuery_eval lower count i)

theorem auxiliaryPrimeBits_workspace :
    ∃ C : ℕ, ∀ n, auxiliaryPrimeBits.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, auxiliaryPrimeBits.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductPrimeBits
