module

public import DepthReduction.Uniform.ShorProductResidueRange

/-! # Observing the scaled dividend in a short CRT coordinate

The operand tape and omitting index select the same product as the
wide arithmetic request. The counter multiplies its short residue
by the bounded scale without constructing the dividend.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCoefficientObservation

open ShorProductResidues ShorProductResidueBits ShorArithmeticTape ShorWideArithmetic
open ShorProductResidueRange ShorWideBatch ShorPowerTape

def scaledPosition (t : Input) (deleted q scale : ℕ) : ℕ :=
  bitPosition t (productResiduePosition t deleted q) scale

def requestedModulus : Expr 9 := .arith .mod innerPosition requestBase

def scaledProductResidue : Query :=
  .counter ⟨8,4,.seq (redirectCode innerPosition factorScan)
    (.set 0 (.arith .mod (.arith .mul (.arith .mod bitOffset requestedModulus) (.reg 6))
      requestedModulus))⟩

/-- The bounded multiplier occupies the low request field, with no
change to the residue scanner's counter capacity. -/
theorem scaledProductResidue_eval (t : Input) (deleted q scale : ℕ)
    (deletedFit : deleted ≤ t.length) (qpos : 0 < q) (qFit : q ≤ auxiliaryBound t)
    (scaleFit : scale < t.length+2)
    (residueFit : productResidue.eval t (productResiduePosition t deleted q) < q) :
    scaledProductResidue.eval t (scaledPosition t deleted q scale) =
      scale*productResidue.eval t (productResiduePosition t deleted q)%q := by
  let a := t.length+2
  let cap := a^5
  let req := productResiduePosition t deleted q
  let pos := scaledPosition t deleted q scale
  have reqFit : req < a^4 := productResiduePosition_lt t deleted q deletedFit qFit
  have two : 2 ≤ a := by dsimp [a]; omega
  have powFit (n : ℕ) (lt : n < 5) : a^n < cap := Nat.pow_lt_pow_right (by omega) lt
  have aFit : a < cap := by simpa only [pow_one] using powFit 1 (by decide)
  have reqCap : req < cap := reqFit.trans (powFit 4 (by decide))
  have posFit : pos < cap := bitPosition_lt t req scale reqFit scaleFit
  have small : t.length < cap := by dsimp [a] at aFit; omega
  have h : 0 < cap := by omega
  have a2 : 4 ≤ a^2 := Nat.pow_le_pow_left two 2
  have a2cap : a^2 < cap := powFit 2 (by decide)
  have a2Next : a^2+1 < cap := calc
    _ ≤ a^2*2 := by omega
    _ ≤ a^2*a := Nat.mul_le_mul_left _ two
    _ = a^3 := (pow_succ _ _).symm
    _ < cap := powFit 3 (by decide)
  have qFit' : q ≤ a^2 := qFit
  have qCap : q < cap := qFit'.trans_lt a2cap
  have divEq : pos/a = req := by
    change (req*a+scale)/a = _
    rw [Nat.mul_comm req, Nat.mul_add_div (by omega), Nat.div_eq_of_lt scaleFit, Nat.add_zero]
  have modEq : pos%a = scale := by
    change (req*a+scale)%a = _
    rw [Nat.mul_comm req, Nat.mul_add_mod, Nat.mod_eq_of_lt scaleFit]
  have stride (s : Fin 9 → Fin cap) : (bitStride.eval h t pos s).val = a := by
    change ((t.length%cap)+(2%cap))%cap = _
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show 2 < cap by omega)]
    exact Nat.mod_eq_of_lt aFit
  have inner (s : Fin 9 → Fin cap) : (innerPosition.eval h t pos s).val = req%cap := by
    change ((pos%cap)/(bitStride.eval h t pos s).val)%cap = _
    rw [stride, Nat.mod_eq_of_lt posFit, divEq]
  have offset (s : Fin 9 → Fin cap) : (bitOffset.eval h t pos s).val = scale := by
    change ((pos%cap)%(bitStride.eval h t pos s).val)%cap = _
    rw [stride, Nat.mod_eq_of_lt posFit, modEq, Nat.mod_eq_of_lt (scaleFit.trans aFit)]
  have base (s : Fin 9 → Fin cap) : (requestBase.eval h t pos s).val = a^2+1 := by
    change (((((t.length%cap+2%cap)%cap)*((t.length%cap+2%cap)%cap))%cap)+(1%cap))%cap = _
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show 2 < cap by omega),
      Nat.mod_eq_of_lt aFit, Nat.mod_eq_of_lt (show 1 < cap by omega), ← pow_two,
      Nat.mod_eq_of_lt a2cap, Nat.mod_eq_of_lt a2Next]
  have modulus (s : Fin 9 → Fin cap) : (requestedModulus.eval h t pos s).val = q := by
    have qEq : req%(a^2+1) = q := by
      change (deleted*(a^2+1)+q)%(a^2+1) = q
      rw [Nat.mul_comm deleted, Nat.mul_add_mod, Nat.mod_eq_of_lt (show q < a^2+1 by omega)]
    change (((innerPosition.eval h t pos s).val)%(requestBase.eval h t pos s).val)%cap = _
    rw [inner, base, Nat.mod_eq_of_lt reqCap, qEq, Nat.mod_eq_of_lt qCap]
  let z : Fin 9 → Fin cap := fun _ => ⟨0,h⟩
  let s := (redirectCode innerPosition factorScan).run h t pos z
  let residue := productResidue.eval t req
  have value : (s 6).val = residue := by
    change (s 6).val = (factorScan.run h t req z 6).val
    rw [show s = factorScan.run h t req z from redirectCode_run _ _ _ _ _ _ _ inner]
  have productFit : scale%q*residue < cap := calc
    _ < q*q := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ qpos) residueFit.le qpos
    _ ≤ a^2*a^2 := Nat.mul_le_mul qFit' qFit'
    _ = a^4 := by ring
    _ < cap := powFit 4 (by decide)
  have remainderFit : (scale%q*residue)%q < cap := (Nat.mod_lt _ qpos).trans qCap
  change ((((((bitOffset.eval h t pos s).val%(requestedModulus.eval h t pos s).val)%cap)*
    (s 6).val)%cap)%(requestedModulus.eval h t pos s).val)%cap = _
  rw [offset,modulus,value,Nat.mod_eq_of_lt ((Nat.mod_lt scale qpos).trans qCap),
    Nat.mod_eq_of_lt productFit,Nat.mod_eq_of_lt remainderFit]
  conv_rhs => rw [Nat.mul_mod]
  rw [Nat.mod_eq_of_lt residueFit]

theorem scaledOperandResidue_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (deleted q scale : ℕ) (valid : deleted ≤ r) (qpos : 0 < q)
    (qFit : q ≤ auxiliaryBound (operandTape factors divisor))
    (scaleFit : scale < (operandTape factors divisor).length+2) :
    let t := operandTape factors divisor
    scaledProductResidue.eval t (scaledPosition t deleted q scale) =
      (scale*∏ i, selectedFactors factors deleted i)%q := by
  dsimp only
  have del : deleted ≤ (operandTape factors divisor).length := by
    rw [operandTape_length]
    omega
  have residue := productResidue_operand factors divisor deleted q valid qpos qFit
  dsimp only at residue
  rw [scaledProductResidue_eval _ _ _ _ del qpos qFit scaleFit
      (residue.trans_lt (Nat.mod_lt _ qpos)), residue]
  exact Nat.ModEq.rfl.mul (Nat.mod_modEq _ _)

def expandedScaledProductResidue : Query :=
  .pullback scaledProductResidue expandedOperands.lengthQuery expandedOperands.bitQuery

def expandedScaledPosition (t : Input) (deleted q scale : ℕ) : ℕ :=
  scaledPosition (expandedOperands.output t) deleted q scale

set_option maxHeartbeats 500000 in
/-- The ordinary operand tape suffices to observe the scaled dividend at
every auxiliary modulus covered by the checked zero padding. -/
theorem expandedScaledProductResidue_eval {r w b : ℕ} (factors : Fin r → BitVec w)
    (divisor : BitVec b) (deleted q scale : ℕ) (valid : deleted ≤ r) (qpos : 0 < q)
    (qFit : q ≤ (gridSize (operandTape factors divisor))^2)
    (scaleFit : scale ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    expandedScaledProductResidue.eval t (expandedScaledPosition t deleted q scale) =
      (scale*∏ i, selectedFactors factors deleted i)%q := by
  let t := operandTape factors divisor
  let pad := expandedOperands.output t
  let bits : Fin r × Fin w → Bool := fun ij => (factors ij.1).getLsbD ij.2.val
  let tail := CircuitCode.putNat b ++ List.ofFn (fun j : Fin b => divisor.getLsbD j.val)
  have padded : pad = factorTape bits (tail ++ List.replicate (gridSize t) false) :=
    expandedOperands_output bits tail
  have lg : pad.length = t.length+gridSize t := by
    rw [padded, factorTape_length, show t.length = r+w+2+r*w+tail.length from factorTape_length bits tail]
    simp only [List.length_append,List.length_replicate]
    omega
  have del : deleted ≤ pad.length := by
    have sz := operandTape_length factors divisor
    change t.length = _ at sz
    omega
  have scaleBound : scale < pad.length+2 := by
    change scale ≤ t.length at scaleFit
    omega
  have fit : q ≤ auxiliaryBound pad :=
    qFit.trans (Nat.pow_le_pow_left (show gridSize t ≤ pad.length+2 by omega) _)
  have res := expandedProductResidue_eval factors divisor deleted q valid qpos qFit
  change productResidue.eval pad (productResiduePosition pad deleted q) = _ at res
  change scaledProductResidue.eval pad (scaledPosition pad deleted q scale) = _
  rw [scaledProductResidue_eval _ _ _ _ del qpos fit scaleBound
    (res.trans_lt (Nat.mod_lt _ qpos)), res]
  exact Nat.ModEq.rfl.mul (Nat.mod_modEq _ _)

theorem expandedScaledProductResidue_workspace :
    ∃ C : ℕ, ∀ n, expandedScaledProductResidue.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, expandedScaledProductResidue.workspaceBits_le⟩


end DepthReduction.Uniform.ShorProductCoefficientObservation
