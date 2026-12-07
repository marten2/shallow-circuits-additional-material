module

public import DepthReduction.Uniform.ShorProductResidues

/-! # Bit addresses for short product residues

The original residue request is the major index. The low index
selects a bit of the residue after the same factor scan finishes.
Both indices together fit the original counter capacity.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductResidueBits

open ShorProductResidues ShorArithmeticTape ShorUniform ShorWideArithmetic
open DepthReduction.Exact.ShorModExp DepthReduction.Exact.CatalyticQFT

def bitPosition (t : Input) (request bit : ℕ) : ℕ := request*(t.length+2)+bit

theorem bitPosition_lt (t : Input) (request bit : ℕ)
    (requestFit : request < (t.length+2)^4) (bitFit : bit < t.length+2) :
    bitPosition t request bit < (t.length+2)^5 := by
  calc
    bitPosition t request bit < (request+1)*(t.length+2) := by
      unfold bitPosition
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left bitFit _
    _ ≤ (t.length+2)^4*(t.length+2) := Nat.mul_le_mul_right _ requestFit
    _ = _ := (pow_succ _ _).symm

def bitStride : Expr 9 := .arith .add .length (.const 2)

def innerPosition : Expr 9 := .arith .div .position bitStride

def bitOffset : Expr 9 := .arith .mod .position bitStride

def shiftResidue : Code 9 := .set 0 (.arith .div (.reg 0) (.const 2))

def productResidueBit : Query :=
  .counter ⟨8,4,.seq (redirectCode innerPosition factorScan)
    (.seq (.set 0 (.reg 6)) (.repeat bitOffset shiftResidue))⟩

private theorem shiftResidue_eval {c : ℕ} (t : Input) (pos k : ℕ)
    (positive : 0 < c) (two : 2 < c) (s : Fin 9 → Fin c) :
    (((shiftResidue.run positive t pos)^[k] s) 0).val = (s 0).val >>> k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let u := (shiftResidue.run positive t pos)^[k] s
    change ((u 0).val/(2%c))%c = (s 0).val >>> (k+1)
    rw [Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (u 0).isLt),
      show (u 0).val = _ from ih, Nat.shiftRight_succ]

theorem productResidueBit_eval (t : Input) (deleted q bit : ℕ)
    (deletedFit : deleted ≤ t.length) (qFit : q ≤ auxiliaryBound t) (bitFit : bit < t.length+2) :
    (productResidueBit.eval t (bitPosition t (productResiduePosition t deleted q) bit)).testBit 0 =
      (productResidue.eval t (productResiduePosition t deleted q)).testBit bit := by
  let a := t.length+2
  let cap := a^5
  let req := productResiduePosition t deleted q
  let pos := bitPosition t req bit
  have reqFit : req < a^4 := productResiduePosition_lt t deleted q deletedFit qFit
  have two : 2 ≤ a := by dsimp [a]; omega
  have aFit : a < cap := by simpa only [pow_one] using
    (Nat.pow_lt_pow_right (by omega : 1 < a) (by decide : 1 < 5))
  have posFit : pos < cap := bitPosition_lt t req bit reqFit bitFit
  have small : t.length < cap := by dsimp [a] at aFit; omega
  have hp : 0 < cap := by omega
  have divEq : pos/a = req := by
    change (req*a+bit)/a = _
    rw [Nat.mul_comm req, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bitFit, Nat.add_zero]
  have modEq : pos%a = bit := by
    change (req*a+bit)%a = _
    rw [Nat.mul_comm req, Nat.mul_add_mod, Nat.mod_eq_of_lt bitFit]
  have stride (s : Fin 9 → Fin cap) : (bitStride.eval hp t pos s).val = a := by
    change ((t.length%cap)+(2%cap))%cap = _
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show 2 < cap by omega)]
    exact Nat.mod_eq_of_lt aFit
  have inner (s : Fin 9 → Fin cap) : (innerPosition.eval hp t pos s).val = req%cap := by
    change ((pos%cap)/(bitStride.eval hp t pos s).val)%cap = _
    rw [stride, Nat.mod_eq_of_lt posFit, divEq]
  have offset (s : Fin 9 → Fin cap) : (bitOffset.eval hp t pos s).val = bit := by
    change ((pos%cap)%(bitStride.eval hp t pos s).val)%cap = _
    rw [stride, Nat.mod_eq_of_lt posFit, modEq, Nat.mod_eq_of_lt (bitFit.trans aFit)]
  let z : Fin 9 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (redirectCode innerPosition factorScan).run hp t pos z
  let d := (.set 0 (.reg 6) : Code 9).run hp t pos u
  have copy : (d 0).val = productResidue.eval t req := by
    change (u 6).val = (factorScan.run hp t req z 6).val
    rw [show u = factorScan.run hp t req z from redirectCode_run _ _ _ _ _ _ _ inner]
  change (((shiftResidue.run hp t pos)^[((bitOffset.eval hp t pos d).val)] d) 0).val.testBit 0 =
    (productResidue.eval t req).testBit bit
  rw [offset, shiftResidue_eval t pos bit hp (by omega), copy, Nat.testBit_shiftRight, Nat.add_zero]

def sourceProductResidueBit : Query :=
  .pullback productResidueBit candidateTapeTransducer.lengthQuery candidateTapeTransducer.bitQuery

theorem sourceProductResidueBit_eval (src : Source) (deleted q bit : ℕ)
    (deletedFit : deleted ≤ (candidateTape src).length)
    (qFit : q ≤ auxiliaryBound (candidateTape src)) (bitFit : bit < (candidateTape src).length+2) :
    let t := candidateTape src
    (sourceProductResidueBit.eval src.tape (bitPosition t (productResiduePosition t deleted q) bit)).testBit 0 =
      (sourceProductResidue.eval src.tape (productResiduePosition t deleted q)).testBit bit := by
  change (productResidueBit.eval (candidateTapeTransducer.output src.tape) _).testBit 0 =
    (productResidue.eval (candidateTapeTransducer.output src.tape) _).testBit bit
  rw [candidateTapeTransducer_output]
  exact productResidueBit_eval _ deleted q bit deletedFit qFit bitFit

theorem sourceFullProductResidueBit_eval (src : Source) (q bit : ℕ) (qpos : 0 < q)
    (qFit : q ≤ auxiliaryBound (candidateTape src)) (bitFit : bit < (candidateTape src).length+2) :
    let t := candidateTape src
    (sourceProductResidueBit.eval src.tape
      (bitPosition t (productResiduePosition t (src.crtBound+1) q) bit)).testBit 0 =
      ((∏ i, oddBankModulus src.crtBound i)%q).testBit bit := by
  have len : src.crtBound+1 ≤ (candidateTape src).length := by
    rw [← operandTape_candidateTape, operandTape_length]
    omega
  dsimp only
  rw [sourceProductResidueBit_eval src _ _ _ len qFit bitFit, sourceFullProductResidue_eval src q qpos qFit]

theorem sourceCofactorResidueBit_eval (src : Source)
    (i : Fin (oddBankSize src.crtBound)) (q bit : ℕ) (qpos : 0 < q)
    (qFit : q ≤ auxiliaryBound (candidateTape src)) (bitFit : bit < (candidateTape src).length+2) :
    let t := candidateTape src
    (sourceProductResidueBit.eval src.tape
      (bitPosition t (productResiduePosition t (oddBankPrime src.crtBound i) q) bit)).testBit 0 =
      (maskCRTWeight (oddBankModulus src.crtBound) i%q).testBit bit := by
  have primeLe : oddBankPrime src.crtBound i ≤ src.crtBound := by
    unfold oddBankPrime
    exact (Nat.mem_primesLE.mp (Finset.mem_erase.mp ((Fintype.equivFin _).symm i).property).2).1
  have len : oddBankPrime src.crtBound i ≤ (candidateTape src).length := by
    rw [← operandTape_candidateTape, operandTape_length]
    omega
  dsimp only
  rw [sourceProductResidueBit_eval src _ _ _ len qFit bitFit,
    sourceCofactorResidue_eval src i q qpos qFit]

theorem productResidueBits_workspace (n : ℕ) :
    productResidueBit.workspaceBits n ≤ productResidueBit.workWords*productResidueBit.workDegree*Nat.clog 2 (n+2) ∧
      sourceProductResidueBit.workspaceBits n ≤
        sourceProductResidueBit.workWords*sourceProductResidueBit.workDegree*Nat.clog 2 (n+2) :=
  ⟨productResidueBit.workspaceBits_le n,sourceProductResidueBit.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorProductResidueBits
