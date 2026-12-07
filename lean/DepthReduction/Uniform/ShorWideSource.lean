module

public import DepthReduction.Uniform.ShorWideBatch

/-! # Requesting CRT residue bits from the original source tape

A single arithmetic kernel gets generated factor rows and the original
binary target modulus through a virtual tape. The request selects a
full product or a cofactor and carries the bounded row coefficient.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideArithmetic

open ShorUniform ShorArithmeticTape ShorPowerTape ShorTables ShorWideBatch
open DepthReduction.Exact.DyadicCatalysis DepthReduction.Exact.ShorModExp
open DepthReduction.Exact.CatalyticQFT

noncomputable abbrev sourceWords (src : Source) (i : Fin (src.crtBound+1)) : BitVec (src.crtBound+1) :=
  wordValue (fun j => candidateBits src.crtBound (i,j))

theorem operandTape_candidateTape (src : Source) :
    operandTape (sourceWords src) src.modulus = candidateTape src := by
  unfold operandTape candidateTape Source.modulusBits
  congr 1
  funext ij
  exact congrFun ((wordEquiv (src.crtBound+1)).apply_symm_apply
    (fun j => candidateBits src.crtBound (ij.1,j))) ij.2

theorem cofactorScales_fit (src : Source) : src.crtBound ≤ (candidateTape src).length := by
  rw [← operandTape_candidateTape, operandTape_length]
  omega

def sourceWideBit (kernel : ProductRemainderBits) : Query :=
  .pullback kernel.query candidateTapeTransducer.lengthQuery candidateTapeTransducer.bitQuery

private theorem sourceWideBit_eval (kernel : ProductRemainderBits) (src : Source)
    (deleted scale : ℕ) (negative : Bool) (bit : Fin (src.residueWidth+1))
    (pos : 0 < src.modulus.toNat) (validIndex : deleted ≤ src.crtBound+1)
    (validScale : scale ≤ (candidateTape src).length) :
    (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) deleted scale negative bit.val)).testBit 0 =
      (signedResidue (scale * ∏ i, selectedFactors (sourceWords src) deleted i)
        src.modulus.toNat negative).testBit bit.val := by
  change (kernel.query.eval (candidateTapeTransducer.output src.tape) _).testBit 0 = _
  rw [candidateTapeTransducer_output src, ← operandTape_candidateTape src]
  exact kernel.correct (sourceWords src) src.modulus deleted scale negative bit pos validIndex
    (by simpa only [operandTape_candidateTape] using validScale)

theorem sourceFullProductBit_eval (kernel : ProductRemainderBits) (src : Source)
    (scale : ℕ) (negative : Bool) (bit : Fin (src.residueWidth+1))
    (pos : 0 < src.modulus.toNat) (validScale : scale ≤ (candidateTape src).length) :
    (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) (src.crtBound+1) scale negative bit.val)).testBit 0 =
      (signedResidue (scale * ∏ i, oddBankModulus src.crtBound i)
        src.modulus.toNat negative).testBit bit.val := by
  rw [sourceWideBit_eval kernel src _ _ _ _ pos (by rfl) validScale,
    selectedProduct_all]
  simp only [sourceWords, candidateFactor_word, candidateFullProduct]

theorem sourceCofactorBit_eval (kernel : ProductRemainderBits) (src : Source)
    (i : Fin (oddBankSize src.crtBound)) (scale : ℕ) (bit : Fin (src.residueWidth+1))
    (pos : 0 < src.modulus.toNat) (validScale : scale ≤ (candidateTape src).length) :
    (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) (oddBankPrime src.crtBound i) scale false bit.val)).testBit 0 =
      ((scale * maskCRTWeight (oddBankModulus src.crtBound) i) %
        src.modulus.toNat).testBit bit.val := by
  have bankSize : 7 ≤ src.crtBound := by unfold Source.crtBound; omega
  have hprime := (oddBankPrime_properties bankSize i).1
  have primeLe : oddBankPrime src.crtBound i ≤ src.crtBound := by
    unfold oddBankPrime
    exact (Nat.mem_primesLE.mp (Finset.mem_erase.mp ((Fintype.equivFin _).symm i).property).2).1
  rw [sourceWideBit_eval kernel src _ _ _ _ pos (by omega) validScale]
  simp only [selectedFactors, sourceWords, candidateFactor_word, candidateOmittedProduct,
    signedResidue, Bool.false_and, Bool.false_eq_true, ite_false]

theorem sourceCorrectionTableBit_eval (kernel : ProductRemainderBits) (src : Source)
    (rowBits : ℕ) (u : Fin (2^rowBits)) (bit : Fin src.residueWidth)
    (pos : 0 < src.modulus.toNat) (validScale : u.val ≤ (candidateTape src).length) :
    (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) (src.crtBound+1) u.val true bit.val)).testBit 0 =
      ShorCorrection.correctionTable rowBits src.residueWidth (∏ i, oddBankModulus src.crtBound i)
        src.modulus.toNat (u,bit) := by
  have word := sourceFullProductBit_eval kernel src u.val true bit.castSucc pos validScale
  simp only [Fin.val_castSucc] at word
  rw [word, signedResidue_negative _ _ pos]
  simp only [ShorCorrection.correctionTable, Nat.cast_mul, neg_mul]

/-- All rows of the checked high-word correction fit the coefficient
range of the one operand tape. -/
theorem sourceCorrectionScales_fit (src : Source) :
    2^(Nat.clog 2 (oddBankSize src.crtBound+1)+1) ≤ (candidateTape src).length := by
  let K := src.crtBound
  let s := oddBankSize K
  let c := Nat.clog 2 (s+1)
  have sBound : s ≤ K+1 := oddBankSize_bound K
  have low : 8 ≤ K := by unfold K Source.crtBound; omega
  have power : 2^c ≤ 2*(s+2) := by
    by_cases hz : s = 0
    · simp [c,hz]
    · have top : 1 < s+1 := by omega
      have cp : 0 < c := Nat.clog_pos (by decide) top
      have h := Nat.pow_pred_clog_lt_self 2 top
      change 2^(c-1) < s+1 at h
      rw [show c = c-1+1 by omega, pow_succ]
      omega
  change 2^(c+1) ≤ (candidateTape src).length
  rw [pow_succ, ← operandTape_candidateTape, operandTape_length]
  change 2^c*2 ≤ (K+1)+(K+1)+3+(K+1)*(K+1)+2*(src.residueWidth+1)
  have many := Nat.mul_le_mul_right 2 power
  have square : 4*(K+3) ≤ (K+1)*(K+1) := by
    nlinarith [Nat.mul_le_mul_right K low]
  omega

def sourceCorrectionTable (kernel : ProductRemainderBits) (src : Source)
    (b : ℕ) (index : Fin (2^b) × Fin src.residueWidth) : Bool :=
  (sourceCorrectionSelector kernel.query |>.eval src.tape
    (correctionPosition (src.residueWidth+1) index.1.val index.2.val)).testBit 0

theorem sourceCorrectionTable_eq (kernel : ProductRemainderBits) (src : Source)
    (pos : 0 < src.modulus.toNat) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    sourceCorrectionTable kernel src b =
      ShorCorrection.correctionTable b src.residueWidth (∏ i, oddBankModulus src.crtBound i)
        src.modulus.toNat := by
  dsimp only
  funext index
  have fits := index.1.isLt.le.trans (sourceCorrectionScales_fit src)
  have read := sourceCorrectionSelector_eval kernel.query src (sourceWords src) src.modulus
    (operandTape_candidateTape src).symm index.1.val index.2.castSucc fits
  simp only [Fin.val_castSucc] at read
  unfold sourceCorrectionTable
  rw [read]
  have bit := sourceCorrectionTableBit_eval kernel src _ index.1 index.2 pos fits
  change (kernel.query.eval (candidateTapeTransducer.output src.tape) _).testBit 0 = _ at bit
  rw [candidateTapeTransducer_output] at bit
  exact bit

/-- The existing reconstruction lookup gets the exact signed row when
its binary table is populated by the source-driven bit query. -/
theorem sourceCorrectionLookup_eval (kernel : ProductRemainderBits) (src : Source) (d : ℕ)
    (pos : 0 < src.modulus.toNat) :
    let b := Nat.clog 2 (oddBankSize src.crtBound+1)+1
    let product := ∏ i, oddBankModulus src.crtBound i
    let tape := ShorTableOutput.wordTape (2^b) 1 src.residueWidth
      (sourceCorrectionTable kernel src b) []
    ∀ (x : Fin (b+d) → Bool) (j : Fin src.residueWidth),
      (ShorTableOutput.wordBitQuery.eval tape
        (packedPosition tape (ShorCorrection.correctionCount b d x) j.val)).testBit 0 =
        ShorCorrection.correctionBit b d src.residueWidth product src.modulus.toNat x j := by
  dsimp only
  rw [sourceCorrectionTable_eq kernel src pos]
  intro x j
  rfl

/-- The arithmetic answer at the coefficient selected by the checked
occurrence count gives the existing wide reconstruction arm bit. -/
theorem sourceReconstructionArmBit_eval (kernel : ProductRemainderBits) (src : Source)
    (b h D : ℕ) (x : Fin (oddBankSize src.crtBound) × Fin b → Bool)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin src.residueWidth)
    (pos : 0 < src.modulus.toNat) :
    let q := oddBankModulus src.crtBound
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let inv := inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i)
    let u := coefficient (q i) inv (armCount q x i)
    (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) (oddBankPrime src.crtBound i) u false bit.val)).testBit 0 =
      reconstructionArmBits q pair b h src.residueWidth D src.modulus.toNat x (i,.inr bit) := by
  let q := oddBankModulus src.crtBound
  have low : 7 ≤ src.crtBound := by unfold Source.crtBound; omega
  let pair := oddBankModulus_coprime low
  let inv := inverseResidue (q i) (maskCRTWeight q i) (maskCRTWeight_coprime q pair i)
  let u := coefficient (q i) inv (armCount q x i)
  have qpos : 0 < q i := Nat.pow_pos (oddBankPrime_properties low i).1.pos
  have bound : u ≤ (candidateTape src).length :=
    ((Nat.mod_lt _ qpos).le.trans (oddBankPrime_properties low i).2.2).trans
      (cofactorScales_fit src)
  change (sourceWideBit kernel |>.eval src.tape
      (requestPosition (candidateTape src) (oddBankPrime src.crtBound i) u false bit.val)).testBit 0 = _
  have word := sourceCofactorBit_eval kernel src i u bit.castSucc pos bound
  simp only [Fin.val_castSucc] at word
  rw [word]
  unfold u inv
  rw [coefficient_eq_maskCRTTable _ _ _ _ qpos, armCount_modEq q x i]
  rfl

theorem sourceWideBit_workspace (kernel : ProductRemainderBits) :
    ∃ C : ℕ, ∀ n, (sourceWideBit kernel).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (sourceWideBit kernel).workspaceBits_le⟩

end DepthReduction.Uniform.ShorWideArithmetic
