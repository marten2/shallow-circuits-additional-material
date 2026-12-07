module

public import DepthReduction.Uniform.ShorReconstructionSource
public import DepthReduction.Uniform.ShorResidueSiteDimensions

/-! # The short binary addresses of the source-derived CRT arm tables -/

@[expose] public section

namespace DepthReduction.Uniform.ShorRawCRTArm

open ShorUniform ShorReconstructionSource ShorResidueSource ShorCRTBankRank
open Exact.ShorModExp Exact.DyadicCatalysis

abbrev addressWidth (src : Source) := Nat.clog 2 (src.crtBound+1)

theorem addressWidth_le (src : Source) : addressWidth src ≤ lookupColumns src :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := src.crtBound+1)).le

theorem addressRows_bound (src : Source) : 2^addressWidth src ≤ 2*(src.crtBound+1) := by
  have large : 1 < src.crtBound+1 := by unfold Source.crtBound; omega
  have pos : 0 < addressWidth src := Nat.clog_pos (by decide) large
  have p := Nat.pow_pred_clog_lt_self 2 large
  have eq : 2^addressWidth src = 2^(addressWidth src-1)*2 := by
    rw [← pow_succ,show addressWidth src-1+1 = addressWidth src by omega]
  rw [eq]
  change 2^(addressWidth src-1) < src.crtBound+1 at p
  omega

theorem address_request_fit (src : Source) (v : Fin (2^addressWidth src)) :
    v.val < (src.tape.length+2)^2 := by
  have t := src.tape_length
  have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
  exact v.isLt.trans_le ((addressRows_bound src).trans (show 2*(src.crtBound+1) ≤ _ by nlinarith))

noncomputable def lowBank (src : Source) (x : Fin src.exponentWidth → Bool) :
    Fin (oddBankSize src.crtBound) × Fin (addressWidth src) → Bool :=
  fun p => residueBankBit src x ((sortedPermutation src.crtBound).symm p.1,Fin.castLE (addressWidth_le src) p.2)

theorem lowBank_eq (src : Source) (x : Fin src.exponentWidth → Bool) :
    lowBank src x = selectedResidueBits src.factor (oddBankModulus src.crtBound) (addressWidth src) x := by
  funext p
  exact residueBankBit_canonical src x _ (addressWidth_le src) p.1 p.2

private theorem residueWord (n a : ℕ) (h : a < 2^n) :
    (wordValue (fun i : Fin n => a.testBit i.val)).toNat = a := by
  have eq : wordValue (fun i : Fin n => a.testBit i.val) = BitVec.ofNat n a := by
    apply (wordEquiv n).injective
    simp only [wordValue,Equiv.apply_symm_apply]
    funext j
    change a.testBit j.val = (BitVec.ofNat n a).getLsbD j.val
    rw [BitVec.getLsbD_ofNat]
    simp [j.isLt]
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

/-- The actual numbered residue wires supply a short binary table address.
No count or high-bit data are needed from the exponent tape. -/
theorem lowBank_word (src : Source) (x : Fin src.exponentWidth → Bool)
    (i : Fin (oddBankSize src.crtBound)) :
    (wordValue (fun j => lowBank src x (i,j))).toNat =
      selectedProduct src.factor x % oddBankModulus src.crtBound i := by
  rw [lowBank_eq]
  simp only [selectedResidueBits]
  apply residueWord
  have q := oddBankPrime_properties (show 7 ≤ src.crtBound by unfold Source.crtBound; omega) i
  have pos : 0 < oddBankModulus src.crtBound i := Nat.pow_pos q.1.pos
  exact (Nat.mod_lt _ pos).trans_le (q.2.2.trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

theorem roundedArmBit_bank (src : Source) (x : Fin src.exponentWidth → Bool) (h : ℕ)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin h) (fit : bit.val < (src.tape.length+2)^2) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    (roundedArmBit.eval src.tape (armPosition src.tape i.val (selectedProduct src.factor x % q j) bit.val)).testBit 0 =
      reconstructionArmBits q pair (addressWidth src) h src.residueWidth D src.modulus.toNat
        (lowBank src x) (j,.inl bit) := by
  have small : (wordValue (fun k => lowBank src x (sortedPermutation src.crtBound i,k))).toNat <
      (src.tape.length+2)^2 :=
    address_request_fit src ⟨_,(wordValue _).isLt⟩
  have c := roundedArmBit_value src _ h (lowBank src x) i bit small fit
  dsimp only at c ⊢
  rwa [lowBank_word] at c

theorem wideArmBit_bank (src : Source) (x : Fin src.exponentWidth → Bool) (h : ℕ)
    (i : Fin (oddBankSize src.crtBound)) (bit : Fin src.residueWidth) (positive : 0 < src.modulus.toNat) :
    let q := oddBankModulus src.crtBound
    let j := sortedPermutation src.crtBound i
    let pair := oddBankModulus_coprime (K := src.crtBound) (by unfold Source.crtBound; omega)
    let D := 2^(Nat.clog 2 (oddBankSize src.crtBound+1)+2)
    (wideArmBit.eval src.tape (armPosition src.tape i.val (selectedProduct src.factor x % q j) bit.val)).testBit 0 =
      reconstructionArmBits q pair (addressWidth src) h src.residueWidth D src.modulus.toNat
        (lowBank src x) (j,.inr bit) := by
  have small : (wordValue (fun k => lowBank src x (sortedPermutation src.crtBound i,k))).toNat <
      (src.tape.length+2)^2 :=
    address_request_fit src ⟨_,(wordValue _).isLt⟩
  have c := wideArmBit_value src _ h (lowBank src x) i bit small positive
  dsimp only at c ⊢
  rwa [lowBank_word] at c

end DepthReduction.Uniform.ShorRawCRTArm
