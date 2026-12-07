module

public import DepthReduction.Uniform.ShorProductPrimeBits
public import DepthReduction.Uniform.ShorProductResidueBits

/-! # Virtual factor rows of the auxiliary CRT basis

The compact two-field prime pool header generates an exact factor
tape. The small-modulus product query can scan that tape while
omitting the selected prime, computing the cofactor residue needed
for normalized CRT comparison.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductBasisTape

open CircuitCode SerializedScan ShorArithmeticTape ShorPowerTape
open ShorWideArithmetic ShorProductPrimePool ShorProductPrimeQuery ShorProductPrimeBits
open ShorProductResidues ShorProductResidueBits

def basisWidth (lower count : ℕ) : ℕ := primePoolBound lower count+1

def basisWords (lower count : ℕ) (i : Fin count) : BitVec (basisWidth lower count) :=
  BitVec.ofNat _ (auxiliaryPrime lower count i)

theorem basisWords_toNat (lower count : ℕ) (i : Fin count) :
    (basisWords lower count i).toNat = auxiliaryPrime lower count i := by
  have fits := (auxiliaryPrime_bounds lower count i).2.1
  have large : primePoolBound lower count < 2^(basisWidth lower count) := by
    exact (Nat.lt_two_pow_self (n := primePoolBound lower count)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  simp only [basisWords,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits.trans_lt large)]

def scanPoolCount : Code 3 := .seq (unary 0 1) (unary 0 2)

private theorem poolHeader_length (lower count : ℕ) :
    (poolHeader lower count).length = lower+count+2 := by
  simp [poolHeader,Input.ofList,putNat]
  omega

private theorem scanPoolCount_run {cap : ℕ} (lower count p : ℕ) (big : 1 < cap)
    (fits : (poolHeader lower count).length < cap) :
    let hp : 0 < cap := by omega
    let t := poolHeader lower count
    let z : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
    (scanPoolCount.run hp t p z 2).val = count := by
  let hp : 0 < cap := by omega
  let t := poolHeader lower count
  let z : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  let u := (unary 0 1).run hp t p z
  have start : (u 0).val = (putNat lower).length := by
    have out := (unary_correct t p big z 0 1 (by decide) [] (putNat count) lower
      (by rfl) fits rfl).1
    simpa only [List.length_nil,Nat.zero_add] using out
  exact (unary_correct t p big u 0 2 (by decide) (putNat lower) [] count
    (by simp [t,poolHeader]) fits start).2.1

def basisCountHeader : Transducer :=
  ⟨.counter ⟨2,1,.seq scanPoolCount (.set 0 (.arith .add (.reg 2) (.const 1)))⟩,
   .counter ⟨2,1,.seq scanPoolCount (.set 0 (.arith .less .position (.reg 2)))⟩⟩

theorem basisCountHeader_output (lower count : ℕ) :
    basisCountHeader.output (poolHeader lower count) = Input.ofList (putNat count) := by
  let t := poolHeader lower count
  let cap := (t.length+2)^2
  have len : t.length = lower+count+2 := poolHeader_length lower count
  have room : t.length+2 < cap := by dsimp [cap]; nlinarith
  have big : 1 < cap := by omega
  let hp : 0 < cap := by omega
  let z : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  have nc : count+1 < cap := by omega
  have leftLen : (basisCountHeader.output t).length = count+1 := by
    have count0 : (scanPoolCount.run hp t 0 z 2).val = count :=
      scanPoolCount_run lower count 0 big (show t.length < cap by omega)
    change (((scanPoolCount.run hp t 0 z 2).val+1%cap)%cap) = _
    rw [count0,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt nc]
  have rightLen : (Input.ofList (putNat count)).length = count+1 := by simp [Input.ofList,putNat]
  apply Input.eq_of_read (leftLen.trans rightLen.symm)
  intro p
  by_cases fits : p < count+1
  · rw [Input.read,dite_eq_left (by omega : p < (basisCountHeader.output t).length),
      Input.read,dite_eq_left (by omega : p < (Input.ofList (putNat count)).length)]
    have countP : (scanPoolCount.run hp t p z 2).val = count :=
      scanPoolCount_run lower count p big (show t.length < cap by omega)
    have fieldFit : p < (putNat count).length := by simpa only [putNat,List.length_append,
      List.length_replicate,List.length_singleton] using fits
    change ((if p%cap < (scanPoolCount.run hp t p z 2).val then 1 else 0 : ℕ)%cap).testBit 0 =
      (putNat count)[p]'fieldFit
    rw [Nat.mod_eq_of_lt (by omega : p < cap),countP]
    by_cases low : p < count
    · have repeated : p < (List.replicate count true).length := by simpa using low
      simp [putNat,List.getElem_append_left repeated,low,Nat.mod_eq_of_lt big]
    · have eq : p = count := by omega
      subst p
      simp [putNat]
  · rw [Input.read,dite_eq_right (by omega : ¬ p < (basisCountHeader.output t).length),
      Input.read,dite_eq_right (by omega : ¬ p < (Input.ofList (putNat count)).length)]

def basisMatrixWidth : Expr 3 := .arith .add
  (.arith .mul (.const 4) (.arith .mul .length .length)) (.const 1)

def basisMatrix : Transducer :=
  ⟨.counter ⟨2,4,.seq scanPoolCount (.set 0 (.arith .mul (.reg 2) basisMatrixWidth))⟩,
    auxiliaryPrimeBits⟩

theorem basisMatrix_output (lower count : ℕ) :
    basisMatrix.output (poolHeader lower count) =
      Input.ofList (List.ofFn ((fun ij : Fin count × Fin (basisWidth lower count) =>
        (basisWords lower count ij.1).getLsbD ij.2.val) ∘ finProdFinEquiv.symm)) := by
  let t := poolHeader lower count
  let len := t.length
  let w := basisWidth lower count
  let cap := (len+2)^5
  have dims : len = lower+count+2 := poolHeader_length lower count
  have formula : w = 4*(len*len)+1 := by
    rw [dims]; simp only [w,basisWidth,primePoolBound,pow_two]
  have span : len+2 ≤ (len+2)^2 := by nlinarith
  have space : len+4 < cap := by
    have h : (len+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have wcube : w < (len+2)^3 := by rw [formula]; nlinarith
  have product : count*w < cap := by
    calc
      _ ≤ len*w := Nat.mul_le_mul_right _ (by omega)
      _ < (len+2)*(len+2)^3 := by
        exact (Nat.mul_le_mul_right _ (by omega : len ≤ len+2)).trans_lt
          (Nat.mul_lt_mul_of_pos_left wcube (by omega))
      _ = (len+2)^4 := by ring
      _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
  have wFit : w < cap := wcube.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  let hp : 0 < cap := by omega
  let z : Fin 3 → Fin cap := fun _ => ⟨0,hp⟩
  let u := scanPoolCount.run hp t 0 z
  have count0 : (u 2).val = count :=
    scanPoolCount_run lower count 0 (show 1 < cap by omega) (show len < cap by omega)
  have fromCode : (basisMatrixWidth.eval hp t 0 u).val = w := by
    have sq : len*len < cap := by rw [formula] at wFit; omega
    have mul : 4*(len*len) < cap := by rw [formula] at wFit; omega
    change ((4%cap*((len%cap)*(len%cap)%cap))%cap+1%cap)%cap = w
    rw [Nat.mod_eq_of_lt (by omega : 4 < cap),Nat.mod_eq_of_lt (by omega : len < cap),
      Nat.mod_eq_of_lt sq,Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt (by omega : 1 < cap),
      ← formula,Nat.mod_eq_of_lt wFit]
  have leftLen : (basisMatrix.output t).length = count*w := by
    change (((u 2).val*(basisMatrixWidth.eval hp t 0 u).val)%cap) = _
    rw [count0,fromCode,Nat.mod_eq_of_lt product]
  let v := (fun ij : Fin count × Fin w => (basisWords lower count ij.1).getLsbD ij.2.val)
  let data := List.ofFn (v ∘ finProdFinEquiv.symm)
  have rightLen : (Input.ofList data).length = count*w := List.length_ofFn
  apply Input.eq_of_read (leftLen.trans rightLen.symm)
  intro j
  by_cases inside : j < count*w
  · let k : Fin (count*w) := ⟨j,inside⟩
    let xy := (finProdFinEquiv : (Fin count × Fin w) ≃ Fin (count*w)).symm k
    have key : j = xy.1.val*w+xy.2.val := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
      change xy.2.val+w*xy.1.val = j at h
      simpa only [Nat.add_comm, Nat.mul_comm] using h.symm
    rw [Input.read,dite_eq_left (by omega : j < (basisMatrix.output t).length),
      Input.read,dite_eq_left (by omega : j < (Input.ofList data).length)]
    have fieldFits : j < data.length := by
      rw [show data.length = count*w from rightLen]
      exact inside
    change (auxiliaryPrimeBits.eval (poolHeader lower count) j).testBit 0 = data[j]'fieldFits
    have target : data[j]'fieldFits = v xy := by
      simp only [data,List.getElem_ofFn,Function.comp_apply]
      rfl
    have bitEq := auxiliaryPrimeBits_eval lower count xy.1 xy.2.val (by
      have h := xy.2.isLt
      change xy.2.val < primePoolBound lower count+1 at h
      omega)
    change (auxiliaryPrimeBits.eval (poolHeader lower count) (xy.1.val*w+xy.2.val)).testBit 0 = _ at bitEq
    rw [target,key,bitEq]
    have small : xy.2.val < basisWidth lower count := xy.2.isLt
    simp [v,basisWords,BitVec.getLsbD_ofNat,small]
  · rw [Input.read,dite_eq_right (by omega),Input.read,dite_eq_right (by omega)]

def generatedBasisTape : Transducer :=
  (basisCountHeader.append ((unaryLengthOutput 1).comp poolPadding)).append basisMatrix

theorem generatedBasisTape_output (lower count : ℕ) :
    generatedBasisTape.output (poolHeader lower count) =
      factorTape (fun ij : Fin count × Fin (basisWidth lower count) =>
        (basisWords lower count ij.1).getLsbD ij.2.val) [] := by
  rw [generatedBasisTape,Transducer.append_output,Transducer.append_output,
    Transducer.comp_output,basisCountHeader_output,poolPadding_output,
    unaryLengthOutput_correct 1 le_rfl,poolTape_length,basisMatrix_output]
  simp only [factorTape,basisWidth,Input.append_ofList,List.append_nil,List.append_assoc]

def basisProductResidue : Query :=
  .pullback productResidue generatedBasisTape.lengthQuery generatedBasisTape.bitQuery

theorem basisProductResidue_eval (lower count deleted q : ℕ)
    (valid : deleted ≤ count) (qpos : 0 < q) (fits : q ≤ primePoolBound lower count) :
    let t := factorTape (fun ij : Fin count × Fin (basisWidth lower count) =>
      (basisWords lower count ij.1).getLsbD ij.2.val) []
    basisProductResidue.eval (poolHeader lower count) (productResiduePosition t deleted q) =
      (∏ i : Fin count, if i.val = deleted then 1 else auxiliaryPrime lower count i) % q := by
  dsimp only
  change productResidue.eval (generatedBasisTape.output (poolHeader lower count)) _ = _
  rw [generatedBasisTape_output,productResidue_eval _ _ _ _ valid qpos]
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show DepthReduction.Exact.DyadicCatalysis.wordValue
      (fun j : Fin (basisWidth lower count) => (basisWords lower count i).getLsbD j.val) =
        basisWords lower count i from
          (DepthReduction.Exact.DyadicCatalysis.wordEquiv _).symm_apply_apply _,
      basisWords_toNat]
  · unfold auxiliaryBound
    rw [factorTape_length]
    have : primePoolBound lower count ≤ basisWidth lower count := by unfold basisWidth; omega
    apply fits.trans (this.trans _)
    let h := count + basisWidth lower count + 2 + count*basisWidth lower count + ([] : List Bool).length + 2
    change basisWidth lower count ≤ h^2
    have positive : 0 < h := by dsimp [h]; omega
    exact (show basisWidth lower count ≤ h by dsimp [h]; omega).trans
      (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ positive)

theorem basisProductResidue_workspace :
    ∃ C : ℕ, ∀ n, basisProductResidue.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, basisProductResidue.workspaceBits_le⟩

def basisProductResidueBit : Query :=
  .pullback productResidueBit generatedBasisTape.lengthQuery generatedBasisTape.bitQuery

/-- A virtual coefficient table can request any bit of a locally
reduced basis product or cofactor. -/
theorem basisProductResidueBit_eval (lower count deleted q j : ℕ)
    (valid : deleted ≤ count) (pos : 0 < q) (fits : q ≤ primePoolBound lower count)
    (smallBit : j ≤ primePoolBound lower count) :
    let t := factorTape (fun ij : Fin count × Fin (basisWidth lower count) =>
      (basisWords lower count ij.1).getLsbD ij.2.val) []
    (basisProductResidueBit.eval (poolHeader lower count)
      (bitPosition t (productResiduePosition t deleted q) j)).testBit 0 =
      (((∏ i : Fin count, if i.val = deleted then 1 else auxiliaryPrime lower count i) % q).testBit j) := by
  dsimp only
  let t := factorTape (fun ij : Fin count × Fin (basisWidth lower count) =>
    (basisWords lower count ij.1).getLsbD ij.2.val) []
  have size : t.length = count+basisWidth lower count+2+count*basisWidth lower count := by
    rw [show t.length = _ from factorTape_length ..]
    simp
  have ge : primePoolBound lower count < t.length := by rw [size]; unfold basisWidth; omega
  have room : q ≤ auxiliaryBound t := by
    unfold auxiliaryBound
    exact (fits.trans ge.le).trans ((Nat.le_add_right ..).trans
      (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)))
  change (productResidueBit.eval (generatedBasisTape.output (poolHeader lower count)) _).testBit 0 = _
  rw [generatedBasisTape_output, productResidueBit_eval t deleted q j (by omega) room (by omega)]
  have arithmetic := basisProductResidue_eval lower count deleted q valid pos fits
  change productResidue.eval (generatedBasisTape.output (poolHeader lower count)) _ = _ at arithmetic
  rw [generatedBasisTape_output] at arithmetic
  rw [arithmetic]

theorem basisProductResidueBit_workspace :
    ∃ C : ℕ, ∀ n, basisProductResidueBit.workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, basisProductResidueBit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductBasisTape
