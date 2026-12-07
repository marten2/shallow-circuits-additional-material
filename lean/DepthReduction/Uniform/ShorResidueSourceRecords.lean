module

public import DepthReduction.Uniform.ShorResidueSourceGeneratorSearch
public import DepthReduction.Uniform.ShorResidueSourceValuation

/-! # No-advice CRT weights from the prescribed source tape -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode SerializedScan ShorUniform ShorCRTBankRank ShorProductCoefficientStream
open DepthReduction.Exact.ShorModExp

private def constant (n : ℕ) : Query := .counter ⟨0,n,.set 0 (.const n)⟩

@[simp] private theorem zero_eval (t : Input) (i : ℕ) : (constant 0).eval t i = 0 := by
  change 0 % (t.length+2) = _
  simp

@[simp] private theorem one_eval (t : Input) (i : ℕ) : (constant 1).eval t i = 1 := by
  change 1 % (t.length+2)^2 = _
  exact Nat.mod_eq_of_lt ((by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_left (by omega) _))

private theorem bank_parameters (src : Source) (j : Fin (oddBankSize src.crtBound)) :
    (oddBankPrime src.crtBound j).Prime ∧ oddBankPrime src.crtBound j ≠ 2 ∧
      0 < oddBankExponent src.crtBound j ∧ oddBankModulus src.crtBound j ≤ src.crtBound := by
  obtain ⟨prime,odd,small⟩ := oddBankPrime_properties
    (show 7 ≤ src.crtBound from by change 7 ≤ 2*(src.exponentWidth*src.residueWidth+4); omega) j
  have pK : oddBankPrime src.crtBound j ≤ src.crtBound :=
    (Nat.mem_primesLE.mp (Finset.mem_erase.mp
      ((Fintype.equivFin (OddBankPrime src.crtBound)).symm j).property).2).1
  exact ⟨prime,odd,Nat.log_pos prime.one_lt pK,small⟩

/-- Generator requests depend only on the sorted bank rank. Work and
source inputs stay the same even when the source has no factor rows. -/
@[no_expose] def sourceGenerator : Query :=
  readRecordAt 1 generatorQuery
    [constant 0,sourceCRTPrime,.reindex sourceCRTModulus sourceCRTPrime]

theorem sourceGenerator_eval (src : Source) (i : Fin (oddBankSize src.crtBound)) :
    let j := sortedPermutation src.crtBound i
    GeneratorTest (oddBankPrime src.crtBound j) (oddBankModulus src.crtBound j)
      (sourceGenerator.eval src.tape i.val) := by
  let j := sortedPermutation src.crtBound i
  let p := oddBankPrime src.crtBound j
  let e := oddBankExponent src.crtBound j
  let q := oddBankModulus src.crtBound j
  obtain ⟨prime,odd,ep,_⟩ := bank_parameters src j
  obtain ⟨pp,qp,_⟩ := sourceCRTFields_eval src i
  have size := i.isLt.trans_le (oddBankSize_bound src.crtBound)
  change i.val < 2*(src.exponentWidth*src.residueWidth+4)+1 at size
  have pos : i.val < (src.tape.length+2)^1 := by rw [pow_one,src.tape_length]; omega
  have rel : (Query.reindex sourceCRTModulus sourceCRTPrime).eval src.tape i.val = q := qp
  have out : sourceGenerator.eval src.tape i.val = generatorQuery.eval (powerMatchTape 0 p q) 0 := by
    rw [sourceGenerator,readRecordAt_eval _ _ _ _ _ pos]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,zero_eval,pp,rel,
      powerMatchTape,List.append_assoc,p,q,j]
  change GeneratorTest p q (sourceGenerator.eval src.tape i.val)
  rw [out]
  exact generatorQuery_eval prime odd ep

@[no_expose] def generatorAt : Query := .reindex sourceGenerator (packedRequest 1 1)

theorem generatorAt_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    generatorAt.eval src.tape (position src.tape i.val row.val) =
      sourceGenerator.eval src.tape i.val := by
  obtain ⟨hi,hr⟩ := request_bounds src i row
  exact congrArg (sourceGenerator.eval src.tape)
    (packedSplit_eval 1 1 src.tape i.val row.val (by simpa using hi) (by simpa using hr)).1

private def matchAt : Query := readRecordAt 2 powerMatchQuery [generatorAt,unitPartAt,modulusAt]

/-- If the valuation is saturated, the zero residue needs no particular
logarithm. The zero sentinel decodes to exponent zero as well. -/
@[no_expose] def logarithmAt : Query := .arithAt .sub matchAt (constant 1)

theorem sourceResidueWeights_eval (src : Source) (i : Fin (oddBankSize src.crtBound))
    (row : Fin src.exponentWidth) :
    let j := sortedPermutation src.crtBound i
    let p := oddBankPrime src.crtBound j
    let e := oddBankExponent src.crtBound j
    let q := oddBankModulus src.crtBound j
    let k := position src.tape i.val row.val
    let g := sourceGenerator.eval src.tape i.val
    let v := valuationAt.eval src.tape k
    let b := logarithmAt.eval src.tape k
    v ≤ e ∧ b < q ∧ src.factor row ≡ p^v*g^b [MOD q] := by
  let j := sortedPermutation src.crtBound i
  let p := oddBankPrime src.crtBound j
  let e := oddBankExponent src.crtBound j
  let q := oddBankModulus src.crtBound j
  let k := position src.tape i.val row.val
  let g := sourceGenerator.eval src.tape i.val
  let v := valuationAt.eval src.tape k
  let a := unitPartAt.eval src.tape k
  have qeq : q = p^e := rfl
  obtain ⟨prime,_,ep,_⟩ := bank_parameters src j
  have qpos : 0 < q := Nat.pow_pos prime.pos
  have gen := sourceGenerator_eval src i
  have gq : g < q := gen.1
  obtain ⟨lim,fac,stop⟩ := valuationAt_eval src i row
  change src.factor row % q = p^v*a at fac
  change v = e ∨ ¬ p ∣ a at stop
  have amod : a < q := by
    have h : p^v*a < q := fac ▸ Nat.mod_lt (src.factor row) qpos
    exact ((Nat.le_mul_of_pos_left _ (Nat.pow_pos prime.pos)).trans_lt h)
  have qm : modulusAt.eval src.tape k = q := (fields_eval src i row).2.2.1
  have evalLog : logarithmAt.eval src.tape k = powerMatchQuery.eval (powerMatchTape g a q) 0 - 1 := by
    change matchAt.eval src.tape k - (constant 1).eval src.tape k = _
    rw [one_eval,matchAt,readRecordAt_eval _ _ _ _ _ (position_lt src i row)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,generatorAt_eval,
      powerMatchTape,List.append_assoc,g]
    rw [show modulusAt.eval src.tape (position src.tape i.val row.val) = q from qm]

  change v ≤ e ∧ logarithmAt.eval src.tape k < q ∧
    src.factor row ≡ p^v*g^(logarithmAt.eval src.tape k) [MOD q]
  rw [evalLog]
  let ans := powerMatchQuery.eval (powerMatchTape g a q) 0
  change v ≤ e ∧ ans-1 < q ∧ src.factor row ≡ p^v*g^(ans-1) [MOD q]
  obtain ⟨empty,matched⟩ := powerMatchQuery_eval g a q qpos gq
  change (ans = 0 ↔ ¬ ∃ b < q, g^b%q=a) at empty
  change ans ≠ 0 → ans-1 < q ∧ g^(ans-1)%q=a at matched
  refine ⟨lim,?_⟩
  by_cases sat : v = e
  · have ansBound : ans-1 < q := by
      by_cases z : ans = 0
      · simpa [z] using qpos
      · exact (matched z).1
    refine ⟨ansBound,?_⟩
    have az : a = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro ap
      have lower : q ≤ q*a := Nat.le_mul_of_pos_right _ ap
      have upper := Nat.mod_lt (src.factor row) qpos
      rw [fac,sat,← qeq] at upper
      exact (Nat.not_lt_of_ge lower) upper
    unfold Nat.ModEq
    rw [fac,sat,← qeq,az,mul_zero,Nat.mul_mod_right]
  · have h := stop.resolve_left sat
    have hit : ∃ b < q, g^b%q = a := generatorTest_covers prime ep gen a amod h
    obtain ⟨bd,eq⟩ := matched (fun z => (empty.mp z) hit)
    refine ⟨bd,?_⟩
    unfold Nat.ModEq
    calc
      _ = p^v*a := fac
      _ = (p^v*a)%q := (Nat.mod_eq_of_lt (fac ▸ Nat.mod_lt (src.factor row) qpos)).symm
      _ = _ := by
        rw [Nat.mul_mod (p^v) a q,Nat.mul_mod (p^v) (g^(ans-1)) q,Nat.mod_eq_of_lt amod,eq]

/-- The retrieved valuation and logarithm coordinates give the actual
weighted-threshold residue table for every exponent word. -/
theorem sourceResidueWeights_truthBit (src : Source) (i : Fin (oddBankSize src.crtBound))
    (x : Fin src.exponentWidth → Bool) (bit : ℕ) :
    let j := sortedPermutation src.crtBound i
    let p := oddBankPrime src.crtBound j
    let q := oddBankModulus src.crtBound j
    let g := sourceGenerator.eval src.tape i.val
    let radix := src.exponentWidth*src.crtBound+1
    let v (row : Fin src.exponentWidth) := valuationAt.eval src.tape (position src.tape i.val row.val)
    let b (row : Fin src.exponentWidth) := logarithmAt.eval src.tape (position src.tape i.val row.val)
    let count := ∑ row, (v row+radix*b row)*(x row).toNat
    let input := ShorResidueWeights.truthTape p g q radix
    (ShorResidueWeights.truthBitQuery.eval input
      (ShorTables.packedPosition input count (min bit input.length))).testBit 0 =
        (selectedProduct src.factor x % q).testBit bit := by
  let j := sortedPermutation src.crtBound i
  obtain ⟨prime,_,_,small⟩ := bank_parameters src j
  apply ShorResidueWeights.truthBitQuery_selectedProduct src.factor _ _
    (oddBankPrime src.crtBound j) (sourceGenerator.eval src.tape i.val)
    (oddBankModulus src.crtBound j) src.crtBound bit x (Nat.pow_pos prime.pos)
  · intro row
    have eSmall : oddBankExponent src.crtBound j ≤ oddBankModulus src.crtBound j :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left prime.two_le _)
    exact (sourceResidueWeights_eval src i row).1.trans (eSmall.trans small)
  · intro row
    exact (sourceResidueWeights_eval src i row).2.1.le.trans small
  · intro row
    exact (sourceResidueWeights_eval src i row).2.2

end DepthReduction.Uniform.ShorResidueSource
