module

public import DepthReduction.Uniform.ShorSubtotalRemainderBridge
public import DepthReduction.Uniform.ShorRawCRTArmTape

/-! # Exact reconstruction rows for the source-emitted Shor remainder tail -/

@[expose] public section

namespace DepthReduction.Uniform.ShorSubtotalReconstruction

open Circuit NativeBank ShorUniform ShorManySum ShorSubtotalRemainderBridge ShorCRTBankRank
open Exact.ShorModExp Exact.DyadicCatalysis Exact.CatalyticQFT

noncomputable abbrev q (src : Source) := oddBankModulus src.crtBound
abbrev D (src : Source) : ℕ := 2^(sourceLog src+2)
noncomputable abbrev product (src : Source) := ∏ k, q src k

theorem bankLower (src : Source) : 7 ≤ src.crtBound := by unfold Source.crtBound; omega

noncomputable def coefficient (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) : ℕ :=
  maskCRTTable (q src i) (maskCRTWeight (q src) i)
    (selectedProduct src.factor x % q src i) (maskCRTWeight_coprime _ (oddBankModulus_coprime (bankLower src)) i)

noncomputable def rounded (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) : ℕ :=
  ⌈(D src : ℝ)*(coefficient src x i : ℝ)/(q src i : ℝ)⌉₊

noncomputable def unsigned (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) : ℕ :=
  (coefficient src x i * maskCRTWeight (q src) i) % src.modulus.toNat

noncomputable def correction (src : Source) (x : Fin src.exponentWidth → Bool) : ℕ :=
  (-(((∑ i, rounded src x i)/D src : ℕ) : ZMod src.modulus.toNat)*(product src : ZMod src.modulus.toNat)).val

/-- The first input row is the unsigned correction. The other rows are in the
same sorted CRT-site order as the emitted residue and truth-table banks. -/
noncomputable def rows (src : Source) (x : Fin src.exponentWidth → Bool) : ArmInput src → Bool :=
  fun i => (Fin.cases (motive := fun _ => ℕ) (correction src x) (unsigned src x ∘ sortedPermutation src.crtBound) i.1).testBit i.2.val

private theorem reconstruction (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    (∑ i, rounded src x i)/D src ≤ sourceArms src ∧
    ((∑ i, unsigned src x i)+correction src x) < (sourceArms src+1)*src.modulus.toNat ∧
    ((∑ i, unsigned src x i)+correction src x)%src.modulus.toNat = selectedProduct src.factor x%src.modulus.toNat := by
  exact selected_product_crt_correct src.factor src.residueWidth src.modulus.toNat valid.1
    (fun j => (src.factor_lt j).le) x

private theorem rowNat (n v : ℕ) (fit : v < 2^n) :
    (wordValue (fun i : Fin n => v.testBit i.val)).toNat = v := by
  have eq : wordValue (fun i : Fin n => v.testBit i.val) = BitVec.ofNat n v := by
    apply (wordEquiv n).injective
    simp only [wordValue,Equiv.apply_symm_apply]
    funext j
    change v.testBit j.val = (BitVec.ofNat n v).getLsbD j.val
    rw [BitVec.getLsbD_ofNat]
    simp [j.isLt]
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

private theorem sumScale (src : Source) (a : ℕ) (valid : src.ValidFor a) :
    (sourceArms src+1)*src.modulus.toNat ≤ 2^subtotalWordWidth src := by
  change _ ≤ 2^(src.residueWidth+sourceLog src)
  rw [pow_add,Nat.mul_comm (2^src.residueWidth)]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) valid.2.1

theorem subtotal_value (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    (wordValue (subtotal src (rows src x))).toNat = (∑ i, unsigned src x i)+correction src x := by
  let : NeZero src.modulus.toNat := ⟨valid.1.ne'⟩
  let row := Fin.cases (motive := fun _ => ℕ) (correction src x) (unsigned src x ∘ sortedPermutation src.crtBound)
  have size : src.modulus.toNat ≤ 2^subtotalWordWidth src :=
    valid.2.1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have small : ∀ i, row i < 2^subtotalWordWidth src := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa only [row,Fin.cases_zero,correction] using ((ZMod.val_lt
        (-(((∑ i, rounded src x i)/D src : ℕ) : ZMod src.modulus.toNat)*
          (product src : ZMod src.modulus.toNat))).trans_le size)
    · apply (Nat.mod_lt _ valid.1).trans_le size
  have count : (∑ i, row i) = (∑ i, unsigned src x i)+correction src x := by
    rw [Fin.sum_univ_succ]
    simp only [row,Fin.cases_zero,Fin.cases_succ,Function.comp_apply]
    rw [Equiv.sum_comp (sortedPermutation src.crtBound) (unsigned src x),Nat.add_comm]
  change (wordValue (manySumFunction (sourceArms src+1) (subtotalWordWidth src) (rows src x))).toNat = _
  unfold manySumFunction
  have per (i : Fin (sourceArms src+1)) :
      (wordValue (fun j => rows src x (i,j))).toNat = row i := rowNat _ _ (small i)
  simp only [per,count]
  exact rowNat _ _ ((reconstruction src a valid x).2.1.trans_le (sumScale src a valid))

theorem rows_bounded (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    (wordValue (subtotal src (rows src x))).toNat < (sourceArms src+1)*src.modulus.toNat := by
  rw [subtotal_value src a valid]
  exact (reconstruction src a valid x).2.1

theorem rows_result (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    (fun j : Fin src.residueWidth =>
      ((wordValue (subtotal src (rows src x))).toNat % src.modulus.toNat).testBit j.val) =
      modExpBits src.residueWidth src.modulus.toNat a x := by
  rw [subtotal_value src a valid,(reconstruction src a valid x).2.2]
  exact congrFun (src.factor_semantics a valid) x

/-- The exact emitted subtotal/remainder tail acts as modular exponentiation
once its actual CRT rows are loaded. The source exponent remains a label in
this statement. It can be retained as a physical spectator in a front end. -/
theorem reconstruction_tail_basis (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (out : Fin src.residueWidth → Bool) :
    let k (y : Fin src.residueWidth → Bool) := relabel finSumFinEquiv
      (basis (Sum.elim (sumWord src (rows src x) (fun _ => false)) (remWord src (fun _ => false) y)))
    run (ShorSubtotalRemainderBridge.program src) (k out) =
      k (fun j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat a x j)) := by
  dsimp only
  have h := ShorSubtotalRemainderBridge.program_basis src a valid (rows src x) out (rows_bounded src a valid x)
  dsimp only at h
  have e := rows_result src a valid x
  simpa only [congrFun e] using h

/-- The basis labels for the exponent are retained on their own wires.
The target can be dirty and entangled with the exponent, while the
loaded rows remain coherently available for their inverse preparation. -/
noncomputable def withExponent (src : Source)
    (ψ : Ket (Fin src.exponentWidth ⊕ Fin src.residueWidth))
    (target : (Fin src.exponentWidth → Bool) → (Fin src.residueWidth → Bool) → Fin src.residueWidth → Bool) :
    Ket (Fin src.exponentWidth ⊕ Fin (sumW src+remW src)) := by
  classical
  exact ∑ z : (Fin src.exponentWidth → Bool) × (Fin src.residueWidth → Bool),
    ψ (Sum.elim z.1 z.2) • tensor (basis z.1)
      (relabel finSumFinEquiv (basis (Sum.elim
        (sumWord src (rows src z.1) (fun _ => false)) (remWord src (fun _ => false) (target z.1 z.2)))))

theorem reconstruction_tail_exact (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (ψ : Ket (Fin src.exponentWidth ⊕ Fin src.residueWidth)) :
    run (parallel ([] : Program (Fin src.exponentWidth)) (ShorSubtotalRemainderBridge.program src))
      (withExponent src ψ (fun _ out => out)) =
      withExponent src ψ (fun x out j => xor (out j) (modExpBits src.residueWidth src.modulus.toNat a x j)) := by
  classical
  simp only [withExponent,← linearRun_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [linearRun_apply,parallel_run,run_nil,reconstruction_tail_basis src a valid z.1 z.2]

open ShorRawCRTArm ShorWideCorrectionTape ShorProductRemainderSource ShorReconstructionSource

/-- The selected truth-table row on the native sorted residue bank. -/
noncomputable def bankAddress (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) :
    Fin (2^addressWidth src) :=
  ⟨(wordValue (fun k => lowBank src x (sortedPermutation src.crtBound i,k))).toNat,
    (wordValue _).isLt⟩

theorem bankAddress_val (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) :
    (bankAddress src x i).val = selectedProduct src.factor x % q src (sortedPermutation src.crtBound i) :=
  lowBank_word src x (sortedPermutation src.crtBound i)

theorem rounded_table_selected (src : Source) (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src))
    (j : Fin (roundedWordWidth src)) :
    let p := (i.val*2^addressWidth src+(bankAddress src x i).val)*roundedWordWidth src+j.val
    ((emitTruth false).output src.tape).read p = (rounded src x (sortedPermutation src.crtBound i)).testBit j.val := by
  dsimp only
  have rd := emitTruth_read false src i (bankAddress src x i) j
  change ((emitTruth false).output src.tape).read
    ((i.val*2^addressWidth src+(bankAddress src x i).val)*roundedWordWidth src+j.val) = _ at rd
  rw [rd]
  change (roundedArmBit.eval src.tape (armPosition src.tape i.val (bankAddress src x i).val j.val)).testBit 0 = _
  rw [bankAddress_val]
  have fit : j.val < (src.tape.length+2)^2 := by
    have t := src.tape_length
    have K : src.crtBound+1 ≤ src.tape.length := by unfold Source.crtBound; omega
    have s : sourceArms src ≤ src.tape.length := (oddBankSize_bound _).trans K
    have c : sourceLog src ≤ src.tape.length+1 :=
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := sourceArms src+1)).le).trans (by omega)
    exact j.isLt.trans_le (show roundedWordWidth src ≤ _ by dsimp [roundedWordWidth]; nlinarith)
  rw [roundedArmBit_bank src x _ i j fit]
  simp [reconstructionArmBits,rounded,coefficient,lowBank_word,D]

theorem wide_table_selected (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (i : Fin (sourceArms src)) (j : Fin src.residueWidth) :
    let p := (i.val*2^addressWidth src+(bankAddress src x i).val)*src.residueWidth+j.val
    ((emitTruth true).output src.tape).read p = rows src x (i.succ,Fin.castLE (Nat.le_add_right ..) j) := by
  dsimp only
  have rd := emitTruth_read true src i (bankAddress src x i) j
  change ((emitTruth true).output src.tape).read
    ((i.val*2^addressWidth src+(bankAddress src x i).val)*src.residueWidth+j.val) = _ at rd
  rw [rd]
  change (wideArmBit.eval src.tape (armPosition src.tape i.val (bankAddress src x i).val j.val)).testBit 0 = _
  rw [bankAddress_val,wideArmBit_bank src x (roundedWordWidth src) i j valid.1]
  simp [reconstructionArmBits,rows,unsigned,coefficient,lowBank_word,Function.comp_def]

theorem rounded_sum_bound (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) : (∑ k, rounded src x k) < 2^roundedWordWidth src := by
  have division := (reconstruction src a valid x).1
  have pos : 0 < D src := Nat.two_pow_pos _
  apply ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le division)).trans_le
  rw [show roundedWordWidth src = (sourceLog src+1)+(sourceLog src+2) by dsimp [roundedWordWidth]; omega,
    pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide : 1 < 2) (sourceArms src+1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

/-- The arithmetic function realized by the emitted rounded accumulator
produces the exact binary total from the sorted table entries. -/
theorem roundedAccumulator_value (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) :
    manySumFunction (sourceArms src) (roundedWordWidth src)
      (fun p => (rounded src x (sortedPermutation src.crtBound p.1)).testBit p.2.val) =
      fun j => (∑ k, rounded src x k).testBit j.val := by
  have one (i : Fin (sourceArms src)) : rounded src x i < 2^roundedWordWidth src :=
    (Finset.single_le_sum (f := rounded src x) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      (rounded_sum_bound src a valid x)
  have each (i : Fin (sourceArms src)) : (wordValue (fun j : Fin (roundedWordWidth src) =>
      (rounded src x (sortedPermutation src.crtBound i)).testBit j.val)).toNat =
        rounded src x (sortedPermutation src.crtBound i) :=
    rowNat _ _ (one (sortedPermutation src.crtBound i))
  have perm := Equiv.sum_comp (sortedPermutation src.crtBound) (rounded src x)
  funext j
  unfold manySumFunction
  simp only [each,perm]

/-- The correction control register consists of the high bits of the exact
rounded subtotal. The source truth query prepares the same unsigned row as
the first row of the serial remainder tail. -/
theorem correction_table_selected (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.exponentWidth → Bool) (j : Fin src.residueWidth) :
    let b := sourceLog src+1
    let d := sourceLog src+2
    let roundedWord (i : Fin (b+d)) := (∑ k, rounded src x k).testBit i.val
    let table := ShorCorrection.correctionTape b src.residueWidth (product src) src.modulus.toNat
    ((sourceCorrectionLookup productRemainderBits.query).eval src.tape
      (ShorTables.packedPosition table (ShorCorrection.correctionCount b d roundedWord) j.val)).testBit 0 =
      rows src x (0,Fin.castLE (Nat.le_add_right ..) j) := by
  let b := sourceLog src+1
  let d := sourceLog src+2
  let v : Fin (b+d) → Bool := fun i => (∑ k, rounded src x k).testBit i.val
  have fit : (∑ k, rounded src x k) < 2^(b+d) := by
    have := rounded_sum_bound src a valid x
    rwa [show b+d = roundedWordWidth src by dsimp [b,d,roundedWordWidth]; omega]
  dsimp only
  have h := sourceCorrectionLookup_eval productRemainderBits src d valid.1 v j
  rw [h,ShorCorrection.correctionBit_eval,rowNat _ _ fit]
  rfl

end DepthReduction.Uniform.ShorSubtotalReconstruction
