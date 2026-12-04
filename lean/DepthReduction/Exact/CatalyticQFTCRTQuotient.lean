module

public import DepthReduction.Exact.CatalyticQFTCRTArms
public import DepthReduction.Exact.AbsoluteCollapse

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation AbsoluteCollapse

noncomputable section

def maskCRTLimit (n : ℕ) : ℕ := max 7 (n*n+n+1)

abbrev MaskCRTPrimes (n : ℕ) := {p : ℕ // p ∈ Nat.primesLE (maskCRTLimit n)}

def maskCRTSize (n : ℕ) : ℕ := Fintype.card (MaskCRTPrimes n)

def maskCRTPrime (n : ℕ) (i : Fin (maskCRTSize n)) : ℕ :=
  ((Fintype.equivFin (MaskCRTPrimes n)).symm i).val

def maskCRTModulus (n : ℕ) (i : Fin (maskCRTSize n)) : ℕ :=
  (maskCRTPrime n i)^((maskCRTPrime n i).log (maskCRTLimit n))

theorem maskCRTPrime_mem (n : ℕ) (i : Fin (maskCRTSize n)) :
    maskCRTPrime n i ∈ Nat.primesLE (maskCRTLimit n) :=
  ((Fintype.equivFin (MaskCRTPrimes n)).symm i).property

theorem maskCRTModuli_pair (n : ℕ) : Pairwise fun i j =>
    (maskCRTModulus n i).Coprime (maskCRTModulus n j) := by
  intro i j ne
  have pq : maskCRTPrime n i ≠ maskCRTPrime n j := fun h =>
    ne ((Fintype.equivFin (MaskCRTPrimes n)).symm.injective (Subtype.ext h))
  have pi := (Nat.mem_primesLE.mp (maskCRTPrime_mem n i)).2
  have pj := (Nat.mem_primesLE.mp (maskCRTPrime_mem n j)).2
  exact ((Nat.coprime_primes pi pj).mpr pq).pow _ _

theorem maskCRTModuli_bounds (n : ℕ) (i : Fin (maskCRTSize n)) :
    0 < maskCRTModulus n i ∧ maskCRTModulus n i ≤ maskCRTLimit n := by
  have pp := (Nat.mem_primesLE.mp (maskCRTPrime_mem n i)).2
  exact ⟨Nat.pow_pos pp.pos,(mask_prime_power_range _ (le_max_left _ _)).1 _ (maskCRTPrime_mem n i)⟩

theorem maskCRTModuli_product (n : ℕ) : 2^maskCRTLimit n ≤ ∏ i, maskCRTModulus n i := by
  let f (p : ℕ) := p^(p.log (maskCRTLimit n))
  have eq : (∏ i, maskCRTModulus n i) = ∏ p ∈ Nat.primesLE (maskCRTLimit n), f p := by
    change (∏ i, f (((Fintype.equivFin (MaskCRTPrimes n)).symm i).val)) = _
    rw [((Fintype.equivFin (MaskCRTPrimes n)).symm).prod_comp (fun j => f j.val)]
    exact (Finset.prod_subtype (Nat.primesLE (maskCRTLimit n)) (fun _ => Iff.rfl) f).symm
  rw [eq]
  exact (mask_prime_power_range _ (le_max_left _ _)).2

theorem maskCRTSize_bound (n : ℕ) : maskCRTSize n ≤ maskCRTLimit n+1 := by
  change Fintype.card {p : ℕ // p ∈ Nat.primesLE (maskCRTLimit n)} ≤ maskCRTLimit n+1
  have card : Fintype.card (MaskCRTPrimes n) = (Nat.primesLE (maskCRTLimit n)).card :=
    Fintype.card_coe (Nat.primesLE (maskCRTLimit n))
  rw [card]
  have sub : Nat.primesLE (maskCRTLimit n) ⊆ Finset.range (maskCRTLimit n+1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  simpa only [Finset.card_range] using Finset.card_le_card sub

def maskCRTDigits (n : ℕ) := Nat.clog 2 (maskCRTLimit n+1)
def maskCRTQuotientBits (n : ℕ) := Nat.clog 2 (maskCRTSize n+1)
def maskCRTRoundBits (n : ℕ) := maskCRTQuotientBits n+2
def maskCRTRoundedWidth (n : ℕ) := maskCRTQuotientBits n+maskCRTRoundBits n
def maskCRTScale (n : ℕ) := 2^maskCRTRoundBits n

def maskCRTConcreteArm (n a c : ℕ) (i : Fin (maskCRTSize n)) : ℕ :=
  maskCRTArmValue n (maskCRTModulus n) (maskCRTModuli_pair n) i
    (a % maskCRTModulus n i) (c % maskCRTModulus n i)

def maskCRTConcreteT (n a c : ℕ) : ℕ :=
  ∑ i : Fin (maskCRTSize n), ⌈(maskCRTScale n : ℝ)*(maskCRTConcreteArm n a c i : ℝ)/
    (maskCRTModulus n i : ℝ)⌉₊

def maskCRTConcreteS (n a c : ℕ) : ℕ :=
  ∑ i : Fin (maskCRTSize n), maskCRTConcreteArm n a c i * maskCRTWeight (maskCRTModulus n) i

theorem maskCRTConcreteT_fits (n a c : ℕ) :
    maskCRTConcreteT n a c < 2^maskCRTRoundedWidth n := by
  have each (i : Fin (maskCRTSize n)) :
      ⌈(maskCRTScale n : ℝ)*(maskCRTConcreteArm n a c i : ℝ)/(maskCRTModulus n i : ℝ)⌉₊ ≤ maskCRTScale n := by
    apply Nat.ceil_le.mpr
    have q : (0 : ℝ) < maskCRTModulus n i := by exact_mod_cast (maskCRTModuli_bounds n i).1
    have small : (maskCRTConcreteArm n a c i : ℝ) ≤ maskCRTModulus n i := by
      exact_mod_cast (maskCRTArmValue_bounds n _ (maskCRTModuli_pair n)
        (fun i => (maskCRTModuli_bounds n i).1) i a c).1.le
    exact (div_le_iff₀ q).mpr (mul_le_mul_of_nonneg_left small (by positivity))
  have T : maskCRTConcreteT n a c ≤ maskCRTSize n*maskCRTScale n := by
    unfold maskCRTConcreteT
    calc
      _ ≤ ∑ _ : Fin (maskCRTSize n), maskCRTScale n := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have len : maskCRTSize n < 2^maskCRTQuotientBits n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  unfold maskCRTRoundedWidth
  rw [pow_add]
  exact T.trans_lt (Nat.mul_lt_mul_of_pos_right len (by simp [maskCRTScale]))

theorem maskCRTConcrete_low (n a c : ℕ) (hn : 0 < n) (ha : a < 2^n) (hc : c < 2^n) :
    let M := ∏ i, maskCRTModulus n i
    let T := maskCRTConcreteT n a c
    let S := maskCRTConcreteS n a c
    (S : ZMod (2^n)) - (T/maskCRTScale n : ℕ)*(M : ZMod (2^n)) =
      (c*(∑ j ∈ Finset.range n, a^j) : ℕ) := by
  dsimp only
  let X := c*(∑ j ∈ Finset.range n, a^j)
  have size := mask_quotient_integer_bound n a c hn ha hc
  have twice : 2*X < 2^maskCRTLimit n := by
    calc
      _ < 2*2^(n*n+n) := Nat.mul_lt_mul_of_pos_left size (by decide)
      _ = 2^(n*n+n+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have congruent : maskCRTConcreteS n a c ≡ X [MOD ∏ i, maskCRTModulus n i] := by
    apply mask_crt_sum_modEq
    · exact (Finset.nodup_toList _).imp (fun h => maskCRTModuli_pair n h)
    · intro i _
      exact (maskCRTArmValue_bounds n _ (maskCRTModuli_pair n)
        (fun j => (maskCRTModuli_bounds n j).1) i a c).2
  have budget : 4*Fintype.card (Fin (maskCRTSize n)) ≤ maskCRTScale n := by
    simp only [Fintype.card_fin,maskCRTScale,maskCRTRoundBits,pow_add]
    have h : maskCRTSize n ≤ 2^maskCRTQuotientBits n :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    simpa only [show (2 : ℕ)^2 = 4 from rfl,Nat.mul_comm] using Nat.mul_le_mul_right 4 h
  have out := mask_crt_lowWord (maskCRTModulus n) (maskCRTConcreteArm n a c) (maskCRTScale n)
    X n (fun i => (maskCRTModuli_bounds n i).1) (by simp [maskCRTScale]) budget
    (twice.trans_le (maskCRTModuli_product n)) congruent
  dsimp only at out
  simpa only [maskCRTConcreteS,maskCRTConcreteT,maskCRTWeight,X,Nat.cast_sum,Nat.cast_mul] using out


def maskCRTHighWord (b d : ℕ) (x : Fin (b+d) → Bool) : Fin b → Bool :=
  fun i => x ⟨i.val+d,Nat.add_lt_add_right i.isLt _⟩

theorem maskCRTHighWord_value (b d : ℕ) (x : Fin (b+d) → Bool) :
    (wordValue (maskCRTHighWord b d x)).toNat = (wordValue x).toNat/2^d := by
  let a := wordValue x
  have fits : a.toNat/2^d < 2^b := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add]
    exact a.isLt
  have eq : maskCRTHighWord b d x = fun i => (a.toNat/2^d).testBit i.val := by
    funext j
    rw [Nat.testBit_div_two_pow]
    exact (congrFun ((wordEquiv (b+d)).apply_symm_apply x)
      ⟨j.val+d,Nat.add_lt_add_right j.isLt _⟩).symm
  rw [eq,mask_word_ofNat_testBit,Nat.mod_eq_of_lt fits]

def maskCRTCorrection (b d n M : ℕ) (x : Fin (b+d) → Bool) : Fin n → Bool :=
  wordEquiv n (-(BitVec.ofNat n ((wordValue x).toNat/2^d*M)))

theorem maskCRTCorrection_clean :
    ∃ C E, ∀ b d n M,
      DecoderOracle (maskCRTCorrection b d n M) (6*manySumDepth)
        ((3*n*(b*2^b+1)+n)*(1+C*(b*2^b+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskWeightedTable_clean
  refine ⟨C,E,fun b d n M => ?_⟩
  let w (i : Fin b) := 2^i.val
  let port (_ : Fin n) (i : Fin b) : Fin (b+d) := ⟨i.val+d,Nat.add_lt_add_right i.isLt _⟩
  let table (j : Fin n) (a : ℕ) := wordEquiv n (-(BitVec.ofNat n (a*M))) j
  obtain ⟨R,p,dep,s,act⟩ := H w port table
  have fit : (∑ i : Fin b, w i) ≤ b*2^b := by
    calc
      _ ≤ ∑ _ : Fin b, 2^b := Finset.sum_le_sum (fun i _ =>
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le)
      _ = _ := by simp
  refine ⟨R,p,dep,?_,?_⟩
  · simp only [Fintype.card_fin] at s
    exact s.trans (by gcongr)
  · intro ψ
    rw [act]
    have eq : (fun (x : Fin (b+d) → Bool) j => table j (∑ i : Fin b, w i*(x (port j i)).toNat)) =
        maskCRTCorrection b d n M := by
      funext x j
      let v := wordValue (maskCRTHighWord b d x)
      have bits (i : Fin b) : x (port j i) = v.toNat.testBit i.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (maskCRTHighWord b d x)) i).symm
      have count : (∑ i : Fin b, w i*(x (port j i)).toNat) = (wordValue x).toNat/2^d := by
        simp only [bits,w]
        rw [maskBinary_weight _ _ v.isLt]
        exact maskCRTHighWord_value b d x
      rw [count]
      rfl
    rw [eq]

def maskCRTFinish (b d n M : ℕ) (x : Fin (b+d) ⊕ Fin n → Bool) : Fin n → Bool :=
  wordEquiv n (wordValue (x ∘ Sum.inr) -
    BitVec.ofNat n ((wordValue (x ∘ Sum.inl)).toNat/2^d*M))

/-- The last CRT step uses the high bits of the rounded sum as a small
table address, adds the negative correction and selects the low sum. -/
theorem maskCRTFinish_clean :
    ∃ C E A B P, ∀ b d n M,
      DecoderOracle (maskCRTFinish b d n M) (15*manySumDepth+2*(Arithmetic.writeDepth+18))
        (4*n + (3*n*(b*2^b+1)+n)*(1+C*(b*2^b+7)^E) + n*P +
          Arithmetic.writeWidth A B n + n*P) := by
  obtain ⟨C,E,H⟩ := maskCRTCorrection_clean
  obtain ⟨A,B,W⟩ := mask_add_write
  obtain ⟨L,K,F⟩ := mask_wire_clean
  let P := L*6^K
  refine ⟨C,E,A,B,P,fun b d n M => ?_⟩
  let keep (j : Fin n) := some j
  let out (j : Fin n) : Option (Words n) := some (.inr j)
  obtain ⟨R,p,dep,s,act⟩ := ((H b d n M).disjointPair (F keep)).comp ((W n).comp (F out))
  refine ⟨R,p,dep.trans_eq (by ring),?_,?_⟩
  · simp only [Words,Fintype.card_sum,Fintype.card_fin] at s
    exact s.trans_eq (by simp only [P]; ring)
  · intro ψ
    rw [act]
    have eq : (fun x (j : Fin n) => ((out j).map x).getD false) ∘ Subtraction.addition ∘
        (fun (x : Fin (b+d) ⊕ Fin n → Bool) =>
          Sum.elim (maskCRTCorrection b d n M (x ∘ Sum.inl))
            (fun o => ((keep o).map (x ∘ Sum.inr)).getD false)) = maskCRTFinish b d n M := by
      funext x j
      let a := -(BitVec.ofNat n ((wordValue (x ∘ Sum.inl)).toNat/2^d*M))
      let b' := wordValue (x ∘ Sum.inr)
      have bits : (wordEquiv n) b' = x ∘ Sum.inr := (wordEquiv n).apply_symm_apply _
      change Subtraction.addition (Sum.elim (wordEquiv n a) (x ∘ Sum.inr)) (.inr j) = _
      rw [← bits]
      change Subtraction.addition (encode a b') (.inr j) = _
      rw [Subtraction.addition_correct]
      change (b'+a).getLsbD j.val = (b'-BitVec.ofNat n ((wordValue (x ∘ Sum.inl)).toNat/2^d*M)).getLsbD j.val
      rw [BitVec.sub_eq_add_neg]
    rw [← eq]
    rfl


def maskCRTResidueWords (n : ℕ) (x : Words n → Bool) :
    CRTResidues (maskCRTSize n) (maskCRTDigits n) ⊕ CRTResidues (maskCRTSize n) (maskCRTDigits n) → Bool :=
  Sum.elim
    (fun o => ((wordValue (x ∘ Sum.inl)).toNat % maskCRTModulus n o.1).testBit o.2.val)
    (fun o => ((wordValue (x ∘ Sum.inr)).toNat % maskCRTModulus n o.1).testBit o.2.val)

def maskCRTTerms (n : ℕ)
    (x : CRTResidues (maskCRTSize n) (maskCRTDigits n) ⊕ CRTResidues (maskCRTSize n) (maskCRTDigits n) → Bool) :
    CRTArmWords (maskCRTSize n) (maskCRTRoundedWidth n) n → Bool :=
  fun o =>
    let r := Sum.elim Prod.fst Prod.fst o
    maskCRTArmTable n _ _ (maskCRTScale n) (maskCRTModulus n) (maskCRTModuli_pair n) o
      (wordValue (fun i => x (.inl (r,i)))).toNat (wordValue (fun i => x (.inr (r,i)))).toNat

def maskCRTSums (n : ℕ) (x : CRTArmWords (maskCRTSize n) (maskCRTRoundedWidth n) n → Bool) :
    Fin (maskCRTRoundedWidth n) ⊕ Fin n → Bool :=
  Sum.elim (manySumFunction _ _ (x ∘ Sum.inl)) (manySumFunction _ _ (x ∘ Sum.inr))

def maskCRTGeometric (n : ℕ) (x : Words n → Bool) : Fin n → Bool :=
  let a := (wordValue (x ∘ Sum.inl)).toNat
  let c := (wordValue (x ∘ Sum.inr)).toNat
  wordEquiv n (BitVec.ofNat n (c*(∑ j ∈ Finset.range n, a^j)))

theorem maskCRTSums_values (n : ℕ) (x : Words n → Bool) :
    let a := (wordValue (x ∘ Sum.inl)).toNat
    let c := (wordValue (x ∘ Sum.inr)).toNat
    let y := maskCRTSums n (maskCRTTerms n (maskCRTResidueWords n x))
    (wordValue (y ∘ Sum.inl)).toNat = maskCRTConcreteT n a c ∧
      wordResidue (wordValue (y ∘ Sum.inr)) = (maskCRTConcreteS n a c : ZMod (2^n)) := by
  dsimp only
  let a := (wordValue (x ∘ Sum.inl)).toNat
  let c := (wordValue (x ∘ Sum.inr)).toNat
  let h := maskCRTRoundedWidth n
  let b := maskCRTDigits n
  let t (i : Fin (maskCRTSize n)) := ⌈(maskCRTScale n : ℝ)*(maskCRTConcreteArm n a c i : ℝ)/
    (maskCRTModulus n i : ℝ)⌉₊
  let s (i : Fin (maskCRTSize n)) := maskCRTConcreteArm n a c i * maskCRTWeight (maskCRTModulus n) i
  have res (r : Fin (maskCRTSize n)) (v : ℕ) :
      (wordValue (fun j : Fin b => (v % maskCRTModulus n r).testBit j.val)).toNat =
        v % maskCRTModulus n r := by
    rw [mask_word_ofNat_testBit,Nat.mod_eq_of_lt]
    exact (Nat.mod_lt _ (maskCRTModuli_bounds n r).1).trans_le
      ((maskCRTModuli_bounds n r).2.trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))
  have left (i : Fin (maskCRTSize n)) (j : Fin h) :
      maskCRTTerms n (maskCRTResidueWords n x) (.inl (i,j)) = (t i).testBit j.val := by
    unfold maskCRTTerms maskCRTArmTable
    change (⌈(maskCRTScale n : ℝ)*
        (maskCRTArmValue n _ _ i
          (wordValue (fun j : Fin b => (a % maskCRTModulus n i).testBit j.val)).toNat
          (wordValue (fun j : Fin b => (c % maskCRTModulus n i).testBit j.val)).toNat : ℝ)/
        (maskCRTModulus n i : ℝ)⌉₊).testBit j.val = _
    rw [res,res]
    rfl
  have right (i : Fin (maskCRTSize n)) (j : Fin n) :
      maskCRTTerms n (maskCRTResidueWords n x) (.inr (i,j)) = (s i).testBit j.val := by
    unfold maskCRTTerms maskCRTArmTable
    change (maskCRTArmValue n _ _ i
          (wordValue (fun j : Fin b => (a % maskCRTModulus n i).testBit j.val)).toNat
          (wordValue (fun j : Fin b => (c % maskCRTModulus n i).testBit j.val)).toNat *
        maskCRTWeight _ i).testBit j.val = _
    rw [res,res]
    rfl
  constructor
  · have eq : maskCRTSums n (maskCRTTerms n (maskCRTResidueWords n x)) ∘ Sum.inl =
        fun j : Fin h => (∑ i, t i).testBit j.val := by
      funext j
      change (∑ i, (wordValue (fun l : Fin h =>
        maskCRTTerms n (maskCRTResidueWords n x) (.inl (i,l)))).toNat).testBit j.val = _
      simp_rw [left,mask_word_ofNat_testBit]
      have ht : (∑ i, t i) < 2^h := maskCRTConcreteT_fits n a c
      have each (i : Fin (maskCRTSize n)) : t i < 2^h :=
        (Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans_lt ht
      simp only [Nat.mod_eq_of_lt (each _)]
    rw [eq,mask_word_ofNat_testBit]
    change maskCRTConcreteT n a c % 2^h = _
    exact Nat.mod_eq_of_lt (maskCRTConcreteT_fits n a c)
  · have eq : maskCRTSums n (maskCRTTerms n (maskCRTResidueWords n x)) ∘ Sum.inr =
        fun j : Fin n => (∑ i, s i % 2^n).testBit j.val := by
      funext j
      change (∑ i, (wordValue (fun l : Fin n =>
        maskCRTTerms n (maskCRTResidueWords n x) (.inr (i,l)))).toNat).testBit j.val = _
      simp_rw [right,mask_word_ofNat_testBit]
    rw [eq,wordResidue,mask_word_ofNat_testBit,ZMod.natCast_mod]
    simp only [Nat.cast_sum,ZMod.natCast_mod,maskCRTConcreteS,s]
    rfl

theorem maskCRTGeometric_assembly (n : ℕ) :
    maskCRTFinish (maskCRTQuotientBits n) (maskCRTRoundBits n) n (∏ i, maskCRTModulus n i) ∘
      maskCRTSums n ∘ maskCRTTerms n ∘ maskCRTResidueWords n = maskCRTGeometric n := by
  funext x j
  let a := wordValue (x ∘ Sum.inl)
  let c := wordValue (x ∘ Sum.inr)
  let y := maskCRTSums n (maskCRTTerms n (maskCRTResidueWords n x))
  let M := ∏ i, maskCRTModulus n i
  let T := maskCRTConcreteT n a.toNat c.toNat
  let X := c.toNat*(∑ j ∈ Finset.range n, a.toNat^j)
  have ht : (wordValue (y ∘ Sum.inl)).toNat = T := (maskCRTSums_values n x).1
  have hs : wordResidue (wordValue (y ∘ Sum.inr)) = (maskCRTConcreteS n a.toNat c.toNat : ZMod (2^n)) :=
    (maskCRTSums_values n x).2
  have cast (v : ℕ) : wordResidue (BitVec.ofNat n v) = (v : ZMod (2^n)) := by
    simp [wordResidue,BitVec.toNat_ofNat,ZMod.natCast_mod]
  have injective : Function.Injective (wordResidue (k := n)) := by
    intro u v eq
    apply BitVec.eq_of_toNat_eq
    have h := congrArg ZMod.val eq
    simpa [wordResidue,ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using h
  change wordEquiv n (wordValue (y ∘ Sum.inr) -
    BitVec.ofNat n ((wordValue (y ∘ Sum.inl)).toNat/2^maskCRTRoundBits n*M)) j =
      wordEquiv n (BitVec.ofNat n X) j
  rw [ht]
  apply congrArg (fun u : BitVec n => wordEquiv n u j)
  apply injective
  rw [wordResidue_sub,hs,cast,cast]
  simpa only [Nat.cast_mul,M,T,X,maskCRTScale] using maskCRTConcrete_low n a.toNat c.toNat (by have := j.isLt; omega) a.isLt c.isLt


theorem maskCRTClog_bounds (a : ℕ) :
    Nat.clog 2 (a+1) ≤ a+1 ∧ 2^Nat.clog 2 (a+1) ≤ 2*(a+1) := by
  constructor
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := a+1)).le
  · cases a with
    | zero => simp
    | succ a =>
      let b := Nat.clog 2 (a+1+1)
      have bp : 0 < b := Nat.clog_pos (by decide) (by omega)
      have lo : 2^(b-1) < a+1+1 := Nat.pow_pred_clog_lt_self 2 (x := a+1+1) (by omega)
      change 2^b ≤ _
      calc
        _ = 2^(b-1)*2 := (congrArg (fun t : ℕ => 2^t) (show b = (b-1)+1 by omega)).trans (pow_succ _ _)
        _ ≤ _ := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 lo.le

def maskCRTPolySize (n : ℕ) := 16*(n+4)^2

theorem maskCRTPolySize_bounds (n : ℕ) :
    let j := maskCRTPolySize n
    n ≤ j ∧ maskCRTLimit n ≤ j ∧ maskCRTSize n ≤ j ∧
      maskCRTRoundedWidth n ≤ j ∧ maskCRTDigits n ≤ j ∧
      2^maskCRTDigits n ≤ j ∧ maskCRTQuotientBits n ≤ j ∧ 2^maskCRTQuotientBits n ≤ j := by
  dsimp only
  have hn : n ≤ maskCRTPolySize n := by unfold maskCRTPolySize; nlinarith
  have hk : 2*(maskCRTLimit n+2)+2 ≤ maskCRTPolySize n := by
    unfold maskCRTLimit maskCRTPolySize
    rcases le_total 7 (n*n+n+1) with h|h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  have hs := maskCRTSize_bound n
  have hb := maskCRTClog_bounds (maskCRTLimit n)
  have ht := maskCRTClog_bounds (maskCRTSize n)
  refine ⟨hn,by omega,by omega,?_,?_,?_,?_,?_⟩
  · unfold maskCRTRoundedWidth maskCRTRoundBits maskCRTQuotientBits
    omega
  · unfold maskCRTDigits
    omega
  · unfold maskCRTDigits
    omega
  · unfold maskCRTQuotientBits
    omega
  · unfold maskCRTQuotientBits
    omega

theorem maskWriteWidth_poly {k : ℕ → ℕ} (hk : PolynomialWidth k) (C E : ℕ) :
    PolynomialWidth (fun n => Arithmetic.writeWidth C E (k n)) := by
  let c := PolynomialWidth.constant
  have two := (c 2).mul hk
  have oneTwo := (c 1).add two
  exact (oneTwo.add ((oneTwo.mul (c 3)).mul (c (C*8^E)))).add
    ((two.mul (hk.add (c 2))).mul ((c C).mul ((hk.add (c 7)).pow E)))

theorem maskManySumWork_poly {m n : ℕ → ℕ} (hm : PolynomialWidth m) (hn : PolynomialWidth n)
    (C E A B P : ℕ) : PolynomialWidth (fun t => manySumWork C E A B P (m t) (n t)) := by
  let c := PolynomialWidth.constant
  have bp := hm.add (c 2)
  have kp := bp.mul (hn.add (c 1))
  have pads := hn.mul (hm.mul bp)
  have digits := hn.mul ((c 2).mul bp)
  have up := (hm.mul bp).mul ((c 2).mul bp)
  have two := (c 2).mul kp
  exact ((pads.add (pads.mul (c P))).add
    ((digits.add ((((c 3).mul digits).mul (up.add (c 1))).add digits |>.mul
      ((c 1).add ((c C).mul ((up.add (c 7)).pow E))))).add
      ((two.add (two.mul (c P))).add ((two.add (maskWriteWidth_poly kp A B)).add
        (hn.mul (c P))))))

set_option maxHeartbeats 1500000 in
/-- All CRT stages act as clean XOR writes, with a fixed physical depth
bound and polynomial work at the chosen prime-power parameters. -/
theorem maskCRTGeometric_clean :
    ∃ (D : ℕ) (work : ℕ → ℕ), PolynomialWidth work ∧
      ∀ n, DecoderOracle (maskCRTGeometric n) D (work n) := by
  obtain ⟨C,E,P,R⟩ := maskResidueBank_clean
  obtain ⟨A,B,T⟩ := maskCRTArms_clean
  obtain ⟨F,G,L,K,U,S⟩ := maskCRTArmSums_clean
  obtain ⟨V,W,Y,Z,J,H⟩ := maskCRTFinish_clean
  let size := maskCRTPolySize
  let res (j : ℕ) := j+1+(j+1)*P+(3*(j*j)*(j*j+1)+j*j)*(1+C*(j*j+7)^E)
  let terms (j : ℕ) := (3*(2*j*j)*(2*j*j*j+1)+2*j*j)*(1+A*(2*j*j*j+7)^B)
  let finish (j : ℕ) := 4*j+(3*j*(j*j+1)+j)*(1+V*(j*j+7)^W)+j*J+
    Arithmetic.writeWidth Y Z j+j*J
  let work (n : ℕ) :=
    let j := size n
    2*(j*j)+(res j+res j)+(2*(j*j)+terms j)+(j+j+
      (manySumWork F G L K U j j+manySumWork F G L K U j j))+finish j
  have poly : PolynomialWidth work := by
    let c := PolynomialWidth.constant
    have j : PolynomialWidth size := (c 16).mul ((PolynomialWidth.identity.add (c 4)).pow 2)
    have j2 := j.mul j
    have j2x := ((c 2).mul j).mul j
    have j3x := j2x.mul j
    have resPoly : PolynomialWidth (fun n => res (size n)) :=
      (((j.add (c 1)).add ((j.add (c 1)).mul (c P))).add
        (((((c 3).mul j2).mul (j2.add (c 1))).add j2).mul
          ((c 1).add ((c C).mul ((j2.add (c 7)).pow E)))))
    have termsPoly : PolynomialWidth (fun n => terms (size n)) :=
      ((((c 3).mul j2x).mul (j3x.add (c 1))).add j2x).mul
        ((c 1).add ((c A).mul ((j3x.add (c 7)).pow B)))
    have finishPoly : PolynomialWidth (fun n => finish (size n)) :=
      (((((c 4).mul j).add (((((c 3).mul j).mul (j2.add (c 1))).add j).mul
        ((c 1).add ((c V).mul ((j2.add (c 7)).pow W))))).add (j.mul (c J))).add
        (maskWriteWidth_poly j Y Z)).add (j.mul (c J))
    have sumPoly := maskManySumWork_poly j j F G L K U
    exact (((((c 2).mul j2).add (resPoly.add resPoly)).add
      (((c 2).mul j2).add termsPoly)).add ((j.add j).add (sumPoly.add sumPoly))).add finishPoly
  refine ⟨2*(16*manySumDepth)+2*(6*manySumDepth)+
    2*(manySumNativeDepth+manySumNativeDepth)+(15*manySumDepth+2*(Arithmetic.writeDepth+18)),
    work,poly,fun n => ?_⟩
  let s := maskCRTSize n
  let b := maskCRTDigits n
  let h := maskCRTRoundedWidth n
  let Q := maskCRTLimit n
  let q := maskCRTModulus n
  let M := ∏ i, q i
  have residue := R s n b Q q (maskCRTModuli_bounds n)
  have table := T n s h (maskCRTScale n) b q (maskCRTModuli_pair n)
  have sums := S s h n
  have fin := H (maskCRTQuotientBits n) (maskCRTRoundBits n) n M
  obtain ⟨Bank,p,d,w,act⟩ := (residue.disjointPair residue).comp
    (table.comp (sums.comp fin))
  refine ⟨Bank,p,d.trans_eq (by ring),?_,?_⟩
  · apply w.trans
    have bounds := maskCRTPolySize_bounds n
    change n ≤ size n ∧ Q ≤ size n ∧ s ≤ size n ∧ h ≤ size n ∧ b ≤ size n ∧
      2^b ≤ size n ∧ maskCRTQuotientBits n ≤ size n ∧ 2^maskCRTQuotientBits n ≤ size n at bounds
    obtain ⟨nb,Qb,sb,hb,bb,pb,tb,tp⟩ := bounds
    have bp : 2^(2*b) ≤ size n*size n := by
      rw [Nat.mul_comm 2 b,pow_mul,pow_two]
      exact Nat.mul_le_mul pb pb
    have cardO : Fintype.card (CRTArmWords s h n) ≤ 2*(size n*size n) := by
      simp only [CRTArmWords,ManyWords,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      calc
        _ ≤ size n*size n+size n*size n :=
          Nat.add_le_add (Nat.mul_le_mul sb hb) (Nat.mul_le_mul sb nb)
        _ = _ := by ring
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    dsimp only [work,res,terms,finish]
    -- Collect the site counts before applying the common parameter bound.
    have cardO' : Fintype.card (CRTArmWords s h n) ≤ 2*size n*size n :=
      cardO.trans_eq (by ring)
    have o : Fintype.card (CRTArmWords s h n) = s*h+s*n := by
      simp [CRTArmWords,ManyWords,Fintype.card_sum,Fintype.card_prod]
    have ta : 2*b*2^(2*b) ≤ 2*size n*size n*size n := by
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 bb) bp).trans_eq (by ring)
    rw [← o]
    -- Reassociate the width sums to expose the four stage budgets.
    calc
      _ = (s*b+s*b)+
          ((n+1+(n+1)*P+(3*(s*b)*(n*Q+1)+s*b)*(1+C*(n*Q+7)^E))+
            (n+1+(n+1)*P+(3*(s*b)*(n*Q+1)+s*b)*(1+C*(n*Q+7)^E)))+
          (Fintype.card (CRTArmWords s h n)+
            (3*Fintype.card (CRTArmWords s h n)*(2*b*2^(2*b)+1)+Fintype.card (CRTArmWords s h n))*
              (1+A*(2*b*2^(2*b)+7)^B))+
          ((h+n)+(manySumWork F G L K U s h+manySumWork F G L K U s n))+
          (4*n+(3*n*(maskCRTQuotientBits n*2^maskCRTQuotientBits n+1)+n)*
            (1+V*(maskCRTQuotientBits n*2^maskCRTQuotientBits n+7)^W)+n*J+
              Arithmetic.writeWidth Y Z n+n*J) := by ring
      _ ≤ _ := by
        dsimp [manySumWork,Arithmetic.writeWidth]
        rw [← two_mul (s*b)]
        gcongr
  · intro ψ
    rw [act]
    have residueEq : (fun (x : Words n → Bool) =>
        Sum.elim (fun (o : Fin s × Fin b) =>
          ((wordValue (x ∘ Sum.inl)).toNat % q o.1).testBit o.2.val)
          (fun (o : Fin s × Fin b) => ((wordValue (x ∘ Sum.inr)).toNat % q o.1).testBit o.2.val)) =
        maskCRTResidueWords n := rfl
    have stage : (fun x (o : CRTArmWords s h n) =>
        let r := Sum.elim Prod.fst Prod.fst o
        maskCRTArmTable n s h (maskCRTScale n) q (maskCRTModuli_pair n) o
          (wordValue (fun i : Fin b => x (.inl (r,i)))).toNat
          (wordValue (fun i : Fin b => x (.inr (r,i)))).toNat) = maskCRTTerms n := rfl
    rw [residueEq,stage]
    change cleanInput (ψ ∘ writeMove
      (maskCRTFinish (maskCRTQuotientBits n) (maskCRTRoundBits n) n M ∘
        maskCRTSums n ∘ maskCRTTerms n ∘ maskCRTResidueWords n)) = _
    rw [maskCRTGeometric_assembly]


/-- Retain a copy of the input alongside an arbitrary clean XOR write.
The copy and compute inputs occupy distinct ports during the write. -/
theorem mask_keepInput_clean :
    ∃ P, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (f : (I → Bool) → O → Bool) (d w : ℕ), DecoderOracle f d w →
      DecoderOracle (fun x => Sum.elim x (f x)) (3*manySumDepth+d)
        (2*Fintype.card I+3*Fintype.card I*P+w) := by
  obtain ⟨C,E,H⟩ := mask_wire_clean
  let P := C*6^E
  refine ⟨P,fun {I O} _ _ _ _ f d w hf => ?_⟩
  let source : I ⊕ I → Option I := Sum.elim some some
  let copy : I → Option I := some
  obtain ⟨R,p,dep,sz,act⟩ := (H source).comp ((H copy).disjointPair hf)
  refine ⟨R,p,dep.trans_eq (by ring),?_,?_⟩
  · simp only [Fintype.card_sum] at sz
    exact sz.trans_eq (by simp only [P]; ring)
  · intro ψ
    rw [act]
    have eq : (fun x => Sum.elim (fun i => ((copy i).map (x ∘ Sum.inl)).getD false) (f (x ∘ Sum.inr))) ∘
        (fun x o => ((source o).map x).getD false) = fun x => Sum.elim x (f x) := rfl
    rw [eq]

def maskOneSubInput (n : ℕ) : ThresholdLayer.Layer (Fin n) (Words n) where
  arity := Sum.elim (fun _ => 1) (fun _ => 0)
  source o := match o with
    | .inl j => fun _ => j
    | .inr _ => Fin.elim0
  cutoff := Sum.elim (fun _ => 1) (fun j => if j.val = 0 then 0 else 1)
  negate _ := false

theorem maskOneSubInput_value (n : ℕ) (x : Fin n → Bool) :
    (maskOneSubInput n).value x = encode (wordValue x) (1 : BitVec n) := by
  funext j
  rcases j with i|i
  · have bit := congrFun ((wordEquiv n).apply_symm_apply x) i
    change (false ^^ decide (1 ≤ ∑ _ : Fin 1, (x i).toNat)) = (wordEquiv n) (wordValue x) i
    change (wordEquiv n) (wordValue x) i = x i at bit
    rw [bit]
    cases x i <;> simp
  · change (false ^^ decide ((if i.val = 0 then 0 else 1) ≤ ∑ _ : Fin 0, (0 : ℕ))) =
      (BitVec.ofNat n 1).getLsbD i.val
    rw [BitVec.getLsbD_ofNat]
    by_cases h : i.val = 0
    · have hp : 0 < n := by have := i.isLt; omega
      simp [h,hp]
    · have hi : 1 ≤ i.val := by omega
      have hpow : 1 < 2^i.val := (show 1 < 2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) hi)
      have hp := Nat.testBit_lt_two_pow hpow
      simp [h,hp]

def maskOneSub (n : ℕ) (x : Fin n → Bool) : Fin n → Bool :=
  wordEquiv n (1-wordValue x)

theorem maskOneSub_clean :
    ∃ C E A B P, ∀ n, DecoderOracle (maskOneSub n) (3*manySumDepth+2*Arithmetic.writeDepth)
      (4*n+2*n*(C*6^E)+Arithmetic.writeWidth A B n+n*P) := by
  obtain ⟨C,E,H⟩ := maskLayer_clean
  obtain ⟨A,B,W⟩ := Arithmetic.subtraction_write
  obtain ⟨U,V,P⟩ := mask_wire_clean
  refine ⟨C,E,A,B,U*6^V,fun n => ?_⟩
  have layer := H (maskOneSubInput n) 1 (fun o => by cases o <;> simp [maskOneSubInput])
  obtain ⟨R,p,d,w,act⟩ := W n
  have sub : DecoderOracle (SubtractionWrite.subtraction (k := n)) Arithmetic.writeDepth
      (Arithmetic.writeWidth A B n) := by
    refine ⟨R,p,d,w,fun ψ => ?_⟩
    rw [act]
    apply congrArg cleanInput
    funext x
    apply congrArg ψ
    funext j
    cases j <;> simp [CoherentWrite.move,CoherentWrite.controls,writeMove]
  let out (j : Fin n) : Option (Words n) := some (.inr j)
  obtain ⟨Q,q,dep,sz,exactQ⟩ := layer.comp (sub.comp (P out))
  refine ⟨Q,q,dep.trans_eq (by ring),?_,?_⟩
  · simp only [Words,Fintype.card_sum,Fintype.card_fin] at sz
    exact sz.trans_eq (by ring)
  · intro ψ
    rw [exactQ]
    have eq : (fun x (j : Fin n) => ((out j).map x).getD false) ∘ SubtractionWrite.subtraction ∘
        (maskOneSubInput n).value = maskOneSub n := by
      funext x j
      change SubtractionWrite.subtraction ((maskOneSubInput n).value x) (.inr j) = _
      rw [maskOneSubInput_value,SubtractionWrite.subtraction_correct]
      rfl
    rw [← eq]
    rfl


theorem maskCRTGeometric_oneSub (n : ℕ) (x : Words n → Bool) :
    maskCRTGeometric n (Sum.elim (maskOneSub n (x ∘ Sum.inl)) (x ∘ Sum.inr)) =
      wordEquiv n ((wordValue (x ∘ Sum.inr)) *
        ∑ j ∈ Finset.range n, (1-wordValue (x ∘ Sum.inl))^j) := by
  let a := 1-wordValue (x ∘ Sum.inl)
  let c := wordValue (x ∘ Sum.inr)
  let y : Words n → Bool := Sum.elim (wordEquiv n a) (x ∘ Sum.inr)
  have left : wordValue (y ∘ Sum.inl) = a := (wordEquiv n).symm_apply_apply _
  have right : wordValue (y ∘ Sum.inr) = c := rfl
  change maskCRTGeometric n y = _
  unfold maskCRTGeometric
  rw [left,right]
  apply congrArg (wordEquiv n)
  have injective : Function.Injective (wordResidue (k := n)) := by
    intro u v eq
    apply BitVec.eq_of_toNat_eq
    simpa [wordResidue,ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using
      congrArg ZMod.val eq
  apply injective
  simp only [wordResidue,BitVec.toNat_ofNat,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow]
  change ((c.toNat : ZMod (2^n)) * ∑ j ∈ Finset.range n, (a.toNat : ZMod (2^n))^j) =
    wordResidue (c * ∑ j ∈ Finset.range n, a^j)
  rw [mask_wordResidue_mul,mask_wordResidue_sum]
  have power (j : ℕ) : wordResidue (a^j) = wordResidue a ^ j := by
    induction j with
    | zero => simpa only [pow_zero] using mask_wordResidue_one n
    | succ j ih => rw [pow_succ,pow_succ,mask_wordResidue_mul,ih]
  change wordResidue c * (∑ j ∈ Finset.range n, wordResidue a^j) =
    wordResidue c * ∑ j ∈ Finset.range n, wordResidue (a^j)
  simp only [power]

/-- Unconditional quotient write for nonempty words. All tables are
over the internal finite prime-power construction and the final even
branch is a native rejection layer. -/
theorem mask_quotient_clean :
    ∃ (D : ℕ) (work : ℕ → ℕ), PolynomialWidth work ∧
      ∀ n, DecoderOracle (guardedMaskQuotient (n+1)) D (work (n+1)) := by
  obtain ⟨D,w,pw,geo⟩ := maskCRTGeometric_clean
  obtain ⟨C,E,A,B,P,sub⟩ := maskOneSub_clean
  obtain ⟨U,V,W⟩ := mask_wire_clean
  obtain ⟨J,keep⟩ := mask_keepInput_clean
  obtain ⟨F,G,guard⟩ := maskCRTGuard_clean
  let Wc := U*6^V
  let work (k : ℕ) :=
    7*k+6*k*J +
      (2*k+(4*k+2*k*(C*6^E)+Arithmetic.writeWidth A B k+k*P+k*Wc)+w k) +
      (2*k+2*k*Wc+(k+1)*(F*7^G))
  have poly : PolynomialWidth work := by
    let c := PolynomialWidth.constant
    let j := PolynomialWidth.identity
    have two := (c 2).mul j
    have four := (c 4).mul j
    have subw := (((four.add (two.mul (c (C*6^E)))).add (maskWriteWidth_poly j A B)).add (j.mul (c P)))
    exact (((((c 7).mul j).add (((c 6).mul j).mul (c J))).add
      ((two.add (subw.add (j.mul (c Wc)))).add pw)).add
      ((two.add (two.mul (c Wc))).add ((j.add (c 1)).mul (c (F*7^G)))))
  refine ⟨6*manySumDepth+2*(2*(4*manySumDepth+2*Arithmetic.writeDepth)+D)+5*manySumDepth,
    work,poly,fun n => ?_⟩
  let k := n+1
  let same (i : Fin k) : Option (Fin k) := some i
  let out (o : Words k) : Option (Words k ⊕ Fin k) :=
    Sum.elim (fun i => some (.inl (.inl i))) (fun i => some (.inr i)) o
  have candidate := ((sub k).disjointPair (W same)).comp (geo k)
  have retained := keep _ _ _ candidate
  obtain ⟨R,p,d,s,act⟩ := retained.comp ((W out).comp (guard n))
  refine ⟨R,p,?_,?_,?_⟩
  · -- The retain pass is replayed by the final guarded write.
    exact d.trans (by omega)
  · simp only [Words,Fintype.card_sum,Fintype.card_fin] at s
    apply s.trans_eq
    dsimp only [work,Wc,k]
    ring
  · intro ψ
    rw [act]
    have formula :
        (maskCRTGuard n ∘ (fun x o => ((out o).map x).getD false)) ∘
          (fun (x : Words k → Bool) => Sum.elim x
            (maskCRTGeometric k (Sum.elim (maskOneSub k (x ∘ Sum.inl))
              (fun o => ((same o).map (x ∘ Sum.inr)).getD false)))) =
          guardedMaskQuotient k := by
      funext x j
      let g := maskCRTGeometric k (Sum.elim (maskOneSub k (x ∘ Sum.inl)) (x ∘ Sum.inr))
      have a : (wordValue (x ∘ Sum.inl)).getLsbD 0 = x (.inl 0) :=
        congrFun ((wordEquiv k).apply_symm_apply (x ∘ Sum.inl)) 0
      have eq := maskCRTGeometric_oneSub k x
      cases j with
      | inl j =>
        change (x (.inl 0) && g j) = _
        rw [show g = _ from eq]
        unfold guardedMaskQuotient
        rw [a]
        rfl
      | inr j =>
        change (!x (.inl 0)) = _
        unfold guardedMaskQuotient
        rw [a]
        rfl
    rw [← formula]
    rfl

end

end DepthReduction.Exact.CatalyticQFT
