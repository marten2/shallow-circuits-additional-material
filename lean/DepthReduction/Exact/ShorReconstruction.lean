module

public import DepthReduction.Exact.ShorResidues
public import DepthReduction.Exact.IntervalFlags

/-! # Clean CRT reconstruction and bounded remainder -/

@[expose] public section

namespace DepthReduction.Exact.ShorModExp

open Circuit ThresholdLayer DyadicCatalysis CatalyticQFT SubtractionPreparation
open SmallRegister

noncomputable section

private theorem word_bits (n a : ℕ) :
    wordValue (fun i : Fin n => a.testBit i.val) = BitVec.ofNat n a := by
  apply (wordEquiv n).injective
  change (wordEquiv n) ((wordEquiv n).symm _) = _
  rw [Equiv.apply_symm_apply]
  funext i
  change a.testBit i.val = (BitVec.ofNat n a).getLsbD i.val
  rw [BitVec.getLsbD_ofNat]
  simp [i.isLt]

private theorem word_bits_toNat (n a : ℕ) (h : a < 2^n) :
    (wordValue (fun i : Fin n => a.testBit i.val)).toNat = a := by
  rw [word_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem addressWord_bits (n a : ℕ) :
    IntervalFlags.addressWord n a = fun i : Fin n => a.testBit i.val := by
  induction n generalizing a with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [IntervalFlags.addressWord,Nat.testBit_zero]
    · simp only [IntervalFlags.addressWord,Fin.cons_succ,ih,Fin.val_succ]
      rw [← Nat.testBit_div_two_pow]

theorem addressValue_toNat (n : ℕ) (x : Fin n → Bool) :
    IntervalFlags.addressValue n x = (wordValue x).toNat := by
  let a := IntervalFlags.addressValue n x
  have word : (fun i : Fin n => a.testBit i.val) = x :=
    (addressWord_bits n a).symm.trans (IntervalFlags.addressWord_value n x)
  change a = (wordValue x).toNat
  conv_rhs => rw [← word,word_bits_toNat n a (IntervalFlags.addressValue_lt n x)]

def railsLayer (w : ℕ) : Layer (Fin w) (IntervalFlags.Literal w) :=
  ⟨fun _ => 1,fun o _ => o.1,fun _ => 1,fun o => !o.2⟩

theorem railsLayer_value (w : ℕ) : (railsLayer w).value = IntervalFlags.literalValues := by
  funext x o
  rcases o with ⟨i,b⟩
  have wt : WeightProbe.weight (fun _ : Fin 1 => x i) = (x i).toNat := by
    simp [WeightProbe.weight]
  change xor (!b) (decide (1 ≤ WeightProbe.weight (fun _ : Fin 1 => x i))) = decide (x i = b)
  rw [wt]
  cases x i <;> cases b <;> decide

def remainderFlags (s w N : ℕ) (x : Fin w → Bool) : Fin (s+1) → Bool :=
  fun j => decide (j.val*N ≤ (wordValue x).toNat ∧ (wordValue x).toNat < (j.val+1)*N)

theorem remainder_flags_clean :
    ∃ B C E, ∀ s w N : ℕ, DecoderOracle (remainderFlags s w N)
      (2*manySumDepth+70*Manuscript.depthBound+246)
      (2*w+2*w*B+((s+1)*(2*(w+1)))*(C*(w+6)^E)) := by
  obtain ⟨A,F,H⟩ := maskLayer_clean
  obtain ⟨C,E,I⟩ := IntervalFlags.native_interval_flags
  refine ⟨A*6^F,C,E,fun s w N => ?_⟩
  let lo (j : Fin (s+1)) := j.val*N
  let hi (j : Fin (s+1)) := (j.val+1)*N
  obtain ⟨R,p,dp,wp,act,flag⟩ := I w lo hi
  have f : DecoderOracle (CoherentWrite.values (fun j => IntervalFlags.intervalPoly w (lo j) (hi j)))
      (70*Manuscript.depthBound+246) (((s+1)*(2*(w+1)))*(C*(w+6)^E)) := by
    refine ⟨R,p,dp,?_,?_⟩
    · simp only [Fintype.card_sum,Fintype.card_fin] at wp
      omega
    · intro ψ
      rw [act]
      apply congrArg cleanInput
      funext x
      apply congrArg ψ
      funext j
      cases j <;> simp [CoherentWrite.move,CoherentWrite.controls,writeMove]
  have rails := H (railsLayer w) 1 (fun _ => le_rfl)
  rw [railsLayer_value] at rails
  obtain ⟨S,q,d,v,h⟩ := rails.comp f
  refine ⟨S,q,d.trans_eq (by ring),?_,?_⟩
  · simpa only [IntervalFlags.Literal,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.mul_comm w 2] using v
  · intro ψ
    rw [h]
    have eq : CoherentWrite.values (fun j => IntervalFlags.intervalPoly w (lo j) (hi j)) ∘
        IntervalFlags.literalValues = remainderFlags s w N := by
      funext x j
      rw [Function.comp_apply, flag x j (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        addressValue_toNat]
      rfl
    rw [eq]

def correctionSupport (s w N : ℕ) (j : Fin w) : Finset (Fin (s+1)) :=
  Finset.univ.filter (fun k => (-(BitVec.ofNat w (k.val*N))).getLsbD j.val)

def correctionRows (s w N : ℕ) : Layer (Fin (s+1)) (Fin w) where
  arity j := (correctionSupport s w N j).card
  source j i := ((correctionSupport s w N j).equivFin.symm i).val
  cutoff _ := 1
  negate _ := false

private theorem correctionRows_oneHot (s w N : ℕ) (k : Fin (s+1)) :
    (correctionRows s w N).value (fun j => decide (j = k)) =
      wordEquiv w (-(BitVec.ofNat w (k.val*N))) := by
  funext j
  let S := correctionSupport s w N j
  rw [Layer.value]
  change xor false (decide (1 ≤ ∑ i : Fin S.card, (decide ((S.equivFin.symm i).val = k)).toNat)) =
    (-(BitVec.ofNat w (k.val*N))).getLsbD j.val
  rw [Bool.false_xor]
  rw [S.equivFin.symm.sum_comp (fun i : S => (decide (i.val = k)).toNat)]
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => (decide (i = k)).toNat)]
  have indicator (i : Fin (s+1)) : (decide (i = k)).toNat = if i = k then 1 else 0 := by
    by_cases e : i = k <;> simp [e]
  simp only [indicator,Finset.sum_ite_eq']
  have mem : k ∈ S ↔ (-(BitVec.ofNat w (k.val*N))).getLsbD j.val = true := by
    simp only [S,correctionSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show (if k ∈ S then 1 else 0) =
    ((-(BitVec.ofNat w (k.val*N))).getLsbD j.val).toNat from by
      rw [ite_congr (propext mem) (fun _ => rfl) (fun _ => rfl)]
      cases (-(BitVec.ofNat w (k.val*N))).getLsbD j.val <;> rfl]
  cases (-(BitVec.ofNat w (k.val*N))).getLsbD j.val <;> rfl

private theorem remainderFlags_oneHot (s w N : ℕ) (x : Fin w → Bool) (pos : 0 < N)
    (bound : (wordValue x).toNat < (s+1)*N) :
    remainderFlags s w N x = fun j => decide (j = ⟨(wordValue x).toNat/N,
      (Nat.div_lt_iff_lt_mul pos).mpr bound⟩) := by
  funext j
  unfold remainderFlags
  congr 1
  apply propext
  constructor
  · rintro ⟨lo,hi⟩
    apply Fin.ext
    change j.val = (wordValue x).toNat/N
    have a := (Nat.le_div_iff_mul_le pos).mpr lo
    have b := (Nat.div_lt_iff_lt_mul pos).mpr hi
    omega
  · rintro rfl
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

def remainderRead (s w n N : ℕ) (hn : n ≤ w) (x : Fin w → Bool) (j : Fin n) : Bool :=
  Subtraction.addition
    (Sum.elim x ((correctionRows s w N).value (remainderFlags s w N x)))
    (.inr (Fin.castLE hn j))

theorem remainderRead_correct (s w n N : ℕ) (hn : n ≤ w) (x : Fin w → Bool)
    (pos : 0 < N) (bound : (wordValue x).toNat < (s+1)*N) :
    remainderRead s w n N hn x = fun j => ((wordValue x).toNat % N).testBit j.val := by
  let a := wordValue x
  let k : Fin (s+1) := ⟨a.toNat/N,(Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  have one : remainderFlags s w N x = fun j => decide (j = k) :=
    remainderFlags_oneHot s w N x pos bound
  have input : Sum.elim x ((correctionRows s w N).value (remainderFlags s w N x)) =
      encode a (-(BitVec.ofNat w (k.val*N))) := by
    rw [one,correctionRows_oneHot]
    change Sum.elim x _ = Sum.elim (wordEquiv w a) _
    have left : wordEquiv w a = x := (wordEquiv w).apply_symm_apply x
    rw [left]
    rfl
  have eq : a = BitVec.ofNat w (a.toNat % N)+BitVec.ofNat w (k.val*N) := by
    rw [← BitVec.ofNat_add]
    have decomp := Nat.mod_add_div a.toNat N
    rw [Nat.mul_comm N] at decomp
    rw [show a.toNat % N+k.val*N = a.toNat from decomp,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have add : a+(-BitVec.ofNat w (k.val*N)) = BitVec.ofNat w (a.toNat%N) := by
    rw [BitVec.add_neg_eq_sub]
    exact (BitVec.sub_eq_iff_eq_add).mpr eq
  funext j
  unfold remainderRead
  rw [input,Subtraction.addition_correct]
  change ((-BitVec.ofNat w (k.val*N)) + a).getLsbD j.val = _
  rw [BitVec.add_comm,add,BitVec.getLsbD_ofNat]
  simp [j.isLt.trans_le hn,a]

def remainderDepth : ℕ :=
  2*(manySumDepth+(3*manySumDepth+70*Manuscript.depthBound+246)+2*manySumDepth)+
    (Arithmetic.writeDepth+18)*2+manySumDepth

def remainderWork (B C E A F G H P : ℕ) (s w n : ℕ) : ℕ :=
  2*w*P+(2*w+(w*P+(2*w+2*w*B+((s+1)*(2*(w+1)))*(C*(w+6)^E))))+
    ((w+(s+1))+(w*P+w*(G*(s+6)^H)))+
    (2*w+(Arithmetic.writeWidth A F w+(2*w+n*P)))

set_option maxHeartbeats 900000 in
theorem remainder_clean :
    ∃ B C E A F G H P, ∀ s w n N (hn : n ≤ w),
      DecoderOracle (remainderRead s w n N hn) remainderDepth
        (remainderWork B C E A F G H P s w n) := by
  obtain ⟨B,C,E,I⟩ := remainder_flags_clean
  obtain ⟨A,F,add⟩ := mask_add_write
  obtain ⟨G,H,Q⟩ := maskLayer_clean
  obtain ⟨U,V,wire⟩ := mask_wire_clean
  let P := U*6^V
  refine ⟨B,C,E,A,F,G,H,P,fun s w n N hn => ?_⟩
  let split : Fin w ⊕ Fin w → Option (Fin w) := Sum.elim some some
  let keep (i : Fin w) : Option (Fin w) := some i
  let read (i : Fin n) : Option (Words w) := some (.inr (Fin.castLE hn i))
  have rows : ∀ o, (correctionRows s w N).arity o ≤ s+1 := by
    intro o
    change (correctionSupport s w N o).card ≤ s+1
    simpa only [Fintype.card_fin] using Finset.card_le_univ (correctionSupport s w N o)
  obtain ⟨R,p,d,v,act⟩ := (wire split).comp
    (((wire keep).disjointPair (I s w N)).comp
      (((wire keep).disjointPair (Q _ (s+1) rows)).comp ((add w).comp (wire read))))
  refine ⟨R,p,?_,?_,?_⟩
  · exact d.trans_eq (by unfold remainderDepth; ring)
  · apply v.trans_eq
    simp only [Fintype.card_sum,Fintype.card_fin,Words,remainderWork,P]
    ring
  · intro ψ
    rw [act]
    apply congrArg cleanInput
    apply congrArg (fun f => ψ ∘ writeMove f)
    funext x j
    rfl

def armSplit (s h n : ℕ) :
    ManyWords s h ⊕ ManyWords s n → Option (Fin s × (Fin h ⊕ Fin n)) :=
  Sum.elim (fun j => some (j.1,.inl j.2)) (fun j => some (j.1,.inr j.2))

def extendCorrection (s n w : ℕ) :
    ManyWords (s+1) w → Option (Fin n ⊕ ManyWords s n) :=
  fun j => if h : j.2.val < n then
    j.1.cases (some (.inl ⟨j.2.val,h⟩)) (fun i => some (.inr (i,⟨j.2.val,h⟩)))
    else none

def reconstructionFinish (s b d n w M N : ℕ)
    (x : Fin s × (Fin (b+d) ⊕ Fin n) → Bool) : Fin w → Bool :=
  let rounded := manySumFunction s (b+d) (fun j => x (j.1,.inl j.2))
  let correction (j : Fin n) :=
    (-(((wordValue rounded).toNat/2^d : ℕ) : ZMod N)*(M : ZMod N)).val.testBit j.val
  let y := Sum.elim correction (fun j : ManyWords s n => x (j.1,.inr j.2))
  manySumFunction (s+1) w (fun j => ((extendCorrection s n w j).map y).getD false)

def reconstructionFinishDepth : ℕ := 20*manySumDepth+3*manySumNativeDepth

def reconstructionFinishWork (C E A B P U V J : ℕ) (s b d n w : ℕ) : ℕ :=
  let h := b+d
  let arms := s*n
  ((s*h+arms)*J+(s*h+arms))+
    (manySumWork C E A B P s h+arms*J+(h+arms))+
    (((3*n*(b*2^b+1)+n)*(1+U*(b*2^b+7)^V))+arms*J+(n+arms))+
    ((s+1)*w*(J+1)+manySumWork C E A B P (s+1) w)

theorem reconstruction_finish_clean :
    ∃ C E A B P U V J, ∀ s b d n w M N,
      DecoderOracle (reconstructionFinish s b d n w M N) reconstructionFinishDepth
        (reconstructionFinishWork C E A B P U V J s b d n w) := by
  obtain ⟨C,E,A,B,P,S⟩ := mask_manySum_clean
  obtain ⟨U,V,Q⟩ := reconstruction_correction_clean
  obtain ⟨H,K,W⟩ := mask_wire_clean
  let J := H*6^K
  refine ⟨C,E,A,B,P,U,V,J,fun s b d n w M N => ?_⟩
  let identity (i : ManyWords s n) : Option (ManyWords s n) := some i
  obtain ⟨R,p,dp,wp,hp⟩ := (W (armSplit s (b+d) n)).comp
    (((S s (b+d)).disjointPair (W identity)).comp
      (((Q b d n M N).disjointPair (W identity)).comp
        ((W (extendCorrection s n w)).comp (S (s+1) w))))
  refine ⟨R,p,?_,?_,?_⟩
  · exact dp.trans_eq (by unfold reconstructionFinishDepth; ring)
  · apply wp.trans_eq
    simp only [reconstructionFinishWork,J,ManyWords,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  · intro ψ
    rw [hp]
    apply congrArg cleanInput
    apply congrArg (fun f => ψ ∘ writeMove f)
    funext x j
    simp [Function.comp_def,armSplit,identity,reconstructionFinish]

private theorem zeroExtend_bits (n w a : ℕ) (ha : a < 2^n) (j : Fin w) :
    (if h : j.val < n then a.testBit (⟨j.val,h⟩ : Fin n).val else false) = a.testBit j.val := by
  by_cases h : j.val < n
  · simp [h]
  · rw [dite_eq_right h]
    symm
    exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem reconstructionFinish_bits (s b d n w M N : ℕ) (hn : n ≤ w) (pos : 0 < N)
    (hN : N ≤ 2^n) (rounded unsigned : Fin s → ℕ)
    (rh : ∀ i, rounded i < 2^(b+d)) (uh : ∀ i, unsigned i < N)
    (sumFit : (∑ i, rounded i) < 2^(b+d)) :
    reconstructionFinish s b d n w M N
      (fun j => Sum.elim (fun i : Fin (b+d) => (rounded j.1).testBit i.val)
        (fun i : Fin n => (unsigned j.1).testBit i.val) j.2) =
      fun j => ((∑ i, unsigned i)+
        (-(((∑ i, rounded i)/2^d : ℕ) : ZMod N)*(M : ZMod N)).val).testBit j.val := by
  let T := ∑ i, rounded i
  let correction := (-((T/2^d : ℕ) : ZMod N)*(M : ZMod N)).val
  let x (j : Fin s × (Fin (b+d) ⊕ Fin n)) :=
    Sum.elim (fun i : Fin (b+d) => (rounded j.1).testBit i.val)
      (fun i : Fin n => (unsigned j.1).testBit i.val) j.2
  let : NeZero N := ⟨pos.ne'⟩
  have co : correction < N := ZMod.val_lt _
  have sumRead : manySumFunction s (b+d) (fun j => x (j.1,.inl j.2)) =
      fun j => T.testBit j.val := by
    funext j
    unfold x manySumFunction
    simp only [Sum.elim_inl,word_bits_toNat _ _ (rh _),T]
  have totalRead (j : ManyWords (s+1) w) :
      ((extendCorrection s n w j).map
        (Sum.elim (fun z : Fin n => correction.testBit z.val)
          (fun i : ManyWords s n => x (i.1,.inr i.2)))).getD false =
      (Fin.cases (motive := fun _ => ℕ) correction unsigned j.1).testBit j.2.val := by
    rcases j with ⟨i,j⟩
    cases i using Fin.cases with
    | zero =>
      have eq := zeroExtend_bits n w correction (co.trans_le hN) j
      by_cases h : j.val < n <;> simp [extendCorrection,h] at eq ⊢; exact eq
    | succ k =>
      have eq := zeroExtend_bits n w (unsigned k) ((uh k).trans_le hN) j
      by_cases h : j.val < n <;> simp [extendCorrection,h,x] at eq ⊢; exact eq
  funext j
  change reconstructionFinish s b d n w M N x j = _
  unfold reconstructionFinish
  rw [sumRead,word_bits_toNat _ _ sumFit]
  change manySumFunction (s+1) w _ j = ((∑ i, unsigned i)+correction).testBit j.val
  unfold manySumFunction
  have each (i : Fin (s+1)) : (wordValue (fun j : Fin w =>
      ((extendCorrection s n w (i,j)).map (Sum.elim (fun z : Fin n => correction.testBit z.val)
        (fun ij : ManyWords s n => x (ij.1,.inr ij.2)))).getD false)).toNat =
      (Fin.cases (motive := fun _ => ℕ) correction unsigned i) := by
    have hit : (Fin.cases (motive := fun _ => ℕ) correction unsigned i) < 2^w := by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact (co.trans_le hN).trans_le (Nat.pow_le_pow_right (by decide) hn)
      · exact ((uh _).trans_le hN).trans_le (Nat.pow_le_pow_right (by decide) hn)
    rw [show (fun j : Fin w => _) = (fun j : Fin w => ((Fin.cases (motive := fun _ => ℕ) correction unsigned i)).testBit j.val)
      from funext (fun j => totalRead (i,j)),word_bits_toNat _ _ hit]
  have readSum : (∑ i : Fin (s+1), Fin.cases (motive := fun _ => ℕ) correction unsigned i) =
      (∑ i, unsigned i)+correction := by
    rw [Fin.sum_univ_succ,Fin.cases_zero,Nat.add_comm]
    simp only [Fin.cases_succ]
  rw [← readSum]
  apply congrArg (fun a : ℕ => a.testBit j.val)
  apply Finset.sum_congr rfl
  intro i _
  exact each i

def selectedResidueBits {r s : ℕ} (a : Fin r → ℕ) (q : Fin s → ℕ) (b : ℕ)
    (x : Fin r → Bool) (o : Fin s × Fin b) : Bool :=
  (selectedProduct a x % q o.1).testBit o.2.val

def reconstructionArmBits {s : ℕ} (q : Fin s → ℕ)
    (pair : Pairwise (fun i j => (q i).Coprime (q j))) (b h n D N : ℕ)
    (x : Fin s × Fin b → Bool) (o : Fin s × (Fin h ⊕ Fin n)) : Bool :=
  let a := (wordValue (fun i => x (o.1,i))).toNat
  let u := maskCRTTable (q o.1) (maskCRTWeight q o.1) (a % q o.1)
    (maskCRTWeight_coprime q pair o.1)
  let v : ℕ := ⌈(D : ℝ)*(u : ℝ)/(q o.1 : ℝ)⌉₊
  let z := (u*maskCRTWeight q o.1) % N
  Sum.elim (fun i : Fin h => v.testBit i.val) (fun i : Fin n => z.testBit i.val) o.2

def selectedCRTValue {r : ℕ} (a : Fin r → ℕ) (n N : ℕ) : (Fin r → Bool) → Fin n → Bool :=
  let K := 2*(r*n+4)
  let s := oddBankSize K
  let b := Nat.clog 2 (K+1)
  let c := Nat.clog 2 (s+1)
  let d := c+2
  let h := c+1+d
  let w := n+c
  let q := oddBankModulus K
  let M := ∏ i, q i
  let pair := oddBankModulus_coprime (K := K) (by dsimp [K]; omega)
  remainderRead s w n N (Nat.le_add_right ..) ∘ reconstructionFinish s (c+1) d n w M N ∘
    reconstructionArmBits q pair b h n (2^d) N ∘ selectedResidueBits a q b

set_option maxHeartbeats 900000 in
theorem selectedCRTValue_correct {r : ℕ} (a : Fin r → ℕ) (n N : ℕ)
    (pos : 0 < N) (hN : N ≤ 2^n) (factors : ∀ i, a i ≤ 2^n) :
    selectedCRTValue a n N = fun x => modularBits n N (selectedProduct a x) := by
  funext x j
  let K := 2*(r*n+4)
  let s := oddBankSize K
  let b := Nat.clog 2 (K+1)
  let c := Nat.clog 2 (s+1)
  let d := c+2
  let h := c+1+d
  let w := n+c
  let q := oddBankModulus K
  let D : ℕ := 2^d
  let Ptot := ∏ i, q i
  have hK : 7 ≤ K := by dsimp [K]; omega
  have specs (i : Fin s) := oddBankPrime_properties hK i
  have pairs := oddBankModulus_coprime hK
  have qt (i : Fin s) : 0 < q i := Nat.pow_pos (specs i).1.pos
  have hn : n ≤ w := Nat.le_add_right ..
  let X := selectedProduct a x
  let u (i : Fin s) := maskCRTTable (q i) (maskCRTWeight q i) (X%q i)
    (maskCRTWeight_coprime q pairs i)
  let v (i : Fin s) : ℕ := ⌈(D : ℝ)*(u i : ℝ)/(q i : ℝ)⌉₊
  let arm (i : Fin s) : ℕ := (u i*maskCRTWeight q i)%N
  let total := (∑ i, arm i)+(-(((∑ i, v i)/D : ℕ) : ZMod N)*(Ptot : ZMod N)).val
  let xr (o : Fin s × Fin b) := (X%q o.1).testBit o.2.val
  let xa (o : Fin s × (Fin h ⊕ Fin n)) :=
    Sum.elim (fun i : Fin h => (v o.1).testBit i.val) (fun i : Fin n => (arm o.1).testBit i.val) o.2
  have xaEq (o : Fin s × (Fin h ⊕ Fin n)) :
      (wordValue (fun i => xr (o.1,i))).toNat = X%q o.1 := by
    apply word_bits_toNat b (X%q o.1)
    have lt := (Nat.mod_lt X (qt o.1)).trans_le (specs o.1).2.2
    exact lt.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_pow_clog (by decide) _))
  have bound : (∑ i, v i)/D ≤ s ∧ total < (s+1)*N ∧ total%N = X%N :=
    selected_product_crt_correct a n N pos factors x
  have termBound (i : Fin s) : v i ≤ D := by
    have hu := (maskCRTTable_modEq (q i) (maskCRTWeight q i) (X%q i)
      (maskCRTWeight_coprime q pairs i) (qt i)).1
    have hq : (0 : ℝ) < q i := by exact_mod_cast qt i
    have hsmall : (u i : ℝ) ≤ q i := by exact_mod_cast hu.le
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have Dpos : 0 < D := Nat.pow_pos (by decide)
  have fit : (s+1)*D ≤ 2^h := by
    change (s+1)*2^d ≤ 2^(c+1+d)
    rw [pow_add 2 (c+1) d]
    have first : s+1 ≤ 2^c := Nat.le_pow_clog (by decide : 1 < 2) _
    exact Nat.mul_le_mul_right _ (first.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  have sumFit : (∑ i, v i) < 2^h :=
    ((Nat.div_lt_iff_lt_mul Dpos).mp (Nat.lt_succ_of_le bound.1)).trans_le fit
  have termFit (i : Fin s) : v i < 2^h := by
    apply (termBound i).trans_lt
    change 2^d < 2^(c+1+d)
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have totalFit : total < 2^w := by
    refine bound.2.1.trans_le ?_
    rw [show 2^w = 2^c*2^n by dsimp [w]; rw [pow_add,Nat.mul_comm]]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hN
  have reconstruct : reconstructionFinish s (c+1) d n w Ptot N xa =
      fun j => total.testBit j.val :=
    reconstructionFinish_bits s (c+1) d n w Ptot N hn pos hN v arm termFit
      (fun _ => Nat.mod_lt _ pos) sumFit
  have final := congrFun (remainderRead_correct s w n N hn (fun i => total.testBit i.val) pos
    (by rw [word_bits_toNat _ _ totalFit]; exact bound.2.1)) j
  rw [word_bits_toNat _ _ totalFit,bound.2.2] at final
  dsimp only [selectedCRTValue,Function.comp_apply]
  change remainderRead s w n N hn (reconstructionFinish s (c+1) d n w Ptot N _) j = _
  have ae : (fun (o : Fin s × (Fin h ⊕ Fin n)) =>
      let a := (wordValue (fun i => xr (o.1,i))).toNat
      let u := maskCRTTable (q o.1) (maskCRTWeight q o.1) (a % q o.1)
        (maskCRTWeight_coprime q pairs o.1)
      let v : ℕ := ⌈(D : ℝ)*(u : ℝ)/(q o.1 : ℝ)⌉₊
      let z := (u*maskCRTWeight q o.1) % N
      Sum.elim (fun i : Fin h => v.testBit i.val) (fun i : Fin n => z.testBit i.val) o.2) = xa := by
    funext o
    dsimp only
    rw [xaEq,Nat.mod_mod]
  exact (congrArg (fun χ => remainderRead s w n N hn (reconstructionFinish
    s (c+1) d n w Ptot N χ) j) ae).trans
    ((congrArg (fun χ => remainderRead s w n N hn χ j) reconstruct).trans final)

def productDepth : ℕ :=
  32*manySumDepth + 2*reconstructionFinishDepth + remainderDepth

def crtResidueWork (C E P r s b K : ℕ) : ℕ :=
  let h := K+(r*K+1)*K
  r+1+(r+1)*P+(3*(s*b)*(r*h+1)+s*b)*(1+C*(r*h+7)^E)

def crtArmWork (C E P s b h n K : ℕ) : ℕ :=
  s*b+1+(s*b+1)*P+(3*(s*(h+n))*(b*K+1)+s*(h+n))*(1+C*(b*K+7)^E)

set_option maxHeartbeats 900000 in
theorem selected_product_clean :
    ∃ C E P U V J S F A B Z Y Q R L M I G O H T W,
      ∀ {r : ℕ} (a : Fin r → ℕ) n N, 0 < N → N ≤ 2^n → (∀ i, a i ≤ 2^n) →
      let K := 2*(r*n+4)
      let s := oddBankSize K
      let b := Nat.clog 2 (K+1)
      let c := Nat.clog 2 (s+1)
      let d := c+2
      let h := c+1+d
      let w := n+c
      DecoderOracle (fun x => modularBits n N (selectedProduct a x)) productDepth
        ((s*b+crtResidueWork C E P r s b K)+
          (s*(h+n)+crtArmWork U V J s b h n K)+
          (w+reconstructionFinishWork S F A B Z Y Q R s (c+1) d n w)+
          remainderWork L M I G O H T W s w n) := by
  obtain ⟨C,E,P,residue⟩ := selected_product_residue_bank_clean
  obtain ⟨U,V,J,arms⟩ := reconstruction_arms_clean
  obtain ⟨S,F,A,B,Z,Y,Q,R,finish⟩ := reconstruction_finish_clean
  obtain ⟨L,M,I,G,O,H,T,W,remainder⟩ := remainder_clean
  -- Keep the witnesses from the final remainder compiler independent of the earlier stages.
  refine ⟨C,E,P,U,V,J,S,F,A,B,Z,Y,Q,R,L,M,I,G,O,H,T,W,?_⟩
  intro r a n N pos hN factors K s b c d h w
  let p := oddBankPrime K
  let e := oddBankExponent K
  let q := oddBankModulus K
  let D : ℕ := 2^d
  let Ptot := ∏ i, q i
  have hK : 7 ≤ K := by dsimp [K]; omega
  have specs (i : Fin s) := oddBankPrime_properties hK i
  have pairs := oddBankModulus_coprime hK
  have qt (i : Fin s) : 0 < q i := Nat.pow_pos (specs i).1.pos
  have hr := residue a s b K p e specs
  have ha := arms s b h n K D N q (fun i => ⟨qt i,(specs i).2.2⟩) pairs
  have hf := finish s (c+1) d n w Ptot N
  have hn : n ≤ w := Nat.le_add_right ..
  have hh := remainder s w n N hn
  obtain ⟨T',out,dep,mem,act⟩ := hr.comp (ha.comp (hf.comp hh))
  refine ⟨T',out,?_,?_,?_⟩
  · exact dep.trans_eq (by unfold productDepth; ring)
  · apply mem.trans_eq
    simp only [crtResidueWork,crtArmWork,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum,h]
    ring
  · intro ψ
    rw [act]
    apply congrArg cleanInput
    apply congrArg (fun f => ψ ∘ writeMove f)
    funext x j
    exact congrFun (congrFun (selectedCRTValue_correct a n N pos hN factors) x) j

open AbsoluteCollapse in
private theorem crtPowClog_bound (m : ℕ) : 2^(Nat.clog 2 m) ≤ 2*(m+1) := by
  by_cases small : m ≤ 1
  · have eq : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one small 2
    rw [eq,pow_zero]
    omega
  · have pos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
    have lt : 2^(Nat.clog 2 m-1) < m := Nat.pow_pred_clog_lt_self 2 (by omega)
    calc
      2^(Nat.clog 2 m) = 2^(Nat.clog 2 m-1)*2 := by
        rw [← pow_succ,show Nat.clog 2 m-1+1 = Nat.clog 2 m by omega]
      _ ≤ m*2 := Nat.mul_le_mul_right _ lt.le
      _ ≤ _ := by omega

private def finishEnvelope (C E A B P U V J v : ℕ) : ℕ :=
  ((v*v+v*v)*J+(v*v+v*v))+
    (manySumWork C E A B P v v+v*v*J+(v+v*v))+
    (((3*v*(v*v+1)+v)*(1+U*(v*v+7)^V))+v*v*J+(v+v*v))+
    (v*v*(J+1)+manySumWork C E A B P v v)

private theorem finishEnvelope_bound (C E A B P U V J s b d n w v : ℕ)
    (hs : s+1 ≤ v) (hb : b ≤ v) (hh : b+d ≤ v) (hpow : 2^b ≤ v) (hn : n ≤ v) (hw : w ≤ v) :
    reconstructionFinishWork C E A B P U V J s b d n w ≤ finishEnvelope C E A B P U V J v := by
  have hsmall : s ≤ v := (Nat.le_succ _).trans hs
  unfold reconstructionFinishWork finishEnvelope manySumWork Arithmetic.writeWidth
  dsimp only
  gcongr

syntax "crt_poly" : tactic

macro_rules
  | `(tactic| crt_poly) => `(tactic|
    first
      | exact AbsoluteCollapse.PolynomialWidth.identity
      | exact AbsoluteCollapse.PolynomialWidth.constant _
      | apply AbsoluteCollapse.PolynomialWidth.add <;> crt_poly
      | apply AbsoluteCollapse.PolynomialWidth.mul <;> crt_poly
      | apply AbsoluteCollapse.PolynomialWidth.pow <;> crt_poly)

set_option maxHeartbeats 1600000 in
/-- A uniform, phase-exact selected-product XOR write. The factor range
depends on the binary input size, and the modulus may be one. -/
theorem selected_product_uniform :
    ∃ C E, ∀ {r : ℕ} (a : Fin r → ℕ) n N, 0 < N → N ≤ 2^n → (∀ i, a i ≤ 2^n) →
      DecoderOracle (fun x => modularBits n N (selectedProduct a x)) productDepth (C*(r+n+4)^E) := by
  obtain ⟨C,E,P,U,V,J,S,F,A,B,Z,Y,Q,R,L,M,I,G,O,H,T,W,make⟩ := selected_product_clean
  let cost (k : ℕ) :=
    (k*k+crtResidueWork C E P k k k k)+
    (k*(k+k)+crtArmWork U V J k k k k k)+
    (k+finishEnvelope S F A B Z Y Q R k)+remainderWork L M I G O H T W k k k
  have pol : AbsoluteCollapse.PolynomialWidth cost := by
    unfold cost crtResidueWork crtArmWork finishEnvelope remainderWork manySumWork Arithmetic.writeWidth
    dsimp only
    crt_poly
  let envelope (a : ℕ) := 32*(a+4)^2
  have pv : AbsoluteCollapse.PolynomialWidth envelope := by
    unfold envelope
    crt_poly
  obtain ⟨C',E',le⟩ := pol.comp pv
  refine ⟨C',E',fun {r} a n N pos upper factors => ?_⟩
  let v := envelope (r+n)
  let K := 2*(r*n+4)
  let s := oddBankSize K
  let b := Nat.clog 2 (K+1)
  let c := Nat.clog 2 (s+1)
  let d := c+2
  let h := c+1+d
  let w := n+c
  obtain ⟨Q',p,dp,wp,act⟩ := make a n N pos upper factors
  have sK : s ≤ K+1 := oddBankSize_bound K
  have bK : b ≤ K+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := K+1)).le
  have cK : c ≤ s+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := s+1)).le
  have pw : 2^(c+1) ≤ 4*(s+2) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right 2 (crtPowClog_bound (s+1))).trans_eq (by ring)
  have kv : 4*(K+3) ≤ v := by
    dsimp [v,envelope,K]
    nlinarith [Nat.zero_le (r*r),Nat.zero_le (n*n),Nat.zero_le (r*n)]
  have base : r+n+4 ≤ v := by
    dsimp [v,envelope]
    calc
      _ ≤ (r+n+4)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have nv : n ≤ v := (by omega : n ≤ r+n+4).trans base
  have rv : r ≤ v := (by omega : r ≤ r+n+4).trans base
  have hv : h ≤ v := by dsimp [h,d]; omega
  have wv : w ≤ v := by
    dsimp [w]
    have mixed : n+4*(K+3) ≤ v := by
      dsimp [v,envelope,K]
      nlinarith [Nat.zero_le (r*r),Nat.zero_le (n*n),Nat.zero_le (r*n)]
    omega
  have envelope_bound :
      (s*b+crtResidueWork C E P r s b K)+
        (s*(h+n)+crtArmWork U V J s b h n K)+
        (w+reconstructionFinishWork S F A B Z Y Q R s (c+1) d n w)+
        remainderWork L M I G O H T W s w n ≤ cost v := by
    unfold cost
    have first : crtResidueWork C E P r s b K ≤ crtResidueWork C E P v v v v := by
      unfold crtResidueWork
      dsimp only
      gcongr <;> omega
    have second : crtArmWork U V J s b h n K ≤ crtArmWork U V J v v v v v := by
      unfold crtArmWork
      gcongr <;> omega
    have third := finishEnvelope_bound S F A B Z Y Q R s (c+1) d n w v
      (by omega) (by omega) hv (by omega) nv wv
    have last : remainderWork L M I G O H T W s w n ≤ remainderWork L M I G O H T W v v v := by
      unfold remainderWork Arithmetic.writeWidth
      gcongr <;> omega
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) first)
        (Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.add_le_add hv nv)) second))
        (Nat.add_le_add wv third)) last
  exact ⟨Q',p,dp,(wp.trans envelope_bound).trans (le (r+n)),act⟩

/-- Internal CRT modular exponentiation with exact scratch cleanup. -/
theorem native_mod_exp_unconditional :
    ∃ D C E : ℕ, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
      ∃ (R : Paper.Composition.Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        Clean p (· ∘ writeMove (modExpBits n N a)) ∧ depth p ≤ D ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨C,E,eval⟩ := selected_product_uniform
  refine ⟨productDepth,C+1,max 1 E,fun r n N a pos upper => ?_⟩
  let factors (j : Fin r) := a^(2^j.val)%N
  obtain ⟨R,p,d,w,act⟩ := eval factors n N pos upper
    (fun j => (Nat.mod_lt _ pos).le.trans upper)
  have eq : (fun x => modularBits n N (selectedProduct factors x)) = modExpBits n N a := by
    funext x j
    exact congrArg (·.testBit j.val) (selected_squares r a N x)
  rw [eq] at act
  refine ⟨R,p,⟨1,by simp,fun ψ => by simpa only [one_smul] using act ψ⟩,d,?_⟩
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_comm C 1,Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add
  · exact (by omega : r+n ≤ r+n+4).trans
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < r+n+4) (le_max_left 1 E))
  · exact w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- Catalyst-free bounded-arity modular exponentiation for positive moduli,
including the trivial zero residue when the modulus is one. -/
theorem exact_mod_exp_unconditional :
    ∃ D K C E : ℕ, ∀ r n N a : ℕ, 0 < N → N ≤ 2^n →
      ∃ (R : Paper.Composition.Register) (p : Program ((Fin r ⊕ Fin n) ⊕ R.Wire)),
        FanoutExpansion.OrdinaryProgram p ∧ Clean p (· ∘ writeMove (modExpBits n N a)) ∧
        FanoutExpansion.tClocks p ≤ D ∧ depth p ≤ K*Nat.clog 2 (r+n+4) ∧
        Fintype.card ((Fin r ⊕ Fin n) ⊕ R.Wire) ≤ C*(r+n+4)^E := by
  obtain ⟨D,C,E,h⟩ := native_mod_exp_unconditional
  refine ⟨D,D*(2*(Nat.clog 2 C+E)+1),C,E,?_⟩
  intro r n N a hp hn
  obtain ⟨R,p,⟨z,hz,act⟩,dp,wp⟩ := h r n N a hp hn
  obtain ⟨q,ord,t,d,eq⟩ := logarithmic_expansion p D C E (r+n) dp wp
  exact ⟨R,q,ord,⟨z,hz,fun ψ => (eq _).trans (act ψ)⟩,t,d,wp⟩

end
end DepthReduction.Exact.ShorModExp
