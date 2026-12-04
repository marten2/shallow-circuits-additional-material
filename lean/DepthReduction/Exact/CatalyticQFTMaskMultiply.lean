module

public import DepthReduction.Exact.CatalyticQFTManySum
public import DepthReduction.Exact.CatalyticQFTMaskPhase

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation

noncomputable section

def maskProductRows (n : ℕ) : ThresholdLayer.Layer (Words n) (ManyWords n n) where
  arity _ := 2
  source o i := if i.val = 0 then .inl o.1
    else .inr ⟨o.2.val-o.1.val,(Nat.sub_le _ _).trans_lt o.2.isLt⟩
  cutoff o := if o.1 ≤ o.2 then 2 else 3
  negate _ := false

def maskProduct (n : ℕ) (x : Words n → Bool) : Fin n → Bool :=
  wordEquiv n (wordValue (x ∘ Sum.inl)*wordValue (x ∘ Sum.inr))

theorem maskProductRows_value (n : ℕ) (x : Words n → Bool) (r j : Fin n) :
    (maskProductRows n).value x (r,j) =
      (x (.inl r) && (if r ≤ j then x (.inr ⟨j.val-r.val,(Nat.sub_le _ _).trans_lt j.isLt⟩)
          else false)) := by
  let a := x (.inl r)
  let b := x (.inr ⟨j.val-r.val,(Nat.sub_le _ _).trans_lt j.isLt⟩)
  change xor false (decide ((if r ≤ j then 2 else 3) ≤ ∑ i : Fin 2,
    (if i.val = 0 then a else b).toNat)) = _
  rw [Fin.sum_univ_two]
  by_cases h : r ≤ j <;> cases ha : a <;> cases hb : b <;> simp [h,ha,hb,a,b]

theorem maskProductRows_shift (n : ℕ) (x : Words n → Bool) (r : Fin n) :
    wordValue (fun j => (maskProductRows n).value x (r,j)) =
      if x (.inl r) then wordValue (x ∘ Sum.inr) <<< r.val else 0 := by
  apply (wordEquiv n).injective
  change (wordEquiv n) ((wordEquiv n).symm _) = _
  rw [Equiv.apply_symm_apply]
  funext j
  rw [maskProductRows_value]
  have right (i : Fin n) : (wordValue (x ∘ Sum.inr)).getLsbD i.val = x (.inr i) :=
    congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inr)) i
  cases h : x (.inl r)
  · simp [wordEquiv]
  · have eq : (wordValue (x ∘ Sum.inr)).getLsbD (j.val-r.val) =
        x (.inr ⟨j.val-r.val,(Nat.sub_le _ _).trans_lt j.isLt⟩) := right ⟨j.val-r.val,(Nat.sub_le _ _).trans_lt j.isLt⟩
    change (true && (if r ≤ j then _ else false)) =
      (if true then wordValue (x ∘ Sum.inr) <<< r.val else 0).getLsbD j.val
    simp only [ite_true,Bool.true_and,BitVec.getLsbD_shiftLeft,eq,j.isLt,decide_true]
    by_cases hj : r ≤ j
    · have hnot : ¬ j.val < r.val := by exact Nat.not_lt_of_ge hj
      simp [hj,hnot]
    · have hlt : j.val < r.val := Nat.lt_of_not_ge hj
      simp [hj,hlt]

theorem maskProduct_sum (n : ℕ) :
    manySumFunction n n ∘ (maskProductRows n).value = maskProduct n := by
  funext x j
  let a := wordValue (x ∘ Sum.inl)
  let b := wordValue (x ∘ Sum.inr)
  have lh (r : Fin n) : x (.inl r) = a.toNat.testBit r.val :=
    (congrFun ((wordEquiv n).apply_symm_apply (x ∘ Sum.inl)) r).symm
  have as := maskBinary_weight n a.toNat a.isLt
  have split : (∑ r : Fin n, if x (.inl r) then b.toNat*2^r.val else 0) = a.toNat*b.toNat := by
    rw [← as,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [lh]
    cases a.toNat.testBit r.val <;> simp [mul_comm]
  have hm : (∑ r : Fin n, (wordValue (fun i => (maskProductRows n).value x (r,i))).toNat) ≡
      a.toNat*b.toNat [MOD 2^n] := by
    rw [← split]
    apply Nat.ModEq.sum
    intro r _
    rw [maskProductRows_shift]
    by_cases hh : x (.inl r) = true
    · simp only [hh,ite_true,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      exact Nat.mod_modEq _ _
    · have hfalse : x (.inl r) = false := Bool.eq_false_of_not_eq_true hh
      simp [hfalse,Nat.ModEq]
  change ((∑ r : Fin n, (wordValue (fun i => (maskProductRows n).value x (r,i))).toNat).testBit j.val) =
    ((a*b).toNat).testBit j.val
  rw [BitVec.toNat_mul]
  have eq := congrArg (fun z : ℕ => z.testBit j.val)
    (show (∑ r : Fin n, (wordValue (fun i => (maskProductRows n).value x (r,i))).toNat) % 2^n =
      (a.toNat*b.toNat) % 2^n from hm)
  simpa only [Nat.testBit_mod_two_pow,j.isLt,decide_true,Bool.true_and] using eq

def maskProductDepth : ℕ := 2*manySumDepth+manySumNativeDepth

def maskProductWork (C E A B P U : ℕ) (n : ℕ) : ℕ :=
  n*n+n*n*U+manySumWork C E A B P n n

/-- Clean multiplication modulo the word size by one parallel batch of
shifted AND rows followed by the uniform many-word adder. -/
theorem mask_product_clean :
    ∃ C E A B P U, ∀ n, DecoderOracle (maskProduct n) maskProductDepth (maskProductWork C E A B P U n) := by
  obtain ⟨C,E,A,B,P,add⟩ := mask_manySum_clean
  obtain ⟨F,G,layer⟩ := maskLayer_clean
  refine ⟨C,E,A,B,P,F*7^G,fun n => ?_⟩
  have rows := layer (maskProductRows n) 2 (fun _ => le_rfl)
  obtain ⟨R,p,d,w,act⟩ := rows.comp (add n n)
  refine ⟨R,p,d,?_,?_⟩
  · simpa only [maskProductWork,ManyWords,Fintype.card_prod,Fintype.card_fin] using w
  · intro ψ
    rw [act,maskProduct_sum]


/-- Run two XOR writes on disjoint logical ports and gather their outputs.
The placement identities hold on arbitrary entangled input and target kets. -/
theorem DecoderOracle.disjointPair {I J O K : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    {f : (I → Bool) → O → Bool} {g : (J → Bool) → K → Bool} {d e a b : ℕ}
    (hf : DecoderOracle f d a) (hg : DecoderOracle g e b) :
    DecoderOracle (fun x => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr)))
      (d+e) (a+b) := by
  obtain ⟨A,p,dp,wp,hp⟩ := hf
  obtain ⟨B,q,dq,wq,hq⟩ := hg
  let W := (I ⊕ J) ⊕ (O ⊕ K)
  let i : I ⊕ O ↪ W := ⟨Sum.elim (fun x => .inl (.inl x)) (fun x => .inr (.inl x)),by
    rintro (x|x) (y|y) h <;> cases h <;> rfl⟩
  let j : J ⊕ K ↪ W := ⟨Sum.elim (fun x => .inl (.inr x)) (fun x => .inr (.inr x)),by
    rintro (x|x) (y|y) h <;> cases h <;> rfl⟩
  obtain ⟨p',F,ep,onF,offF,hF⟩ := Manuscript.Classical.place_phased i p (writeMove f) 1
    (fun ψ => by simpa only [one_smul] using hp ψ)
  obtain ⟨q',G,eq,onG,offG,hG⟩ := Manuscript.Classical.place_phased j q (writeMove g) 1
    (fun ψ => by simpa only [one_smul] using hq ψ)
  let R : Paper.Composition.Register := ⟨A.Wire ⊕ B.Wire,inferInstance,inferInstance⟩
  refine ⟨R,onSharedData p' q',?_,?_,fun ψ => ?_⟩
  · rw [onSharedData_depth,ep,eq]
    exact Nat.add_le_add dp dq
  · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add wp wq
  · rw [onSharedData_exact _ _ (· ∘ F) (· ∘ G)
      (fun χ => by simpa only [one_smul] using hF χ)
      (fun χ => by simpa only [one_smul] using hG χ)]
    apply congrArg cleanInput
    funext x
    apply congrArg ψ
    funext l
    have fi (x : W → Bool) (k : I) : F x (.inl (.inl k)) = x (.inl (.inl k)) :=
      congrFun (onF x) (.inl k)
    have gj (x : W → Bool) (k : J) : G x (.inl (.inr k)) = x (.inl (.inr k)) :=
      congrFun (onG x) (.inl k)
    have ti (x : W → Bool) (k : I) : G x (.inl (.inl k)) = x (.inl (.inl k)) :=
      offG x _ (by rintro ⟨k|k,h⟩ <;> cases h)
    have tj (x : W → Bool) (k : J) : F x (.inl (.inr k)) = x (.inl (.inr k)) :=
      offF x _ (by rintro ⟨k|k,h⟩ <;> cases h)
    rcases l with ((l|l)|(l|l))
    · change F (G x) (.inl (.inl l)) = _
      rw [fi,ti]
      rfl
    · change F (G x) (.inl (.inr l)) = _
      rw [tj,gj]
      rfl
    · have off : G x (.inr (.inl l)) = x (.inr (.inl l)) :=
        offG x _ (by rintro ⟨k|k,h⟩ <;> cases h)
      have val : F (G x) (.inr (.inl l)) =
          xor (G x (.inr (.inl l))) (f (fun k => G x (.inl (.inl k))) l) :=
        congrFun (onF (G x)) (.inr l)
      change F (G x) (.inr (.inl l)) = _
      rw [val,off]
      have cfg : (fun k => G x (.inl (.inl k))) = fun k => x (.inl (.inl k)) := funext (ti x)
      rw [cfg]
      rfl
    · have off : F (G x) (.inr (.inr l)) = G x (.inr (.inr l)) :=
        offF _ _ (by rintro ⟨k|k,h⟩ <;> cases h)
      have val : G x (.inr (.inr l)) = xor (x (.inr (.inr l))) (g (fun k => x (.inl (.inr k))) l) :=
        congrFun (onG x) (.inr l)
      change F (G x) (.inr (.inr l)) = _
      rw [off,val]
      rfl

theorem manySumFunction_word (m n : ℕ) (x : ManyWords m n → Bool) :
    manySumFunction m n x = wordEquiv n (∑ r : Fin m, wordValue (fun i => x (r,i))) := by
  have num (s : Finset (Fin m)) :
      (∑ r ∈ s, wordValue (fun i => x (r,i))).toNat =
        (∑ r ∈ s, (wordValue (fun i => x (r,i))).toNat) % 2^n := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,BitVec.toNat_add,ih,Nat.add_mod_mod]
  funext j
  change _ = (∑ r : Fin m, wordValue (fun i => x (r,i))).toNat.testBit j.val
  rw [num,Nat.testBit_mod_two_pow]
  simp [manySumFunction,j.isLt]

/-- The arithmetic exponent for both Fourier sample batches is now an
unconditional clean XOR write, using one sum and one multiplication. -/
theorem mask_sample_write_unconditional :
    ∃ D C E A B P U V W X Y Z : ℕ, ∀ n L,
      DecoderOracle (sampleExponent n L) D
        (2*n+(n*U+manySumWork C E A B P L n)+maskProductWork V W X Y Z U n) := by
  obtain ⟨C,E,A,B,P,add⟩ := mask_manySum_clean
  obtain ⟨V,W,X,Y,Z,U,mul⟩ := mask_product_clean
  obtain ⟨H,K,wire⟩ := mask_wire_clean
  let M := max U (H*6^K)
  refine ⟨2*(manySumDepth+manySumNativeDepth)+maskProductDepth,C,E,A,B,P,M,V,W,X,Y,Z,fun n L => ?_⟩
  have a := wire (fun i : Fin n => some i)
  obtain ⟨R,q,d,w,h⟩ := (a.disjointPair (add L n)).comp (mul n)
  refine ⟨R,q,d,?_,?_⟩
  · apply w.trans
    have u1 : U ≤ M := le_max_left _ _
    have u2 : H*6^K ≤ M := le_max_right _ _
    simp only [Fintype.card_sum,Fintype.card_fin,maskProductWork,← two_mul]
    gcongr
  · intro ψ
    rw [h]
    have eq : maskProduct n ∘
        (fun (x : MaskSamples n L → Bool) => Sum.elim
          (fun i => ((some i : Option (Fin n)).map (x ∘ Sum.inl)).getD false)
          (manySumFunction L n (x ∘ Sum.inr))) = sampleExponent n L := by
      funext x j
      have right : manySumFunction L n (x ∘ Sum.inr) =
          wordEquiv n (∑ r : Fin L, wordValue (fun i => x (.inr (r,i)))) :=
        manySumFunction_word L n _
      let y : Words n → Bool := Sum.elim (x ∘ Sum.inl) (manySumFunction L n (x ∘ Sum.inr))
      change maskProduct n y j = sampleExponent n L x j
      have left : y ∘ Sum.inl = x ∘ Sum.inl := rfl
      have r : y ∘ Sum.inr = manySumFunction L n (x ∘ Sum.inr) := rfl
      unfold maskProduct sampleExponent
      rw [left,r,right]
      simp only [wordValue,Equiv.symm_apply_apply]

    rw [← eq]


theorem native_mask_sample_batches_unconditional :
    ∃ D C E A B P U V W X Y Z G H : ℕ, ∀ n L,
      MaskSamplePhaseAt n L D
        (2*n+(n*U+manySumWork C E A B P L n)+maskProductWork V W X Y Z U n) G H := by
  obtain ⟨D,C,E,A,B,P,U,V,W,X,Y,Z,h⟩ := mask_sample_write_unconditional
  obtain ⟨G,H,compiled⟩ := native_mask_sample_batches_of_write D _ h
  exact ⟨D,C,E,A,B,P,U,V,W,X,Y,Z,G,H,compiled⟩

end

end DepthReduction.Exact.CatalyticQFT
