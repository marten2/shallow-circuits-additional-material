module

public import DepthReduction.Exact.CatalyticQFTMaskArithmetic
public import DepthReduction.Exact.CatalyticQFTMaskTables
public import DepthReduction.Exact.SumTree

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis SubtractionPreparation

noncomputable section

def manySumDepth : ℕ := 35*Manuscript.depthBound+119

theorem maskLayer_clean :
    ∃ C E, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (l : ThresholdLayer.Layer I O) (m : ℕ), (∀ o, l.arity o ≤ m) →
      DecoderOracle l.value manySumDepth (Fintype.card O*(C*(m+5)^E)) := by
  obtain ⟨C,E,H⟩ := parallel_threshold
  refine ⟨C,E,fun {I O} _ _ _ _ l m fan => ?_⟩
  obtain ⟨R,p,d,w,act⟩ := H l m fan
  refine ⟨R,p,d,?_,act⟩
  simp only [Fintype.card_sum] at w
  omega

def maskPort {I : Type} : (i : Option I) → Fin (if i.isSome then 1 else 0) → I
  | none, j => Fin.elim0 j
  | some i, _ => i

/-- Copy selected bits, with a threshold-zero negated row for a constant zero. -/
def maskWireLayer {I O : Type} (src : O → Option I) : ThresholdLayer.Layer I O where
  arity o := if (src o).isSome then 1 else 0
  source o := maskPort (src o)
  cutoff o := if (src o).isSome then 1 else 0
  negate o := !(src o).isSome

theorem maskWireLayer_value {I O : Type} (src : O → Option I) (x : I → Bool) (o : O) :
    (maskWireLayer src).value x o = ((src o).map x).getD false := by
  change xor (!(src o).isSome) (decide
    ((if (src o).isSome then 1 else 0) ≤ WeightProbe.weight (x ∘ maskPort (src o)))) = _
  cases src o with
  | none => simp
  | some i => cases h : x i <;> simp [maskPort,WeightProbe.weight,h]

theorem mask_wire_clean :
    ∃ C E, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (src : O → Option I),
      DecoderOracle (fun x o => ((src o).map x).getD false) manySumDepth (Fintype.card O*(C*6^E)) := by
  obtain ⟨C,E,H⟩ := maskLayer_clean
  refine ⟨C,E,fun {I O} _ _ _ _ src => ?_⟩
  have ar (o : O) : (maskWireLayer src).arity o ≤ 1 := by
    cases h : src o <;> simp [maskWireLayer,h]
  have eq : (maskWireLayer src).value = fun x o => ((src o).map x).getD false := by
    funext x o
    exact maskWireLayer_value src x o
  rw [← eq]
  exact H _ 1 ar

theorem mask_add_write :
    ∃ C E, ∀ k,
      DecoderOracle (Subtraction.addition (k := k)) (Arithmetic.writeDepth+18)
        (Arithmetic.writeWidth C E k) := by
  obtain ⟨C,E,H⟩ := Arithmetic.subtraction_write
  refine ⟨C,E,fun k => ?_⟩
  obtain ⟨R,p,d,w,h⟩ := H k
  obtain ⟨q,dq,hq⟩ := Subtraction.addition_write_of p h
  refine ⟨R,q,dq ▸ Nat.add_le_add_right d 18,w,fun ψ => ?_⟩
  rw [hq]
  apply congrArg cleanInput
  funext x
  apply congrArg ψ
  funext i
  cases i <;> simp [CoherentWrite.move,CoherentWrite.controls,writeMove]

abbrev DigitInputs (c m b : ℕ) := Fin c × (Fin m × Fin b)
abbrev DigitOutputs (c b : ℕ) := Fin c × (Bool × Fin b)
abbrev PackedWidth (c b : ℕ) := b*(c+1)

def radixRows (c m b : ℕ) (x : DigitInputs c m b → Bool) (i : Fin c) (r : Fin m) : ℕ :=
  (wordValue (fun j => x (i,r,j))).toNat

def radixSplit (c m b : ℕ) (x : DigitInputs c m b → Bool) (o : DigitOutputs c b) : Bool :=
  let d := ∑ r : Fin m, radixRows c m b x o.1 r
  (if o.2.1 then d/2^b else d%2^b).testBit o.2.2.val

def radixPackSource (c b : ℕ) : Words (PackedWidth c b) → Option (DigitOutputs c b) :=
  Sum.elim
    (fun j =>
      let i := (SumTree.bitIndex b (c+1)).symm j
      if h : i.1.val < c then some (⟨i.1.val,h⟩,false,i.2) else none)
    (fun j =>
      let i := (SumTree.bitIndex b (c+1)).symm j
      i.1.cases (none : Option (DigitOutputs c b)) (fun l => some (l,true,i.2)))

def radixPacked (c b : ℕ) (x : DigitOutputs c b → Bool) : Words (PackedWidth c b) → Bool :=
  fun i => ((radixPackSource c b i).map x).getD false


theorem mask_word_binary_index (b c : ℕ) (x : Fin c × Fin b → Bool) :
    (wordValue (x ∘ (SumTree.bitIndex b c).symm)).toNat =
      ∑ i : Fin c, (wordValue (fun j => x (i,j))).toNat * (2^b)^i.val := by
  let e := SumTree.bitIndex b c
  let a := wordValue (x ∘ e.symm)
  have bits (i : Fin (b*c)) : a.toNat.testBit i.val = x (e.symm i) :=
    congrFun ((wordEquiv (b*c)).apply_symm_apply (x ∘ e.symm)) i
  rw [← maskBinary_weight (b*c) a.toNat a.isLt]
  simp only [bits]
  rw [← e.sum_comp (fun j : Fin (b*c) => 2^j.val * (x (e.symm j)).toNat),Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  let v := wordValue (fun j : Fin b => x (i,j))
  have localBits (j : Fin b) : v.toNat.testBit j.val = x (i,j) :=
    congrFun ((wordEquiv b).apply_symm_apply (fun j => x (i,j))) j
  change (∑ j : Fin b, 2^(e (i,j)).val * (x (i,j)).toNat) = v.toNat*(2^b)^i.val
  rw [← maskBinary_weight b v.toNat v.isLt]
  simp only [localBits,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [SumTree.bitIndex_val,pow_add,pow_mul]
  ring

theorem mask_word_ofNat_testBit (b : ℕ) (a : ℕ) :
    (wordValue (fun j : Fin b => a.testBit j.val)).toNat = a % 2^b := by
  have eq : wordValue (fun j : Fin b => a.testBit j.val) = BitVec.ofNat b a := by
    apply (wordEquiv b).injective
    rw [show wordValue (fun j : Fin b => a.testBit j.val) =
      (wordEquiv b).symm (fun j : Fin b => a.testBit j.val) from rfl,Equiv.apply_symm_apply]
    funext j
    change a.testBit j.val = (BitVec.ofNat b a).getLsbD j.val
    rw [BitVec.getLsbD_ofNat]
    simp [j.isLt]
  rw [eq,BitVec.toNat_ofNat]

theorem radixPacked_low (c m b : ℕ) (x : DigitInputs c m b → Bool) :
    (wordValue (radixPacked c b (radixSplit c m b x) ∘ Sum.inl)).toNat =
      ∑ i : Fin c, ((∑ r : Fin m, radixRows c m b x i r) % 2^b)*(2^b)^i.val := by
  let e := SumTree.bitIndex b (c+1)
  let f : Fin (c+1) × Fin b → Bool := fun ij =>
    if h : ij.1.val < c then radixSplit c m b x (⟨ij.1.val,h⟩,false,ij.2) else false
  have eq : radixPacked c b (radixSplit c m b x) ∘ Sum.inl = f ∘ e.symm := by
    funext i
    simp only [radixPacked,radixPackSource,Sum.elim_inl,Function.comp_apply,f,e]
    split <;> rfl
  rw [eq,mask_word_binary_index,Fin.sum_univ_castSucc]
  have zero : wordValue (fun j : Fin b => f (Fin.last c,j)) = 0 := by
    apply (wordEquiv b).injective
    rw [show wordValue _ = (wordEquiv b).symm (fun j : Fin b => f (Fin.last c,j)) from rfl,
      Equiv.apply_symm_apply]
    funext j
    change f (Fin.last c,j) = (0 : BitVec b).getLsbD j.val
    simp [f]
  rw [zero]
  simp only [show (0 : BitVec b).toNat = 0 from rfl,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have g : (fun j : Fin b => f (i.castSucc,j)) =
      (fun j : Fin b => ((∑ r : Fin m, radixRows c m b x i r)%2^b).testBit j.val) := by
    funext j
    simp [f,radixSplit,i.isLt]
  rw [g,mask_word_ofNat_testBit,Nat.mod_mod]
  rfl

theorem radixPacked_high (c m b : ℕ) (x : DigitInputs c m b → Bool) (bound : m < 2^b) :
    (wordValue (radixPacked c b (radixSplit c m b x) ∘ Sum.inr)).toNat =
      ∑ i : Fin c, ((∑ r : Fin m, radixRows c m b x i r) / 2^b)*(2^b)^(i.val+1) := by
  let e := SumTree.bitIndex b (c+1)
  let f : Fin (c+1) × Fin b → Bool := fun ij =>
    ij.1.cases false (fun l => radixSplit c m b x (l,true,ij.2))
  have eq : radixPacked c b (radixSplit c m b x) ∘ Sum.inr = f ∘ e.symm := by
    funext i
    simp only [radixPacked,radixPackSource,Sum.elim_inr,Function.comp_apply,f,e]
    generalize (SumTree.bitIndex b (c+1)).symm i = ij
    cases ij.1 using Fin.cases <;> rfl
  rw [eq,mask_word_binary_index,Fin.sum_univ_succ]
  have zero : wordValue (fun j : Fin b => f (0,j)) = 0 := by
    apply (wordEquiv b).injective
    rw [show wordValue _ = (wordEquiv b).symm (fun j : Fin b => f (0,j)) from rfl,
      Equiv.apply_symm_apply]
    funext j
    change f (0,j) = (0 : BitVec b).getLsbD j.val
    simp [f]
  rw [zero]
  simp only [show (0 : BitVec b).toNat = 0 from rfl,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have g : (fun j : Fin b => f (i.succ,j)) =
      (fun j : Fin b => ((∑ r : Fin m, radixRows c m b x i r)/2^b).testBit j.val) := by
    funext j
    simp [f,radixSplit]
  have hi := (mask_radix_column_bounds bound (radixRows c m b x i)
    (fun r => (wordValue (fun j => x (i,r,j))).isLt)).2.2
  rw [g,mask_word_ofNat_testBit,Nat.mod_eq_of_lt hi]
  rfl


def radixTotal (c m b : ℕ) (x : DigitInputs c m b → Bool) : ℕ :=
  ∑ i : Fin c, (∑ r : Fin m, radixRows c m b x i r)*(2^b)^i.val

theorem packedAddition_bit (c m b n : ℕ) (x : DigitInputs c m b → Bool)
    (bound : m < 2^b) (fits : n ≤ PackedWidth c b) (j : Fin n) :
    Subtraction.addition (radixPacked c b (radixSplit c m b x)) (.inr (Fin.castLE fits j)) =
      (radixTotal c m b x).testBit j.val := by
  let v := radixPacked c b (radixSplit c m b x)
  let a := wordValue (v ∘ Sum.inl)
  let h := wordValue (v ∘ Sum.inr)
  have e : encode a h = v := by
    funext l
    cases l with
    | inl l => exact congrFun ((wordEquiv _).apply_symm_apply (v ∘ Sum.inl)) l
    | inr l => exact congrFun ((wordEquiv _).apply_symm_apply (v ∘ Sum.inr)) l
  have sum : h.toNat+a.toNat = radixTotal c m b x := by
    dsimp only [h,a,v]
    rw [Nat.add_comm,radixPacked_low,radixPacked_high _ _ _ _ bound]
    exact (mask_radix_pack Finset.univ (fun i : Fin c => i.val) (2^b)
      (fun i => ∑ r : Fin m, radixRows c m b x i r)).symm
  change Subtraction.addition v _ = _
  rw [← e,Subtraction.addition_correct]
  change ((h+a).toNat).testBit j.val = _
  rw [BitVec.toNat_add,sum,Nat.testBit_mod_two_pow]
  simp [j.isLt.trans_le fits]

abbrev ManyWords (m n : ℕ) := Fin m × Fin n

def paddedDigitSource (m n b : ℕ) (i : DigitInputs n m b) : Option (ManyWords m n) :=
  let j := (SumTree.bitIndex b n (i.1,i.2.2)).val
  if h : j < n then some (i.2.1,⟨j,h⟩) else none

def paddedDigits (m n b : ℕ) (x : ManyWords m n → Bool) : DigitInputs n m b → Bool :=
  fun i => ((paddedDigitSource m n b i).map x).getD false

theorem paddedDigits_total (m n b : ℕ) (hb : 0 < b) (x : ManyWords m n → Bool) :
    radixTotal n m b (paddedDigits m n b x) =
      ∑ r : Fin m, (wordValue (fun i => x (r,i))).toNat := by
  have hn : n ≤ b*n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ b by omega)
  simp only [radixTotal,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let f (ij : Fin n × Fin b) := paddedDigits m n b x (ij.1,r,ij.2)
  change (∑ i : Fin n, (wordValue (fun j => f (i,j))).toNat*(2^b)^i.val) = _
  rw [← mask_word_binary_index]
  let a := wordValue (fun i => x (r,i))
  let e := SumTree.bitIndex b n
  have bits : f ∘ e.symm = fun i => a.toNat.testBit i.val := by
    funext i
    have q : e (e.symm i) = i := e.apply_symm_apply i
    have eq (j : Fin n) : x (r,j) = a.toNat.testBit j.val :=
      (congrFun ((wordEquiv n).apply_symm_apply (fun j => x (r,j))) j).symm
    change ((paddedDigitSource m n b ((e.symm i).1,r,(e.symm i).2)).map x).getD false = _
    change ((if h : (e (e.symm i)).val < n then some (r,⟨(e (e.symm i)).val,h⟩) else none).map x).getD false = _
    simp only [q]
    split
    · simpa only [Option.map_some,Option.getD_some] using eq ⟨i.val,by assumption⟩
    · symm
      exact Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [bits,mask_word_ofNat_testBit,Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn))]

/-- Ceiling-log radix width. The extra unit makes the width positive
even on an empty row register. -/
def manySumRadix (m : ℕ) := Nat.clog 2 (m+2)

theorem manySumRadix_bounds (m : ℕ) :
    0 < manySumRadix m ∧ m < 2^manySumRadix m ∧
      2^manySumRadix m ≤ 2*(m+2) ∧ manySumRadix m ≤ m+2 := by
  let b := manySumRadix m
  have pos : 0 < b := Nat.clog_pos (by decide) (by omega)
  have lo : m+2 ≤ 2^b := Nat.le_pow_clog (by decide) _
  have small : 2^(b-1) < m+2 := Nat.pow_pred_clog_lt_self 2 (x := m+2) (by omega)
  have hi : 2^b ≤ 2*(m+2) := by
    calc
      2^b = 2^(b-1)*2 := (congrArg (fun t : ℕ => 2^t) (show b = (b-1)+1 by omega)).trans (pow_succ _ _)
      _ ≤ 2*(m+2) := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 small.le
  have blog : b ≤ m+2 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m+2)).le
  exact ⟨pos,(show m < 2^b by omega),hi,blog⟩


def manySumFunction (m n : ℕ) (x : ManyWords m n → Bool) (j : Fin n) : Bool :=
  (∑ r : Fin m, (wordValue (fun i => x (r,i))).toNat).testBit j.val

def manySumNativeDepth : ℕ := 17*manySumDepth+2*(Arithmetic.writeDepth+18)

/-- The resource bound uses only polynomial operations on the input
dimensions and the constants of the existing primitive compilers. -/
def manySumWork (C E A B P : ℕ) (m n : ℕ) : ℕ :=
  let b := m+2
  let k := b*(n+1)
  let pads := n*(m*b)
  let digits := n*(2*b)
  let u := m*b*(2*b)
  pads + pads*P + (digits + (3*digits*(u+1)+digits)*(1+C*(u+7)^E) +
    (2*k + 2*k*P + (2*k + Arithmetic.writeWidth A B k + n*P)))

/-- Unconditional modular many-word addition. All radix columns are
computed in one batch, followed by one clean binary addition write. -/
theorem mask_manySum_clean :
    ∃ C E A B P, ∀ m n,
      DecoderOracle (manySumFunction m n) manySumNativeDepth (manySumWork C E A B P m n) := by
  obtain ⟨C,E,digits⟩ := maskRadixDigits_clean
  obtain ⟨A,B,add⟩ := mask_add_write
  obtain ⟨U,V,wire⟩ := mask_wire_clean
  let P := U*6^V
  refine ⟨C,E,A,B,P,fun m n => ?_⟩
  let b := manySumRadix m
  let k := PackedWidth n b
  let u := m*b*2^b
  have bounds := manySumRadix_bounds m
  change 0 < b ∧ m < 2^b ∧ 2^b ≤ 2*(m+2) ∧ b ≤ m+2 at bounds
  have fits : n ≤ k := by
    change n ≤ b*(n+1)
    exact (Nat.le_succ n).trans (by simpa using Nat.mul_le_mul_right (n+1) (show 1 ≤ b by omega))
  let out (j : Fin n) : Option (Words k) := some (.inr (Fin.castLE fits j))
  have p := wire (paddedDigitSource m n b)
  have s := digits n m b
  have w := wire (radixPackSource n b)
  have a := add k
  have t := wire out
  have hs : DecoderOracle (radixSplit n m b) (6*manySumDepth)
      ((3*Fintype.card (DigitOutputs n b)*(u+1)+Fintype.card (DigitOutputs n b))*(1+C*(u+7)^E)) := s
  obtain ⟨R,q,d,mem,act⟩ := p.comp (hs.comp (w.comp (a.comp t)))
  refine ⟨R,q,?_,?_,?_⟩
  · exact d.trans_eq (by unfold manySumNativeDepth; ring)
  · apply mem.trans
    simp only [DigitInputs,DigitOutputs,Words,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
      Fintype.card_bool]
    have kb : k ≤ (m+2)*(n+1) := Nat.mul_le_mul_right _ bounds.2.2.2
    have ub : u ≤ m*(m+2)*(2*(m+2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m bounds.2.2.2) bounds.2.2.1
    unfold manySumWork Arithmetic.writeWidth
    have bytes := bounds.2.2.2
    simp only [← two_mul]
    gcongr
  · intro ψ
    rw [act]
    have formula :
        (fun x j => ((out j).map x).getD false) ∘ Subtraction.addition ∘
          radixPacked n b ∘ radixSplit n m b ∘ paddedDigits m n b = manySumFunction m n := by
      funext x j
      change Subtraction.addition (radixPacked n b (radixSplit n m b (paddedDigits m n b x)))
        (.inr (Fin.castLE fits j)) = _
      rw [packedAddition_bit _ _ _ _ _ bounds.2.1 fits,paddedDigits_total m n b bounds.1]
      rfl
    change cleanInput (ψ ∘ writeMove
      ((fun x j => ((out j).map x).getD false) ∘ Subtraction.addition ∘ radixPacked n b ∘
        radixSplit n m b ∘ paddedDigits m n b)) = _
    rw [formula]

end

end DepthReduction.Exact.CatalyticQFT
