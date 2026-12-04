module

public import DepthReduction.Exact.CatalyticQFTManySum

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit ThresholdLayer DyadicCatalysis

noncomputable section

def maskVaryingPort {I J O : Type} [Fintype J] (h : ℕ) (w : O → J → ℕ)
    (port : O → J → I) (o : O) (i : Fin (Fintype.card J*h)) : I ⊕ Unit :=
  let v := finProdFinEquiv.symm i
  let j := (Fintype.equivFin J).symm v.1
  if v.2.val < w o j then .inl (port o j) else .inr ()

def maskZeroPort (I : Type) : I ⊕ Unit → Option I := Sum.elim some (fun _ => none)

theorem maskVaryingCount {I J O : Type} [Fintype J] (h : ℕ) (w : O → J → ℕ)
    (bound : ∀ o j, w o j ≤ h) (port : O → J → I) (o : O) (x : I → Bool) :
    WeightProbe.weight (fun i => ((maskZeroPort I (maskVaryingPort h w port o i)).map x).getD false) =
      ∑ j : J, w o j*(x (port o j)).toNat := by
  let p (xj : Fin (Fintype.card J) × Fin h) : ℕ :=
    if xj.2.val < w o ((Fintype.equivFin J).symm xj.1) then
      (x (port o ((Fintype.equivFin J).symm xj.1))).toNat else 0
  have item (i : Fin (Fintype.card J*h)) :
      (((maskZeroPort I (maskVaryingPort h w port o i)).map x).getD false).toNat =
        p (finProdFinEquiv.symm i) := by
    dsimp only [maskVaryingPort,p]
    split <;> simp_all [maskZeroPort]
  simp only [WeightProbe.weight,item]
  rw [finProdFinEquiv.symm.sum_comp p,Fintype.sum_prod_type]
  have row (j : Fin (Fintype.card J)) :
      (∑ i : Fin h, p (j,i)) =
        w o ((Fintype.equivFin J).symm j)*(x (port o ((Fintype.equivFin J).symm j))).toNat := by
    dsimp only [p]
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      Fin.card_filter_val_lt,min_eq_right (bound _ _)]
  simp_rw [row]
  exact (Fintype.equivFin J).symm.sum_comp (fun j => w o j*(x (port o j)).toNat)

/-- Varying-modulus banks use replicated weights specific to each
output. A shared clean zero pads all rows to the same fan-in. -/
theorem maskVaryingTable_clean :
    ∃ C E P, ∀ {I J O : Type} [Fintype I] [DecidableEq I] [Fintype J]
      [Fintype O] [DecidableEq O] (h : ℕ) (w : O → J → ℕ)
      (port : O → J → I) (table : O → ℕ → Bool), (∀ o j, w o j ≤ h) →
      let m := Fintype.card J*h
      DecoderOracle (fun x o => table o (∑ j : J, w o j*(x (port o j)).toNat))
        (8*manySumDepth)
        (Fintype.card I+1+(Fintype.card I+1)*P+
          (3*Fintype.card O*(m+1)+Fintype.card O)*(1+C*(m+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskCountTable_clean
  obtain ⟨A,B,W⟩ := mask_wire_clean
  let P := A*6^B
  refine ⟨C,E,P,fun {I J O} _ _ _ _ _ h w port table bound => ?_⟩
  let m := Fintype.card J*h
  let src := maskVaryingPort h w port
  let f := maskCountTable m src (fun o j => table o j.val)
  obtain ⟨R,p,d,s,act⟩ := (W (maskZeroPort I)).comp (H m src (fun o j => table o j.val))
  refine ⟨R,p,d.trans_eq (by unfold manySumDepth; ring),?_,?_⟩
  · simpa only [Fintype.card_sum,Fintype.card_unit] using s
  · intro ψ
    rw [act]
    have eq : f ∘ (fun (x : I → Bool) (i : I ⊕ Unit) => ((maskZeroPort I i).map x).getD false) =
        fun x o => table o (∑ j : J, w o j*(x (port o j)).toNat) := by
      funext x o
      change table o (WeightProbe.weight
        (fun i => ((maskZeroPort I (maskVaryingPort h w port o i)).map x).getD false)) = _
      rw [maskVaryingCount h w bound port o x]
    rw [← eq]

/-- All fixed moduli for a whole input bank are computed in parallel.
The bound counts at most `n*Q` replicated occurrences per row. -/
theorem maskResidueBank_clean :
    ∃ C E P, ∀ s n b Q (q : Fin s → ℕ), (∀ i, 0 < q i ∧ q i ≤ Q) →
      DecoderOracle (fun (x : Fin n → Bool) (o : Fin s × Fin b) =>
          ((wordValue x).toNat % q o.1).testBit o.2.val)
        (8*manySumDepth)
        (n+1+(n+1)*P+(3*(s*b)*(n*Q+1)+s*b)*(1+C*(n*Q+7)^E)) := by
  obtain ⟨C,E,P,H⟩ := maskVaryingTable_clean
  refine ⟨C,E,P,fun s n b Q q bound => ?_⟩
  let w (o : Fin s × Fin b) (j : Fin n) := 2^j.val % q o.1
  let port (_ : Fin s × Fin b) (j : Fin n) := j
  let table (o : Fin s × Fin b) (a : ℕ) := (a % q o.1).testBit o.2.val
  have fan (o : Fin s × Fin b) (j : Fin n) : w o j ≤ Q :=
    (Nat.mod_lt _ (bound o.1).1).le.trans (bound o.1).2
  obtain ⟨R,p,d,wk,act⟩ := H Q w port table fan
  refine ⟨R,p,d,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using wk
  · intro ψ
    rw [act]
    have eq : (fun (x : Fin n → Bool) o => table o (∑ j : Fin n, w o j*(x (port o j)).toNat)) =
        fun x (o : Fin s × Fin b) => ((wordValue x).toNat % q o.1).testBit o.2.val := by
      funext x o
      let a := wordValue x
      have bits (i : Fin n) : x i = a.toNat.testBit i.val :=
        (congrFun ((wordEquiv n).apply_symm_apply x) i).symm
      have numeric : (∑ j : Fin n, 2^j.val*(x j).toNat) = a.toNat := by
        conv_lhs => simp only [bits]
        exact maskBinary_weight n a.toNat a.isLt
      have modEq : (∑ j : Fin n, w o j*(x j).toNat) ≡ a.toNat [MOD q o.1] := by
        rw [← numeric]
        exact Nat.ModEq.sum (fun j _ => (Nat.mod_modEq (2^j.val) (q o.1)).mul Nat.ModEq.rfl)
      exact congrArg (fun r : ℕ => r.testBit o.2.val)
        (show (∑ j : Fin n, w o j*(x j).toNat) % q o.1 = a.toNat % q o.1 from modEq)
    rw [eq]


/-- Each row's pair of short residue words is an exact table address.
Rows share no arithmetic depth, and the address weights are bounded
by the square of the maximum residue alphabet. -/
theorem maskResiduePairTable_clean :
    ∃ C E, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (b : ℕ) (ports : O → Bool × Fin b → I) (table : O → ℕ → ℕ → Bool),
      let u := 2*b*2^(2*b)
      DecoderOracle (fun x o =>
        table o (wordValue (fun i => x (ports o (false,i)))).toNat
          (wordValue (fun i => x (ports o (true,i)))).toNat)
        (6*manySumDepth)
        ((3*Fintype.card O*(u+1)+Fintype.card O)*(1+C*(u+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskWeightedTable_clean
  refine ⟨C,E,fun {I O} _ _ _ _ b ports table => ?_⟩
  let w (j : Bool × Fin b) := if j.1 then 2^(b+j.2.val) else 2^j.2.val
  let read (o : O) (k : ℕ) := table o (k%2^b) (k/2^b)
  obtain ⟨R,p,d,sz,act⟩ := H w ports read
  have fit : (∑ j : Bool × Fin b, w j) ≤ 2*b*2^(2*b) := by
    calc
      _ ≤ ∑ _ : Bool × Fin b, 2^(2*b) := by
        apply Finset.sum_le_sum
        intro j _
        have h := j.2.isLt
        unfold w
        split <;> apply Nat.pow_le_pow_right (by decide : 1 ≤ 2) <;> omega
      _ = _ := by simp
  refine ⟨R,p,d,sz.trans (by gcongr),fun ψ => ?_⟩
  rw [act]
  have formula : (fun (x : I → Bool) o => read o (∑ j : Bool × Fin b, w j*(x (ports o j)).toNat)) =
      (fun x o => table o (wordValue (fun i => x (ports o (false,i)))).toNat
        (wordValue (fun i => x (ports o (true,i)))).toNat) := by
    funext x o
    let a := wordValue (fun i => x (ports o (false,i)))
    let c := wordValue (fun i => x (ports o (true,i)))
    have num (t : Bool) :
        (∑ j : Fin b, 2^j.val*(x (ports o (t,j))).toNat) =
          (wordValue (fun i => x (ports o (t,i)))).toNat := by
      let v := wordValue (fun i => x (ports o (t,i)))
      have bits (i : Fin b) : x (ports o (t,i)) = v.toNat.testBit i.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (fun j => x (ports o (t,j)))) i).symm
      conv_lhs => simp only [bits]
      exact maskBinary_weight b v.toNat v.isLt
    have addr : (∑ j : Bool × Fin b, w j*(x (ports o j)).toNat) = a.toNat+2^b*c.toNat := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [w,ite_true,Bool.false_eq_true,ite_false,pow_add,mul_assoc,← Finset.mul_sum]
      rw [num true,num false,Nat.add_comm]
    rw [addr]
    change table o ((a.toNat+2^b*c.toNat)%2^b) ((a.toNat+2^b*c.toNat)/2^b) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt a.isLt,zero_add]
  rw [formula]


/-- The quotient guard consumes the old divisor and the reconstructed
word. It zeros the word and toggles rejection when the divisor is even. -/
def maskCRTGuardLayer (n : ℕ) :
    ThresholdLayer.Layer (Fin (n+1) ⊕ Fin (n+1)) (QuotientOutput (n+1)) where
  arity := Sum.elim (fun _ => 2) (fun _ => 1)
  source o := match o with
    | .inl i => fun j => if j.val = 0 then .inl 0 else .inr i
    | .inr _ => fun _ => .inl 0
  cutoff := Sum.elim (fun _ => 2) (fun _ => 1)
  negate := Sum.elim (fun _ => false) (fun _ => true)

def maskCRTGuard (n : ℕ) (x : Fin (n+1) ⊕ Fin (n+1) → Bool) : QuotientOutput (n+1) → Bool :=
  Sum.elim (fun j => x (.inl 0) && x (.inr j)) (fun _ => !x (.inl 0))

theorem maskCRTGuard_value (n : ℕ) : (maskCRTGuardLayer n).value = maskCRTGuard n := by
  funext x o
  rcases o with o|⟨⟩
  · change xor false (decide (2 ≤ ∑ j : Fin 2,
      (if j.val = 0 then x (.inl 0) else x (.inr o)).toNat)) = (x (.inl 0) && x (.inr o))
    rw [Fin.sum_univ_two]
    cases x (.inl 0) <;> cases x (.inr o) <;> simp
  · change xor true (decide (1 ≤ ∑ _ : Fin 1, (x (.inl 0)).toNat)) = !x (.inl 0)
    cases x (.inl 0) <;> simp

theorem maskCRTGuard_clean :
    ∃ C E, ∀ n, DecoderOracle (maskCRTGuard n) manySumDepth ((n+2)*(C*7^E)) := by
  obtain ⟨C,E,H⟩ := maskLayer_clean
  refine ⟨C,E,fun n => ?_⟩
  have ar (o : QuotientOutput (n+1)) : (maskCRTGuardLayer n).arity o ≤ 2 := by
    cases o <;> simp [maskCRTGuardLayer]
  have h := H (maskCRTGuardLayer n) 2 ar
  simpa only [maskCRTGuard_value,QuotientOutput,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using h

end

end DepthReduction.Exact.CatalyticQFT
