module

public import DepthReduction.Exact.CatalyticQFTMaskCode
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open ThresholdLayer

noncomputable section

/-- Each row may repeat its input ports to represent an integer weight.
Two unary flags per count identify its exact value. -/
def maskTableUnary {I O : Type} (m : ℕ) (port : O → Fin m → I) :
    Layer I (O × Fin (m+1) × Bool) where
  arity _ := m
  source o := port o.1
  cutoff o := o.2.1.val + o.2.2.toNat
  negate o := o.2.2

def maskTableSelect {O : Type} (m : ℕ) (table : O → Fin (m+1) → Bool) :
    Layer (O × Fin (m+1) × Bool) (O × Fin (m+1)) where
  arity _ := 2
  source o i := (o.1,o.2,i = 1)
  cutoff o := if table o.1 o.2 then 2 else 3
  negate _ := false

def maskTableOutput (O : Type) (m : ℕ) : Layer (O × Fin (m+1)) O where
  arity _ := m+1
  source o i := (o,i)
  cutoff _ := 1
  negate _ := false

theorem maskTableSelect_value {I O : Type} (m : ℕ)
    (port : O → Fin m → I) (table : O → Fin (m+1) → Bool) (x : I → Bool)
    (o : O) (k : Fin (m+1)) :
    (maskTableSelect m table).value ((maskTableUnary m port).value x) (o,k) =
      decide (table o k = true ∧ k.val = WeightProbe.weight (x ∘ port o)) := by
  let w := WeightProbe.weight (x ∘ port o)
  let t (i : Fin 2) := (maskTableUnary m port).value x (o,k,i = 1)
  change xor false (decide ((if table o k then 2 else 3) ≤ WeightProbe.weight t)) = _
  rw [Bool.false_xor]
  by_cases hk : table o k = true
  · simp only [hk,ite_true,true_and,decide_eq_decide,allTrials]
    have first : t 0 = decide (k.val ≤ w) := by simp [t,maskTableUnary,Layer.value,w]
    have last : t 1 = !(decide (k.val+1 ≤ w)) := by simp [t,maskTableUnary,Layer.value,w]
    constructor
    · intro h
      have a : k.val ≤ w := by simpa [first] using h 0
      have b : ¬ k.val+1 ≤ w := by simpa [last] using h 1
      change k.val = w
      omega
    · intro h i
      change k.val = w at h
      fin_cases i
      · change t 0 = true
        simp [first,h]
      · change t 1 = true
        simp [last,h]
  · have le := WeightProbe.weight_le t
    simp [hk,show ¬ 3 ≤ WeightProbe.weight t by omega]

/-- Fixed tables of a weighted count use three native-compiler layers,
regardless of the number of bits in the input or the table size. -/
def maskCountTable {I O : Type} (m : ℕ) (port : O → Fin m → I)
    (table : O → Fin (m+1) → Bool) (x : I → Bool) (o : O) : Bool :=
  table o ⟨WeightProbe.weight (x ∘ port o),Nat.lt_succ_of_le (WeightProbe.weight_le _)⟩

theorem maskCountTable_eval {I O : Type} (m : ℕ) (port : O → Fin m → I)
    (table : O → Fin (m+1) → Bool) (x : I → Bool) (o : O) :
    (maskTableOutput O m).value ((maskTableSelect m table).value ((maskTableUnary m port).value x)) o =
      maskCountTable m port table x o := by
  let k : Fin (m+1) := ⟨WeightProbe.weight (x ∘ port o),Nat.lt_succ_of_le (WeightProbe.weight_le _)⟩
  change xor false (decide (1 ≤ ∑ j : Fin (m+1),
    ((maskTableSelect m table).value ((maskTableUnary m port).value x) (o,j)).toNat)) = table o k
  simp only [Bool.false_xor,maskTableSelect_value]
  have entry (j : Fin (m+1)) :
      (decide (table o j = true ∧ j.val = k.val)).toNat =
        if j = k then (table o k).toNat else 0 := by
    by_cases h : j = k
    · subst j
      cases table o k <;> simp
    · have h' : j.val ≠ k.val := fun e => h (Fin.ext e)
      simp [h,h']
  change decide (1 ≤ ∑ j : Fin (m+1), (decide (table o j = true ∧ j.val = k.val)).toNat) = _
  simp only [entry,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases table o k <;> simp

theorem maskCountTable_clean :
    ∃ C E, ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      (m : ℕ) (port : O → Fin m → I) (table : O → Fin (m+1) → Bool),
      DecoderOracle (maskCountTable m port table) (6*(35*Manuscript.depthBound+119))
        ((3*Fintype.card O*(m+1)+Fintype.card O)*(1+C*(m+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskThreshold_compile
  refine ⟨C,E,fun {I O} _ _ _ _ m port table => ?_⟩
  let code : MaskThresholdCode (maskRegister I) (maskRegister O) :=
    .cons (M := maskRegister (O × Fin (m+1) × Bool)) (maskTableUnary m port)
      (.cons (M := maskRegister (O × Fin (m+1))) (maskTableSelect m table)
        (.last (maskTableOutput O m)))
  have fan : code.fanin (m+2) := by
    change (∀ _ : O × Fin (m+1) × Bool, m ≤ m+2) ∧
      (∀ _ : O × Fin (m+1), 2 ≤ m+2) ∧ ∀ _ : O, m+1 ≤ m+2
    exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
  have formula : code.eval = maskCountTable m port table := by
    funext x o
    exact maskCountTable_eval m port table x o
  have size : code.sites = 3*Fintype.card O*(m+1)+Fintype.card O := by
    change Fintype.card (O × Fin (m+1) × Bool) + (Fintype.card (O × Fin (m+1)) + Fintype.card O) = _
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  have clocks : code.clocks = 3 := rfl
  have ar : m+2+5 = m+7 := by omega
  have d : 2*3 = 6 := rfl
  simpa only [formula,size,clocks,ar,d] using H code (m+2) fan


/-- Replicating a port by its integer weight realizes that weight inside
the ordinary checked Hamming-weight semantics. -/
theorem maskWeightedCount {I J O : Type} [Fintype J] (w : J → ℕ)
    (port : O → J → I) (x : I → Bool) (o : O) :
    let e := (Fintype.equivFin (Σ j : J, Fin (w j))).symm
    WeightProbe.weight (fun i => x (port o (e i).1)) =
      ∑ j : J, w j*(x (port o j)).toNat := by
  dsimp only
  unfold WeightProbe.weight
  rw [((Fintype.equivFin (Σ j : J, Fin (w j))).symm).sum_comp (fun j => (x (port o j.1)).toNat),
    Fintype.sum_sigma]
  simp

/-- Clean weighted-count tables, with a work bound measured in replicated
occurrences. This covers radix digits and residue tables with polynomial
weights, even when many rows read the same source wire. -/
theorem maskWeightedTable_clean :
    ∃ C E, ∀ {I J O : Type} [Fintype I] [DecidableEq I] [Fintype J]
      [Fintype O] [DecidableEq O] (w : J → ℕ) (port : O → J → I) (table : O → ℕ → Bool),
      let m := ∑ j : J, w j
      DecoderOracle (fun x o => table o (∑ j : J, w j*(x (port o j)).toNat))
        (6*(35*Manuscript.depthBound+119))
        ((3*Fintype.card O*(m+1)+Fintype.card O)*(1+C*(m+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskCountTable_clean
  refine ⟨C,E,fun {I J O} _ _ _ _ _ w port table => ?_⟩
  let m := Fintype.card (Σ j : J, Fin (w j))
  let e := (Fintype.equivFin (Σ j : J, Fin (w j))).symm
  have a : m = ∑ j : J, w j := by simp [m,Fintype.card_sigma]
  have f : maskCountTable m (fun o i => port o (e i).1) (fun o k => table o k.val) =
      fun x o => table o (∑ j : J, w j*(x (port o j)).toNat) := by
    funext x o
    change table o (WeightProbe.weight (fun i => x (port o (e i).1))) = _
    rw [maskWeightedCount w port x o]
  simpa only [f,a] using H m (fun o i => port o (e i).1) (fun o k => table o k.val)


theorem maskBinary_weight (n a : ℕ) (h : a < 2^n) :
    (∑ j : Fin n, 2^j.val * (a.testBit j.val).toNat) = a := by
  induction n generalizing a with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have low : (a.testBit 0).toNat = a%2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [pow_zero,Nat.div_one]
      have h := Nat.mod_lt a (by decide : 0 < 2)
      by_cases e : a%2 = 1
      · simp [e]
      · simp [e]
        omega
    have high : a/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by
      simpa only [pow_succ] using h)
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_mul,low,Nat.testBit_succ,pow_succ]
    calc
      _ = a%2 + (∑ j : Fin n, 2^j.val * ((a/2).testBit j.val).toNat)*2 := by
        rw [Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = a := by rw [ih _ high,mul_comm (a/2) 2,Nat.mod_add_div]

/-- A fixed small modulus is a clean weighted-count table. Reducing the
place weights before copying gives at most (k(q-1)) occurrences. -/
theorem maskSmallResidue_clean :
    ∃ C E, ∀ k b q : ℕ, 0 < q →
      DecoderOracle (fun (x : Fin k → Bool) (j : Fin b) =>
          ((DyadicCatalysis.wordValue x).toNat % q).testBit j.val)
        (6*(35*Manuscript.depthBound+119))
        ((3*b*(k*(q-1)+1)+b)*(1+C*(k*(q-1)+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskWeightedTable_clean
  refine ⟨C,E,fun k b q qp => ?_⟩
  let w (j : Fin k) := 2^j.val % q
  let port (_ : Fin b) (j : Fin k) := j
  let table (j : Fin b) (a : ℕ) := (a % q).testBit j.val
  obtain ⟨R,p,d,s,act⟩ := H w port table
  have semantics : (fun (x : Fin k → Bool) (o : Fin b) =>
    table o (∑ j : Fin k, w j*(x (port o j)).toNat)) =
      (fun x j => ((DyadicCatalysis.wordValue x).toNat % q).testBit j.val) := by
    funext x o
    let a := DyadicCatalysis.wordValue x
    have bits (i : Fin k) : x i = a.toNat.testBit i.val :=
      (congrFun ((DyadicCatalysis.wordEquiv k).apply_symm_apply x) i).symm
    have numeric : (∑ j : Fin k, 2^j.val*(x j).toNat) = a.toNat := by
      simp only [bits]
      exact maskBinary_weight k a.toNat a.isLt
    have modEq : (∑ j : Fin k, w j*(x j).toNat) ≡ a.toNat [MOD q] := by
      rw [← numeric]
      exact Nat.ModEq.sum (fun j _ => (Nat.mod_modEq (2^j.val) q).mul Nat.ModEq.rfl)
    change (∑ j : Fin k, w j*(x j).toNat) % q = a.toNat % q at modEq
    exact congrArg (fun r : ℕ => r.testBit o.val) modEq
  have size : (∑ j : Fin k, w j) ≤ k*(q-1) := by
    calc
      _ ≤ ∑ _ : Fin k, (q-1) := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.le_pred_of_lt (Nat.mod_lt (2^j.val) qp)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  refine ⟨R,p,d,?_,?_⟩
  · simp only [Fintype.card_fin] at s
    exact s.trans (by gcongr)
  · intro ψ
    rw [← semantics]
    exact act ψ


/-- The two pieces of each column are written simultaneously on
arbitrary input and target kets. The high digit still lands at its
column's local address so the later word layout can shift it by one. -/
theorem maskRadixDigits_clean :
    ∃ C E, ∀ columns m b : ℕ,
      let I := Fin columns × (Fin m × Fin b)
      let O := Fin columns × (Bool × Fin b)
      let u := m*b*2^b
      DecoderOracle (fun (x : I → Bool) (o : O) =>
          let d := ∑ row : Fin m,
            (DyadicCatalysis.wordValue (fun i => x (o.1,row,i))).toNat
          (if o.2.1 then d/2^b else d%2^b).testBit o.2.2.val)
        (6*(35*Manuscript.depthBound+119))
        ((3*Fintype.card O*(u+1)+Fintype.card O)*(1+C*(u+7)^E)) := by
  obtain ⟨C,E,H⟩ := maskWeightedTable_clean
  refine ⟨C,E,fun columns m b => ?_⟩
  dsimp only
  let I := Fin columns × (Fin m × Fin b)
  let O := Fin columns × (Bool × Fin b)
  let J := Fin m × Fin b
  let w (j : J) := 2^j.2.val
  let port (o : O) (j : J) : I := (o.1,j)
  let table (o : O) (d : ℕ) := (if o.2.1 then d/2^b else d%2^b).testBit o.2.2.val
  obtain ⟨R,p,d,s,act⟩ := H w port table
  have semantics (x : I → Bool) (o : O) :
      (∑ j : J, w j*(x (port o j)).toNat) =
        ∑ row : Fin m, (DyadicCatalysis.wordValue (fun i => x (o.1,row,i))).toNat := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro row _
    let a := DyadicCatalysis.wordValue (fun i => x (o.1,row,i))
    have bits (i : Fin b) : x (o.1,row,i) = a.toNat.testBit i.val :=
      (congrFun ((DyadicCatalysis.wordEquiv b).apply_symm_apply (fun j => x (o.1,row,j))) i).symm
    change (∑ i : Fin b, 2^i.val*(x (o.1,row,i)).toNat) = a.toNat
    simp only [bits]
    exact maskBinary_weight b a.toNat a.isLt
  have size : (∑ j : J, w j) ≤ m*b*2^b := by
    calc
      _ ≤ ∑ _ : J, 2^b := Finset.sum_le_sum (fun j _ =>
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) j.2.isLt.le)
      _ = _ := by simp [J]
  refine ⟨R,p,d,s.trans (by gcongr),fun ψ => ?_⟩
  have eq : (fun (x : I → Bool) (o : O) => table o (∑ j : J, w j*(x (port o j)).toNat)) =
      (fun (x : I → Bool) (o : O) =>
        let value := ∑ row : Fin m, (DyadicCatalysis.wordValue (fun i => x (o.1,row,i))).toNat
        (if o.2.1 then value/2^b else value%2^b).testBit o.2.2.val) := by
    funext x o
    rw [semantics]

  rw [← eq]
  exact act ψ

end

end DepthReduction.Exact.CatalyticQFT
