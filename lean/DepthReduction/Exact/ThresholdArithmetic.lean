module

public import DepthReduction.Exact.ThresholdNetwork
public import DepthReduction.Exact.CatalyticQFTManySum

/-! # Polynomial, weighted-table, and word arithmetic threshold networks -/

@[expose] public section

namespace DepthReduction.Exact.ThresholdLayer.Network

open Circuit
open SubtractionPreparation DyadicCatalysis CatalyticQFT

noncomputable section

def weightedRow {I O J : Type} [Fintype J] [DecidableEq J]
    (port : O → J → I) (weight : O → J → ℕ) (o : O) : List I :=
  (Finset.univ : Finset J).toList.flatMap fun j => List.replicate (weight o j) (port o j)

theorem weightedRow_length {I O J : Type} [Fintype J] [DecidableEq J]
    (port : O → J → I) (weight : O → J → ℕ) (o : O) :
    (weightedRow port weight o).length = ∑ j, weight o j := by
  unfold weightedRow
  rw [← Finset.sum_map_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => rfl
  | cons j js ih => simp [ih]

theorem weightedRow_value {I O J : Type} [Fintype J] [DecidableEq J]
    (port : O → J → I) (weight : O → J → ℕ) (x : I → Bool) (o : O) :
    (((weightedRow port weight o).map fun i => (x i).toNat).sum) =
      ∑ j, weight o j * (x (port o j)).toNat := by
  unfold weightedRow
  rw [← Finset.sum_map_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => rfl
  | cons j js ih => simp [ih]

theorem weightedTable {I O J : Type} [Fintype O] [Fintype J] [DecidableEq J]
    (port : O → J → I) (weight : O → J → ℕ) (q : ℕ) (table : O → ℕ → Bool)
    (cap : ∀ o, (∑ j, weight o j) ≤ q) :
    ∃ p : Network (Fintype.card O*(2*(q+2))) (q+2) I O,
      p.length = 3 ∧ ∀ x o, p.apply x o = table o (∑ j, weight o j*(x (port o j)).toNat) := by
  obtain ⟨p,d,h⟩ := table_network (weightedRow port weight) q table
    (fun o => (weightedRow_length port weight o).trans_le (cap o))
  refine ⟨p,d,fun x o => ?_⟩
  rw [h,weightedRow_value]

private theorem row_all {I : Type} (x : I → Bool) (terms : List I) :
    decide (terms.length ≤ (terms.map (fun i => (x i).toNat)).sum) = terms.all x := by
  have cap (l : List I) : (l.map (fun i => (x i).toNat)).sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have one : (x a).toNat ≤ 1 := by cases x a <;> decide
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_comm _ 1] using Nat.add_le_add one ih
  induction terms with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.all_cons]
    cases h : x a with
    | false => simp [cap l]
    | true => simpa [h,Nat.add_comm 1] using ih

private theorem eval_parity {I : Type} (x : I → Bool) (terms : Bank.Poly I) :
    ((terms.map (fun l : List I => (l.all x).toNat)).sum).testBit 0 = Bank.eval terms x := by
  induction terms with
  | nil => simp [Bank.eval]
  | cons l ls ih =>
    change ((l.all x).toNat+((ls.map fun t => (t.all x).toNat).sum)).testBit 0 =
      xor (l.all x) (Bank.eval ls x)
    rw [← ih,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
    have h := Nat.mod_lt ((ls.map fun t => (t.all x).toNat).sum) (by decide : 0 < 2)
    generalize ((ls.map fun t => (t.all x).toNat).sum)%2 = z at *
    have casesZ : z = 0 ∨ z = 1 := by omega
    rcases casesZ with rfl | rfl <;> cases l.all x <;> decide

abbrev TermPort {I O : Type} (ps : O → Bank.Poly I) := Σ o, Fin (ps o).length

/-- Exact XOR of monomials as Boolean threshold clocks. The depth
does not depend on the number of terms or their degree. -/
theorem poly_network {I O : Type} [Fintype O] (ps : O → Bank.Poly I) (terms degree : ℕ)
    (termCap : ∀ o, (ps o).length ≤ terms) (degCap : ∀ o, Bank.degreeLE (ps o) degree) :
    ∃ p : Network (Fintype.card O*(2*(terms+2))) (max degree (terms+2)) I O,
      p.length = 4 ∧ ∀ x o, p.apply x o = Bank.eval (ps o) x := by
  classical
  let rows (t : TermPort ps) := (ps t.1).get t.2
  let first := listClock rows (fun t => (rows t).length) (fun _ => false)
  let sources (o : O) := (List.finRange (ps o).length).map (fun i : Fin (ps o).length => (⟨o,i⟩ : TermPort ps))
  have firstSize : Fintype.card (TermPort ps) ≤ Fintype.card O*(2*(terms+2)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _o : O, terms := Finset.sum_le_sum (fun i _ => termCap i)
      _ = _ * terms := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have firstCap (o : TermPort ps) : first.arity o ≤ max degree (terms+2) :=
    (degCap o.1 _ (List.get_mem _ _)).trans (le_max_left ..)
  obtain ⟨second,sd,sa⟩ := table_network sources terms (fun _ j => j.testBit 0)
    (fun o => by simpa [sources] using termCap o)
  let p := (one first firstSize firstCap).comp (second.widen le_rfl (le_max_right ..))
  refine ⟨p,by simp [p,comp_length,sd],fun x o => ?_⟩
  simp only [p,comp_apply,one_apply,widen_apply,sa]
  have read : first.value x = fun t => (rows t).all x := by
    funext t
    rw [listClock_value,Bool.false_xor,row_all]
  rw [read]
  have eq : List.map (fun t : TermPort ps => ((rows t).all x).toNat) (sources o) =
      (ps o).map (fun l => (l.all x).toNat) := by
    dsimp only [sources,rows]
    rw [List.map_map]
    change (List.finRange (ps o).length).map (fun i => (((ps o).get i).all x).toNat) = _
    change (List.finRange (ps o).length).map ((fun l : List I => (l.all x).toNat) ∘ (ps o).get) = _
    rw [← List.map_map,← List.ofFn_eq_map,List.ofFn_get]
  rw [eq,eval_parity]

theorem implements_weightedTable {I O J : Type} [Fintype O] [Fintype J] [DecidableEq J]
    (port : O → J → I) (weight : O → J → ℕ) (q : ℕ) (table : O → ℕ → Bool)
    (cap : ∀ o, (∑ j, weight o j) ≤ q) :
    Implements (fun x o => table o (∑ j, weight o j*(x (port o j)).toNat))
      3 (Fintype.card O*(2*(q+2))) (q+2) := by
  obtain ⟨p,h,act⟩ := weightedTable port weight q table cap
  exact ⟨p,h.le,fun x => funext (act x)⟩

theorem implements_poly {I O : Type} [Fintype O] (ps : O → Bank.Poly I) (terms degree : ℕ)
    (termCap : ∀ o, (ps o).length ≤ terms) (degCap : ∀ o, Bank.degreeLE (ps o) degree) :
    Implements (fun x o => Bank.eval (ps o) x) 4
      (Fintype.card O*(2*(terms+2))) (max degree (terms+2)) := by
  obtain ⟨p,h,act⟩ := poly_network ps terms degree termCap degCap
  exact ⟨p,h.le,fun x => funext (act x)⟩

def complementClock (k : ℕ) : Layer (Words k) (Words k) :=
  listClock (fun j => [j]) (fun _ => 1) (Sum.elim (fun _ => false) (fun _ => true))

theorem complementClock_value (k : ℕ) : (complementClock k).value = Subtraction.complement := by
  funext x i
  rw [complementClock,listClock_value]
  rcases i with j|j
  · cases h : x (.inl j) <;> simp [h,Subtraction.complement,Function.comp_def]
  · cases h : x (.inr j) <;> simp [h,Subtraction.complement,Function.comp_def]

def addWidth (k : ℕ) : ℕ :=
  14*k+(2*k+1)*10+(2*k)*(2*(k+4))

theorem addition_network (k : ℕ) : Implements (Subtraction.addition (k := k))
    12 (addWidth k) (k+5) := by
  have flagBound (j : Flags k) : (rows k j).length ≤ 3 := by
    rcases j with j | (j|j) <;> simp [rows]
  have resultBound (j : Words k) : (resultRows k j).length ≤ k+2 := by
    rcases j with i|i
    · simp [resultRows]
    · simp only [resultRows,List.length_append,List.length_singleton,List.length_map,
        (CarryLookahead.polynomial_bounds (generateWire k) (propagateWire k) (.inl ()) i.val).1]
      have hi := i.isLt
      omega
  have resultDeg (j : Words k) : Bank.degreeLE (resultRows k j) (k+1) :=
    SubtractionPreparation.result_degree k j
  have flag := implements_poly (rows k) 3 2 flagBound (rows_degree k)
  have result := implements_poly (resultRows k) (k+2) (k+1) resultBound resultDeg
  have mask := Implements.stage (complementClock k) 1 (fun _ => le_rfl)
  let duplicate : Words k ⊕ Words k → Option (Words k) := Sum.elim some some
  have keep := Implements.wire (some : Words k → Option (Words k))
  rw [complementClock_value] at mask
  have flagsEq : (fun x o => Bank.eval (rows k o) x) = flags := rows_correct k
  rw [flagsEq] at flag
  have net := mask.comp ((Implements.wire duplicate).comp ((keep.both flag).comp (result.comp mask)))
  have eq : (Subtraction.complement ∘
      ((fun x o => Bank.eval (resultRows k o) x) ∘
        ((fun x => Sum.elim (fun o => ((some o : Option (Words k)).map (x ∘ Sum.inl)).getD false)
          (flags (x ∘ Sum.inr))) ∘
          ((fun x o => ((duplicate o).map x).getD false) ∘ Subtraction.complement)))) =
      Subtraction.addition := by
    funext x j
    rfl
  -- Normalize the composition once, before comparing the resource bounds.
  simp only [Function.comp_assoc,eq] at net
  apply net.mono (by decide)
  · simp only [addWidth,Words,Flags,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    apply le_of_eq
    ring
  · omega

def sumWidth (m n : ℕ) : ℕ :=
  let b := m+2
  let p := b*(n+1)
  n*(m*b)+((n*(2*b))*(2*(m*b*(2*b)+2))+(2*p+(addWidth p+n)))

theorem manySum_network (m n : ℕ) :
    Implements (manySumFunction m n) 18 (sumWidth m n) (sumWidth m n + m*(m+2)*(2*(m+2))+8) := by
  let b := manySumRadix m
  let k := PackedWidth n b
  have bounds := manySumRadix_bounds m
  change 0 < b ∧ m < 2^b ∧ 2^b ≤ 2*(m+2) ∧ b ≤ m+2 at bounds
  let port (o : DigitOutputs n b) (i : Fin m × Fin b) : DigitInputs n m b := (o.1,i)
  let weight (_ : DigitOutputs n b) (i : Fin m × Fin b) := 2^i.2.val
  let table (o : DigitOutputs n b) (a : ℕ) :=
    (if o.2.1 then a/2^b else a%2^b).testBit o.2.2.val
  have weights (o : DigitOutputs n b) : (∑ i : Fin m × Fin b, weight o i) ≤ m*b*2^b := by
    have le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m × Fin b)))
      (f := weight o) (g := fun _ => 2^b)
      (fun i _ => Nat.pow_le_pow_right (by decide : 0 < 2) i.2.isLt.le)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using le
  have tables := implements_weightedTable port weight (m*b*2^b) table weights
  have tEq : (fun (x : DigitInputs n m b → Bool) o =>
      table o (∑ i, weight o i * (x (port o i)).toNat)) = radixSplit n m b := by
    funext x o
    have sum : (∑ i, weight o i * (x (port o i)).toNat) = ∑ r : Fin m, radixRows n m b x o.1 r := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      let a := wordValue (fun i : Fin b => x (o.1,r,i))
      have bit (i : Fin b) : x (o.1,r,i) = a.toNat.testBit i.val :=
        (congrFun ((wordEquiv b).apply_symm_apply (fun j : Fin b => x (o.1,r,j))) i).symm
      change ∑ i : Fin b, 2^i.val*(x (o.1,r,i)).toNat = a.toNat
      simp only [bit]
      exact maskBinary_weight b a.toNat a.isLt
    rw [sum]
    rfl
  rw [tEq] at tables
  have fits : n ≤ k := by
    change n ≤ b*(n+1)
    exact (Nat.le_succ n).trans (by simpa using Nat.mul_le_mul_right (n+1) (show 1 ≤ b by omega))
  let take (j : Fin n) : Option (Words k) := some (.inr (Fin.castLE fits j))
  have net := (Implements.wire (paddedDigitSource m n b)).comp (tables.comp
    ((Implements.wire (radixPackSource n b)).comp ((addition_network k).comp (Implements.wire take))))
  have eq : (fun x j => ((take j).map x).getD false) ∘ Subtraction.addition ∘
      radixPacked n b ∘ radixSplit n m b ∘ paddedDigits m n b = manySumFunction m n := by
    funext x j
    change Subtraction.addition (radixPacked n b (radixSplit n m b (paddedDigits m n b x)))
      (.inr (Fin.castLE fits j)) = _
    rw [packedAddition_bit _ _ _ _ _ bounds.2.1 fits,paddedDigits_total m n b bounds.1]
    rfl
  simp only [Function.comp_assoc] at net
  change Implements ((fun x j => ((take j).map x).getD false) ∘ Subtraction.addition ∘
      radixPacked n b ∘ radixSplit n m b ∘ paddedDigits m n b) _ _ _ at net
  rw [eq] at net
  have bcap : b ≤ m+2 := bounds.2.2.2
  have kb : k ≤ (m+2)*(n+1) := Nat.mul_le_mul_right _ bounds.2.2.2
  have ub : m*b*2^b ≤ m*(m+2)*(2*(m+2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left m bounds.2.2.2) bounds.2.2.1
  apply net.mono (by decide)
  · simp only [DigitInputs,DigitOutputs,Words,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_sum,Fintype.card_bool, sumWidth,addWidth,← two_mul]
    gcongr
  · have le : k+5 ≤ sumWidth m n+m*(m+2)*(2*(m+2))+8 := by
      unfold sumWidth addWidth
      dsimp only
      omega
    repeat apply max_le
    all_goals omega

end
end DepthReduction.Exact.ThresholdLayer.Network
