module

public import DepthReduction.NativeCatalyst
public import DepthReduction.WeightedBit

/-! # Physical Choi resource for a positive-arity sign site

The prepared state contains the two Choi halves and the one-hot catalyst
after the first reflection controlled by each subset parity. Its circuit
acts only on fresh wires and can precede the Bell connection to the data.
-/

@[expose] public section

namespace DepthReduction.Catalyst.SignResource
open Circuit NativeBank Encoding SiteCompiler

def controlWord : (k : ℕ) → (Fin k → Bool) → Bool → Bool → BitMask k → Bool × Bool
  | 0, _, odd, b, _ => (odd,b)
  | k+1, x, odd, b, (p,m) =>
    if p then controlWord k (x ∘ Fin.succ) (!odd) (xor b (x 0)) m
    else controlWord k (x ∘ Fin.succ) odd b m

theorem control_eq (xs : List Bool) (odd b : Bool) (m : Mask xs) :
    controlWord xs.length xs.get odd b m = controls xs odd b m := by
  induction xs generalizing odd b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,m⟩ := m
    cases p <;> apply ih

abbrev Rows (k : ℕ) := LiveMask (k+1)
abbrev SeedBit (k : ℕ) := Fin (k+1) ⊕ Encoding.Input (pivotMask k) k
abbrev Physical (k : ℕ) := (Fin (k+1) ⊕ Fin (k+1)) ⊕ Output (Rows k) k

def reflection (k : ℕ) (x : Fin (k+1) → Bool) (i : Rows k) (j : Position k) :=
  let (positive,fire) := controlWord (k+1) x false false i.val
  if fire then A positive j else j

theorem reflect_twice (k : ℕ) (x : Fin (k+1) → Bool) (i : Rows k) :
    Function.Involutive (reflection k x i) := by
  intro q
  unfold reflection
  rcases h : controlWord (k+1) x false false i.val with ⟨p,b⟩
  cases b <;> simp [A_involution p q]

def physicalWord (k : ℕ) (x : Fin (k+1) → Bool) (q : Rows k → Position k) : Physical k → Bool :=
  Sum.elim (Sum.elim x x) (oneHot k q)

noncomputable def load (k : ℕ) (s : SeedBit k → Bool) : Physical k → Bool :=
  let x := s ∘ Sum.inl
  physicalWord k x (fun i => reflection k x i (positions (pivotMask k) k (s ∘ Sum.inr) i))

theorem load_injective (k : ℕ) : Function.Injective (load k) := by
  intro s t h
  have hx : s ∘ Sum.inl = t ∘ Sum.inl := funext fun i => congrFun h (.inl (.inl i))
  have hot := congrArg (fun w : Physical k → Bool => w ∘ Sum.inr) h
  change oneHot k (fun i => reflection k (s ∘ Sum.inl) i (positions _ k (s ∘ Sum.inr) i)) =
    oneHot k (fun i => reflection k (t ∘ Sum.inl) i (positions _ k (t ∘ Sum.inr) i)) at hot
  rw [hx] at hot
  have eq := oneHot_injective k hot
  have hr : s ∘ Sum.inr = t ∘ Sum.inr := positions_injective (pivotMask k) k (funext fun i =>
    (reflect_twice k _ i).injective (congrFun eq i))
  funext i; cases i with
  | inl q => exact congrFun hx q
  | inr q => exact congrFun hr q

noncomputable def injection (k : ℕ) : (SeedBit k → Bool) ↪ (Physical k → Bool) := ⟨load k,load_injective k⟩

instance seedEq (k : ℕ) : DecidableEq (SeedBit k) := by unfold SeedBit; infer_instance
instance physicalEq (k : ℕ) : DecidableEq (Physical k) := by unfold Physical; infer_instance

/-- Bell control bits and binary position bits for every reflected row. -/
abbrev Compact (k : ℕ) := Fin (k+1) ⊕ (Rows k × Fin (k+1))

instance compactEq (k : ℕ) : DecidableEq (Compact k) := by unfold Compact; infer_instance

noncomputable def gatherRows (k : ℕ) : Compact k → Bank.Poly (Physical k)
  | .inl a => Bank.lit (.inl (.inl a))
  | .inr (i,j) => ((Finset.univ.filter (fun q : Position k => binary (k+1) q j = true)).toList.map
      fun q => [.inr (i,q)])

theorem gatherRows_degree (k : ℕ) (i : Compact k) : Bank.degreeLE (gatherRows k i) 1 := by
  rcases i with a | ⟨i,j⟩
  · exact Bank.degree_lit _
  · rintro t ht
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    rfl

theorem gatherRows_length (k : ℕ) (i : Compact k) :
    (gatherRows k i).length ≤ Fintype.card (Physical k) := by
  rcases i with a | ⟨i,j⟩
  · exact Nat.succ_le_of_lt (Fintype.card_pos (α := Physical k))
  · have h : Fintype.card (Position k) ≤ Fintype.card (Physical k) :=
      Fintype.card_le_of_injective (fun q => Sum.inr (i,q)) (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
    simpa only [gatherRows,List.length_map,Finset.length_toList] using
      (Finset.card_le_univ _).trans h

/-- A one-hot row's parity on selected columns is its selected bit. -/
private theorem eval_oneHot_row (k : ℕ) (x : Fin (k+1) → Bool) (q : Rows k → Position k)
    (i : Rows k) (as : List (Position k)) (nd : as.Nodup) :
    Bank.eval (as.map fun a => [.inr (i,a)]) (physicalWord k x q) =
      decide (q i ∈ as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change xor (decide (q i = a) && true)
      (Bank.eval (as.map fun b => [.inr (i,b)]) (physicalWord k x q)) = _
    rw [ih tail]
    by_cases e : q i = a
    · simp [e, fresh]
    · simp [e]

theorem gatherRows_exact (k : ℕ) (x : Fin (k+1) → Bool) (q : Rows k → Position k) :
    CoherentWrite.values (gatherRows k) (physicalWord k x q) =
      Sum.elim x (fun ij => binary (k+1) (q ij.1) ij.2) := by
  funext i
  rcases i with a | ⟨i,j⟩
  · exact Bank.eval_lit _ _
  · let ps := Finset.univ.filter (fun v : Position k => binary (k+1) v j = true)
    change Bank.eval (ps.toList.map fun v => [.inr (i,v)]) (physicalWord k x q) =
      binary (k+1) (q i) j
    rw [eval_oneHot_row _ _ _ _ _ ps.nodup_toList]
    simp [ps]

open Bank

/-- The binary inputs for the free position in one subset register. -/
noncomputable def positionWeights (k : ℕ) (i : {i : Rows k // i ≠ pivotMask k}) :
    List (SeedBit k × ℕ) :=
  (Finset.univ : Finset (Fin (k+1))).toList.map fun j => (.inr (.inr (i,j)),j.val)

noncomputable def sumWeights (k : ℕ) : List (SeedBit k × ℕ) :=
  (.inr (.inl ()),k) :: (Finset.univ : Finset {i : Rows k // i ≠ pivotMask k}).toList.flatMap
    (positionWeights k)

private theorem reconstruct_bits (w n : ℕ) (bound : n < 2^w) :
    (∑ j : Fin w, if n.testBit j.val then 2^j.val else 0) = n := by
  induction w generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using bound
    simp [hn]
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, pow_succ']
    have hsmall : n/2 < 2^w := by
      rw [pow_succ'] at bound; omega
    have move (j : Fin w) : (if (n/2).testBit j.val then 2*2^j.val else 0) =
        2*(if (n/2).testBit j.val then 2^j.val else 0) := by
      split <;> simp
    simp only [move, ← Finset.mul_sum, ih _ hsmall]
    have hmod : (if n.testBit 0 then 2^0 else 0) = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]
    change (if n.testBit 0 then 2^0 else 0) + 2*(n/2) = n
    rw [hmod,Nat.mod_add_div]

private theorem binary_testBit (w : ℕ) (q : ZMod (2^w)) (j : Fin w) :
    binary w q j = q.val.testBit j.val := by
  have value (n : ℕ) [NeZero n] (z : ZMod n) : ((ZMod.finEquiv n).symm z).val = z.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  unfold binary
  change ((ZMod.finEquiv (2^w)).symm q).val.testBit j.val = _
  rw [value]

theorem binary_value (w : ℕ) (q : ZMod (2^w)) :
    (∑ j : Fin w, if binary w q j then 2^j.val else 0) = q.val := by
  simp_rw [binary_testBit]
  exact reconstruct_bits w q.val (ZMod.val_lt q)

private theorem position_weight (k : ℕ) (i : {i : Rows k // i ≠ pivotMask k})
    (s : SeedBit k → Bool) :
    ResiduePolynomial.weight (positionWeights k i) s =
      (freeRow (pivotMask k) k (s ∘ Sum.inr) i).val := by
  rw [← binary_value (k+1) (freeRow (pivotMask k) k (s ∘ Sum.inr) i)]
  simp only [freeRow,Equiv.apply_symm_apply,Function.comp_apply,positionWeights,
    ResiduePolynomial.weight,List.map_map,Finset.sum_map_toList]

private theorem sum_weight (k : ℕ) (s : SeedBit k → Bool) :
    (ResiduePolynomial.weight (sumWeights k) s : Position k) =
      sector k (s (.inr (.inl ()))) + ∑ i, freeRow (pivotMask k) k (s ∘ Sum.inr) i := by
  have concat (ps : List {i : Rows k // i ≠ pivotMask k}) :
      ResiduePolynomial.weight (ps.flatMap (positionWeights k)) s =
        (ps.map (fun i => (freeRow (pivotMask k) k (s ∘ Sum.inr) i).val)).sum := by
    induction ps with
    | nil => rfl
    | cons i ps ih =>
      rw [List.flatMap_cons,List.map_cons,List.sum_cons,← ih,← position_weight k i s]
      simp [ResiduePolynomial.weight]
  change (↑((if s (.inr (.inl ())) then 2^k else 0) + ResiduePolynomial.weight
    (Finset.univ.toList.flatMap (positionWeights k)) s : ℕ) : Position k) = _
  rw [concat,Finset.sum_map_toList]
  push_cast
  simp [sector,half]

private theorem sector_twice (k : ℕ) (s : Bool) : sector k s + sector k s = 0 := by
  cases s
  · simp [sector]
  · change (2 : Position k)^k + (2 : Position k)^k = 0
    rw [← two_mul,← pow_succ']
    exact_mod_cast ZMod.natCast_self (2^(k+1))

noncomputable def positionTest (k : ℕ) (i : Rows k) (q : Position k) : Poly (SeedBit k) :=
  if eq : i = pivotMask k then
    ResiduePolynomial.residue (k+1) (sumWeights k) (-q)
  else ResiduePolynomial.residue (k+1) (positionWeights k ⟨i,eq⟩) q

private theorem position_test (k : ℕ) (i : Rows k) (q : Position k) (s : SeedBit k → Bool) :
    eval (positionTest k i q) s = decide (positions (pivotMask k) k (s ∘ Sum.inr) i = q) := by
  unfold positionTest positions
  split
  · rw [ResiduePolynomial.exact_residue,sum_weight]
    congr 1
    have two := sector_twice k (s (.inr (.inl ())))
    simp only [Function.comp_apply]
    have eq : sector k (s (.inr (.inl ()))) = -sector k (s (.inr (.inl ()))) :=
      eq_neg_of_add_eq_zero_left two
    conv_rhs => rw [eq,← neg_add']
    rw [neg_eq_iff_eq_neg]
  · rw [ResiduePolynomial.exact_residue,position_weight,ZMod.natCast_zmod_val]

def maskTerms {A : Type*} : (m : ℕ) → BitMask m → (Fin m → A) → Poly A
  | 0, _, _ => []
  | m+1, (flag, tail), names =>
      (if flag then lit (names 0) else []) ++ maskTerms m tail (names ∘ Fin.succ)

private theorem mask_length {A : Type*} (m : ℕ) (mask : BitMask m) (names : Fin m → A) :
    (maskTerms m mask names).length ≤ m := by
  induction m with
  | zero => simp [maskTerms]
  | succ m ih =>
    obtain ⟨flag,tail⟩ := mask
    cases flag <;> simp [maskTerms,lit] <;> have h := ih tail (names ∘ Fin.succ) <;> omega

private theorem mask_degree {A : Type*} (m : ℕ) (mask : BitMask m) (names : Fin m → A) :
    degreeLE (maskTerms m mask names) 1 := by
  induction m with
  | zero => simp [maskTerms,degreeLE]
  | succ m ih =>
    obtain ⟨flag,tail⟩ := mask
    apply degree_add _ (ih tail _)
    cases flag <;> simp [lit,degreeLE]

private theorem control_fire {A : Type*} (m : ℕ) (mask : BitMask m)
    (names : Fin m → A) (x : A → Bool) (odd b : Bool) :
    (controlWord m (x ∘ names) odd b mask).2 = xor b (eval (maskTerms m mask names) x) := by
  induction m generalizing odd b with
  | zero => simp [controlWord,maskTerms,eval]
  | succ m ih =>
    obtain ⟨flag,tail⟩ := mask
    have assoc : (x ∘ names) ∘ Fin.succ = x ∘ (names ∘ Fin.succ) := rfl
    cases flag
    · simpa only [controlWord,maskTerms,Bool.false_eq_true,ite_false,List.nil_append,assoc] using
        ih tail (names ∘ Fin.succ) odd b
    · simpa only [controlWord,maskTerms,ite_true,eval_add,eval_lit,Bool.xor_assoc,assoc,
        Function.comp_apply] using ih tail (names ∘ Fin.succ) (!odd) (xor b (x (names 0)))

private theorem control_orientation (m : ℕ) (mask : BitMask m)
    (x y : Fin m → Bool) (odd a b : Bool) :
    (controlWord m x odd a mask).1 = (controlWord m y odd b mask).1 := by
  induction m generalizing odd a b with
  | zero => rfl
  | succ m ih =>
    obtain ⟨flag,tail⟩ := mask
    cases flag <;> simp only [controlWord,Bool.false_eq_true,ite_false,ite_true] <;> apply ih

/-- A one-hot output tests a residue of a sum of binary weights.
The conditional reflection selects between two residue tests. -/
noncomputable def forwardRows (k : ℕ) : Physical k → Poly (SeedBit k)
  | .inl (.inl i) | .inl (.inr i) => lit (.inl i)
  | .inr (i,q) =>
    select (maskTerms (k+1) i.val Sum.inl) (positionTest k i q)
      (positionTest k i (A (controlWord (k+1) (fun _ => false) false false i.val).1 q))

theorem forwardRows_exact (k : ℕ) :
    CoherentWrite.values (forwardRows k) = load k := by
  funext s j
  rcases j with (i|i)|⟨i,q⟩
  · exact eval_lit _ _
  · exact eval_lit _ _
  · change eval (forwardRows k (.inr (i,q))) s = decide (reflection k (s ∘ Sum.inl) i
      (positions (pivotMask k) k (s ∘ Sum.inr) i) = q)
    unfold forwardRows reflection
    rw [eval_select,position_test,position_test,← show
      (controlWord (k+1) (s ∘ Sum.inl) false false i.val).2 =
        eval (maskTerms (k+1) i.val Sum.inl) s by
        simpa only [Bool.false_xor] using control_fire (k+1) i.val Sum.inl s false false]
    rw [← control_orientation (k+1) i.val (s ∘ Sum.inl) (fun _ => false) false false false]
    by_cases h : (controlWord (k+1) (s ∘ Sum.inl) false false i.val).2 = true
    · simp only [h,ite_true]
      congr 1
      apply propext
      exact ⟨fun e => by rw [e,A_involution],fun e => by rw [← e,A_involution]⟩
    · simp [h]

private theorem forward_residue_degree (k : ℕ) (j : Physical k) :
    degreeLE (forwardRows k j) (2^(k+1)) := by
  rcases j with (i|i)|⟨i,q⟩
  · exact degree_mono (degree_lit _) (Nat.two_pow_pos _)
  · exact degree_mono (degree_lit _) (Nat.two_pow_pos _)
  · have test (p : Position k) : degreeLE (positionTest k i p) (2^(k+1)-1) := by
      unfold positionTest
      split <;> exact ResiduePolynomial.residue_degree _ _ _
    exact degree_mono (degree_select (mask_degree _ _ _) (test _) (test _))
      (by have h := Nat.two_pow_pos (k+1); omega)

private theorem position_length (k : ℕ) (i : {i : Rows k // i ≠ pivotMask k}) :
    (positionWeights k i).length = k+1 := by simp [positionWeights]

private theorem weight_length (k : ℕ) :
    (sumWeights k).length + (k+1) ≤ Fintype.card (SeedBit k) := by
  simp [sumWeights, List.length_flatMap, position_length, SeedBit, Input, Nat.mul_comm]
  omega

private theorem position_vars (k : ℕ) (i : {i : Rows k // i ≠ pivotMask k}) :
    (positionWeights k i).length ≤ (sumWeights k).length := by
  have pos : 1 ≤ Fintype.card {i : Rows k // i ≠ pivotMask k} := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [position_length]
  have h := Nat.le_mul_of_pos_right (k+1) (by omega : 0 < Fintype.card {i : Rows k // i ≠ pivotMask k})
  have size : (sumWeights k).length = 1 + (k+1)*Fintype.card {i : Rows k // i ≠ pivotMask k} := by
    simp [sumWeights, List.length_flatMap, position_length, Nat.mul_comm, Nat.add_comm]
  omega

private theorem test_degree (k : ℕ) (i : Rows k) (p : Position k) :
    degreeLE (positionTest k i p) (sumWeights k).length := by
  unfold positionTest
  split
  · exact ResiduePolynomial.residue_degree_length _ _ _
  · exact degree_mono (ResiduePolynomial.residue_degree_length _ _ _) (position_vars k _)

theorem forwardRows_degree (k : ℕ) (j : Physical k) :
    degreeLE (forwardRows k j) (Fintype.card (SeedBit k)) := by
  have size := weight_length k
  rcases j with (i|i)|⟨i,q⟩
  · exact degree_mono (degree_lit _) (by omega)
  · exact degree_mono (degree_lit _) (by omega)
  · exact degree_mono (degree_select (mask_degree _ _ _) (test_degree k i _) (test_degree k i _))
      (by omega)

private theorem nonpivot_count (k : ℕ) :
    Fintype.card {i : Rows k // i ≠ pivotMask k} + 2 ≤ 2^(k+1) := by
  have emp (m : ℕ) : maskPositions m (emptyMask m) = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [emptyMask, maskPositions, ih]
  have live := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : Rows k → BitMask (k+1)) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (emptyMask (k+1))
      exact m.property (by rw [hm, emp]))
  rw [mask_card] at live
  change Fintype.card (Rows k) < 2^(k+1) at live
  have nonpivot := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {i : Rows k // i ≠ pivotMask k} → Rows k) Subtype.val_injective (by
      intro h
      obtain ⟨m,hm⟩ := h (pivotMask k)
      exact m.property hm)
  omega

private theorem position_unit_count (k : ℕ) (i : {i : Rows k // i ≠ pivotMask k}) :
    (positionWeights k i).countP (fun v => decide (v.2 = 0)) = 1 := by
  simp only [positionWeights, List.countP_map, Function.comp_def]
  have eq (j : Fin (k+1)) : decide (j.val = 0) = (j == 0) := by
    by_cases h : j = 0
    · rw [h]; simp
    · have hv : j.val ≠ 0 := fun eq => h (Fin.ext (by exact eq))
      exact (decide_eq_false hv).trans (beq_false_of_ne h).symm
  simp_rw [eq, ← List.count_eq_countP]
  exact (Finset.nodup_toList _).count_of_mem (by simp)

private theorem sum_unit_count (k : ℕ) (pos : 0 < k) :
    (sumWeights k).countP (fun v => decide (v.2 = 0)) =
      Fintype.card {i : Rows k // i ≠ pivotMask k} := by
  have ne : k ≠ 0 := by omega
  simp [sumWeights, ne, List.countP_flatMap, Function.comp_def, position_unit_count]

theorem forwardRows_degree_small (k : ℕ) (hk : k < 12) (j : Physical k) :
    degreeLE (forwardRows k j) 4095 := by
  by_cases h : k < 11
  · exact degree_mono (forward_residue_degree k j)
      ((Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 11)).trans (by decide))
  have eq : k = 11 := by omega
  subst k
  rcases j with (i|i)|⟨i,q⟩
  · exact degree_mono (degree_lit _) (by decide)
  · exact degree_mono (degree_lit _) (by decide)
  have test (p : Position 11) : degreeLE (positionTest 11 i p) 4094 := by
    unfold positionTest
    split
    · unfold ResiduePolynomial.residue
      apply ResiduePolynomial.degree_lt_if_fewer_units
      rw [sum_unit_count _ (by decide)]
      have := nonpivot_count 11
      omega
    · exact degree_mono (ResiduePolynomial.residue_degree_length _ _ _)
        (by rw [position_length]; decide)
  exact degree_select (mask_degree _ _ _) (test _) (test _)

theorem forwardRows_length (k : ℕ) (j : Physical k) :
    (forwardRows k j).length ≤ 3^Fintype.card (SeedBit k) := by
  let c := Fintype.card (SeedBit k)
  have hc : 2 ≤ c := by
    unfold c
    simp [SeedBit, Input]
    omega
  have exp : 2*2^c ≤ 3^c := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hc
    rw [hr, pow_add, pow_add]
    calc
      _ = 8 * 2^r := by ring
      _ ≤ 9 * 3^r := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      _ = 3^2 * 3^r := rfl
  have test (i : Rows k) (q : Position k) : (positionTest k i q).length ≤ 2^(sumWeights k).length := by
    unfold positionTest
    split
    · exact ResiduePolynomial.residue_terms _ _ _
    · exact (ResiduePolynomial.residue_terms _ _ _).trans
        (Nat.pow_le_pow_right (by decide) (position_vars k _))
  rcases j with (i|i)|⟨i,q⟩
  · exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.one_le_pow _ _ (by decide)
  · simp only [forwardRows,select,List.length_append,length_mul]
    let m := k+1
    let a := (sumWeights k).length
    have h := mask_length m i.val (Sum.inl : Fin m → SeedBit k)
    have s := Nat.add_le_add (test i q) (test i (A (controlWord m (fun _ => false) false false i.val).1 q))
    have coeffBound : 1+2*m ≤ 2*2^m := by have := Nat.lt_two_pow_self (n := m); omega
    calc
      _ ≤ 2^a + m*(2^a+2^a) := Nat.add_le_add (test i q) (Nat.mul_le_mul h s)
      _ = (1+2*m)*2^a := by ring
      _ ≤ (2*2^m)*2^a := Nat.mul_le_mul_right _ coeffBound
      _ = 2*2^(a+m) := by rw [pow_add]; ring
      _ ≤ 2*2^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (weight_length k))
      _ ≤ _ := exp

/-- Express a negative binary weight modulo a power of two as a sum of
the intervening nonnegative binary weights. -/
def consecutiveWeights {W : Type*} (p : Poly W) (j : ℕ) : ℕ → List (Poly W × ℕ)
  | 0 => []
  | n+1 => (p,j) :: consecutiveWeights p (j+1) n

private theorem consecutive_degree {W : Type*} (p : Poly W) (j n : ℕ)
    (h : degreeLE p (2^j)) :
    ∀ a ∈ consecutiveWeights p j n, degreeLE a.1 (2^a.2) := by
  induction n generalizing j with
  | zero => simp [consecutiveWeights]
  | succ n ih =>
    intro a ha
    simp only [consecutiveWeights, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h
    · exact ih (j+1) (degree_mono h (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) a ha

private theorem consecutive_value {W : Type*} (p : Poly W) (j n : ℕ) (x : W → Bool) :
    (WeightedBit.weight (consecutiveWeights p j n) x : Position k) =
      if eval p x then (2 : Position k)^(j+n) - 2^j else 0 := by
  induction n generalizing j with
  | zero => simp [consecutiveWeights]
  | succ n ih =>
    rw [consecutiveWeights, WeightedBit.weight_cons, Nat.cast_add, ih]
    cases h : eval p x
    · simp
    · simp [pow_succ, Nat.add_comm n 1, Nat.add_assoc]
      ring

def compactFire (k : ℕ) (i : Rows k) : Poly (Compact k) :=
  maskTerms (k+1) i.val Sum.inl

def compactPosition (k : ℕ) (i : Rows k) (j : Fin (k+1)) :
    List (Poly (Compact k) × ℕ) :=
  (lit (.inr (i,j)),j.val) ::
    consecutiveWeights (mul (compactFire k i) (lit (.inr (i,j)))) (j.val+1) (k-j.val)

/-- A reflected position is (q + c(o-2q)): (c) is the mask parity
and (o) is zero for odd masks and two for even masks. -/
noncomputable def reflectedWeights (k : ℕ) (i : Rows k) : List (Poly (Compact k) × ℕ) :=
  (if (controlWord (k+1) (fun _ => false) false false i.val).1
    then [] else [(compactFire k i,1)]) ++
    (Finset.univ : Finset (Fin (k+1))).toList.flatMap (compactPosition k i)

private theorem reflected_degree (k : ℕ) (i : Rows k) :
    ∀ p ∈ reflectedWeights k i, degreeLE p.1 (2^p.2) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · split at hp
    · exact (List.not_mem_nil hp).elim
    · obtain rfl := List.mem_singleton.mp hp
      exact degree_mono (mask_degree _ _ _) (show 1 ≤ 2^1 by decide)
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hj with rfl | hj
    · exact degree_mono (degree_lit _) (Nat.two_pow_pos _)
    · exact consecutive_degree _ _ _ (degree_mono
        (degree_mul (mask_degree _ _ _) (degree_lit _))
        (by rw [pow_succ]; have := Nat.two_pow_pos j.val; omega)) _ hj

private theorem reflected_value (k : ℕ) (x : Fin (k+1) → Bool) (q : Rows k → Position k) (i : Rows k) :
    let s : Compact k → Bool := Sum.elim x (fun ij => binary (k+1) (q ij.1) ij.2)
    (WeightedBit.weight (reflectedWeights k i) s : Position k) = reflection k x i (q i) := by
  let s : Compact k → Bool := Sum.elim x (fun ij => binary (k+1) (q ij.1) ij.2)
  let c := (controlWord (k+1) x false false i.val).2
  let o := (controlWord (k+1) x false false i.val).1
  change (WeightedBit.weight (reflectedWeights k i) s : Position k) = _
  have fire : eval (compactFire k i) s = c := by
    unfold compactFire c
    simpa only [Bool.false_xor, show s ∘ Sum.inl = x from rfl] using
      (control_fire (k+1) i.val Sum.inl s false false).symm
  have orient : (controlWord (k+1) (fun _ => false) false false i.val).1 = o :=
    control_orientation (k+1) i.val (fun _ => false) x false false false
  have zero : (2 : Position k)^(k+1) = 0 := by
    norm_cast
    exact ZMod.natCast_self _
  have oneBit (j : Fin (k+1)) :
      (WeightedBit.weight (compactPosition k i j) s : Position k) =
        (if binary (k+1) (q i) j then 2^j.val else 0) +
        if c && binary (k+1) (q i) j then -2^(j.val+1) else 0 := by
    rw [compactPosition, WeightedBit.weight_cons, Nat.cast_add, consecutive_value, eval_mul,
      fire, eval_lit]
    have h : j.val+1+(k-j.val) = k+1 := by have := j.isLt; omega
    rw [h,zero,zero_sub]
    change ((if binary (k+1) (q i) j then 2^j.val else 0 : ℕ) : Position k) + _ = _
    norm_cast
  have bits : (∑ j : Fin (k+1), if binary (k+1) (q i) j then (2 : Position k)^j.val else 0) =
      q i := by
    calc
      _ = ((∑ j : Fin (k+1), if binary (k+1) (q i) j then 2^j.val else 0 : ℕ) : Position k) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        cases binary (k+1) (q i) j <;> simp
      _ = _ := by rw [binary_value, ZMod.natCast_zmod_val]
  have allBits : (∑ j : Fin (k+1), (WeightedBit.weight (compactPosition k i j) s : Position k)) =
      if c then -(q i) else q i := by
    simp_rw [oneBit]
    cases hc : c
    · simpa using bits
    · simp only [Bool.true_and, Finset.sum_add_distrib, bits, ite_true]
      have neg (j : Fin (k+1)) :
          (if binary (k+1) (q i) j then -(2 : Position k)^(j.val+1) else 0) =
            -2 * (if binary (k+1) (q i) j then 2^j.val else 0) := by
        split <;> simp [pow_succ, mul_comm]
      rw [Finset.sum_congr rfl (fun j _ => neg j), ← Finset.mul_sum, bits]
      ring
  rw [reflectedWeights, WeightedBit.weight_append, WeightedBit.weight_flatMap, Finset.sum_map_toList,
    Nat.cast_add, Nat.cast_sum, allBits, orient]
  change ((WeightedBit.weight (if o then [] else [(compactFire k i,1)]) s : Position k) +
    (if c then -(q i) else q i)) = if c then A o (q i) else q i
  cases ho : o <;> cases hc : c <;> simp [WeightedBit.weight_cons, fire, hc, A, sub_eq_add_neg]

private theorem extract_pos (ps : List (Poly (Compact k) × ℕ)) (j : Fin (k+1))
    (x : Compact k → Bool) :
    eval (WeightedBit.extract ps j.val) x =
      binary (k+1) (WeightedBit.weight ps x : Position k) j := by
  rw [WeightedBit.exact_extract, binary_testBit, ZMod.val_natCast, Nat.testBit_mod_two_pow,
    decide_eq_true j.isLt, Bool.true_and]

noncomputable def eraseRows (k : ℕ) : SeedBit k → Poly (Compact k)
  | .inl j => lit (.inl j)
  | .inr (.inr (i,j)) => WeightedBit.extract (reflectedWeights k i) j.val
  | .inr (.inl ()) => WeightedBit.extract
      ((Finset.univ : Finset (Rows k)).toList.flatMap (reflectedWeights k)) k

theorem eraseRows_inverse (k : ℕ) :
    Function.LeftInverse (CoherentWrite.values (eraseRows k) ∘ CoherentWrite.values (gatherRows k))
      (load k) := by
  intro x
  let zs := positions (pivotMask k) k (x ∘ Sum.inr)
  let q := fun i => reflection k (x ∘ Sum.inl) i (zs i)
  let s : Compact k → Bool := Sum.elim (x ∘ Sum.inl) (fun ij => binary (k+1) (q ij.1) ij.2)
  change CoherentWrite.values (eraseRows k) (CoherentWrite.values (gatherRows k) (physicalWord k _ q)) = x
  rw [gatherRows_exact]
  change CoherentWrite.values (eraseRows k) s = x
  have each (i : Rows k) : (WeightedBit.weight (reflectedWeights k i) s : Position k) = zs i :=
    (reflected_value k (x ∘ Sum.inl) q i).trans (reflect_twice k _ _ _)
  funext w
  rcases w with j | ⟨⟨⟩⟩ | ⟨i,j⟩
  · exact eval_lit _ _
  · change eval (WeightedBit.extract (Finset.univ.toList.flatMap (reflectedWeights k)) k) s = _
    let j : Fin (k+1) := ⟨k,Nat.lt_succ_self k⟩
    change eval (WeightedBit.extract (Finset.univ.toList.flatMap (reflectedWeights k)) j.val) s = _
    rw [extract_pos, WeightedBit.weight_flatMap, Finset.sum_map_toList, Nat.cast_sum]
    simp_rw [each]
    rw [show (∑ i, zs i) = sector k (x (.inr (.inl ()))) from total _ _ _]
    have below : 2^k < 2^(k+1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
    have val : (half k).val = 2^k := by
      rw [show half k = ((2^k : ℕ) : Position k) by push_cast; rfl,
        ZMod.val_natCast, Nat.mod_eq_of_lt below]
    cases x (.inr (.inl ()))
    · simp [sector, binary_testBit]
    · simp [sector, binary_testBit, val, j]
  · change eval (WeightedBit.extract (reflectedWeights k i.val) j.val) s = _
    rw [extract_pos, each]
    simp [zs, positions, i.property, freeRow, Function.comp_apply]

theorem eraseRows_degree (k : ℕ) (i : SeedBit k) : degreeLE (eraseRows k i) (2^k) := by
  rcases i with j | ⟨⟨⟩⟩ | ⟨i,j⟩
  · exact degree_mono (degree_lit _) (Nat.two_pow_pos _)
  · apply WeightedBit.degree_extract
    intro p hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    exact reflected_degree k i p hi
  · exact degree_mono (WeightedBit.degree_extract _ _ (reflected_degree k i.val))
      (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega))

abbrev Work (k : ℕ) := ResourceEncoding.Compressed.Work (forwardRows k) (gatherRows k) (eraseRows k)
abbrev Wires (k : ℕ) := (SeedBit k ⊕ Physical k) ⊕ Work k
noncomputable instance wireEq (k : ℕ) : DecidableEq (Wires k) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (SeedBit k ⊕ Physical k)))
    (ResourceEncoding.Compressed.workEq _ _ _)

noncomputable def prepare (k : ℕ) : Program (Wires k) :=
  ResourceEncoding.Compressed.prepare (forwardRows k) (gatherRows k) (eraseRows k) (.inr (.inl ()))

noncomputable def state (k : ℕ) (v : Physical k → Bool) : ℂ :=
  ∑ s : SeedBit k → Bool, if load k s = v then
    Slots.scale^Fintype.card (SeedBit k) * Slots.phase (s (.inr (.inl ()))) else 0

theorem prepare_exact (k : ℕ) :
    run (prepare k) (cleanInput (cleanInput (A := Physical k) (basis fun _ : SeedBit k => false))) =
      cleanInput (tensor (basis fun _ : SeedBit k => false) (state k)) := by
  have inv : Function.LeftInverse (CoherentWrite.values (eraseRows k) ∘ CoherentWrite.values (gatherRows k))
      (CoherentWrite.values (forwardRows k)) := by
    rw [forwardRows_exact]
    exact eraseRows_inverse k
  rw [prepare, ResourceEncoding.Compressed.prepare_exact _ _ _ _ inv, forwardRows_exact]
  apply congrArg cleanInput
  funext v
  classical
  have key (s : SeedBit k → Bool) :
      v = ResourceEncoding.outputWord (A := SeedBit k) (load k s) ↔
        (v ∘ Sum.inl = fun _ => false) ∧ load k s = v ∘ Sum.inr := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨h,t⟩; funext i; cases i with
      | inl i => exact congrFun h i
      | inr i => exact (congrFun t i).symm
  by_cases z : v ∘ Sum.inl = (fun _ => false)
  · simp [tensor,state,Finset.sum_apply,basis,key,z,mul_ite]
  · simp [tensor,Finset.sum_apply,basis,key,z]

/-- Coefficient on the two equal Choi halves and a reflected one-hot word.
Summation over the binary seed gives the signed catalyst amplitude. -/
theorem coefficient (k : ℕ) (x : Fin (k+1) → Bool) (q : Rows k → Position k) :
    state k (physicalWord k x (fun i => reflection k x i (q i))) =
      Slots.scale^(k+1) * imageState (pivotMask k) k (oneHot k q) := by
  classical
  let split := Equiv.sumArrowEquivProdArrow (Fin (k+1)) (Encoding.Input (pivotMask k) k) Bool
  unfold state
  rw [← Equiv.sum_comp split.symm,Fintype.sum_prod_type]
  have test (u : Fin (k+1) → Bool) (w : Encoding.Input (pivotMask k) k → Bool) :
      load k (split.symm (u,w)) = physicalWord k x (fun i => reflection k x i (q i)) ↔
        u = x ∧ encode (pivotMask k) k w = oneHot k q := by
    constructor
    · intro h
      have hx : u = x := funext fun i => congrFun h (.inl (.inl i))
      subst u
      refine ⟨rfl,congrArg (oneHot k) (funext fun i => (reflect_twice k x i).injective ?_)⟩
      have hot := congrArg (fun v : Physical k → Bool => v ∘ Sum.inr) h
      change oneHot k (fun j => reflection k x j (positions (pivotMask k) k w j)) = oneHot k (fun j => reflection k x j (q j)) at hot
      exact congrFun (oneHot_injective k hot) i
    · rintro ⟨rfl,h⟩
      have hpos := oneHot_injective k h
      change physicalWord k u (fun i => reflection k u i (positions _ k w i)) = _
      rw [hpos]
  simp_rw [test]
  have fac (u : Fin (k+1) → Bool) (w : Encoding.Input (pivotMask k) k → Bool) :
      (split.symm (u,w)) (.inr (.inl ())) = w (.inl ()) := rfl
  simp only [fac,SeedBit,Fintype.card_sum,Fintype.card_fin,pow_add]
  unfold imageState
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl; intro w _
    simp only [true_and,mul_ite,mul_zero,mul_assoc,eq_self,Encoding.Input,Fintype.card_sum,pow_add]
  · intro y _ ne; simp [ne]
  · simp

set_option maxHeartbeats 1000000 in
/-- Contract the output of the native preparation against an arbitrary
physical one-hot readout, at fixed equal Choi labels. The two normalization
factors come from the Choi controls and the independent binary catalyst seed. -/
theorem contract (x : Bool) (xs : List Bool)
    (bell : Rows xs.length → Position xs.length → ℂ) :
    let bits := x :: xs
    ∑ q : Rows xs.length → Position xs.length, (∏ i, bell i (q i)) *
      state xs.length (physicalWord xs.length bits.get q) =
      (Slots.scale^(xs.length+1)*Slots.scale^Fintype.card (Encoding.Input (pivotMask xs.length) xs.length)) *
        contractedSite bits xs.length bell := by
  intro bits
  let t := fun (q : Rows xs.length → Position xs.length) i => reflection xs.length bits.get i (q i)
  have ht : Function.Involutive t := by intro q; funext i; exact reflect_twice _ _ i _
  rw [← Equiv.sum_comp (ht.toPerm t) (fun q => (∏ i, bell i (q i)) *
    state xs.length (physicalWord xs.length bits.get q))]
  rw [contractedSite,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  change (∏ i, bell i (t q i)) * state xs.length (physicalWord xs.length bits.get (t q)) = _
  rw [coefficient xs.length bits.get q,imageState_oneHot]
  have ref (i : Rows xs.length) :
      t q i = (let (positive,fire) := controls bits false false i.val
               if fire then A positive (q i) else q i) := by
    unfold t reflection
    exact congrArg (fun pf : Bool × Bool => if pf.2 then A pf.1 (q i) else q i) (control_eq bits false false i.val)
  let scale := Slots.scale^(xs.length+1)
  let seedScale := Slots.scale^Fintype.card (Encoding.Input (pivotMask xs.length) xs.length)
  let amp : ℂ := Catalyst.amplitude (Encoding.half xs.length) (∑ i, q i)
  let graph := ∏ i, bell i (t q i)
  change graph * (scale * (seedScale * amp)) = (scale * seedScale) * (_ * amp)
  have graph_eq : graph = ∏ i : Rows xs.length, (let (positive,fire) := controls bits false false i.val
      bell i (if fire then A positive (q i) else q i)) := by
    apply Finset.prod_congr rfl; intro i _
    dsimp only [graph]; rw [ref]
  exact (show graph * (scale * (seedScale * amp)) = (scale * seedScale) * (graph * amp) by ring).trans
    (congrArg (fun g : ℂ => (scale * seedScale) * (g * amp)) graph_eq)

noncomputable def eraseTerms (k : ℕ) :=
  (Finset.univ : Finset (SeedBit k)).sup fun j => (eraseRows k j).length

/-- The bound counts the one-hot register, the compressed readback register,
and the separate workspaces for writing, gathering, and erasing. -/
theorem costs (k : ℕ) :
    let a := Fintype.card (SeedBit k)
    let b := Fintype.card (Physical k)
    let c := Fintype.card (Compact k)
    Fintype.card (Wires k) ≤ a + b + c +
      b*3^a*(2*(a+1)+1) + c*b*5 + a*eraseTerms k*(2*(2^k+1)+1) := by
  have p := ResourceEncoding.Compressed.scratch_bound (forwardRows k) _ _ (forwardRows_degree k) (forwardRows_length k)
  have g := ResourceEncoding.Compressed.scratch_bound (gatherRows k) 1 _ (gatherRows_degree k) (gatherRows_length k)
  have e := ResourceEncoding.Compressed.scratch_bound (eraseRows k) _ _ (eraseRows_degree k)
    (fun j => Finset.le_sup (f := fun j => (eraseRows k j).length) (Finset.mem_univ j))
  simp only [Wires, Work, ResourceEncoding.Compressed.Work, ResourceEncoding.Compressed.DecodeWork,
    Fintype.card_sum, eraseTerms] at p g e ⊢
  omega

/-- The erase polynomial extracts one bit from the sum of reflected
positions. The forward and inverse loaders use the same depth. -/
theorem costs_tree (k : ℕ) :
    depth (prepare k) ≤ 17 + (20 * (Nat.clog 2 (Fintype.card (SeedBit k)+1)-1) + 7) +
      (20 * (Nat.clog 2 (2^k+1)-1) + 7) := by
  have hP := CoherentWrite.depth_tree (forwardRows k) _ (forwardRows_degree k)
  have hG := CoherentWrite.depth_linear (gatherRows k) (gatherRows_degree k)
  have hD := CoherentWrite.depth_tree (eraseRows k) _ (eraseRows_degree k)
  rw [prepare,ResourceEncoding.Compressed.prepare_depth]
  omega

private theorem seed_size (k : ℕ) (hk : k < 12) :
    Fintype.card (SeedBit k) ≤ (k+1) + (1 + 4096*12) := by
  have rows : Fintype.card (Rows k) ≤ 2^(k+1) :=
    (Fintype.card_subtype_le _).trans_eq (mask_card (k+1))
  have wide : Fintype.card (Rows k) ≤ 4096 :=
    rows.trans (Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 12))
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul
    ((Fintype.card_subtype_le _).trans wide) (by omega : k+1 ≤ 12)) _) _

/-- All registers of a site of arity at most twelve fit in twenty-five address bits. -/
theorem register_size (k : ℕ) (hk : k < 12) :
    Fintype.card (SeedBit k) + Fintype.card (Physical k) + 1 ≤ 2^25 := by
  have rows : Fintype.card (Rows k) ≤ 2^(k+1) :=
    (Fintype.card_subtype_le _).trans_eq (mask_card (k+1))
  have power : 2^(k+1) ≤ 4096 := Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 12)
  have wide : Fintype.card (Rows k) ≤ 4096 := rows.trans power
  have seeds := seed_size k hk
  have physical : Fintype.card (Physical k) ≤ (k+1) + (k+1) + 4096*4096 := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    exact Nat.add_le_add_left (Nat.mul_le_mul wide power) _
  omega

/-- The shared preparation and cleanup budget at arity at most twelve. -/
def siteDepthLimit : ℕ := 471

/-- The explicit depth of every native sign resource used at arity at most twelve. -/
theorem depth_small (k : ℕ) (hk : k < 12) : depth (prepare k) ≤ siteDepthLimit := by
  have forward := CoherentWrite.depth_tree (forwardRows k) 4095 (forwardRows_degree_small k hk)
  have gather := CoherentWrite.depth_linear (gatherRows k) (gatherRows_degree k)
  have erase := CoherentWrite.depth_tree (eraseRows k) _ (eraseRows_degree k)
  have log : Nat.clog 2 (4095+1) ≤ 12 := Nat.clog_le_of_le_pow (by decide)
  have compact : Nat.clog 2 (2^k+1) ≤ 12 := Nat.clog_le_of_le_pow (by
    have small : 2^k ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
    omega)
  rw [prepare,ResourceEncoding.Compressed.prepare_depth]
  unfold siteDepthLimit
  omega

/-- Return a prepared sign resource to zero on the same physical register. -/
noncomputable def unprepare (k : ℕ) : Program (Wires k) :=
  ResourceEncoding.Compressed.unprepare (forwardRows k) (gatherRows k) (eraseRows k) (.inr (.inl ()))

theorem unprepare_exact (k : ℕ) (φ : Ket (SeedBit k ⊕ Physical k)) :
    run (unprepare k) (run (prepare k) (cleanInput φ)) = cleanInput φ :=
  ResourceEncoding.Compressed.unprepare_exact _ _ _ _ φ

theorem unprepare_small (k : ℕ) (hk : k < 12) : depth (unprepare k) ≤ siteDepthLimit := by
  rw [unprepare,ResourceEncoding.Compressed.unprepare_depth, ← prepare]
  exact depth_small k hk

end DepthReduction.Catalyst.SignResource
