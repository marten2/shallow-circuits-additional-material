module

public import DepthReduction.Exact.ArithmeticBank

/-! # Exact parallel interval comparison on dual-rail address bits -/

@[expose] public section

namespace DepthReduction.Exact.SmallRegister.IntervalFlags

open Circuit

abbrev Literal (n : ℕ) := Fin n × Bool

def literalValues {n : ℕ} (x : Fin n → Bool) : Literal n → Bool :=
  fun i => decide (x i.1 = i.2)

/-- Least significant address bit first. -/
def addressValue : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, x => 2*addressValue n (fun i => x i.succ)+(x 0).toNat

def addressWord : (n : ℕ) → ℕ → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n+1, a => Fin.cons (decide (a%2 = 1)) (addressWord n (a/2))

theorem addressValue_lt (n : ℕ) (x : Fin n → Bool) : addressValue n x < 2^n := by
  induction n with
  | zero => simp [addressValue]
  | succ n ih =>
    rw [addressValue,pow_succ]
    have a := ih (fun i => x i.succ)
    have b : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
    omega

theorem addressValue_word (n a : ℕ) (bound : a < 2^n) :
    addressValue n (addressWord n a) = a := by
  induction n generalizing a with
  | zero => simp [addressValue] at *; omega
  | succ n ih =>
    have h : a/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using bound)
    simp only [addressValue,addressWord,Fin.cons_zero,Fin.cons_succ,ih _ h]
    have mod := Nat.mod_add_div a 2
    have rem := Nat.mod_lt a (by decide : 0 < 2)
    by_cases odd : a%2 = 1 <;> simp [odd] <;> omega

theorem addressWord_value (n : ℕ) (x : Fin n → Bool) :
    addressWord n (addressValue n x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have b : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
    have half : addressValue (n+1) x / 2 = addressValue n (fun i => x i.succ) := by
      rw [addressValue]
      omega
    have low : addressValue (n+1) x % 2 = (x 0).toNat := by
      rw [addressValue]
      omega
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [addressWord,low,show ((x 0).toNat = 1) ↔ x 0 = true by cases x 0 <;> simp]
    · simp [addressWord,half,ih]

/-- The arithmetic decoding used by the comparison bank is a
bijection onto the full dyadic address space. -/
def addressEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) where
  toFun x := ⟨addressValue n x,addressValue_lt n x⟩
  invFun a := addressWord n a
  left_inv := addressWord_value n
  right_inv a := Fin.ext (addressValue_word n a a.isLt)


def liftLiteral {n : ℕ} (i : Literal n) : Literal (n+1) := (i.1.succ,i.2)

def liftPoly {n : ℕ} (p : Bank.Poly (Literal n)) : Bank.Poly (Literal (n+1)) :=
  p.map (List.map liftLiteral)

private theorem eval_lift {n : ℕ} (p : Bank.Poly (Literal n)) (x : Fin (n+1) → Bool) :
    Bank.eval (liftPoly p) (literalValues x) =
      Bank.eval p (literalValues fun i => x i.succ) := by
  induction p with
  | nil => rfl
  | cons row p ih =>
    change xor ((row.map liftLiteral).all (literalValues x))
      (Bank.eval (liftPoly p) (literalValues x)) = _
    rw [ih,List.all_map]
    rfl

/-- Equality against a fixed natural number takes at most one term. -/
def eqPoly : (n : ℕ) → ℕ → Bank.Poly (Literal n)
  | 0, a => if a = 0 then [[]] else []
  | n+1, a => Bank.mul (Bank.lit (0, decide (a%2 = 1))) (liftPoly (eqPoly n (a/2)))

/-- Unsigned comparison against a fixed endpoint. The odd-endpoint
case has two disjoint branches, so their Boolean OR is an XOR. -/
def ltPoly : (n : ℕ) → ℕ → Bank.Poly (Literal n)
  | 0, a => if 0 < a then [[]] else []
  | n+1, a => liftPoly (ltPoly n (a/2)) ++
      (if a%2 = 1 then Bank.mul (Bank.lit (0,false)) (liftPoly (eqPoly n (a/2))) else [])

theorem eqPoly_eval (n a : ℕ) (x : Fin n → Bool) :
    Bank.eval (eqPoly n a) (literalValues x) = decide (addressValue n x = a) := by
  induction n generalizing a with
  | zero => by_cases h : a = 0 <;> simp [eqPoly,addressValue,Bank.eval,h,eq_comm]
  | succ n ih =>
    simp only [eqPoly,Bank.eval_mul,Bank.eval_lit,eval_lift,ih,literalValues,addressValue]
    have h := Nat.mod_add_div a 2
    have r := Nat.mod_lt a (by decide : 0 < 2)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    by_cases hz : x 0 = false
    · simp [hz]
      omega
    · have ht : x 0 = true := Bool.eq_true_of_not_eq_false hz
      simp [ht]
      omega

theorem ltPoly_eval (n a : ℕ) (x : Fin n → Bool) :
    Bank.eval (ltPoly n a) (literalValues x) = decide (addressValue n x < a) := by
  induction n generalizing a with
  | zero => by_cases h : 0 < a <;> simp [ltPoly,addressValue,Bank.eval,h]
  | succ n ih =>
    simp only [ltPoly,Bank.eval_add,eval_lift,ih,addressValue]
    have h := Nat.mod_add_div a 2
    have r := Nat.mod_lt a (by decide : 0 < 2)
    by_cases odd : a%2 = 1
    · simp only [odd,if_true,Bank.eval_mul,Bank.eval_lit,eval_lift,eqPoly_eval,literalValues]
      have test :
          (2*addressValue n (fun i => x i.succ)+(x 0).toNat < a) ↔
            addressValue n (fun i => x i.succ) < a/2 ∨
              (x 0 = false ∧ addressValue n (fun i => x i.succ) = a/2) := by
        by_cases hz : x 0 = false
        · simp [hz]
          omega
        · have ht : x 0 = true := Bool.eq_true_of_not_eq_false hz
          simp [ht]
          omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,test]
      by_cases hl : addressValue n (fun i => x i.succ) < a/2
      · have he : ¬ addressValue n (fun i => x i.succ) = a/2 := by omega
        simp [hl,he]
      · simp [hl]
    · simp only [odd,ite_false,Bank.eval,List.foldr_nil,Bool.xor_false]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      by_cases hz : x 0 = false
      · simp [hz]
        omega
      · have ht : x 0 = true := Bool.eq_true_of_not_eq_false hz
        simp [ht]
        omega

/-- XOR of the two lower-than tests is the interval predicate for
ordered endpoints, with no quadratic product of the comparison banks. -/
def intervalPoly (n lo hi : ℕ) : Bank.Poly (Literal n) :=
  ltPoly n lo ++ ltPoly n hi

theorem intervalPoly_eval (n lo hi : ℕ) (order : lo ≤ hi) (x : Fin n → Bool) :
    Bank.eval (intervalPoly n lo hi) (literalValues x) =
      decide (lo ≤ addressValue n x ∧ addressValue n x < hi) := by
  unfold intervalPoly
  rw [Bank.eval_add,ltPoly_eval,ltPoly_eval]
  by_cases a : addressValue n x < lo <;> by_cases b : addressValue n x < hi <;>
    simp [a,b] <;> omega

private theorem lift_degree {n : ℕ} {p : Bank.Poly (Literal n)} {d : ℕ}
    (h : Bank.degreeLE p d) : Bank.degreeLE (liftPoly p) d := by
  intro l hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  simpa only [List.length_map] using h t ht

private theorem lit_degree {n : ℕ} (v : Literal n) : Bank.degreeLE (Bank.lit v) 1 := by
  simp [Bank.degreeLE,Bank.lit]

theorem eqPoly_bounds (n a : ℕ) :
    Bank.degreeLE (eqPoly n a) n ∧ (eqPoly n a).length ≤ 1 := by
  induction n generalizing a with
  | zero => unfold eqPoly; split_ifs <;> simp [Bank.degreeLE]
  | succ n ih =>
    obtain ⟨degree,count⟩ := ih (a/2)
    refine ⟨?_,?_⟩
    · exact Bank.degree_mono (Bank.degree_mul (lit_degree _) (lift_degree degree)) (by omega)
    · simpa [eqPoly,Bank.mul,Bank.lit,liftPoly] using count

theorem ltPoly_bounds (n a : ℕ) :
    Bank.degreeLE (ltPoly n a) n ∧ (ltPoly n a).length ≤ n+1 := by
  induction n generalizing a with
  | zero => unfold ltPoly; split_ifs <;> simp [Bank.degreeLE]
  | succ n ih =>
    obtain ⟨degree,count⟩ := ih (a/2)
    obtain ⟨ed,ec⟩ := eqPoly_bounds n (a/2)
    unfold ltPoly
    split_ifs
    · refine ⟨Bank.degree_add (Bank.degree_mono (lift_degree degree) (by omega))
        (Bank.degree_mono (Bank.degree_mul (lit_degree _) (lift_degree ed)) (by omega)),?_⟩
      simp only [List.length_append,liftPoly,List.length_map,Bank.mul,Bank.lit,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      omega
    · exact ⟨Bank.degree_add (Bank.degree_mono (lift_degree degree) (by omega)) (by simp [Bank.degreeLE]),
        by simpa [liftPoly] using (count.trans (Nat.le_succ _))⟩

theorem intervalPoly_bounds (n lo hi : ℕ) :
    Bank.degreeLE (intervalPoly n lo hi) n ∧ (intervalPoly n lo hi).length ≤ 2*(n+1) := by
  obtain ⟨a,al⟩ := ltPoly_bounds n lo
  obtain ⟨b,bl⟩ := ltPoly_bounds n hi
  refine ⟨Bank.degree_add a b,?_⟩
  unfold intervalPoly
  rw [List.length_append]
  omega

/-- Compute all comparison flags in parallel on a dual-rail address.
The targets can contain arbitrary amplitudes and the arithmetic work
returns exactly to zero, with phase one. -/
theorem native_interval_flags :
    ∃ C E : ℕ, ∀ {B : Type} [Fintype B] [DecidableEq B] (n : ℕ) (lo hi : B → ℕ),
      let ps := fun b => intervalPoly n (lo b) (hi b)
      ∃ (R : Paper.Composition.Register) (q : Program ((Literal n ⊕ B) ⊕ R.Wire)),
        depth q ≤ 70*Manuscript.depthBound+246 ∧
        Fintype.card ((Literal n ⊕ B) ⊕ R.Wire) ≤ Fintype.card (Literal n ⊕ B) +
          (Fintype.card B*(2*(n+1)))*(C*(n+6)^E) ∧
        (∀ ψ, run q (cleanInput ψ) =
          cleanInput (ψ ∘ CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls)) ∧
        ∀ x b, lo b ≤ hi b →
          CoherentWrite.values ps (literalValues x) b =
            decide (lo b ≤ addressValue n x ∧ addressValue n x < hi b) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨C,E,?_⟩
  intro B _ _ n lo hi ps
  obtain ⟨R,q,d,w,h⟩ := H ps n (fun b => (intervalPoly_bounds n (lo b) (hi b)).1)
  have terms (bs : List B) : (CoherentWrite.polynomial ps bs).length ≤ bs.length*(2*(n+1)) := by
    induction bs with
    | nil => simp [CoherentWrite.polynomial,Bank.sum]
    | cons b bs ih =>
      change (CoherentWrite.row (ps b) b ++ CoherentWrite.polynomial ps bs).length ≤ _
      simp only [List.length_append,CoherentWrite.row,List.length_map,List.length_cons]
      rw [Nat.succ_mul,Nat.add_comm (bs.length*(2*(n+1)))]
      exact Nat.add_le_add (intervalPoly_bounds n (lo b) (hi b)).2 ih
  have total := terms (CoherentWrite.controls (B := B))
  simp [CoherentWrite.controls] at total
  refine ⟨R,q,d,w.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ total) _),h,?_⟩
  exact fun x b order => intervalPoly_eval n (lo b) (hi b) order x


/-- Clean complementary address rails, as used by the comparison bank.
The program acts by an XOR write, so applying it a second time erases
the prepared rails with the same phase-one semantics. -/
theorem native_address_rails :
    ∃ C : ℕ, ∀ n : ℕ,
      ∃ (R : Paper.Composition.Register) (q : Program ((Fin n ⊕ Fin n) ⊕ R.Wire)),
        depth q ≤ 70*Manuscript.depthBound+246 ∧
        Fintype.card ((Fin n ⊕ Fin n) ⊕ R.Wire) ≤ C*n ∧
        ∀ ψ : Ket (Fin n ⊕ Fin n), run q (cleanInput ψ) =
          cleanInput (fun x => ψ (Sum.elim (x ∘ Sum.inl)
            (fun i => xor (x (.inr i)) (!(x (.inl i)))))) := by
  obtain ⟨C,E,H⟩ := ArithmeticBank.xor_write
  refine ⟨2+2*(C*7^E),fun n => ?_⟩
  let ps : Fin n → Bank.Poly (Fin n) := fun i => [[],[i]]
  obtain ⟨R,q,d,w,h⟩ := H ps 1 (by intro i; simp [ps,Bank.degreeLE])
  have terms (bs : List (Fin n)) :
      (CoherentWrite.polynomial ps bs).length = bs.length*2 := by
    induction bs with
    | nil => simp [CoherentWrite.polynomial,Bank.sum]
    | cons b bs ih =>
      change (CoherentWrite.row (ps b) b ++ CoherentWrite.polynomial ps bs).length = _
      rw [List.length_append,ih]
      change 2+bs.length*2 = (bs.length+1)*2
      omega
  have count : (CoherentWrite.polynomial ps (CoherentWrite.controls (B := Fin n))).length = n*2 := by
    simpa only [CoherentWrite.controls,Finset.length_toList,Finset.card_univ,Fintype.card_fin] using
      terms (CoherentWrite.controls (B := Fin n))
  rw [count] at w
  refine ⟨R,q,d,w.trans (by simp only [Fintype.card_sum,Fintype.card_fin]; ring_nf; omega),?_⟩
  intro ψ
  rw [h]
  congr 1
  funext x
  apply congrArg ψ
  funext j
  rcases j with i | i
  · rfl
  · simp [CoherentWrite.move, CoherentWrite.controls, CoherentWrite.values, ps, Bank.eval]


end DepthReduction.Exact.SmallRegister.IntervalFlags
