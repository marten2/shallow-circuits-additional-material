module

public import DepthReduction.Efficient.CodedSupport

/-! # From physical reflections to the alternating phase sum

Complement the bits of a word when its Bell control fires. Restoring the
physical orientation converts the reflection's remaining offset into one
for every firing subset, independent of its sign.
-/

@[expose] public section
namespace DepthReduction.Efficient.Factory

open Bank Catalyst SiteCompiler

theorem positions_toMask (k : ℕ) (s : Fin k → Bool) :
    maskPositions k (toMask k s) = (List.finRange k).filter s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ]
    simp only [toMask,maskPositions,List.filter_cons,List.filter_map]
    rw [ih (s ∘ Fin.succ)]

theorem oddMask_card (k : ℕ) (s : Fin k → Bool) :
    oddMask k s = decide ((Finset.univ.filter (fun i => s i = true)).card % 2 = 1) := by
  have h (k : ℕ) (s : Fin k → Bool) :
      oddMask k s = decide (((List.finRange k).filter s).length % 2 = 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [odd_step, ih, List.finRange_succ, List.filter_cons, List.filter_map]
      cases s 0 <;> simp only [Bool.false_eq_true,ite_false,ite_true,
        List.length_cons,List.length_map,Bool.false_xor,Bool.true_xor]
      have hm := Nat.mod_lt (((List.finRange k).filter (s ∘ Fin.succ)).length) (by decide : 0 < 2)
      rw [← decide_not]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  rw [h]
  let a := (List.finRange k).filter s
  have eq : a.toFinset = Finset.univ.filter (fun i => s i = true) := by
    ext i
    simp [a]
  rw [← eq,List.toFinset_card_of_nodup]
  exact (List.nodup_finRange k).filter _

/-- Bitwise complement on exactly the rows whose subset parity fires. -/
def xorPlanes (k : ℕ) (x : Fin k → Bool) (a : (Fin k → Bool) → BitVec k) :
    (Fin k → Bool) → BitVec k :=
  fun s => if fires k x s then ~~~(a s) else a s

theorem xorPlanes_bit {k j : ℕ} (hj : j < k) (x : Fin k → Bool)
    (a : (Fin k → Bool) → BitVec k) (s : Fin k → Bool) :
    (xorPlanes k x a s).getLsbD j = xor ((a s).getLsbD j) (fires k x s) := by
  cases h : fires k x s <;> simp [xorPlanes,h,hj]

theorem xorPlanes_code {k p : ℕ} (x : Fin k → Bool) (a : (Fin k → Bool) → BitVec k)
    (ha : WordCode p a) : WordCode p (xorPlanes k x a) := by
  refine ⟨by simp [xorPlanes,(fires_plane k x).empty,ha.1],?_⟩
  intro j hj
  by_cases hk : j < k
  · simp only [xorPlanes_bit hk]
    exact (ha.2 j hj).xor ((fires_plane k x).mono (Nat.two_pow_pos j))
  · simpa [BitVec.getLsbD_of_ge _ _ (by omega : k ≤ j)] using Plane.zero (α := Fin k) (2^j)

private theorem bitsEquiv_not (k : ℕ) (z : ZMod (2^k)) :
    (bitsEquiv k).symm (~~~bitsEquiv k z) = -z - 1 := by
  apply (bitsEquiv k).injective
  rw [(bitsEquiv k).apply_symm_apply,map_sub,map_neg,map_one]
  have eq := BitVec.neg_eq_not_add (bitsEquiv k z)
  rw [eq]
  simp

/-- Individual physical labels split into an oriented XOR word and the
unweighted Bell firing bit. -/
theorem reflected_word (k : ℕ) (x : Fin k → Bool) (r : LiveMask k → ZMod (2^k)) (s : Fin k → Bool) :
    wordAt k (reflectTuple k x r) s =
      orient k s ((bitsEquiv k).symm (xorPlanes k x (oriented k r) s)) +
        (if fires k x s then 1 else 0) := by
  by_cases live : maskPositions k (toMask k s) ≠ []
  · simp only [wordAt,dite_eq_left live,reflectTuple,controls_oriented,Bool.false_xor,
      xorPlanes,oriented]
    cases hf : fires k x s
    · simpa only [hf,Bool.false_eq_true,ite_false,dite_eq_left live,(bitsEquiv k).symm_apply_apply,
        add_zero] using (orient_twice k s (r ⟨toMask k s,live⟩)).symm
    · simp only [ite_true,bitsEquiv_not]
      cases ho : oddMask k s <;> simp [orient,ho,Catalyst.A]; ring
  · have e : s = fun _ => false := (positions_nil_iff k s).mp (not_ne_iff.mp live)
    subst s
    simp only [wordAt,toMask_empty,positions_empty,ne_self_iff_false,dite_false,
      xorPlanes,(fires_plane k x).empty,Bool.false_eq_true,ite_false,oriented_empty,add_zero]
    change 0 = orient k (fun _ => false) ((bitsEquiv k).symm (0 : BitVec k))
    rw [map_zero]
    simp [orient]

/-- Summing the zero extension is exactly the sum over physical registers. -/
theorem sum_wordAt (k : ℕ) (r : LiveMask k → ZMod (2^k)) :
    ∑ s, wordAt k r s = ∑ i, r i := by
  let e : BitMask k ≃ (Fin k → Bool) := ⟨maskBits k,toMask k,toMask_maskBits k,maskBits_toMask k⟩
  rw [← e.sum_comp (wordAt k r)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun m => maskPositions k m ≠ [])]
  have yes (i : LiveMask k) : wordAt k r (e i.val) = r i := by
    simp [e,wordAt,toMask_maskBits,i.property]
  have no (i : {i : BitMask k // ¬maskPositions k i ≠ []}) : wordAt k r (e i.val) = 0 := by
    simp [e,wordAt,toMask_maskBits,i.property]
  simp [yes,no]

private theorem sum_fires_succ (k : ℕ) (x : Fin (k+1) → Bool) :
    (∑ s : Fin (k+1) → Bool, if fires (k+1) x s then (1 : ℕ) else 0) =
      if x 0 then 2^k else 2 * (∑ s : Fin k → Bool,
        if fires k (x ∘ Fin.succ) s then 1 else 0) := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k+1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have eq (b : Bool) (s : Fin k → Bool) :
      fires (k+1) x (e (b,s)) = xor (x 0 && b) (fires k (x ∘ Fin.succ) s) := by
    rw [fires_step]
    rfl
  simp only [eq,Bool.and_true,Bool.and_false,Bool.false_xor]
  cases x 0
  · simp [Nat.two_mul]
  · simp only [Bool.true_xor,ite_true]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin k → Bool, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro s _
        cases fires k (x ∘ Fin.succ) s <;> decide
      _ = _ := by simp

/-- An active parity fires on exactly half of the masks. -/
theorem sum_fires (k : ℕ) (x : Fin k → Bool) :
    (∑ s : Fin k → Bool, if fires k x s then (1 : ℕ) else 0) =
      if x = (fun _ => false) then 0 else 2^(k-1) := by
  induction k with
  | zero =>
    have e : x = fun _ => false := Subsingleton.elim _ _
    simp [e,fires,maskPositions,Junction.parity]
  | succ k ih =>
    rw [sum_fires_succ,ih]
    have eq : x = (fun _ => false) ↔ x 0 = false ∧ x ∘ Fin.succ = (fun _ => false) := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨a,b⟩
        funext i; refine Fin.cases a (fun j => congrFun b j) i
    simp only [eq,Nat.add_sub_cancel]
    cases x 0 <;> simp
    by_cases e : x ∘ Fin.succ = (fun _ => false)
    · simp [e]
    · have hk : 0 < k := by
        by_contra hn
        have z : k = 0 := by omega
        subst k
        exact e (Subsingleton.elim _ _)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [e,pow_succ']

/-- The reflected physical total is the oriented XOR sum plus a single
half-turn when the Bell word is nonzero. -/
theorem reflected_total (k : ℕ) (x : Fin k → Bool) (r : LiveMask k → ZMod (2^k)) :
    (∑ i, reflectTuple k x r i) =
      (∑ s, orient k s ((bitsEquiv k).symm (xorPlanes k x (oriented k r) s))) +
        (if x = (fun _ => false) then 0 else (2^(k-1) : ℕ)) := by
  rw [← sum_wordAt]
  simp_rw [reflected_word]
  rw [Finset.sum_add_distrib]
  congr 1
  simpa only [Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero] using
    congrArg (fun n : ℕ => (n : ZMod (2^k))) (sum_fires k x)

/-- The extra half-turn contributes only the sign of the Bell word's OR. -/
theorem reflected_phase (k : ℕ) (lo : 3 ≤ k)
    (x : Fin k → Bool) (r : LiveMask k → ZMod (2^k)) :
    totalPhase k (∑ i, reflectTuple k x r i) =
      (if x = (fun _ => false) then 1 else -1) *
        totalPhase k (∑ s, orient k s ((bitsEquiv k).symm (xorPlanes k x (oriented k r) s))) := by
  rw [reflected_total]
  by_cases h : x = (fun _ => false)
  · simp [h]
  · simpa only [h,ite_false,neg_one_mul] using totalPhase_half k lo
      (∑ s, orient k s ((bitsEquiv k).symm (xorPlanes k x (oriented k r) s)))

end DepthReduction.Efficient.Factory
