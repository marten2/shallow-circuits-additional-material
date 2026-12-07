module

public import DepthReduction.Uniform.ShorIntervalIncidence
public import DepthReduction.Exact.WeightProbe

/-! # From literal rows to the exact final correction flags -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open ShorUniform
open DepthReduction.Exact.DyadicCatalysis DepthReduction.Exact.ShorModExp
open DepthReduction.Exact

/-- The single per-row predicate needed between the emitted scatter
and the interval-flag parity clocks. -/
def loadedClauseFlag (src : Source) (x : Fin src.paddedWidth → Bool)
    (k : Fin (src.paddedWidth+1)) (p : Fin src.paddedWidth) : Bool :=
  decide (WeightProbe.weight (fun j => loadedLiteral src x (literalSlot src.paddedWidth k p j)) =
    src.paddedWidth+1)

private theorem weight_full {w : ℕ} (x : Fin w → Bool) :
    WeightProbe.weight x = w ↔ ∀ i, x i = true := by
  constructor
  · intro full j
    by_contra fail
    have zero : x j = false := Bool.eq_false_of_not_eq_true fail
    have smaller : WeightProbe.weight x < ∑ _ : Fin w, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro i _
        cases x i <;> decide
      · exact ⟨j,Finset.mem_univ j,by simp [zero]⟩
    simp [full] at smaller
  · intro all
    simp [WeightProbe.weight,all]

theorem loadedClauseFlag_eval (src : Source) (x : Fin src.paddedWidth → Bool)
    (k : Fin (src.paddedWidth+1)) (p : Fin src.paddedWidth) :
    loadedClauseFlag src x k p =
      decide (Clause (k.val*src.modulus.toNat) src.paddedWidth
        ⟨p.val,p.isLt.trans (Nat.lt_succ_self _)⟩ x) := by
  unfold loadedClauseFlag
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,weight_full,loadedLiteral_all_iff]

theorem paddedEndpoint_lt (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (k : Fin (src.paddedWidth+1)) : k.val*src.modulus.toNat < 2^src.paddedWidth := by
  let n := src.residueWidth
  let L := src.tape.length
  have nL : n ≤ L := by dsimp [n,L]; rw [src.tape_length]; omega
  have kb := k.isLt
  change k.val < n+1+L+1 at kb
  have size : k.val < 2^(L+1) := by
    rw [pow_succ]
    have pow : L < 2^L := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ k.val*2^n := Nat.mul_le_mul_left _ valid.2.1
    _ < 2^(L+1)*2^n := Nat.mul_lt_mul_of_pos_right size (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; unfold Source.paddedWidth n L; omega

theorem loadedComparison (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.paddedWidth → Bool) (k : Fin (src.paddedWidth+1)) :
    Nat.bodd (∑ p : Fin src.paddedWidth, (loadedClauseFlag src x k p).toNat) =
      decide ((wordValue x).toNat < k.val*src.modulus.toNat) := by
  let e := k.val*src.modulus.toNat
  let w := src.paddedWidth
  have bound : e < 2^w := paddedEndpoint_lt src a valid k
  have clause (p : Fin w) :
      loadedClauseFlag src x k p = true ↔ PivotTest (wordValue x).toNat e p.val := by
    rw [loadedClauseFlag_eval,decide_eq_true_eq,clause_iff_pivot _ _ bound.le]
  by_cases small : (wordValue x).toNat < e
  · obtain ⟨p,active⟩ := (lt_iff_pivot (wordValue x).toNat e w bound.le).mp small
    have narrow : p.val < w := by
      by_contra! high
      have z : e.testBit p.val = false :=
        Nat.testBit_eq_false_of_lt (bound.trans_le (Nat.pow_le_pow_right (by decide) high))
      exact Bool.false_ne_true (z.symm.trans active.2.1)
    let i : Fin w := ⟨p.val,narrow⟩
    have bit : loadedClauseFlag src x k i = true := (clause i).mpr active
    rw [show decide ((wordValue x).toNat < k.val*src.modulus.toNat) = true from decide_eq_true small,
      Finset.sum_eq_single i]
    · simp [bit]
    · intro j _ ne
      have off : loadedClauseFlag src x k j ≠ true := fun h =>
        ne (Fin.ext (pivot_unique ((clause j).mp h) active))
      simp [Bool.eq_false_of_not_eq_true off]
    · simp
  · have off (p : Fin w) : loadedClauseFlag src x k p = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      have act := (clause p).mp h
      exact small (Nat.lt_of_testBit p.val act.1 act.2.1 act.2.2)
    change Nat.bodd (∑ p : Fin w, (loadedClauseFlag src x k p).toNat) =
      decide ((wordValue x).toNat < e)
    simp [off,small]

def intervalFlag (src : Source) (x : Fin src.paddedWidth → Bool) (k : Fin src.paddedWidth) : Bool :=
  Nat.bodd (∑ p : Fin src.paddedWidth,
    ((loadedClauseFlag src x ⟨k.val,k.isLt.trans (Nat.lt_succ_self _)⟩ p).toNat +
      (loadedClauseFlag src x ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ p).toNat))

theorem intervalFlag_eval (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin src.paddedWidth → Bool) (k : Fin src.paddedWidth) :
    intervalFlag src x k =
      decide (k.val*src.modulus.toNat ≤ (wordValue x).toNat ∧
        (wordValue x).toNat < (k.val+1)*src.modulus.toNat) := by
  rw [intervalFlag,Finset.sum_add_distrib,Nat.bodd_add,loadedComparison src a valid,
    loadedComparison src a valid]
  change xor (decide ((wordValue x).toNat < k.val*src.modulus.toNat))
      (decide ((wordValue x).toNat < (k.val+1)*src.modulus.toNat)) =
    decide (k.val*src.modulus.toNat ≤ (wordValue x).toNat ∧
      (wordValue x).toNat < (k.val+1)*src.modulus.toNat)
  have mono : k.val*src.modulus.toNat ≤ (k.val+1)*src.modulus.toNat :=
    Nat.mul_le_mul_right src.modulus.toNat (Nat.le_succ k.val)
  by_cases first : (wordValue x).toNat < k.val*src.modulus.toNat <;>
    by_cases next : (wordValue x).toNat < (k.val+1)*src.modulus.toNat <;>
    simp [first,next,show k.val*src.modulus.toNat ≤ (wordValue x).toNat ↔
      ¬ (wordValue x).toNat < k.val*src.modulus.toNat by omega] <;> omega

/-- Pad a binary word into the physical width used by the source emitters. -/
def padIntervalData {w W : ℕ} (x : Fin w → Bool) (j : Fin W) : Bool :=
  if h : j.val < w then x ⟨j.val,h⟩ else false

theorem padIntervalData_value {w W : ℕ} (x : Fin w → Bool) (fit : w ≤ W) :
    (wordValue (padIntervalData (W := W) x)).toNat = (wordValue x).toNat := by
  have same : wordValue (padIntervalData (W := W) x) = (wordValue x).setWidth W := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have a := congrFun ((wordEquiv W).apply_symm_apply (padIntervalData (W := W) x)) ⟨i,hi⟩
    change (wordValue (padIntervalData (W := W) x)).getLsbD i = _ at a
    rw [a,BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and]
    by_cases small : i < w
    · have b := congrFun ((wordEquiv w).apply_symm_apply x) ⟨i,small⟩
      exact (dite_eq_left small).trans b.symm
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt small)]
      exact dite_eq_right small
  rw [same,BitVec.toNat_setWidth_of_le fit]

/-- In the actual reconstruction subrectangle, the physically computed
flags are exactly the interval predicates consumed by the final correction. -/
theorem intervalFlag_remainder (src : Source) (a : ℕ) (valid : src.ValidFor a)
    (x : Fin (src.residueWidth+Nat.clog 2 (oddBankSize src.crtBound+1)) → Bool)
    (k : Fin (oddBankSize src.crtBound+1)) :
    let fit := sourceRemainderPivot_parameters src a valid
    intervalFlag src (padIntervalData x) (Fin.castLE fit.2.2 k) =
      remainderFlags (oddBankSize src.crtBound) _ src.modulus.toNat x k := by
  let fit := sourceRemainderPivot_parameters src a valid
  change intervalFlag src (padIntervalData x) (Fin.castLE fit.2.2 k) = _
  rw [intervalFlag_eval src a valid,padIntervalData_value x fit.2.1.le]
  rfl

end DepthReduction.Uniform.ShorIntervalSource
