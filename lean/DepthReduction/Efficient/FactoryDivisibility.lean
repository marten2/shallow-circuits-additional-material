module

public import DepthReduction.Efficient.FactoryOriented
public import DepthReduction.Efficient.FactoryParityExpansion
public import DepthReduction.Efficient.CodeSeed

/-! # Divisibility of the physical sum on the coded support -/

@[expose] public section
namespace DepthReduction.Efficient.Factory

open Bank Catalyst SiteCompiler

theorem lowPlanes_le_clog (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    lowPlanes k ≤ Nat.clog 2 k := by
  have table : ∀ i : Fin 8, lowPlanes (i.val+3) ≤ Nat.clog 2 (i.val+3) := by decide
  let i : Fin 8 := ⟨k-3,by omega⟩
  have he : i.val+3 = k := by dsimp [i]; omega
  simpa only [he] using table i

theorem lowPlanes_le (k : ℕ) : lowPlanes k ≤ k :=
  (Nat.min_le_left ..).trans (Nat.sub_le ..)

private def cubeEquiv (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun := CodeSeed.point
  invFun := CodeSeed.support
  left_inv := CodeSeed.support_point
  right_inv := CodeSeed.point_support

/-- The alternating sum of a low plane includes the weight of that plane. -/
theorem lowPlane_dvd (k j : ℕ)
    (f : (Fin k → Bool) → Bool) (hf : Plane (2^j) f) :
    (2:ℤ)^lowPlanes k ∣ 2^j * (∑ s : Finset (Fin k), cubeSign s * ((f (CodeSeed.point s)).toNat : ℤ)) := by
  obtain ⟨p,hp,hf,_⟩ := hf
  let full := (Finset.univ : Finset (Fin k))
  let ps : List (PlaneTerm (Fin k) Unit) := p.map (fun t => (t.toFinset,()))
  have ok (s : Finset (Fin k)) :
      parityPlane ps (fun _ => true) s = f (CodeSeed.point s) := by
    rw [← hf]
    have evalHere (p : Poly (Fin k)) :
        parityPlane (p.map (fun t => (t.toFinset,()))) (fun _ => true) s =
          eval p (CodeSeed.point s) := by
      induction p with
      | nil => rfl
      | cons m p ih =>
        have hm : decide (m.toFinset ⊆ s) = m.all (CodeSeed.point s) := by
          apply Bool.eq_iff_iff.mpr
          simp [List.all_eq_true,CodeSeed.point,Finset.subset_iff]
        change xor (decide (m.toFinset ⊆ s) && true)
          (parityPlane (p.map (fun t => (t.toFinset,()))) (fun _ => true) s) =
            xor (m.all (CodeSeed.point s)) (eval p (CodeSeed.point s))
        rw [Bool.and_true,hm,ih]
    exact evalHere p
  have fullP : full.powerset = (Finset.univ : Finset (Finset (Fin k))) := by
    ext s; simp [full]
  rw [← fullP]
  simp_rw [← ok]
  have cap (term : PlaneTerm (Fin k) Unit) (ht : term ∈ ps) : term.1.card ≤ 2^j := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
    exact (List.toFinset_card_le m).trans (hp m hm)
  have cardFull : full.card = k := by simp [full]
  exact ⟨lowPlaneQuotient k j full ps (fun _ => true),
    lowPlaneQuotient_correct k j full cardFull ps
      (fun _ _ => Finset.subset_univ _) cap (fun _ => true)⟩

/-- Integer representative of the signed sum of oriented labels. -/
def integerTotal (k : ℕ) (a : (Fin k → Bool) → BitVec k) : ℤ :=
  ∑ s : Finset (Fin k), cubeSign s * ((a (CodeSeed.point s)).toNat : ℤ)

private theorem zmodOfWord_val (k : ℕ) (x : BitVec k) :
    ((bitsEquiv k).symm x).val = x.toNat := by
  have val (n : ℕ) [NeZero n] (i : Fin n) : ((ZMod.finEquiv n) i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  exact val _ _

theorem zmodOfWord_digits (k : ℕ) (x : BitVec k) :
    (∑ j : Fin k, if x.getLsbD j.val then 2^j.val else 0) = x.toNat := by
  have bits (j : Fin k) : Encoding.binary k ((bitsEquiv k).symm x) j = x.getLsbD j.val := by
    change (bitsEquiv k ((bitsEquiv k).symm x)).getLsbD j.val = _
    rw [(bitsEquiv k).apply_symm_apply]
  simpa only [bits,zmodOfWord_val] using SignResource.binary_value k ((bitsEquiv k).symm x)

theorem integerTotal_sum (k : ℕ) (a : (Fin k → Bool) → BitVec k) :
    integerTotal k a =
      ∑ j : Fin k, (2:ℤ)^j.val * (∑ s : Finset (Fin k),
        cubeSign s * (((a (CodeSeed.point s)).getLsbD j.val).toNat : ℤ)) := by
  unfold integerTotal
  have eq (x : BitVec k) :
      (x.toNat : ℤ) = ∑ j : Fin k, (2:ℤ)^j.val * ((x.getLsbD j.val).toNat : ℤ) := by
    rw [← zmodOfWord_digits k x,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases x.getLsbD j.val <;> simp
  simp_rw [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem integerTotal_dvd (k : ℕ)
    (a : (Fin k → Bool) → BitVec k) (ha : WordCode (lowPlanes k) a) :
    (2:ℤ)^lowPlanes k ∣ integerTotal k a := by
  rw [integerTotal_sum]
  apply Finset.dvd_sum
  intro j _
  by_cases hj : j.val < lowPlanes k
  · exact lowPlane_dvd k j.val _ (ha.2 j.val hj)
  · exact (pow_dvd_pow (2:ℤ) (Nat.le_of_not_gt hj)).mul_right _

theorem integerTotal_cast (k : ℕ) (a : (Fin k → Bool) → BitVec k) :
    (integerTotal k a : ZMod (2^k)) =
      ∑ s, orient k s ((bitsEquiv k).symm (a s)) := by
  unfold integerTotal
  push_cast
  rw [← (cubeEquiv k).sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  simp only [cubeEquiv,Equiv.coe_fn_mk,orient,oddMask_card]
  change (cubeSign s : ZMod (2^k)) * ↑(a (CodeSeed.point s)).toNat =
    if decide ((CodeSeed.support (CodeSeed.point s)).card % 2 = 1) then _ else _
  rw [CodeSeed.support_point]
  rw [← zmodOfWord_val k (a (CodeSeed.point s)),ZMod.natCast_zmod_val]
  simp only [cubeSign,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [neg_one_pow_eq_pow_mod_two (s.card+1)]
  rcases Nat.mod_two_eq_zero_or_one s.card with he|ho
  · have e : (s.card + 1) % 2 = 1 := by omega
    simp [he,e]
  · have e : (s.card + 1) % 2 = 0 := by omega
    simp [ho,e]

/-- The canonical representative of the oriented total divides cleanly by
the number of frozen low planes. -/
theorem signed_total_dvd (k : ℕ)
    (a : (Fin k → Bool) → BitVec k) (ha : WordCode (lowPlanes k) a) :
    2^lowPlanes k ∣ (∑ s, orient k s ((bitsEquiv k).symm (a s))).val := by
  let z : ZMod (2^k) := ∑ s, orient k s ((bitsEquiv k).symm (a s))
  have cast : ((z.val : ℤ) : ZMod (2^k)) = (integerTotal k a : ZMod (2^k)) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,integerTotal_cast]
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp cast
  have divides : (2:ℤ)^lowPlanes k ∣ ((2^k : ℕ) : ℤ) := by
    push_cast
    exact pow_dvd_pow (2:ℤ) (lowPlanes_le k)
  have he := hm.of_dvd divides
  change (z.val : ℤ) % (2:ℤ)^lowPlanes k = integerTotal k a % (2:ℤ)^lowPlanes k at he
  have ht := integerTotal_dvd k a ha
  have hzero : (z.val : ℤ) % (2:ℤ)^lowPlanes k = 0 :=
    he.trans (Int.emod_eq_zero_of_dvd ht)
  have hn := Int.dvd_of_emod_eq_zero hzero
  exact_mod_cast hn

/-- The canonical sum of physical labels is compatible with the quotient
used in the phase, including after the first controlled reflection. -/
theorem physical_total_dvd (k : ℕ)
    (r : LiveMask k → ZMod (2^k)) (hr : physicalCode k r) :
    2^lowPlanes k ∣ (∑ i, r i).val := by
  have eq : (∑ s, orient k s ((bitsEquiv k).symm (oriented k r s))) = ∑ s, wordAt k r s := by
    apply Finset.sum_congr rfl
    intro s _
    simp only [oriented,(bitsEquiv k).symm_apply_apply]
    exact orient_twice k s _
  have h := signed_total_dvd k (oriented k r) hr
  rw [eq,sum_wordAt] at h
  exact h

theorem reflected_total_dvd (k : ℕ)
    (x : Fin k → Bool) (r : LiveMask k → ZMod (2^k)) (hr : physicalCode k r) :
    2^lowPlanes k ∣ (∑ i, reflectTuple k x r i).val :=
  physical_total_dvd k _ ((physicalCode_reflect k x r).mpr hr)

end DepthReduction.Efficient.Factory
