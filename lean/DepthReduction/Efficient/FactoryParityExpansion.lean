module

public import DepthReduction.Efficient.FactoryPhase
public import Mathlib.Data.Nat.Choose.Sum

/-! # Alternating sums of low bit planes

A coefficient of a binary plane has a membership support. Expanding the
XOR over the integers introduces the familiar powers of minus two. In the
alternating sum over all membership masks, only products whose supports
cover every coordinate survive.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory

variable {A α : Type*} [DecidableEq A]

/-- A term of a binary plane, paired with its membership support. -/
abbrev PlaneTerm (A α : Type*) := Finset A × α

def parityPlane (ps : List (PlaneTerm A α)) (x : α → Bool) (s : Finset A) : Bool :=
  ps.foldr (fun p b => xor (decide (p.1 ⊆ s) && x p.2) b) false

structure ParityTerm (A α : Type*) where
  support : Finset A
  inputs : List α

def includeTerm (p : PlaneTerm A α) (q : ParityTerm A α) : ParityTerm A α :=
  ⟨p.1 ∪ q.support, p.2 :: q.inputs⟩

/-- The integer XOR expansion, keeping separate coefficient occurrences. -/
def parityExpansion : List (PlaneTerm A α) → List (ParityTerm A α)
  | [] => []
  | p :: ps =>
    ⟨p.1, [p.2]⟩ :: (parityExpansion ps ++ (parityExpansion ps).map (includeTerm p))

def parityWeight (q : ParityTerm A α) : ℤ := (-2 : ℤ) ^ (q.inputs.length - 1)

def parityTermValue (q : ParityTerm A α) (x : α → Bool) (s : Finset A) : ℤ :=
  if q.support ⊆ s ∧ q.inputs.all x then parityWeight q else 0

theorem parityExpansion_nonempty (ps : List (PlaneTerm A α)) (q : ParityTerm A α)
    (h : q ∈ parityExpansion ps) : q.inputs ≠ [] := by
  induction ps generalizing q with
  | nil => simp [parityExpansion] at h
  | cons p ps ih =>
    simp only [parityExpansion, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ht | hnew
    · simp
    · exact ih q ht
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hnew
      simp [includeTerm]

theorem parityExpansion_support_le (ps : List (PlaneTerm A α)) (d : ℕ)
    (bound : ∀ p ∈ ps, p.1.card ≤ d) (q : ParityTerm A α)
    (h : q ∈ parityExpansion ps) : q.support.card ≤ d * q.inputs.length := by
  induction ps generalizing q with
  | nil => simp [parityExpansion] at h
  | cons p ps ih =>
    have htail : ∀ u ∈ ps, u.1.card ≤ d := fun u hu => bound u (by simp [hu])
    simp only [parityExpansion, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ht | hnew
    · simpa using bound p (by simp)
    · exact ih htail q ht
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hnew
      simp only [includeTerm, List.length_cons, Nat.mul_succ]
      have hu := ih htail u hu
      have hp := bound p (by simp)
      have hsum := Finset.card_union_le p.1 u.support
      omega

private theorem includeValue (p : PlaneTerm A α) (q : ParityTerm A α)
    (hne : q.inputs ≠ []) (x : α → Bool) (s : Finset A) :
    parityTermValue (includeTerm p q) x s =
      -2 * (if p.1 ⊆ s ∧ x p.2 then 1 else 0) * parityTermValue q x s := by
  have hlen : q.inputs.length = q.inputs.length - 1 + 1 := by
    have hpos := List.length_pos_iff.mpr hne
    omega
  simp only [parityTermValue, includeTerm, List.length_cons, Finset.union_subset_iff,
    List.all_cons, Bool.and_eq_true, parityWeight, Nat.add_sub_cancel]
  by_cases hp : p.1 ⊆ s <;> by_cases hxp : x p.2 <;>
    by_cases hq : q.support ⊆ s <;> by_cases hxq : q.inputs.all x <;>
    simp [hp, hxp, hq, hxq]
  rw [show (-2 : ℤ) ^ q.inputs.length =
    (-2 : ℤ) ^ (q.inputs.length - 1) * (-2) by conv_lhs => rw [hlen, pow_succ]]
  ring

/-- Integer evaluation of the expansion agrees with binary plane parity. -/
theorem parityExpansion_correct (ps : List (PlaneTerm A α)) (x : α → Bool)
    (s : Finset A) :
    ((parityPlane ps x s).toNat : ℤ) =
      ((parityExpansion ps).map (fun q => parityTermValue q x s)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let v : ℤ := if p.1 ⊆ s ∧ x p.2 then 1 else 0
    have xorInt (a b : Bool) : ((xor a b).toNat : ℤ) =
        (a.toNat : ℤ) + (b.toNat : ℤ) - 2 * (a.toNat : ℤ) * (b.toNat : ℤ) := by
      cases a <;> cases b <;> decide
    have hp : (((decide (p.1 ⊆ s) && x p.2).toNat : ℕ) : ℤ) = v := by
      by_cases hs : p.1 ⊆ s <;> cases hx : x p.2 <;> simp [v, hs, hx]
    have hs : parityTermValue (⟨p.1, [p.2]⟩ : ParityTerm A α) x s = v := by
      simp [parityTermValue, parityWeight, v]
    have hm : ((parityExpansion ps).map (includeTerm p) |>.map
        (fun q => parityTermValue q x s)).sum =
        -2 * v * ((parityExpansion ps).map (fun q => parityTermValue q x s)).sum := by
      have e :
          ((parityExpansion ps).map (includeTerm p) |>.map (fun q => parityTermValue q x s)) =
            (parityExpansion ps).map (fun q => -2 * v * parityTermValue q x s) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro q hq
        exact includeValue p q (parityExpansion_nonempty ps q hq) x s
      rw [e]
      simp only [← List.sum_map_mul_left]
    change ((xor (decide (p.1 ⊆ s) && x p.2) (parityPlane ps x s)).toNat : ℤ) = _
    rw [xorInt, hp, ih]
    simp only [parityExpansion, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hs, hm]
    ring

/-- The sign is `(-1)^(|s|-1)` on nonempty masks. The extension to the
empty mask makes the alternating-sum cancellation uniform. -/
def cubeSign (s : Finset A) : ℤ := (-1 : ℤ) ^ (s.card + 1)

/-- The alternating sum of a membership monomial is zero unless its
support covers every mask coordinate. -/
theorem cube_basis (full support : Finset A) (h : support ⊆ full) :
    (∑ s ∈ full.powerset, if support ⊆ s then cubeSign s else 0) =
      if support = full then cubeSign full else 0 := by
  rw [← Finset.sum_filter]
  calc
    (∑ s ∈ full.powerset.filter (fun s => support ⊆ s), cubeSign s) =
        ∑ s ∈ (full \ support).powerset, cubeSign (support ∪ s) := by
      symm
      refine Finset.sum_bij (fun s _ => support ∪ s) ?_ ?_ ?_ (by simp)
      · intro s hs
        have hs := Finset.mem_powerset.mp hs
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset h (hs.trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩
      · intro s hs t ht he
        have ds (z : Finset A) (hz : z ∈ (full \ support).powerset) :
            (support ∪ z) \ support = z := by
          have sub := Finset.mem_powerset.mp hz
          ext a
          constructor
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            tauto
          · intro ha
            have hn := (Finset.mem_sdiff.mp (sub ha)).2
            simp [ha, hn]
        rw [← ds s hs, ← ds t ht, he]
      · intro s hs
        have hu := Finset.mem_filter.mp hs
        refine ⟨s \ support, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro a ha
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_powerset.mp hu.1 (Finset.mem_sdiff.mp ha).1,
             (Finset.mem_sdiff.mp ha).2⟩
        · ext a
          constructor
          · simp only [Finset.mem_union, Finset.mem_sdiff]
            exact fun ha => ha.elim (hu.2 ·) And.left
          · intro ha
            by_cases hb : a ∈ support <;> simp [ha, hb]
    _ = cubeSign support * ∑ s ∈ (full \ support).powerset, (-1 : ℤ) ^ s.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have disj : Disjoint support s := by
        apply Finset.disjoint_left.mpr
        intro a hap has
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hs has)).2 hap
      rw [cubeSign, cubeSign, Finset.card_union_of_disjoint disj,
        show support.card + s.card + 1 = (support.card + 1) + s.card by omega, pow_add]
    _ = _ := by
      rw [Finset.sum_powerset_neg_one_pow_card]
      by_cases he : support = full
      · simp [he]
      · have hn : full \ support ≠ ∅ := by
          intro hz
          exact he (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp hz))
        simp [he, hn]

def coveredExpansion (full : Finset A) (ps : List (PlaneTerm A α)) :
    List (ParityTerm A α) :=
  (parityExpansion ps).filter (fun q => decide (q.support = full))

/-- Keep the exact integer coefficients after alternating summation. -/
theorem coveredExpansion_correct (full : Finset A) (ps : List (PlaneTerm A α))
    (bounds : ∀ p ∈ ps, p.1 ⊆ full) (x : α → Bool) :
    (∑ s ∈ full.powerset, cubeSign s * ((parityPlane ps x s).toNat : ℤ)) =
      ((coveredExpansion full ps).map fun q =>
        if q.inputs.all x then cubeSign full * parityWeight q else 0).sum := by
  have hs (q : ParityTerm A α) (hq : q ∈ parityExpansion ps) : q.support ⊆ full := by
    induction ps generalizing q with
    | nil => simp [parityExpansion] at hq
    | cons p ps ih =>
      have ht : ∀ u ∈ ps, u.1 ⊆ full := fun u hu => bounds u (by simp [hu])
      simp only [parityExpansion, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | htail | hmap
      · exact bounds p (by simp)
      · exact ih ht q htail
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
        exact Finset.union_subset (bounds p (by simp)) (ih ht u hu)
  simp only [parityExpansion_correct, coveredExpansion]
  have commute (qs : List (ParityTerm A α)) (hq : ∀ q ∈ qs, q.support ⊆ full) :
      (∑ s ∈ full.powerset, cubeSign s * ((qs.map fun q => parityTermValue q x s).sum)) =
        ((qs.filter (fun q => decide (q.support = full))).map fun q =>
          if q.inputs.all x then cubeSign full * parityWeight q else 0).sum := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hs := hq q (by simp)
      have htail : ∀ u ∈ qs, u.support ⊆ full := fun u hu => hq u (by simp [hu])
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [ih htail]
      have he :
          (∑ s ∈ full.powerset, cubeSign s * parityTermValue q x s) =
            if q.support = full then
              (if q.inputs.all x then cubeSign full * parityWeight q else 0)
            else 0 := by
        by_cases hx : q.inputs.all x
        · simp only [parityTermValue, hx, and_true, ite_true]
          have e (s : Finset A) :
              cubeSign s * (if q.support ⊆ s then parityWeight q else 0) =
                (if q.support ⊆ s then cubeSign s else 0) * parityWeight q := by
            split <;> simp
          simp_rw [e]
          rw [←Finset.sum_mul, cube_basis full q.support hs]
          split <;> simp
        · simp [parityTermValue, hx]
      rw [he]
      by_cases e : q.support = full <;> simp [e]
  exact commute _ hs


/-- Determine the sign of a covered XOR term, including the orientation
sign of the full membership mask. -/
def lowNegative (k t : ℕ) : Bool := decide ((k+t)%2 = 1)

def lowWeight (k j t : ℕ) : ℕ := signedWeight k (lowNegative k t) (j+t-1-lowPlanes k)

def signedInteger (negative : Bool) (e : ℕ) : ℤ :=
  if negative then -(2^e) else 2^e

/-- The alternating low plane before reducing its divided weights modulo
the phase period. -/
def lowPlaneQuotient (k j : ℕ) (full : Finset A) (ps : List (PlaneTerm A α))
    (x : α → Bool) : ℤ :=
  ((coveredExpansion full ps).map fun q =>
    if q.inputs.all x then signedInteger (lowNegative k q.inputs.length)
      (j+q.inputs.length-1-lowPlanes k) else 0).sum

/-- Remove weights that vanish on the quotient register and retain
the others as nonnegative representatives. -/
def lowPlaneTerms (k j : ℕ) (full : Finset A)
    (ps : List (PlaneTerm A α)) : List (WeightedTerm α) :=
  ((coveredExpansion full ps).filter
    (fun q => decide (q.inputs.length+j ≤ k))).map
      (fun q => ⟨lowWeight k j q.inputs.length, q.inputs⟩)

private theorem coverage_weight (k j t : ℕ)
    (pos : 0 < t) (cover : k ≤ 2^j*t) : lowPlanes k ≤ j+t-1 := by
  by_contra! h
  have hp : lowPlanes k ≤ k - 3 := Nat.min_le_left _ _
  have hlog : lowPlanes k ≤ (k-1).log2 + 1 := Nat.min_le_right _ _
  have small : 2^(lowPlanes k-1) < k :=
    (Nat.le_log2 (by omega : k-1 ≠ 0)).mp (by omega : lowPlanes k-1 ≤ (k-1).log2)
      |>.trans_lt (by omega)
  have ht : t ≤ 2^(t-1) := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    simpa using Nat.lt_two_pow_self (n := q)
  have grow : 2^j*t ≤ 2^(j+t-1) := by
    rw [show j+t-1 = j+(t-1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ ht
  have compare : 2^(j+t-1) ≤ 2^(lowPlanes k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

omit [DecidableEq A] in
private theorem lowWeight_integer (k j : ℕ) (full : Finset A) (q : ParityTerm A α)
    (hf : full.card = k) (hn : q.inputs ≠ [])
    (h : lowPlanes k ≤ j + q.inputs.length - 1) :
    2^j * (cubeSign full * parityWeight q) =
      (2^lowPlanes k : ℤ) * signedInteger (lowNegative k q.inputs.length)
        (j+q.inputs.length-1-lowPlanes k) := by
  have hpos := List.length_pos_iff.mpr hn
  have e' : j + q.inputs.length - 1 = j + (q.inputs.length - 1) := by omega
  have exp : (k+1)+(q.inputs.length-1) = k+q.inputs.length := by omega
  have e : (2:ℤ)^j * (cubeSign full * parityWeight q) =
      (-1:ℤ)^(k+q.inputs.length) * 2^(j+q.inputs.length-1) := by
    calc
      _ = ((-1:ℤ)^(k+1)*(-1:ℤ)^(q.inputs.length-1)) *
          (2^j*2^(q.inputs.length-1)) := by
        rw [cubeSign,hf,parityWeight,neg_pow (2:ℤ) (q.inputs.length-1)]
        ring
      _ = _ := by rw [←pow_add, exp, ←pow_add, ←e']
  simp only [e, neg_one_pow_eq_ite, lowNegative, signedInteger, Nat.even_iff]
  have he : j+q.inputs.length-1 =
      lowPlanes k+(j+q.inputs.length-1-lowPlanes k) := by omega
  conv_lhs => rw [he, pow_add]
  rcases Nat.mod_two_eq_zero_or_one (k+q.inputs.length) with hh | hh <;> simp [hh]

/-- The exact division by the low-plane modulus is valid over the integers. -/
theorem lowPlaneQuotient_correct (k j : ℕ)
    (full : Finset A) (hf : full.card = k) (ps : List (PlaneTerm A α))
    (inside : ∀ p ∈ ps, p.1 ⊆ full)
    (degree : ∀ p ∈ ps, p.1.card ≤ 2^j) (x : α → Bool) :
    2^j * (∑ s ∈ full.powerset, cubeSign s * ((parityPlane ps x s).toNat : ℤ)) =
      (2^lowPlanes k : ℤ) * lowPlaneQuotient k j full ps x := by
  rw [coveredExpansion_correct full ps inside x, lowPlaneQuotient,
    ←List.sum_map_mul_left, ←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hm := List.mem_filter.mp hq
  have cover := parityExpansion_support_le ps _ degree q hm.1
  have hs : q.support = full := of_decide_eq_true hm.2
  rw [hs, hf] at cover
  have hn := parityExpansion_nonempty ps q hm.1
  have hb := coverage_weight k j q.inputs.length (List.length_pos_iff.mpr hn) cover
  by_cases hx : q.inputs.all x
  · simpa only [hx, ite_true] using lowWeight_integer k j full q hf hn hb
  · simp [hx]

theorem signedWeight_residue (k : ℕ) (negative : Bool) (e : ℕ) :
    (signedWeight k negative e : ZMod (2^quotientBits k)) = signedInteger negative e := by
  unfold signedWeight signedInteger
  have npos : 0 < 2^quotientBits k := Nat.two_pow_pos _
  have h := (Nat.mod_lt (2^e) npos).le
  cases negative
  · simp [ZMod.natCast_mod]
  · change (((2^quotientBits k - (2^e % 2^quotientBits k)) %
        2^quotientBits k : ℕ) : ZMod (2^quotientBits k)) = (-2^e : ℤ)
    rw [ZMod.natCast_mod, Nat.cast_sub h, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
    push_cast
    rfl

private theorem omitted_zero (k j t : ℕ) (h : ¬ t+j ≤ k) :
    (signedInteger (lowNegative k t) (j+t-1-lowPlanes k) : ZMod (2^quotientBits k)) = 0 := by
  have b : quotientBits k ≤ j+t-1-lowPlanes k := by unfold quotientBits; omega
  have hz : ((2^(j+t-1-lowPlanes k) : ℕ) : ZMod (2^quotientBits k)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 b)
  unfold signedInteger
  split <;> push_cast at * <;> simp [hz]

/-- Reducing weights modulo the quotient period does not change the
lookup argument. -/
theorem lowPlaneTerms_correct (k j : ℕ) (full : Finset A)
    (ps : List (PlaneTerm A α)) (x : α → Bool) :
    (weightSum (lowPlaneTerms k j full ps) x : ZMod (2^quotientBits k)) =
      lowPlaneQuotient k j full ps x := by
  unfold weightSum lowPlaneTerms lowPlaneQuotient
  generalize coveredExpansion full ps = qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : q.inputs.length+j ≤ k
    · have keep :
          (q :: qs).filter (fun v => decide (v.inputs.length+j ≤ k)) =
            q :: qs.filter (fun v => decide (v.inputs.length+j ≤ k)) := by simp [h]
      rw [keep]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Int.cast_add, ih]
      cases q.inputs.all x
      · simp
      · simp [lowWeight, signedWeight_residue]
    · have drop :
          (q :: qs).filter (fun v => decide (v.inputs.length+j ≤ k)) =
            qs.filter (fun v => decide (v.inputs.length+j ≤ k)) := by simp [h]
      rw [drop]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      cases q.inputs.all x
      · simp
      · simp [omitted_zero k j q.inputs.length h]

theorem lowPlaneTerms_bound (k j : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (plane : j < lowPlanes k) (full : Finset A) (hf : full.card = k)
    (ps : List (PlaneTerm A α)) (degree : ∀ p ∈ ps, p.1.card ≤ 2^j)
    (q : WeightedTerm α) (hq : q ∈ lowPlaneTerms k j full ps) :
    localBound q (lookupOrder k) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hv, hw⟩ := List.mem_filter.mp hv
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hv
  have e : v.support = full := of_decide_eq_true hs
  have cover := parityExpansion_support_le ps _ degree v hm
  rw [e, hf] at cover
  exact lowTerm_bound k j lo hi _ _ plane cover (of_decide_eq_true hw)

end DepthReduction.Efficient.Factory
