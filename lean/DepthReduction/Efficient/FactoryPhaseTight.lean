module

public import DepthReduction.Efficient.FactoryCodePhase

/-! # Tight degree-and-cost bounds on lookup phase terms for arities 3 through 8

For arities `3 ≤ k ≤ 6`, `lookupOrder k = 1` and the existing slope-3 local
bound gives `v.inputs.length ≤ 3 + 2 * v.cost ≤ 4 + 2 * v.cost`.
For arities `k ∈ {7, 8}`, every surviving binomial coefficient satisfies a
stronger slope-2 local bound `t ≤ 2 * h + 2 * cost`, yielding
`v.inputs.length ≤ 4 + 2 * v.cost` at `k = 7` (`lookupOrder 7 = 2`) and
`v.inputs.length ≤ 8 + 2 * v.cost` at `k = 8` (`lookupOrder 8 = 4`).
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory

variable {α : Type*}

/-- Generalized local degree bound with slope `slope` per binomial order. -/
def localBoundSlope (slope : ℕ) (t : WeightedTerm α) (m : ℕ) : Prop :=
  ∀ h, 0 < h → h ≤ m → t.weight.choose h % 8 ≠ 0 →
    t.inputs.length ≤ slope * h + 2 * coefficientCost (t.weight.choose h)

theorem coefficientTerms_bound_slope (slope : ℕ) (ts : List (WeightedTerm α)) (m M : ℕ)
    (hm : m ≤ M) (bounds : ∀ t ∈ ts, localBoundSlope slope t M) (v : PhaseTerm α)
    (hv : v ∈ coefficientTerms ts m) (hn : v.coefficient % 8 ≠ 0) :
    v.inputs.length ≤ slope * m + 2 * v.cost ∧ 2 ^ v.cost ∣ v.coefficient := by
  induction ts generalizing m v with
  | nil =>
    by_cases h : m = 0 <;> simp [coefficientTerms, h] at hv
    subst v
    simp [h]
  | cons t ts ih =>
    have bts : ∀ u ∈ ts, localBoundSlope slope u M := fun u hu => bounds u (by simp [hu])
    rw [coefficientTerms, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ih m hm bts v hv hn
    · obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hjm
      have h : j + 1 ≤ m := Nat.succ_le_iff.mpr (List.mem_range.mp hj)
      have hnt : t.weight.choose (j + 1) % 8 ≠ 0 := by
        intro he
        exact hn (by simp [extend, Nat.mul_mod, he])
      have hnu : u.coefficient % 8 ≠ 0 := by
        intro he
        exact hn (by simp [extend, Nat.mul_mod, he])
      have bt := bounds t (by simp) (j + 1) (by omega) (h.trans hm) hnt
      have bu := ih (m - (j + 1)) (by omega) bts u hu hnu
      constructor
      · simp only [extend, List.length_append]
        have hmul : slope * (j + 1) + slope * (m - (j + 1)) = slope * m := by
          rw [← Nat.mul_add, Nat.add_sub_of_le h]
        omega
      · simpa only [extend, pow_add] using
          Nat.mul_dvd_mul (cost_dvd (t.weight.choose (j + 1))) bu.2

theorem phaseTerms_cost_bound_slope (slope : ℕ) (ts : List (WeightedTerm α)) (m : ℕ)
    (bounds : ∀ t ∈ ts, localBoundSlope slope t m) (v : PhaseTerm α)
    (hv : v ∈ phaseTerms ts m) :
    v.inputs.length ≤ slope * m + 2 * v.cost ∧ v.cost ≤ 2 ∧ 2 ^ v.cost ∣ v.coefficient := by
  have h := List.mem_filter.mp hv
  have hn : v.coefficient % 8 ≠ 0 := of_decide_eq_true h.2
  have hb := coefficientTerms_bound_slope slope ts m m le_rfl bounds v h.1 hn
  have hc : v.cost ≤ 2 := by
    by_contra! hz
    have h8 : 8 ∣ v.coefficient := (pow_dvd_pow 2 hz).trans hb.2
    exact hn (Nat.dvd_iff_mod_eq_zero.mp h8)
  exact ⟨hb.1, hc, hb.2⟩

private def smallChooseTight (n h : ℕ) : ℕ := n.descFactorial h / h.factorial

private theorem smallChooseTight_eq (n h : ℕ) : smallChooseTight n h = n.choose h :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

private theorem local_table_slope2 :
    ∀ (k : Fin 2) (j : Fin 3) (t : Fin 9) (h : Fin 5),
      let arity := k.val + 7
      let e := j.val + t.val - 1 - lowPlanes arity
      let c := smallChooseTight (signedWeight arity false e) h.val
      let c' := smallChooseTight (signedWeight arity true e) h.val
      j.val < lowPlanes arity →
      arity ≤ 2 ^ j.val * t.val →
      t.val + j.val ≤ arity →
      0 < h.val → h.val ≤ lookupOrder arity →
      (c % 8 ≠ 0 → t.val ≤ 2 * h.val + 2 * coefficientCost c) ∧
      (c' % 8 ≠ 0 → t.val ≤ 2 * h.val + 2 * coefficientCost c') := by decide

theorem highTerm_bound_slope2 (t : WeightedTerm α) (m : ℕ) (d : t.inputs.length ≤ 1) :
    localBoundSlope 2 t m := by
  intro h hh _ _
  omega

theorem lowTerm_bound_slope2 (k j : ℕ) (lo : 7 ≤ k) (hi : k ≤ 8)
    (negative : Bool) (inputs : List α)
    (plane : j < lowPlanes k)
    (coverage : k ≤ 2 ^ j * inputs.length)
    (budget : inputs.length + j ≤ k) :
    localBoundSlope 2
      ⟨signedWeight k negative (j + inputs.length - 1 - lowPlanes k), inputs⟩
      (lookupOrder k) := by
  intro h hh hm hn
  let a : Fin 2 := ⟨k - 7, by omega⟩
  have eq : a.val + 7 = k := by dsimp [a]; omega
  have lp : lowPlanes k ≤ 3 := by
    rw [← eq]
    exact (show ∀ a : Fin 2, lowPlanes (a.val + 7) ≤ 3 by decide) a
  have ho : lookupOrder k ≤ 4 := by
    rw [← eq]
    exact (show ∀ a : Fin 2, lookupOrder (a.val + 7) ≤ 4 by decide) a
  have b := local_table_slope2 a ⟨j, by omega⟩ ⟨inputs.length, by omega⟩ ⟨h, by omega⟩
  dsimp only at b
  rw [eq, smallChooseTight_eq, smallChooseTight_eq] at b
  cases negative
  · exact (b plane coverage budget hh hm).1 hn
  · exact (b plane coverage budget hh hm).2 hn

theorem lowPlaneTerms_bound_slope2 {A : Type*} [DecidableEq A] (k j : ℕ) (lo : 7 ≤ k) (hi : k ≤ 8)
    (plane : j < lowPlanes k) (full : Finset A) (hf : full.card = k)
    (ps : List (PlaneTerm A α)) (degree : ∀ p ∈ ps, p.1.card ≤ 2 ^ j)
    (q : WeightedTerm α) (hq : q ∈ lowPlaneTerms k j full ps) :
    localBoundSlope 2 q (lookupOrder k) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hv, hw⟩ := List.mem_filter.mp hv
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hv
  have e : v.support = full := of_decide_eq_true hs
  have cover := parityExpansion_support_le ps _ degree v hm
  rw [e, hf] at cover
  exact lowTerm_bound_slope2 k j lo hi _ _ plane cover (of_decide_eq_true hw)

theorem codeWeights_bound_slope2 (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 8)
    (t : WeightedTerm (CodeLiteral k)) (ht : t ∈ codeWeights k) :
    localBoundSlope 2 t (lookupOrder k) := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
  unfold planeWeights at hj
  split at hj
  · rename_i h
    exact lowPlaneTerms_bound_slope2 k j.val lo hi h _ (by simp) _
      (lowSources_degree k j h) _ hj
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hj
    exact highTerm_bound_slope2 _ _ (by simp)

/-- Tight degree-and-cost bound for all lookup phase terms of arities `3 ≤ k ≤ 8`. -/
theorem lookupPhase_cost_bound_eight (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8)
    (v : PhaseTerm (CodeLiteral k)) (hv : v ∈ lookupPhase k (codeWeights k)) :
    v.inputs.length ≤ (if k ≤ 7 then 4 else 8) + 2 * v.cost ∧
      v.cost ≤ 2 ∧ 2 ^ v.cost ∣ v.coefficient := by
  by_cases h6 : k ≤ 6
  · have hb := phaseTerms_cost_bound_slope 3 (codeWeights k) (lookupOrder k)
      (fun t ht => codeWeights_bound k lo (by omega) t ht) v hv
    have ho : lookupOrder k = 1 := by
      let a : Fin 4 := ⟨k - 3, by omega⟩
      have eq : a.val + 3 = k := by dsimp [a]; omega
      rw [← eq]
      exact (show ∀ a : Fin 4, lookupOrder (a.val + 3) = 1 by decide) a
    have h7 : k ≤ 7 := by omega
    refine ⟨?_, hb.2.1, hb.2.2⟩
    simp only [h7, ite_true]
    omega
  · have h78 : 7 ≤ k := by omega
    have hb := phaseTerms_cost_bound_slope 2 (codeWeights k) (lookupOrder k)
      (codeWeights_bound_slope2 k h78 hi) v hv
    refine ⟨?_, hb.2.1, hb.2.2⟩
    by_cases h7 : k ≤ 7
    · have hk7 : k = 7 := by omega
      subst hk7
      have ho : lookupOrder 7 = 2 := by decide
      simp only [h7, ite_true]
      omega
    · have hk8 : k = 8 := by omega
      subst hk8
      have ho : lookupOrder 8 = 4 := by decide
      simp only [h7, ite_false]
      omega

end DepthReduction.Efficient.Factory
