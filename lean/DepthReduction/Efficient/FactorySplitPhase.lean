module

public import DepthReduction.Efficient.FactoryPhaseTight
public import DepthReduction.Efficient.FactoryPhaseConstant

/-! # Splitting even-coefficient phase monomials and Bell OR for shallow trees

For `3 ≤ k ≤ 8`, every surviving lookup monomial whose degree exceeds the tree
capacity `D` (`D = 8` for height 3, `D = 4` for height 2 when `k ≤ 7`) has even
coefficient and degree at most `2 * D`. Splitting at `D` via the exact mod-8
CS/CZ identity `r·a + r·b + (7r mod 8)·(a ⊕ b) ≡ 2r·(a ∧ b) (mod 8)` reduces all
monomial degrees to at most `D`. Splitting the Bell-OR half turn at 4 variables
via `2a₀ + 2b₀ + 2(a₀ ⊕ b₀) = 4(a₀ ∨ b₀)` gives 6 height-2 forests for `k ≤ 8`.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory.Schedule.Rows

open Circuit CodeSeed Bank

private theorem eighth_pow_mod (n : ℕ) : eighthRoot ^ n = eighthRoot ^ (n % 8) := by
  conv_lhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul, root_eight, one_pow, mul_one]

/-- Split a phase monomial at degree `D` when its length exceeds `D` and its
coefficient is even, using `r·a + r·b + (7r mod 8)·(a ⊕ b) ≡ c·(a ∧ b) (mod 8)`. -/
def splitPhaseTerm {A B : Type*} (D : ℕ) (literal : B → Poly A) (v : PhaseTerm B) :
    List (Poly A) :=
  if D < v.inputs.length ∧ v.coefficient % 2 = 0 then
    let r := (v.coefficient / 2) % 8
    let a := substitute literal (v.inputs.take D)
    let b := substitute literal (v.inputs.drop D)
    List.replicate r a ++ List.replicate r b ++ List.replicate ((7 * r) % 8) (a ++ b)
  else
    List.replicate (v.coefficient % 8) (substitute literal v.inputs)

private theorem split_mod8_identity (r : ℕ) (a b : Bool) :
    (r * a.toNat + r * b.toNat + (7 * r) % 8 * (xor a b).toNat) % 8 =
      if a && b then (2 * r) % 8 else 0 := by
  have hr : (r % 8) < 8 := Nat.mod_lt r (by decide)
  cases a <;> cases b <;> simp <;> omega

private theorem sum_map_replicate {α : Type*} (n : ℕ) (a : α) (f : α → ℕ) :
    ((List.replicate n a).map f).sum = n * f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem splitPhaseTerm_exact {A B : Type*} (D : ℕ) (literal : B → Poly A)
    (v : PhaseTerm B) (x : A → Bool) :
    eighthRoot ^ ((splitPhaseTerm D literal v).map fun p => (eval p x).toNat).sum =
      eighthRoot ^ (if v.inputs.all (fun b => eval (literal b) x) then v.coefficient else 0) := by
  let q : B → Bool := fun b => eval (literal b) x
  unfold splitPhaseTerm
  split
  · rename_i hcond
    have heven : v.coefficient % 2 = 0 := hcond.2
    let r := (v.coefficient / 2) % 8
    let a := substitute literal (v.inputs.take D)
    let b := substitute literal (v.inputs.drop D)
    have ha : eval a x = (v.inputs.take D).all q := substitute_exact literal _ x
    have hb : eval b x = (v.inputs.drop D).all q := substitute_exact literal _ x
    have hab : eval (a ++ b) x = xor ((v.inputs.take D).all q) ((v.inputs.drop D).all q) := by
      rw [eval_add, ha, hb]
    have hall : v.inputs.all q = ((v.inputs.take D).all q && (v.inputs.drop D).all q) := by
      conv_lhs => rw [← List.take_append_drop D v.inputs]
      exact List.all_append
    simp only [List.map_append, List.sum_append, sum_map_replicate]
    change eighthRoot ^ ((r * (eval a x).toNat + r * (eval b x).toNat +
      (7 * r) % 8 * (eval (a ++ b) x).toNat)) = _
    rw [ha, hb, hab, eighth_pow_mod, split_mod8_identity, ← hall]
    have h2r : (2 * r) % 8 = v.coefficient % 8 := by
      dsimp only [r]
      omega
    cases v.inputs.all q
    · simp
    · simp only [ite_true]
      rw [h2r, ← eighth_pow_mod]
  · rw [sum_map_replicate, substitute_exact]
    cases v.inputs.all q
    · simp
    · simp only [Bool.toNat_true, mul_one, ite_true]
      exact (eighth_pow_mod _).symm

theorem splitPhaseTerm_degree {A B : Type*} (D : ℕ) (literal : B → Poly A)
    (ld : ∀ b, degreeLE (literal b) 1) (v : PhaseTerm B)
    (hv : v.inputs.length ≤ D ∨ (v.inputs.length ≤ 2 * D ∧ 2 ∣ v.coefficient))
    (p : Poly A) (hp : p ∈ splitPhaseTerm D literal v) :
    degreeLE p D := by
  unfold splitPhaseTerm at hp
  split at hp
  · rename_i hcond
    have hlen : v.inputs.length ≤ 2 * D := by
      rcases hv with hle | htwo
      · omega
      · exact htwo.1
    have da : degreeLE (substitute literal (v.inputs.take D)) D := by
      have h := substitute_degree literal 1 ld (v.inputs.take D)
      simp only [Nat.mul_one, List.length_take] at h
      exact degree_mono h (Nat.min_le_left _ _)
    have db : degreeLE (substitute literal (v.inputs.drop D)) D := by
      have h := substitute_degree literal 1 ld (v.inputs.drop D)
      simp only [Nat.mul_one, List.length_drop] at h
      exact degree_mono h (by omega)
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rw [List.eq_of_mem_replicate hp]; exact da
      · rw [List.eq_of_mem_replicate hp]; exact db
    · rw [List.eq_of_mem_replicate hp]; exact degree_add da db
  · rename_i hcond
    rw [List.eq_of_mem_replicate hp]
    have hlen : v.inputs.length ≤ D := by
      rcases hv with hle | htwo
      · exact hle
      · by_contra hgt
        exact hcond ⟨Nat.lt_of_not_ge hgt, Nat.dvd_iff_mod_eq_zero.mp htwo.2⟩
    have h := substitute_degree literal 1 ld v.inputs
    simp only [Nat.mul_one] at h
    exact degree_mono h hlen

/-- OR of the first 4 Bell bits. -/
noncomputable def bellOrLow (k : ℕ) : Poly (ControlledWire k) :=
  table (((List.finRange k).take 4).map Sum.inl) (fun bits => bits.any id)

/-- OR of the remaining Bell bits beyond the first 4. -/
noncomputable def bellOrHigh (k : ℕ) : Poly (ControlledWire k) :=
  table (((List.finRange k).drop 4).map Sum.inl) (fun bits => bits.any id)

/-- Six height-2 polynomials (for `k ≤ 8`) realizing the Bell-OR half turn via
`2a₀ + 2b₀ + 2(a₀ ⊕ b₀) = 4(a₀ ∨ b₀)`. -/
noncomputable def bellOrSplitPolys (k : ℕ) : List (Poly (ControlledWire k)) :=
  let a := bellOrLow k
  let b := bellOrHigh k
  [a, a, b, b, a ++ b, a ++ b]

theorem bellOrSplitPolys_degree (k : ℕ) (hk : k ≤ 8)
    (p : Poly (ControlledWire k)) (hp : p ∈ bellOrSplitPolys k) :
    degreeLE p 4 := by
  have da : degreeLE (bellOrLow k) 4 := by
    have h := degree_table (((List.finRange k).take 4).map (Sum.inl : Fin k → ControlledWire k))
      (fun bits => bits.any id)
    exact degree_mono h (by simp [List.length_take])
  have db : degreeLE (bellOrHigh k) 4 := by
    have h := degree_table (((List.finRange k).drop 4).map (Sum.inl : Fin k → ControlledWire k))
      (fun bits => bits.any id)
    exact degree_mono h (by simp [List.length_drop]; omega)
  simp only [bellOrSplitPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact da
  · exact da
  · exact db
  · exact db
  · exact degree_add da db
  · exact degree_add da db

theorem bellOrSplitPolys_exact (k : ℕ) (x : ControlledWire k → Bool) :
    eighthRoot ^ ((bellOrSplitPolys k).map fun p => (eval p x).toNat).sum =
      if x ∘ Sum.inl = (fun _ => false) then 1 else -1 := by
  have ha : eval (bellOrLow k) x = (((List.finRange k).take 4).map (x ∘ Sum.inl)).any id := by
    rw [bellOrLow, eval_table, List.map_map]
  have hb : eval (bellOrHigh k) x = (((List.finRange k).drop 4).map (x ∘ Sum.inl)).any id := by
    rw [bellOrHigh, eval_table, List.map_map]
  have hor : (eval (bellOrLow k) x || eval (bellOrHigh k) x) =
      decide (x ∘ Sum.inl ≠ (fun _ => false)) := by
    rw [ha, hb, ← List.any_append, ← List.map_append, List.take_append_drop]
    have hb_eq := bellOrRows_exact k x
    rw [bellOrRows, eval_table, List.map_map] at hb_eq
    exact hb_eq
  have arith (a b : Bool) :
      a.toNat + (a.toNat + (b.toNat + (b.toNat + ((xor a b).toNat + ((xor a b).toNat + 0))))) =
        if a || b then 4 else 0 := by
    cases a <;> cases b <;> decide
  have sum_eq : ((bellOrSplitPolys k).map fun p => (eval p x).toNat).sum =
      if decide (x ∘ Sum.inl ≠ (fun _ => false)) then 4 else 0 := by
    simp only [bellOrSplitPolys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_add, arith, hor]
  rw [sum_eq]
  by_cases h : x ∘ Sum.inl = (fun _ => false)
  · simp [h]
  · simp [h, root_four]

/-- Degree-split phase polynomials for the controlled coded factory. -/
noncomputable def splitCodedPhasePolys (D k : ℕ) : List (Poly (ControlledWire k)) :=
  (lookupPhase k (codeWeights k)).flatMap (splitPhaseTerm D (codeLiteralRows k)) ++
    bellOrSplitPolys k

/-- Degree-split phase forests for the controlled coded factory. -/
noncomputable def splitCodedPhases (D k : ℕ) : Polys (ControlledWire k) :=
  phasePolys (splitCodedPhasePolys D k)

private theorem splitLookup_exact (D : ℕ) {A B : Type*} (ts : List (PhaseTerm B))
    (literal : B → Poly A) (x : A → Bool) :
    eighthRoot ^ ((ts.flatMap (splitPhaseTerm D literal)).map fun p => (eval p x).toNat).sum =
      eighthRoot ^ (evaluatePhase ts (fun b => eval (literal b) x)).val := by
  let q : B → Bool := fun b => eval (literal b) x
  have hsum : eighthRoot ^ ((ts.flatMap (splitPhaseTerm D literal)).map fun p => (eval p x).toNat).sum =
      eighthRoot ^ (ts.map fun v => if v.inputs.all q then v.coefficient else 0).sum := by
    induction ts with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        pow_add]
      rw [splitPhaseTerm_exact D literal v x, ih]
  rw [hsum, eighth_pow_mod]
  clear hsum
  have zeq : evaluatePhase ts q =
      ((ts.map fun v => if v.inputs.all q then v.coefficient else 0).sum : ℕ) := by
    induction ts with
    | nil => simp [evaluatePhase]
    | cons v vs ih =>
      simp only [evaluatePhase, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      rw [ih]
      cases v.inputs.all q <;> simp
  rw [zeq, ZMod.val_natCast]

theorem splitCodedPhasePolys_exact (D k : ℕ) (lo : 3 ≤ k) (x : ControlledWire k → Bool) :
    eighthRoot ^ ((splitCodedPhasePolys D k).map fun p => (eval p x).toNat).sum =
      totalPhase k (∑ i, reflectTuple k (x ∘ Sum.inl) (codeword k x) i) := by
  rw [splitCodedPhasePolys, List.map_append, List.sum_append, pow_add,
    splitLookup_exact, bellOrSplitPolys_exact, lookupPhase_correct k lo, ZMod.val_natCast]
  rw [reflected_phase k lo, mul_comm]
  congr 1
  unfold totalPhase exponent
  rw [show xorPlanes k (x ∘ Sum.inl) (oriented k (codeword k x)) = controlledPlanes k x from rfl]
  rw [quotient_for_phase k, Nat.mod_mod, Nat.mod_mod]

private theorem and_zero_split {X : Type} (t : AndTree X) : t.all (fun _ => false) = false := by
  induction t with
  | leaf _ => rfl
  | node t u ht hu => simp [AndTree.all, ht, hu]

private theorem value_zero_split {X : Type} (ts : Trees X) : value (fun _ => false) ts = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [value, Junction.parity, and_zero_split] using ih

private theorem power_zero_split {X : Type} (ts : Polys X) : power (fun _ => false) ts = 0 := by
  simp [power, value_zero_split]

theorem split_coded_phase_constant_one (D k : ℕ) (lo : 3 ≤ k) :
    eighthRoot ^ phaseConstant (splitCodedPhasePolys D k) = 1 := by
  have h1 := phasePolys_power (fun _ => false) (splitCodedPhasePolys D k)
  rw [splitCodedPhasePolys_exact D k lo] at h1
  have h0 := coded_phase_exact k lo (fun _ => false)
  rw [coded_phase_constant_one k lo, one_mul, power_zero_split, pow_zero] at h0
  rw [← h0] at h1
  change eighthRoot ^ phaseConstant (splitCodedPhasePolys D k) *
    eighthRoot ^ power (fun _ => false) (splitCodedPhases D k) = 1 at h1
  simpa [power_zero_split] using h1

/-- Exact match between the degree-split phase rows and `totalPhase k`. -/
theorem split_coded_phase_exact (D k : ℕ) (lo : 3 ≤ k) (x : ControlledWire k → Bool) :
    eighthRoot ^ power x (splitCodedPhases D k) =
      totalPhase k (∑ i, reflectTuple k (x ∘ Sum.inl) (codeword k x) i) := by
  have h := phasePolys_power x (splitCodedPhasePolys D k)
  rw [split_coded_phase_constant_one D k lo, one_mul, splitCodedPhasePolys_exact D k lo] at h
  exact h

/-- Pointwise equality with the unsplit `codedPhases k` phase factor. -/
theorem split_coded_phase_eq_coded (D k : ℕ) (lo : 3 ≤ k) (x : ControlledWire k → Bool) :
    eighthRoot ^ power x (splitCodedPhases D k) = eighthRoot ^ power x (codedPhases k) := by
  rw [split_coded_phase_exact D k lo x]
  have h := coded_phase_exact k lo x
  rw [coded_phase_constant_one k lo, one_mul] at h
  exact h.symm

/-- Every tree in `splitCodedPhases 8 k` has height at most 3 for `3 ≤ k ≤ 8`. -/
theorem split_coded_height_three (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    ∀ ts ∈ splitCodedPhases 8 k, ∀ t ∈ ts, t.height ≤ 3 := by
  intro ts hts
  apply phasePolys_height (splitCodedPhasePolys 8 k) 3 _ ts hts
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hp
    have hb := lookupPhase_cost_bound_eight k lo hi v hv
    apply splitPhaseTerm_degree 8 (codeLiteralRows k) (codeLiteralRows_linear k) v _ p hpv
    have hcost : v.cost = 0 ∨ v.cost = 1 ∨ v.cost = 2 := by omega
    rcases hcost with hc | hc | hc
    · left
      simp only [hc, Nat.mul_zero, Nat.add_zero] at hb
      split at hb <;> omega
    · right
      refine ⟨?_, ?_⟩
      · simp only [hc] at hb
        split at hb <;> omega
      · simpa [hc] using hb.2.2
    · right
      refine ⟨?_, ?_⟩
      · simp only [hc] at hb
        split at hb <;> omega
      · exact (by decide : 2 ∣ 2 ^ 2).trans (hc ▸ hb.2.2)
  · exact degree_mono (bellOrSplitPolys_degree k hi p hp) (by decide)

/-- Both phase and write trees have height at most 3 for `3 ≤ k ≤ 8` when `D = 8`. -/
theorem split_coded_rows_height_three (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 8) :
    ∀ ts ∈ splitCodedPhases 8 k ++ codedWrites k, ∀ t ∈ ts, t.height ≤ 3 := by
  intro ts hts
  rcases List.mem_append.mp hts with hp | hw
  · exact split_coded_height_three k lo hi ts hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ofPoly_height _ 3 (degree_mono (controlledEncodeRows_degree k i) (max_le hi (by decide)))

/-- Every tree in `splitCodedPhases 4 k` has height at most 2 for `3 ≤ k ≤ 7`. -/
theorem split_coded_height_two (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) :
    ∀ ts ∈ splitCodedPhases 4 k, ∀ t ∈ ts, t.height ≤ 2 := by
  intro ts hts
  apply phasePolys_height (splitCodedPhasePolys 4 k) 2 _ ts hts
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hp
    have hb := lookupPhase_cost_bound_eight k lo (by omega) v hv
    simp only [hi, ite_true] at hb
    apply splitPhaseTerm_degree 4 (codeLiteralRows k) (codeLiteralRows_linear k) v _ p hpv
    have hcost : v.cost = 0 ∨ v.cost = 1 ∨ v.cost = 2 := by omega
    rcases hcost with hc | hc | hc
    · left; omega
    · right; exact ⟨by omega, by simpa [hc] using hb.2.2⟩
    · right; exact ⟨by omega, (by decide : 2 ∣ 2 ^ 2).trans (hc ▸ hb.2.2)⟩
  · exact bellOrSplitPolys_degree k (by omega) p hp

end DepthReduction.Efficient.Factory.Schedule.Rows
