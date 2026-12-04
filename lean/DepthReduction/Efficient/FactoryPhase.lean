module

public import DepthReduction.Efficient.Factory
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! # The coded catalyst's weighted phase lookup

The unreduced integer sum is a list of weighted Boolean monomials. Expanding
one binomial generating factor per monomial produces a polynomial with
coefficients modulo eight. The compiler discards terms with zero coefficient.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory

variable {α : Type*}

/-- An integer weight gated by the conjunction of its inputs. Negative
weights are represented by their nonnegative residues on the quotient. -/
structure WeightedTerm (α : Type*) where
  weight : ℕ
  inputs : List α

def weightSum (ts : List (WeightedTerm α)) (x : α → Bool) : ℕ :=
  (ts.map fun t => if t.inputs.all x then t.weight else 0).sum

/-- A monomial in the phase exponent. Cost tracks the power of two known to
divide its coefficient. -/
structure PhaseTerm (α : Type*) where
  coefficient : ℕ
  inputs : List α
  cost : ℕ

def coefficientCost (c : ℕ) : ℕ :=
  if c % 4 = 0 then 2 else if c % 2 = 0 then 1 else 0

theorem cost_dvd (c : ℕ) : 2 ^ coefficientCost c ∣ c := by
  unfold coefficientCost
  split
  · exact Nat.dvd_iff_mod_eq_zero.mpr ‹c % 4 = 0›
  · split
    · exact Nat.dvd_iff_mod_eq_zero.mpr ‹c % 2 = 0›
    · simp

def extend (t : WeightedTerm α) (h : ℕ) (v : PhaseTerm α) : PhaseTerm α :=
  ⟨t.weight.choose h * v.coefficient, t.inputs ++ v.inputs,
    coefficientCost (t.weight.choose h) + v.cost⟩

/-- The coefficient of `z^m` in the product of the binomial factors. The
term with local power zero can omit its gate, since its coefficient is one. -/
def coefficientTerms : List (WeightedTerm α) → ℕ → List (PhaseTerm α)
  | [], m => if m = 0 then [⟨1, [], 0⟩] else []
  | t :: ts, m => coefficientTerms ts m ++ (List.range m).flatMap fun j =>
    (coefficientTerms ts (m - (j + 1))).map (extend t (j + 1))

def evaluatePhase (ts : List (PhaseTerm α)) (x : α → Bool) : ZMod 8 :=
  (ts.map fun t => if t.inputs.all x then (t.coefficient : ZMod 8) else 0).sum

private theorem evaluate_append (ts us : List (PhaseTerm α)) (x : α → Bool) :
    evaluatePhase (ts ++ us) x = evaluatePhase ts x + evaluatePhase us x := by
  simp [evaluatePhase]

private theorem evaluate_extend (t : WeightedTerm α) (h : ℕ) (ts : List (PhaseTerm α))
    (x : α → Bool) :
    evaluatePhase (ts.map (extend t h)) x =
      (if t.inputs.all x then (t.weight.choose h : ZMod 8) else 0) * evaluatePhase ts x := by
  induction ts with
  | nil => simp [evaluatePhase]
  | cons v vs ih =>
    simp only [evaluatePhase, List.map_cons, List.sum_cons, extend, List.all_append,
      Nat.cast_mul] at *
    rw [ih]
    by_cases ht : t.inputs.all x <;> by_cases hv : v.inputs.all x <;> simp [ht, hv, mul_add]

private theorem evaluate_flatMap {ι : Type*} (xs : List ι) (f : ι → List (PhaseTerm α))
    (x : α → Bool) :
    evaluatePhase (xs.flatMap f) x = (xs.map fun i => evaluatePhase (f i) x).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, evaluate_append, ih, List.map_cons, List.sum_cons]

/-- Vandermonde convolution gives the exact coefficient for every input. -/
theorem coefficientTerms_correct (ts : List (WeightedTerm α)) (m : ℕ) (x : α → Bool) :
    evaluatePhase (coefficientTerms ts m) x = ((weightSum ts x).choose m : ZMod 8) := by
  induction ts generalizing m with
  | nil =>
    cases m <;> simp [coefficientTerms, evaluatePhase, weightSum]
  | cons t ts ih =>
    rw [coefficientTerms, evaluate_append, evaluate_flatMap, ih]
    simp only [evaluate_extend, ih]
    have conv : ((weightSum (t :: ts) x).choose m : ZMod 8) =
        ((weightSum ts x).choose m : ZMod 8) +
          ∑ j ∈ Finset.range m,
            (if t.inputs.all x then (t.weight.choose (j + 1) : ZMod 8) else 0) *
              ((weightSum ts x).choose (m - (j + 1)) : ZMod 8) := by
      rw [show weightSum (t :: ts) x = (if t.inputs.all x then t.weight else 0) +
          weightSum ts x by rfl]
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.cast_sum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_mul,
        one_mul, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases ht : t.inputs.all x <;> simp [ht]
    rw [conv]
    rw [show Finset.range m = (List.range m).toFinset from by ext; simp]
    rw [List.sum_toFinset _ List.nodup_range]

/-- Zero-coefficient monomials can be skipped entirely by the circuit. -/
def phaseTerms (ts : List (WeightedTerm α)) (m : ℕ) : List (PhaseTerm α) :=
  (coefficientTerms ts m).filter (fun t => decide (t.coefficient % 8 ≠ 0))

private theorem evaluate_filter (ts : List (PhaseTerm α)) (x : α → Bool) :
    evaluatePhase (ts.filter (fun t => decide (t.coefficient % 8 ≠ 0))) x =
      evaluatePhase ts x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : t.coefficient % 8 = 0
    · have hz : (t.coefficient : ZMod 8) = 0 :=
        (ZMod.natCast_eq_zero_iff t.coefficient 8).mpr (Nat.dvd_iff_mod_eq_zero.mpr ht)
      simp [ht, hz, evaluatePhase] at ih ⊢
      exact ih
    · simpa [ht, evaluatePhase] using congrArg (fun z : ZMod 8 =>
        (if t.inputs.all x then (t.coefficient : ZMod 8) else 0) + z) ih

theorem phaseTerms_correct (ts : List (WeightedTerm α)) (m : ℕ) (x : α → Bool) :
    evaluatePhase (phaseTerms ts m) x = ((weightSum ts x).choose m : ZMod 8) := by
  rw [phaseTerms, evaluate_filter, coefficientTerms_correct]

/-- Local degree condition for a selected coefficient that survives reduction
modulo eight. -/
def localBound (t : WeightedTerm α) (m : ℕ) : Prop :=
  ∀ h, 0 < h → h ≤ m → t.weight.choose h % 8 ≠ 0 →
    t.inputs.length ≤ 3 * h + 2 * coefficientCost (t.weight.choose h)

private theorem coefficientTerms_bound (ts : List (WeightedTerm α)) (m M : ℕ)
    (hm : m ≤ M) (bounds : ∀ t ∈ ts, localBound t M) (v : PhaseTerm α)
    (hv : v ∈ coefficientTerms ts m) (hn : v.coefficient % 8 ≠ 0) :
    v.inputs.length ≤ 3 * m + 2 * v.cost ∧ 2 ^ v.cost ∣ v.coefficient := by
  induction ts generalizing m v with
  | nil =>
    by_cases h : m = 0 <;> simp [coefficientTerms, h] at hv
    subst v
    simp [h]
  | cons t ts ih =>
    have bts : ∀ u ∈ ts, localBound u M := fun u hu => bounds u (by simp [hu])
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
        omega
      · simpa only [extend, pow_add] using
          Nat.mul_dvd_mul (cost_dvd (t.weight.choose (j + 1))) bu.2

/-- The power budget and divisibility of each surviving monomial imply the
total degree bound. -/
theorem phaseTerms_degree_bound (ts : List (WeightedTerm α)) (m : ℕ)
    (bounds : ∀ t ∈ ts, localBound t m) (v : PhaseTerm α) (hv : v ∈ phaseTerms ts m) :
    v.inputs.length ≤ 3*m+4 := by
  have h := List.mem_filter.mp hv
  have hn : v.coefficient % 8 ≠ 0 := of_decide_eq_true h.2
  have hb := coefficientTerms_bound ts m m le_rfl bounds v h.1 hn
  have hc : v.cost ≤ 2 := by
    by_contra! hz
    have h8 : 8 ∣ v.coefficient := (pow_dvd_pow 2 hz).trans hb.2
    exact hn (Nat.dvd_iff_mod_eq_zero.mp h8)
  omega


theorem phaseTerms_degree (ts : List (WeightedTerm α)) (m : ℕ) (hm : m ≤ 8)
    (bounds : ∀ t ∈ ts, localBound t m) (v : PhaseTerm α) (hv : v ∈ phaseTerms ts m) :
    v.inputs.length ≤ 28 :=
  (phaseTerms_degree_bound ts m bounds v hv).trans (by omega)

/-- A signed power of two in canonical quotient coordinates. -/
def signedWeight (k : ℕ) (negative : Bool) (e : ℕ) : ℕ :=
  let period := 2 ^ quotientBits k
  let w := 2 ^ e % period
  if negative then (period - w) % period else w

private def smallChoose (n h : ℕ) : ℕ := n.descFactorial h / h.factorial

private theorem smallChoose_eq (n h : ℕ) : smallChoose n h = n.choose h :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

set_option maxHeartbeats 4000000 in
private theorem local_table :
    ∀ (k : Fin 10) (j : Fin 4) (t : Fin 13) (h : Fin 4),
      let arity := k.val + 3
      let e := j.val + t.val - 1 - lowPlanes arity
      let c := smallChoose (signedWeight arity false e) h.val
      let c' := smallChoose (signedWeight arity true e) h.val
      j.val < lowPlanes arity →
      arity ≤ 2^j.val * t.val →
      t.val + j.val ≤ arity →
      0 < h.val → h.val ≤ lookupOrder arity →
      (c % 8 ≠ 0 → t.val ≤ 3 * h.val + 2 * coefficientCost c) ∧
      (c' % 8 ≠ 0 → t.val ≤ 3 * h.val + 2 * coefficientCost c') := by decide

theorem lookupOrder_le (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10) :
    lookupOrder k ≤ 8 := by
  let a : Fin 8 := ⟨k-3, by omega⟩
  have eq : a.val + 3 = k := by dsimp [a]; omega
  rw [←eq]
  exact (show ∀ a : Fin 8, lookupOrder (a.val+3) ≤ 8 by decide) a

theorem lookupOrder_le_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12) :
    lookupOrder k ≤ 32 := by
  let a : Fin 10 := ⟨k-3, by omega⟩
  have eq : a.val + 3 = k := by dsimp [a]; omega
  rw [←eq]
  exact (show ∀ a : Fin 10, lookupOrder (a.val+3) ≤ 32 by decide) a

/-- A high-plane term reads just one seed literal. -/
theorem highTerm_bound (t : WeightedTerm α) (m : ℕ) (d : t.inputs.length ≤ 1) :
    localBound t m := by
  intro h hh _ _
  omega

/-- The low-plane terms come from subsets whose union covers the whole
membership cube. The signed weight accounts for the XOR expansion and the
division by the low-plane modulus. -/
theorem lowTerm_bound (k j : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (negative : Bool) (inputs : List α)
    (plane : j < lowPlanes k)
    (coverage : k ≤ 2^j * inputs.length)
    (budget : inputs.length + j ≤ k) :
    localBound
      ⟨signedWeight k negative (j + inputs.length - 1 - lowPlanes k), inputs⟩
      (lookupOrder k) := by
  intro h hh hm hn
  by_cases large : 4 ≤ h
  · change inputs.length ≤ 3 * h + _
    omega
  let a : Fin 10 := ⟨k-3, by omega⟩
  have eq : a.val + 3 = k := by dsimp [a]; omega
  have lp := (show ∀ a : Fin 10, lowPlanes (a.val+3) ≤ 4 by decide) a
  rw [eq] at lp
  have b := local_table a ⟨j, by omega⟩ ⟨inputs.length, by omega⟩
    ⟨h, by omega⟩
  dsimp only at b
  rw [eq, smallChoose_eq, smallChoose_eq] at b
  cases negative
  · exact (b plane coverage budget hh hm).1 hn
  · exact (b plane coverage budget hh hm).2 hn

/-- The circuit's phase monomials for the factory's binomial lookup. -/
def lookupPhase (k : ℕ) (ts : List (WeightedTerm α)) : List (PhaseTerm α) :=
  phaseTerms ts (lookupOrder k)

theorem lookupPhase_correct (k : ℕ) (lo : 3 ≤ k)
    (ts : List (WeightedTerm α)) (x : α → Bool) :
    evaluatePhase (lookupPhase k ts) x = (exponent k (weightSum ts x) : ZMod 8) := by
  rw [lookupPhase, phaseTerms_correct, choose_mod_period k _ lo, exponent, ZMod.natCast_mod]

theorem lookupPhase_degree (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (ts : List (WeightedTerm α))
    (bounds : ∀ t ∈ ts, localBound t (lookupOrder k))
    (v : PhaseTerm α) (hv : v ∈ lookupPhase k ts) :
    v.inputs.length ≤ 28 :=
  phaseTerms_degree ts _ (lookupOrder_le k lo hi) bounds v hv

theorem lookupPhase_degree_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (ts : List (WeightedTerm α))
    (bounds : ∀ t ∈ ts, localBound t (lookupOrder k))
    (v : PhaseTerm α) (hv : v ∈ lookupPhase k ts) :
    v.inputs.length ≤ 100 := by
  have h := phaseTerms_degree_bound ts (lookupOrder k) bounds v hv
  have ho := lookupOrder_le_twelve k lo hi
  omega

end DepthReduction.Efficient.Factory
