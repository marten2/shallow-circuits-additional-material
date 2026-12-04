module

public import DepthReduction.Efficient.FactoryPhase
public import DepthReduction.PhaseLayer

/-! # Parallel phase rows for the weighted lookup

Each occurrence of a nonzero coefficient gets between one and seven
independent T targets. This compiles all coefficients in one T clock.
The same construction applies when each literal is a supplied parity.
-/

@[expose] public section

namespace DepthReduction.Efficient.Factory
open Circuit Bank

variable {A B : Type*}

/-- Substitute an affine parity for every factor in a lookup monomial. -/
def substitute (literal : B → Poly A) (xs : List B) : Poly A :=
  xs.foldr (fun b q => Bank.mul (literal b) q) [[]]

theorem substitute_exact (literal : B → Poly A) (xs : List B) (x : A → Bool) :
    Bank.eval (substitute literal xs) x = xs.all (fun b => Bank.eval (literal b) x) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change Bank.eval (Bank.mul (literal b) (substitute literal bs)) x = _
    rw [eval_mul, ih]
    rfl

theorem substitute_degree (literal : B → Poly A) (d : ℕ)
    (ld : ∀ b, degreeLE (literal b) d) (xs : List B) :
    degreeLE (substitute literal xs) (xs.length*d) := by
  induction xs with
  | nil => simp [substitute, degreeLE]
  | cons b bs ih =>
    simpa only [substitute, List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      degree_mul (ld b) ih

/-- Repeat a phase monomial only as many times as its coefficient requires. -/
abbrev PhaseRowsIndex (ts : List (PhaseTerm B)) :=
  Σ i : Fin ts.length, Fin ((ts.get i).coefficient % 8)

def phaseRows (ts : List (PhaseTerm B)) (literal : B → Poly A) :
    PhaseRowsIndex ts → Poly A :=
  fun i => substitute literal (ts.get i.1).inputs

theorem phaseRows_degree (ts : List (PhaseTerm B)) (literal : B → Poly A) (d : ℕ)
    (ld : ∀ b, degreeLE (literal b) 1) (td : ∀ t ∈ ts, t.inputs.length ≤ d)
    (i : PhaseRowsIndex ts) :
    degreeLE (phaseRows ts literal i) d := by
  have h := substitute_degree literal 1 ld (ts.get i.1).inputs
  simp only [Nat.mul_one] at h
  exact degree_mono h (td _ (List.get_mem ts i.1))

theorem lookupPhaseRows_degree (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 10)
    (ts : List (WeightedTerm B)) (bounds : ∀ t ∈ ts, localBound t (lookupOrder k))
    (literal : B → Poly A) (ld : ∀ b, degreeLE (literal b) 1)
    (i : PhaseRowsIndex (lookupPhase k ts)) :
    degreeLE (phaseRows (lookupPhase k ts) literal i) 28 :=
  phaseRows_degree _ _ _ ld (lookupPhase_degree k lo hi ts bounds) i

theorem lookupPhaseRows_degree_twelve (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 12)
    (ts : List (WeightedTerm B)) (bounds : ∀ t ∈ ts, localBound t (lookupOrder k))
    (literal : B → Poly A) (ld : ∀ b, degreeLE (literal b) 1)
    (i : PhaseRowsIndex (lookupPhase k ts)) :
    degreeLE (phaseRows (lookupPhase k ts) literal i) 100 :=
  phaseRows_degree _ _ _ ld (lookupPhase_degree_twelve k lo hi ts bounds) i

private theorem eighth_pow_mod (n : ℕ) : eighthRoot^n = eighthRoot^(n%8) := by
  conv_lhs => rw [←Nat.mod_add_div n 8, pow_add, pow_mul, root_eight, one_pow, mul_one]

/-- The native phase targets apply the weighted polynomial exponent for
each computational basis word. -/
theorem phaseRows_exact (ts : List (PhaseTerm B)) (literal : B → Poly A) (x : A → Bool) :
    PhaseLayer.factor (fun _ : PhaseRowsIndex ts => .T)
      (CoherentWrite.values (phaseRows ts literal) x) =
      eighthRoot ^ (evaluatePhase ts (fun b => Bank.eval (literal b) x)).val := by
  let q : B → Bool := fun b => Bank.eval (literal b) x
  have local_phase (i : Fin ts.length) :
      (∏ j : Fin ((ts.get i).coefficient % 8),
        PhaseLayer.Kind.T.factor (CoherentWrite.values (phaseRows ts literal) x ⟨i,j⟩)) =
        eighthRoot ^ (if (ts.get i).inputs.all q then (ts.get i).coefficient else 0) := by
    simp only [CoherentWrite.values, phaseRows, substitute_exact, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    change (PhaseLayer.Kind.T.factor ((ts.get i).inputs.all q)) ^ ((ts.get i).coefficient % 8) = _
    cases (ts.get i).inputs.all q
    · simp only [PhaseLayer.Kind.factor, Bool.false_eq_true, ite_false, one_pow, pow_zero]
    · simp only [PhaseLayer.Kind.factor, ite_true, PhaseLayer.Kind.root]
      exact (eighth_pow_mod _).symm
  unfold PhaseLayer.factor
  rw [Fintype.prod_sigma]
  simp_rw [local_phase]
  rw [Finset.prod_pow_eq_pow_sum, eighth_pow_mod]
  congr 2
  change (∑ i : Fin ts.length, if (ts.get i).inputs.all q then (ts.get i).coefficient else 0) % 8 =
    (evaluatePhase ts q).val
  have sum_eq : (evaluatePhase ts q) =
      ((∑ i : Fin ts.length, if (ts.get i).inputs.all q then (ts.get i).coefficient else 0) : ℕ) := by
    rw [Nat.cast_sum, evaluatePhase]
    simp only [Nat.cast_ite, Nat.cast_zero]
    rw [← List.sum_ofFn]
    change (ts.map (fun t => if t.inputs.all q then (t.coefficient : ZMod 8) else 0)).sum =
      (List.ofFn fun i : Fin ts.length => if ts[i].inputs.all q then (ts[i].coefficient : ZMod 8) else 0).sum
    exact congrArg List.sum
      (List.ofFn_getElem_eq_map ts (fun t => if t.inputs.all q then (t.coefficient : ZMod 8) else 0)).symm
  rw [sum_eq, ZMod.val_natCast]

/-- The factor for the actual lookup is the signed power on the canonical
quotient representative. -/
theorem lookupPhaseRows_exact (k : ℕ) (lo : 3 ≤ k)
    (ts : List (WeightedTerm B)) (literal : B → Poly A) (x : A → Bool) :
    PhaseLayer.factor (fun _ : PhaseRowsIndex (lookupPhase k ts) => .T)
      (CoherentWrite.values (phaseRows (lookupPhase k ts) literal) x) =
      eighthRoot ^ exponent k (weightSum ts fun b => Bank.eval (literal b) x) := by
  rw [phaseRows_exact, lookupPhase_correct k lo, ZMod.val_natCast]
  unfold exponent
  rw [Nat.mod_mod]

end DepthReduction.Efficient.Factory
