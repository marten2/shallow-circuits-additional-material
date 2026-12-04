module

public import DepthReduction.Efficient.TerminalBellCoherent

/-! # A bank of coded terminal monomials shares two T clocks -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

open Circuit Circuit.FamilyPreparation

noncomputable section

set_option synthInstance.maxSize 4096

variable {A : Type}

abbrev Monomial (A : Type) := A × List A

def literals (t : Monomial A) : List A := t.1 :: t.2

abbrev MonomialWire (t : Monomial A) := Physical t.2.length

def monomialClocks (t : Monomial A) : Pivots.NamedClocks (MonomialWire t) 2 :=
  groupedClocks t.2.length

def monomialWord (t : Monomial A) (x : A → Bool) : Fin (t.2.length+1) → Bool :=
  x ∘ (literals t).get

def monomialState (t : Monomial A) (x : A → Bool) : Ket (MonomialWire t) :=
  branchInput t.2.length (monomialWord t x)
    (Factory.codedAmplitude t.2.length (Factory.Encoded.normalization t.2.length))

private theorem monomial_exact (t : Monomial A) (x : A → Bool) (arity : 3 ≤ t.2.length+1) :
    run (monomialClocks t).program (monomialState t x) =
      Slots.phase ((literals t).all x) • monomialState t x := by
  have h := grouped_eigen_word t.2.length (monomialWord t x) _
    (Factory.Coded.amplitude_shift_all t.2.length arity)
  have eq : (List.ofFn (monomialWord t x)).all id = (literals t).all x := by
    change (List.ofFn (n := (literals t).length) (x ∘ (literals t).get)).all id = _
    rw [← List.map_ofFn, List.ofFn_get, List.all_map]
    rfl
  rw [eq] at h
  exact h

/-- All coded monomials and all their subset registers use the same clock
pair. Repeated occurrences occupy distinct wires in the bundle. -/
def bankClocks (ts : List (Monomial A)) : Pivots.NamedClocks (Bundle MonomialWire ts) 2 :=
  FamilyClocks.batch MonomialWire monomialClocks ts

def bankState (ts : List (Monomial A)) (x : A → Bool) : Ket (Bundle MonomialWire ts) :=
  product MonomialWire (fun t => monomialState t x) ts

private theorem product_exact (ts : List (Monomial A)) (x : A → Bool)
    (arity : ∀ t ∈ ts, 3 ≤ t.2.length+1) :
    product MonomialWire (fun t => run (monomialClocks t).program (monomialState t x)) ts =
      Slots.phase (Bank.eval (ts.map literals) x) • bankState ts x := by
  induction ts with
  | nil => funext z; simp [product,bankState,Bank.eval,Slots.phase]
  | cons t ts ih =>
    change tensor (run (monomialClocks t).program (monomialState t x))
      (product MonomialWire (fun u => run (monomialClocks u).program (monomialState u x)) ts) =
      Slots.phase (xor ((literals t).all x) (Bank.eval (ts.map literals) x)) •
        tensor (monomialState t x) (bankState ts x)
    rw [monomial_exact t x (arity t (List.mem_cons_self ..)),
      ih (fun u hu => arity u (List.mem_cons_of_mem _ hu))]
    funext w
    simp only [tensor,Pi.smul_apply,smul_eq_mul]
    cases (literals t).all x <;> cases Bank.eval (ts.map literals) x <;> simp [Slots.phase]

theorem bank_exact (ts : List (Monomial A)) (x : A → Bool)
    (arity : ∀ t ∈ ts, 3 ≤ t.2.length+1) :
    run (bankClocks ts).program (bankState ts x) =
      Slots.phase (Bank.eval (ts.map literals) x) • bankState ts x := by
  rw [bankClocks,bankState,FamilyClocks.batch_exact]
  exact product_exact ts x arity

instance bankFinite : (ts : List (Monomial A)) → Fintype (Bundle MonomialWire ts)
  | [] => inferInstanceAs (Fintype Empty)
  | t :: ts => by
    letI := bankFinite ts
    exact inferInstanceAs (Fintype (MonomialWire t ⊕ Bundle MonomialWire ts))

/-- Only the middle is charged here. Its exteriors are certified Clifford
by the named pivot compiler. -/
theorem bank_middle_depth (ts : List (Monomial A)) :
    depth (bankClocks ts).middlePivot = 7 :=
  (bankClocks ts).middlePivot_depth

theorem bank_pivot_exact (ts : List (Monomial A)) (x : A → Bool)
    (arity : ∀ t ∈ ts, 3 ≤ t.2.length+1) :
    let c := bankClocks ts
    run (c.firstPivot ++ c.middlePivot ++ c.lastPivot) (cleanInput (bankState ts x)) =
      cleanInput (Slots.phase (Bank.eval (ts.map literals) x) • bankState ts x) := by
  dsimp only
  rw [Pivots.NamedClocks.pivot_exact, bank_exact ts x arity]

end

end DepthReduction.Efficient.TerminalBellBank
