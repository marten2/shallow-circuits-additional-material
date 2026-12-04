module

public import DepthReduction.Efficient.TerminalBellProduct

/-! # Separating Clifford terms from coded monomials -/

@[expose] public section

namespace DepthReduction.Efficient.TerminalBellBank

variable {A : Type}

/-- Terms whose signs can be realized using only Clifford gates. -/
inductive LowTerm (A : Type) where
  | constant
  | linear (a : A)
  | quadratic (a b : A)

def LowTerm.literals : LowTerm A → List A
  | .constant => []
  | .linear a => [a]
  | .quadratic a b => [a,b]

/-- Classify each occurrence by its literal count, preserving the order
within each bank. -/
def splitTerms : Bank.Poly A → List (LowTerm A) × List (Monomial A)
  | [] => ([],[])
  | t :: p =>
    let (low, high) := splitTerms p
    match t with
    | [] => (.constant :: low, high)
    | [a] => (.linear a :: low, high)
    | [a,b] => (.quadratic a b :: low, high)
    | a :: b :: c :: rest => (low, (a,b :: c :: rest) :: high)

private theorem eval_cons (t : List A) (p : Bank.Poly A) (x : A → Bool) :
    Bank.eval (t :: p) x = xor (t.all x) (Bank.eval p x) := rfl

/-- The parities of both banks combine to the value of the original polynomial. -/
theorem split_eval (p : Bank.Poly A) (x : A → Bool) :
    xor (Bank.eval ((splitTerms p).1.map LowTerm.literals) x)
      (Bank.eval ((splitTerms p).2.map literals) x) = Bank.eval p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp only [splitTerms, List.map_cons, LowTerm.literals, eval_cons, Bool.xor_assoc, ih]
    · simp only [splitTerms, List.map_cons, LowTerm.literals, eval_cons, Bool.xor_assoc, ih]
    · simp only [splitTerms, List.map_cons, LowTerm.literals, eval_cons, Bool.xor_assoc, ih]
    · simp only [splitTerms, List.map_cons, literals, eval_cons, Bool.xor_left_comm, ih]

private theorem split_high_spec (p : Bank.Poly A) (t : Monomial A) (ht : t ∈ (splitTerms p).2) :
    3 ≤ t.2.length+1 ∧ literals t ∈ p := by
  induction p with
  | nil => exact False.elim (List.not_mem_nil ht)
  | cons m p ih =>
    have retain (h : t ∈ (splitTerms p).2) : 3 ≤ t.2.length+1 ∧ literals t ∈ m :: p :=
      ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
    rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact retain ht
    · exact retain ht
    · exact retain ht
    · change t ∈ (a,b :: c :: rest) :: (splitTerms p).2 at ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact ⟨by simp, List.mem_cons_self ..⟩
      · exact retain h

theorem split_high_arity (p : Bank.Poly A) (t : Monomial A) (ht : t ∈ (splitTerms p).2) :
    3 ≤ t.2.length+1 :=
  (split_high_spec p t ht).1

/-- Every coded monomial inherits the original polynomial's degree bound. -/
theorem split_high_degree (p : Bank.Poly A) {d : ℕ} (hp : Bank.degreeLE p d)
    (t : Monomial A) (ht : t ∈ (splitTerms p).2) : t.2.length+1 ≤ d :=
  hp (literals t) (split_high_spec p t ht).2

end DepthReduction.Efficient.TerminalBellBank
