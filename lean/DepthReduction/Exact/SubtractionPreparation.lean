module

public import DepthReduction.Exact.CarryLookahead

/-! # Generate and propagate wires for modular subtraction -/

@[expose] public section

namespace DepthReduction.Exact.SubtractionPreparation

open Circuit

abbrev Words (k : ℕ) := Fin k ⊕ Fin k
abbrev Flags (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)

/-- Place the subtrahend on the left and the minuend on the right. -/
def encode (a b : BitVec k) : Words k → Bool :=
  Sum.elim (fun i => a.getLsbD i.val) (fun i => b.getLsbD i.val)

/-- Subtraction is addition with the left word complemented and carry-in one. -/
def flags (v : Words k → Bool) : Flags k → Bool
  | .inl _ => true
  | .inr (.inl i) => v (.inr i) && !v (.inl i)
  | .inr (.inr i) => xor (v (.inr i)) (!v (.inl i))

/-- Each flag requires at most three terms of degree at most two. -/
def rows (k : ℕ) : Flags k → Bank.Poly (Words k)
  | .inl _ => [[]]
  | .inr (.inl i) => [[.inr i], [.inr i, .inl i]]
  | .inr (.inr i) => [[], [.inr i], [.inl i]]

theorem rows_correct (k : ℕ) : CoherentWrite.values (rows k) = flags := by
  funext v j
  rcases j with u | (i | i)
  · simp [CoherentWrite.values, rows, flags, Bank.eval]
  all_goals
    simp only [CoherentWrite.values, rows, flags, Bank.eval, List.foldr_cons, List.foldr_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false]
    cases v (.inr i) <;> cases v (.inl i) <;> rfl

theorem rows_degree (k : ℕ) (j : Flags k) : Bank.degreeLE (rows k j) 2 := by
  intro t ht
  rcases j with u | (i | i)
  all_goals
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp

/-- Clean ordinary XOR write of the flag register. It can be applied a
second time with the operands held fixed to erase those flags. -/
theorem write (k : ℕ) :
    ∃ p : Program (BoundedWrite.Wires (rows k)),
      depth p ≤ 4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (rows k))) + 269 ∧
      FanoutExpansion.OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ CoherentWrite.move flags CoherentWrite.controls) := by
  obtain ⟨p, dep, ordinary, action⟩ := BoundedWrite.expand (rows k) 2 (rows_degree k)
  refine ⟨p, ?_, ordinary, fun ψ => ?_⟩
  · have h : Nat.clog 2 (2 + 1) = 2 := rfl
    rw [h] at dep
    omega
  · rw [action, CoherentWrite.write_exact, rows_correct]
    rfl

/-- Use the carry-in wire for indices outside the word. Each output
prefix uses only the indices below that output. -/
def generateWire (k j : ℕ) : Flags k :=
  if h : j < k then .inr (.inl ⟨j, h⟩) else .inl ()

def propagateWire (k j : ℕ) : Flags k :=
  if h : j < k then .inr (.inr ⟨j, h⟩) else .inl ()

private theorem lookahead_congr (g p g' p' : ℕ → Bool) (cin : Bool) (n : ℕ)
    (hg : ∀ j < n, g j = g' j) (hp : ∀ j < n, p j = p' j) :
    CarryLookahead.lookahead g p cin n = CarryLookahead.lookahead g' p' cin n := by
  induction n with
  | zero => simp [CarryLookahead.lookahead]
  | succ n ih =>
    rw [CarryLookahead.lookahead_succ, CarryLookahead.lookahead_succ,
      hg n (Nat.lt_succ_self _), hp n (Nat.lt_succ_self _)]
    rw [ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)) (fun j hj => hp j (Nat.lt_succ_of_lt hj))]

/-- Once flags have been prepared, each result bit is the XOR of its
propagate flag and the preceding carry. -/
def resultRows (k : ℕ) : Words k → Bank.Poly (Words k ⊕ Flags k)
  | .inl i => [[.inl (.inl i)]]
  | .inr i =>
    [[.inr (propagateWire k i.val)]] ++
      (CarryLookahead.polynomial (generateWire k) (propagateWire k) (.inl ()) i.val).map
        (List.map Sum.inr)

private theorem eval_map {A B : Type} (p : Bank.Poly A) (f : A → B) (x : B → Bool) :
    Bank.eval (p.map (List.map f)) x = Bank.eval p (x ∘ f) := by
  simp [Bank.eval, List.foldr_map]

theorem result_correct (a b : BitVec k) :
    CoherentWrite.values (resultRows k) (Sum.elim (encode a b) (flags (encode a b))) =
      encode a (b - a) := by
  funext j
  cases j with
  | inl i => simp [CoherentWrite.values, resultRows, Bank.eval, encode]
  | inr i =>
    unfold CoherentWrite.values resultRows
    rw [Bank.eval_add, eval_map, CarryLookahead.polynomial_eval]
    simp only [Bank.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      Bool.and_true, Bool.xor_false]
    change xor (flags (encode a b) (propagateWire k i.val))
      (CarryLookahead.lookahead (flags (encode a b) ∘ generateWire k)
        (flags (encode a b) ∘ propagateWire k) true i.val) = (b - a).getLsbD i.val
    have gen (j : ℕ) (hj : j < k) :
        flags (encode a b) (generateWire k j) = (b.getLsbD j && (~~~a).getLsbD j) := by
      simp [generateWire, hj, flags, encode]
    have prop (j : ℕ) (hj : j < k) :
        flags (encode a b) (propagateWire k j) = xor (b.getLsbD j) ((~~~a).getLsbD j) := by
      simp [propagateWire, hj, flags, encode]
    rw [prop i.val i.isLt, CarryLookahead.subtract_bit i.isLt b a]
    rw [lookahead_congr (flags (encode a b) ∘ generateWire k) (flags (encode a b) ∘ propagateWire k) _ _ true i.val
      (fun j hj => gen j (hj.trans i.isLt)) (fun j hj => prop j (hj.trans i.isLt))]
    exact Bool.xor_assoc _ _ _

theorem result_degree (k : ℕ) (j : Words k) : Bank.degreeLE (resultRows k j) (k + 1) := by
  intro t ht
  cases j with
  | inl i =>
    obtain rfl := List.mem_singleton.mp ht
    simp
  | inr i =>
    rcases List.mem_append.mp ht with h | h
    · obtain rfl := List.mem_singleton.mp h
      simp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      rw [List.length_map]
      exact ((CarryLookahead.polynomial_bounds ..).2 q hq).trans (Nat.succ_le_succ i.isLt.le)

theorem result_write (k : ℕ) :
    ∃ p : Program (BoundedWrite.Wires (resultRows k)),
      depth p ≤ 100 * Nat.clog 2 (k + 2) +
        4 * Nat.clog 2 (Fintype.card (BoundedWrite.Wires (resultRows k))) + 69 ∧
      FanoutExpansion.OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput
        (ψ ∘ CoherentWrite.move (CoherentWrite.values (resultRows k)) CoherentWrite.controls) := by
  obtain ⟨p, dep, ordinary, action⟩ := BoundedWrite.expand (resultRows k) (k + 1) (result_degree k)
  refine ⟨p, by simpa only [Nat.add_assoc] using dep, ordinary, fun ψ => ?_⟩
  rw [action, CoherentWrite.write_exact]
  rfl

end DepthReduction.Exact.SubtractionPreparation
