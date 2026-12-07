module

public import DepthReduction.Exact.VasconcelosOAA
public import DepthReduction.Manuscript.ClassicalReadout

/-! # Phase kickback from an exact comparison flag

Only a zero-initialized flag and its exact XOR evaluator are needed.
The diagonal clock reads the flag without changing the clean workspace.
-/

@[expose] public section

namespace DepthReduction.Exact.Vasconcelos

open Circuit NativeBank FanoutExpansion Manuscript.Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

omit [Fintype L] in
/-- Read a Boolean predicate into a clean flag by XOR, apply its
diagonal phase action, and erase the flag by the same computation.
Every assertion is on arbitrary logical kets. -/
theorem apply_flag_phase (p : Program ((L ⊕ Unit) ⊕ R)) (d : Program (L ⊕ Unit))
    (op : OrdinaryProgram p) (od : OrdinaryProgram d)
    (pred : (L → Bool) → Bool) (phase : (L ⊕ Unit → Bool) → ℂ)
    (eval : ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (fun x (_ : Unit) => pred x)))
    (diag : ∀ (ψ : Ket (L ⊕ Unit)) x, run d ψ x = phase x * ψ x) :
    ∃ q : Program (L ⊕ (Unit ⊕ R)),
      OrdinaryProgram q ∧ depth q = 2*depth p+depth d ∧
      gateCount q = 2*gateCount p+gateCount d ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput
        (fun x => phase (Sum.elim x (fun _ => pred x)) * ψ x) := by
  let shift := xorWrite (fun x (_ : Unit) => pred x)
  let e := Equiv.sumAssoc L Unit R
  let gate := parallel d ([] : Program R)
  let q := (p++gate++p).map (Layer.rename e.toEmbedding)
  have dv : depth gate = depth d := by
    simp only [gate, parallel_depth, show depth ([] : Program R) = 0 from rfl, Nat.max_zero]
  refine ⟨q, ordinary_rename _ (ordinary_append
    (ordinary_append op (ordinary_parallel d [] od (by simp [OrdinaryProgram]))) op), ?_, ?_, ?_⟩
  · have eq : depth q = depth p+depth gate+depth p := by
      simp only [q, depth, List.length_map, List.length_append]
    omega
  · simp only [q, gate, gateCount_rename, gateCount_append, gateCount_parallel, gateCount_nil, add_zero]
    omega
  · intro ψ
    rw [show q = _ from rfl, ←nested_input (A := Unit) (B := R) ψ, rename_run]
    simp only [run_append, eval, gate, logical_action]
    let op (x : L ⊕ Unit → Bool) := phase x * cleanInput (A := Unit) ψ (shift x)
    have calcDiag : run d (cleanInput (A := Unit) ψ ∘ shift) = op := by
      funext x
      exact diag _ _
    change relabel e (cleanInput (run d (cleanInput ψ ∘ shift) ∘ shift)) = _
    rw [calcDiag, ←nested_input (A := Unit) (B := R)]
    apply congrArg (relabel e)
    apply congrArg cleanInput
    funext x
    have invol : shift (shift x) = x := by
      funext i
      rcases i with i | ⟨⟩
      · rfl
      · change xor (xor (x (.inr ())) (pred (x ∘ Sum.inl))) (pred (x ∘ Sum.inl)) = _
        cases x (.inr ()) <;> cases pred (x ∘ Sum.inl) <;> rfl
    change phase (shift x) * cleanInput ψ (shift (shift x)) =
      cleanInput (fun w => phase (Sum.elim w (fun _ => pred w)) * ψ w) x
    rw [invol]
    by_cases h : x (.inr ()) = false
    · have hz : ∀ a : Unit, x (.inr a) = false := fun ⟨⟩ => h
      have shift_on : shift x = Sum.elim (x ∘ Sum.inl) (fun _ => pred (x ∘ Sum.inl)) := by
        funext i
        rcases i with i | ⟨⟩
        · rfl
        · change xor (x (.inr ())) _ = _
          rw [h, Bool.false_xor]
          rfl
      simp [cleanInput, hz, shift_on]
    · have hz : ¬ ∀ a : Unit, x (.inr a) = false := fun h' => h (h' ())
      simp [cleanInput, hz]

/-- The all-zero reflection can be realized from any exact zero-test
XOR comparator at linear cost in its depth and gate-count bounds.
The comparison workspace receives zero input on every call. -/
theorem reflect_from_comparator {D A R : Type} [Fintype D] [Fintype A] [Fintype R]
    [DecidableEq D] [DecidableEq A] [DecidableEq R]
    (p : Program (((D ⊕ A) ⊕ Unit) ⊕ R)) (op : OrdinaryProgram p)
    (eval : ∀ ψ, run p (cleanInput ψ) = cleanInput
      (ψ ∘ xorWrite (fun (x : D ⊕ A → Bool) (_ : Unit) => decide (∀ a, x (.inr a) = false)))) :
    ∃ q : Program ((D ⊕ A) ⊕ (Unit ⊕ R)), OrdinaryProgram q ∧
      depth q = 2*depth p+2 ∧ gateCount q = 2*gateCount p+2 ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (zeroReflection ψ) := by
  let z := serial (zGate (.inr () : (D ⊕ A) ⊕ Unit))
  have zo : OrdinaryProgram z := by
    intro l hl g hg
    simp only [z, zGate, serial, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> (obtain rfl := List.mem_singleton.mp hg; trivial)
  have step (ψ : Ket ((D ⊕ A) ⊕ Unit)) (x : (D ⊕ A) ⊕ Unit → Bool) :
      run z ψ x = Slots.phase (x (.inr ())) * ψ x := by
    rw [show z = _ from rfl, run_serial, zGate_act]
  obtain ⟨q, oq, dq, cq, aq⟩ := apply_flag_phase p z op zo
    (fun x => decide (∀ a, x (.inr a) = false)) (fun x => Slots.phase (x (.inr ()))) eval step
  refine ⟨q, oq, dq, cq, fun ψ => ?_⟩
  rw [aq]
  apply congrArg cleanInput
  funext x
  by_cases h : ∀ a : A, x (.inr a) = false <;> simp [zeroReflection, h, Slots.phase]

end
end DepthReduction.Exact.Vasconcelos
