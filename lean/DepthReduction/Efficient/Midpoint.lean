module

public import DepthReduction.Junction

/-! # Fusing the two central banks around a Pauli turn

For each monomial the unchanged highest-degree term cancels. The compiler
enumerates terms obtained by removing at least one flipped literal position.
Repeated positions and the constant monomial have their usual XOR semantics.
-/

@[expose] public section

namespace DepthReduction.Efficient
open Bank Slots

def differenceTerm (mask : α → Bool) : List α → Poly α
  | [] => []
  | w::ws =>
    let d := differenceTerm mask ws
    (d.map (w::·)) ++ (if mask w then ws::d else [])

def midpoint (mask : α → Bool) (p : Poly α) := p.flatMap (differenceTerm mask)

private theorem eval_cons_lits (w : α) (ts : Poly α) (v : α → Bool) :
    eval (ts.map (w::·)) v = (v w && eval ts v) := by
  have h := eval_mul (lit w) ts v
  rw [eval_lit] at h
  simpa [mul,lit] using h

theorem differenceTerm_eval (mask v : α → Bool) (ws : List α) :
    eval (differenceTerm mask ws) v = xor (ws.all v) (ws.all (fun w => xor (v w) (mask w))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [differenceTerm,eval_add,eval_cons_lits,ih]
    have nilEval : eval ([] : Poly α) v = false := rfl
    have consEval : eval (ws :: differenceTerm mask ws) v =
        xor (ws.all v) (eval (differenceTerm mask ws) v) := rfl
    cases hm : mask w <;> simp only [hm, Bool.false_eq_true,ite_false,ite_true,nilEval,consEval,ih,List.all_cons]
    all_goals generalize (v w) = a; generalize ws.all v = b
    all_goals generalize (ws.all fun u => xor (v u) (mask u)) = c
    all_goals cases a <;> cases b <;> cases c <;> rfl

theorem midpoint_eval (mask : α → Bool) (p : Poly α) (v : α → Bool) :
    eval (midpoint mask p) v = xor (eval p v) (eval p (fun w => xor (v w) (mask w))) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change eval (differenceTerm mask t ++ midpoint mask ts) v = _
    rw [eval_add,differenceTerm_eval,ih]
    simp only [eval,List.foldr_cons,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem differenceTerm_short (mask : α → Bool) {ws t : List α} (h : t ∈ differenceTerm mask ws) :
    t.length < ws.length := by
  induction ws generalizing t with
  | nil => simp [differenceTerm] at h
  | cons w ws ih =>
    rcases List.mem_append.mp h with hp | hp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      simpa using ih hu
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | h'
        · simp
        · exact (ih h').trans (by simp)
      · simp at hp

theorem midpoint_degree (mask : α → Bool) (p : Poly α) (h : degreeLE p d) :
    degreeLE (midpoint mask p) (d-1) := by
  intro t ht
  obtain ⟨ws,hw,ht⟩ := List.mem_flatMap.mp ht
  have := differenceTerm_short mask ht
  have := h ws hw
  omega

/-- Coefficient of the complete bank–Pauli–bank turn. Any diagonal Pauli
factor can be retained in the Clifford outside the fused bank. -/
theorem turn (mask : α → Bool) (p : Poly α) (v : α → Bool) (coeff : ℂ) :
    phase (eval p v) * coeff * phase (eval p (fun w => xor (v w) (mask w))) =
      coeff * phase (eval (midpoint mask p) v) := by
  rw [midpoint_eval]
  cases eval p v <;> cases eval p (fun w => xor (v w) (mask w)) <;> simp [phase]

end DepthReduction.Efficient
