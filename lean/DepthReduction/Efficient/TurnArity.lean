module

public import DepthReduction.Efficient.TerminalTurn

/-! # Arity and space budgets for the fused bank sequence -/

@[expose] public section

namespace DepthReduction.Efficient.Turn

open Bank

variable {W : Type*}

private theorem difference_length (mask : W → Bool) (term : List W) :
    (differenceTerm mask term).length ≤ 2^term.length - 1 := by
  induction term with
  | nil => exact Nat.zero_le _
  | cons w term ih =>
    have hp : 0 < 2^term.length := Nat.pow_pos (by decide)
    cases selected : mask w <;> simp [differenceTerm, selected, Nat.pow_succ] <;> omega

theorem midpoint_length (mask : W → Bool) (p : Poly W) (d : ℕ) (h : degreeLE p d) :
    (midpoint mask p).length ≤ 2^d * p.length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (h t (by simp))
    have count := (difference_length mask t).trans ((Nat.sub_le _ _).trans scale)
    have rest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change (differenceTerm mask t ++ midpoint mask ts).length ≤ 2^d * (ts.length+1)
    rw [List.length_append, Nat.mul_succ, Nat.add_comm (2^d*ts.length)]
    exact Nat.add_le_add count rest

/-- The degree of every sign bank is within the forward arity budget. -/
theorem schedule_degree (cut : ℕ → Boundary W) (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (d j : ℕ) (ps : List (Poly W)) (h : ∀ p ∈ ps, degreeLE p d) :
    ∀ p, Step.bank p ∈ schedule cut mask weight true j ps → degreeLE p d := by
  induction ps generalizing j with
  | nil => simp [schedule]
  | cons q qs ih =>
    have head := h q (by simp)
    cases qs with
    | nil =>
      intro p hp
      have eq : p = midpoint mask q := by simpa [schedule] using hp
      subst p
      exact fun term mem => (midpoint_degree mask q head term mem).trans (Nat.sub_le _ _)
    | cons r rs =>
      intro p hp
      simp [schedule] at hp
      rcases hp with rfl | rest | rfl
      · exact head
      · exact ih (j+1) (fun b hb => h b (List.mem_cons_of_mem _ hb)) p rest
      · exact head

/-- Number of terms allocated private terminal resources. -/
def termCount : List (Step W) → ℕ
  | [] => 0
  | .bank p :: ss => p.length + termCount ss
  | .other _ :: ss => termCount ss

theorem term_count_append (ss ts : List (Step W)) :
    termCount (ss ++ ts) = termCount ss + termCount ts := by
  induction ss with
  | nil => simp [termCount]
  | cons st ss ih => cases st <;> simp [termCount, ih, Nat.add_assoc]

/-- Summing over all five banks increases the number of term occurrences by
a fixed factor at bounded physical arity, including the midpoint expansion. -/
theorem schedule_terms (cut : ℕ → Boundary W) (mask : W → Bool) (weight : (W → Bool) → ℂ)
    (d j : ℕ) (ps : List (Poly W)) (h : ∀ p ∈ ps, degreeLE p d) :
    termCount (schedule cut mask weight true j ps) ≤ (2 + 2^d) * (ps.map List.length).sum := by
  induction ps generalizing j with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have head := h p (by simp)
    cases ps with
    | nil =>
      have count := midpoint_length mask p d head
      change (midpoint mask p).length + 0 ≤ (2+2^d) * (p.length+0)
      simp only [Nat.add_zero]
      exact count.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    | cons q qs =>
      have rest := ih (j+1) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ends : p.length + p.length ≤ (2 + 2^d) * p.length := by
        rw [← Nat.two_mul]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      simp only [schedule, term_count_append, termCount, Nat.add_zero, List.map_cons, List.sum_cons, Nat.mul_add]
      simp only [List.map_cons, List.sum_cons, Nat.mul_add] at rest
      omega

end DepthReduction.Efficient.Turn
