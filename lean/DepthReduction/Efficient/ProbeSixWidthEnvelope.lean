module

public import DepthReduction.Efficient.ProbeSixRoundWidth

/-! # Width through successive direct six-qubit rounds -/

@[expose] public section

namespace DepthReduction.Efficient.ProbeSix

open Bank Paper.Composition

noncomputable section

/-- Room for the largest of the symbolic and physical per-round constants. -/
def envelopeBase : ℕ := max Efficient.widthBase directRoundWidthConstant + 2

theorem pass_count_step {m : ℕ} (h : 3 < m) :
    passCount m = passCount (pairCount m) + 1 := by
  by_cases four : m ≤ 4
  · obtain rfl : m = 4 := by omega
    simp [passCount, passes, pairCount]
  · have next : ¬pairCount m ≤ 3 := by unfold pairCount; omega
    simp only [passCount, ite_eq_right (Nat.not_le.mpr h), ite_eq_right next]
    rw [passes, ite_eq_right four]

def degreeBudget (c : ActiveChain) : ℕ := envelopeBase * Paper.incidence c

def layoutMass (s : RoundState) : ℕ := Fintype.card s.old.Wire + s.chain.sites

private theorem base_two : 2 ≤ envelopeBase := Nat.le_add_left ..

private theorem base_symbolic : Efficient.widthBase ≤ envelopeBase :=
  (Nat.le_max_left ..).trans (Nat.le_add_right ..)

private theorem base_physical : directRoundWidthConstant ≤ envelopeBase :=
  (Nat.le_max_right ..).trans (Nat.le_add_right ..)

private theorem base_sites : Pairing.blockConstant 10 ≤ envelopeBase :=
  ((Nat.le_max_right (20*incidenceConstant 10) _).trans (Nat.le_succ _)).trans base_symbolic

private theorem positive_budget (c : ActiveChain) : 0 < degreeBudget c := by
  exact Nat.mul_pos (by have := base_two; omega) (Nat.succ_pos _)

theorem degree_budget_step (c : ActiveChain) (arity : ∀ p ∈ c.banks, degreeLE p 10) :
    degreeBudget (Placement.nextChain c.banks c.cut) ≤ (degreeBudget c)^4 := by
  let I := Paper.incidence c
  have counted := Nat.add_le_add_right (Efficient.rewrite_degree c.banks c.cut 10 arity) 1
  have hI : 0 < I := Nat.succ_pos _
  have bound : Paper.incidence (Placement.nextChain c.banks c.cut) ≤ envelopeBase * I^4 := by
    change (OccurrenceGraph.graph (rewrite c.cut c.banks) Pairing.nextCut).degree + 1 ≤ _
    apply counted.trans
    change 20*incidenceConstant 10 * I^4 + 1 ≤ _
    calc
      _ ≤ (20*incidenceConstant 10+1)*I^4 := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ hI) _
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.le_max_left ..) 1).trans base_symbolic)
  change envelopeBase * _ ≤ (envelopeBase * I)^4
  rw [mul_pow]
  have pow : envelopeBase * envelopeBase ≤ envelopeBase^4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (one_le_two.trans base_two) (by decide)
  exact (Nat.mul_le_mul_left _ bound).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ pow)

-- The extra register can be moved or relabelled by any exact physical pass.
theorem layout_mass_step (s t : RoundState)
    (same : t.chain = Placement.nextChain s.chain.banks s.chain.cut)
    (arity : ∀ p ∈ s.chain.banks, degreeLE p 10)
    (resource : Fintype.card t.old.Wire ≤
      Fintype.card s.old.Wire + s.chain.sites * directRoundWidthConstant * Paper.incidence s.chain^5) :
    layoutMass t ≤ layoutMass s * (degreeBudget s.chain)^6 := by
  let W := Fintype.card s.old.Wire
  let L := s.chain.sites
  let I := Paper.incidence s.chain
  have hI : 1 ≤ I := Nat.succ_pos _
  have hK : 1 ≤ envelopeBase := one_le_two.trans base_two
  have one : 1 ≤ (degreeBudget s.chain)^6 := Nat.one_le_pow _ _ (positive_budget _)
  have next : t.chain.sites ≤ L*(Pairing.blockConstant 10*I^5) := by
    rw [same]
    exact Efficient.rewrite_sites s.chain.banks s.chain.cut 10 arity
  have add : (directRoundWidthConstant + Pairing.blockConstant 10) ≤ envelopeBase^6 := by
    calc
      _ ≤ 2 * envelopeBase := by
        rw [Nat.two_mul]
        exact Nat.add_le_add base_physical base_sites
      _ ≤ envelopeBase^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ base_two
      _ ≤ _ := Nat.pow_le_pow_right hK (by decide)
  have degree : I^5 ≤ I^6 := Nat.pow_le_pow_right hI (by decide)
  change Fintype.card t.old.Wire + t.chain.sites ≤ (W + L) * (degreeBudget s.chain)^6
  calc
    _ ≤ W + L * directRoundWidthConstant * I^5 + L * (Pairing.blockConstant 10 * I^5) :=
      Nat.add_le_add resource next
    _ = W + L * ((directRoundWidthConstant + Pairing.blockConstant 10) * I^5) := by ring
    _ ≤ W * (degreeBudget s.chain)^6 + L * (envelopeBase^6 * I^6) := by
      apply Nat.add_le_add
      · simpa only [Nat.mul_one] using Nat.mul_le_mul_left W one
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul add degree)
    _ = _ := by
      change W * (envelopeBase*I)^6 + _ = (W+L) * (envelopeBase*I)^6
      rw [mul_pow, Nat.add_mul]

/-- For each solved step use the concrete retained register bound. The
estimate does not depend on a choice of layout or contraction. -/
theorem telescope_width (states : ℕ → RoundState) (r : ℕ)
    (moves : ∀ j < r, (states (j+1)).chain = Placement.nextChain (states j).chain.banks (states j).chain.cut)
    (arity : ∀ j < r, ∀ p ∈ (states j).chain.banks, degreeLE p 10)
    (resource : ∀ j < r, Fintype.card (states (j+1)).old.Wire ≤ Fintype.card (states j).old.Wire +
      (states j).chain.sites * directRoundWidthConstant * Paper.incidence (states j).chain^5) :
    layoutMass (states r) ≤ layoutMass (states 0) * (degreeBudget (states 0).chain)^(2*(4^r-1)) := by
  let D := degreeBudget (states 0).chain
  have bounds (j : ℕ) (hj : j ≤ r) :
      degreeBudget (states j).chain ≤ D^(4^j) ∧
        layoutMass (states j) ≤ layoutMass (states 0) * D^(2*(4^j-1)) := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      have small : j < r := hj
      obtain ⟨deg, width⟩ := ih (Nat.le_of_lt small)
      have next := layout_mass_step (states j) (states (j+1)) (moves j small) (arity j small) (resource j small)
      constructor
      · calc
          _ ≤ (degreeBudget (states j).chain)^4 := by
            rw [moves j small]
            exact degree_budget_step (states j).chain (arity j small)
          _ ≤ (D^(4^j))^4 := Nat.pow_le_pow_left deg _
          _ = _ := by rw [← pow_mul, pow_succ 4]
      · calc
          _ ≤ layoutMass (states j) * (degreeBudget (states j).chain)^6 := next
          _ ≤ (layoutMass (states 0) * D^(2*(4^j-1))) * (D^(4^j))^6 :=
            Nat.mul_le_mul width (Nat.pow_le_pow_left deg _)
          _ = _ := by
            rw [← pow_mul, Nat.mul_assoc, ← pow_add, pow_succ 4]
            congr 2
            have pos : 1 ≤ 4^j := Nat.one_le_pow _ _ (by decide)
            omega
  exact (bounds r le_rfl).2

theorem width_by_pass_count (states : ℕ → RoundState) (r : ℕ)
    (stop : r ≤ passCount (states 0).chain.banks.length)
    (moves : ∀ j < r, (states (j+1)).chain = Placement.nextChain (states j).chain.banks (states j).chain.cut)
    (arity : ∀ j < r, ∀ p ∈ (states j).chain.banks, degreeLE p 10)
    (resource : ∀ j < r, Fintype.card (states (j+1)).old.Wire ≤ Fintype.card (states j).old.Wire +
      (states j).chain.sites * directRoundWidthConstant * Paper.incidence (states j).chain^5) :
    layoutMass (states r) ≤ layoutMass (states 0) *
      (degreeBudget (states 0).chain)^(8*((states 0).chain.banks.length+1)^2) := by
  apply (telescope_width states r moves arity resource).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (positive_budget _)
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 4) stop).trans (passCount_square _)
  omega

end
end DepthReduction.Efficient.ProbeSix
