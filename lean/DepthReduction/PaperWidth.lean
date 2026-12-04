module

public import DepthReduction.RewritePost
public import DepthReduction.GeneratedMiddle
public import DepthReduction.SeedIncidence

/-! # Width of the actual reduced bank chain

The graph is recomputed from the output of each pass. Arity twelve suffices
throughout, so the constant in the iterated bound is independent of the source.
-/

@[expose] public section

namespace DepthReduction.Paper
open Bank OccurrenceGraph

/-- The maximum of the two per-pass constants with room for the additive
one in the incidence parameter. -/
def widthBase := max (Pairing.blockConstant 12) (Pairing.degreeConstant 12) + 1

def step (c : ActiveChain) : ActiveChain :=
  ⟨Pairing.Wire,Pairing.rewrite c.cut c.banks,Pairing.nextCut⟩

def sourceChain (ls : List (Seed.Layer n)) : ActiveChain :=
  ⟨Seed.Wire n,Seed.emit 0 (fun _ => []) ls,Seed.cut⟩

def ArityOK (c : ActiveChain) := ∀ p ∈ c.banks, degreeLE p 12
noncomputable def incidence (c : ActiveChain) := (graph c.banks c.cut).degree+1

theorem widthBase_pos : 1 ≤ widthBase := Nat.le_add_left ..

theorem step_arity (c : ActiveChain) : ArityOK (step c) := Pairing.emit_arity c.cut 0 _ c.banks

theorem step_counts (c : ActiveChain) (h : ArityOK c) :
    incidence (step c) ≤ widthBase * incidence c ^ 4 ∧
      (step c).sites ≤ widthBase * c.sites * incidence c ^ 5 := by
  constructor
  · have bound := Pairing.rewrite_degree c.banks c.cut 12 h
    change (graph (Pairing.rewrite c.cut c.banks) Pairing.nextCut).degree+1 ≤ widthBase * incidence c ^ 4
    have leConst : Pairing.degreeConstant 12+1 ≤ widthBase := Nat.add_le_add_right (Nat.le_max_right ..) 1
    apply (Nat.add_le_add_right bound 1).trans
    change Pairing.degreeConstant 12*incidence c^4+1 ≤ _
    calc
      _ ≤ (Pairing.degreeConstant 12+1)*incidence c^4 := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _
      _ ≤ _ := Nat.mul_le_mul_right _ leConst
  · apply (Pairing.rewrite_sites c.banks c.cut 12 h).trans
    change c.sites*(Pairing.blockConstant 12*incidence c^5) ≤ _
    rw [← Nat.mul_assoc,Nat.mul_comm c.sites]; gcongr
    exact (Nat.le_max_left ..).trans (Nat.le_succ _)

private noncomputable def counts (c : ActiveChain) (h : ArityOK c) : Counts widthBase where
  sites j := (step^[j] c).sites
  incidence j := incidence (step^[j] c)
  pair_incidence j := by
    rw [Function.iterate_succ_apply']
    exact (step_counts _ (by cases j with
      | zero => exact h
      | succ j => rw [Function.iterate_succ_apply']; exact step_arity _)).1
  pair_sites j := by
    rw [Function.iterate_succ_apply']
    exact (step_counts _ (by cases j with
      | zero => exact h
      | succ j => rw [Function.iterate_succ_apply']; exact step_arity _)).2

/-- Before a pairing pass both the number of sites and its fanout in the
prior incidence graph contribute to the number of fresh registers. -/
theorem intermediate_work (c : ActiveChain) (h : ArityOK c) (j : ℕ) (hj : j < passes c.banks.length) :
    (step^[j] c).sites * incidence (step^[j] c)^5 ≤
      c.sites*(widthBase*(incidence c+1))^(2*(c.banks.length+1)^2) := by
  let B := widthBase*(incidence c+1)
  obtain ⟨boundI,boundL⟩ := (counts c h).envelopes widthBase_pos j
  have i : incidence (step^[j] c) ≤ B^(4^j) := (Nat.le_mul_of_pos_left _ widthBase_pos).trans boundI
  calc
    _ ≤ (c.sites * B^(2*(4^j-1))) * (B^(4^j))^5 :=
      Nat.mul_le_mul boundL (Nat.pow_le_pow_left i _)
    _ ≤ _ := by
      rw [mul_assoc,← pow_mul,← pow_add]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (Nat.mul_pos widthBase_pos (Nat.succ_pos _))
      have h4 := (Nat.pow_le_pow_right (by decide : 0 < 4) hj).trans (passes_square _)
      rw [pow_succ] at h4
      omega

/-- Applies to terminal and intermediate passes, including a short unreduced seed. -/
theorem intermediate_sites (c : ActiveChain) (h : ArityOK c) (j : ℕ) (hj : j ≤ passes c.banks.length) :
    (step^[j] c).sites ≤ c.sites*(widthBase*(incidence c+1))^(2*(c.banks.length+1)^2) := by
  apply ((counts c h).envelopes widthBase_pos j).2.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.mul_pos widthBase_pos (Nat.succ_pos _))
  have h4 := (Nat.pow_le_pow_right (by decide : 0 < 4) hj).trans (passes_square _)
  omega

private theorem rounds_eq (ps : List (Poly Pairing.Wire)) (j : ℕ) :
    step^[j] (⟨Pairing.Wire,ps,Pairing.nextCut⟩ : ActiveChain) =
      ⟨Pairing.Wire,Pairing.rounds j ps,Pairing.nextCut⟩ := by
  induction j generalizing ps with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih _

def reducedChain (ls : List (Seed.Layer n)) : ActiveChain :=
  match Seed.reduce ls with
  | .inl ps => ⟨Seed.Wire n,ps,Seed.cut⟩
  | .inr ps => ⟨Pairing.Wire,ps,Pairing.nextCut⟩

theorem actual_chain (ls : List (Seed.Layer n)) :
    reducedChain ls = step^[passes (sourceChain ls).banks.length] (sourceChain ls) := by
  let c := sourceChain ls
  by_cases short : c.banks.length ≤ 4
  · rw [show passes c.banks.length = 0 by rw [passes,ite_eq_left short]]
    simp only [reducedChain,Seed.reduce,show (Seed.emit 0 (fun _ => []) ls).length ≤ 4 from short,ite_true]
    rfl
  · have longer : ¬(Seed.emit 0 (fun _ => []) ls).length ≤ 4 := short
    simp only [reducedChain,Seed.reduce,ite_eq_right longer]
    rw [show passes c.banks.length = passes (pairCount c.banks.length)+1 by rw [passes,ite_eq_right short]]
    rw [Function.iterate_succ_apply]
    change _ = step^[passes (pairCount c.banks.length)] (⟨_,Pairing.rewrite c.cut c.banks,Pairing.nextCut⟩ : ActiveChain)
    rw [rounds_eq]
    have length_eq : (Pairing.rewrite c.cut c.banks).length = pairCount c.banks.length := Pairing.emit_length ..
    rw [← length_eq]
    rfl

private theorem reduced_sites (ls : List (Seed.Layer n)) (sites degree : ℕ)
    (hL : (sourceChain ls).sites ≤ sites) (ha : (graph (sourceChain ls).banks (sourceChain ls).cut).degree ≤ degree) :
    (reducedChain ls).sites ≤ sites*(widthBase*(degree+2))^(2*(ls.length+2)^2) := by
  let c := sourceChain ls
  have arity : ArityOK c := fun t ht => degree_mono (Seed.emit_degree 0 (fun _ => []) ls (by simp [degreeLE]) t ht) (by decide)
  rw [actual_chain]
  apply (intermediate_sites c arity _ le_rfl).trans
  have len : c.banks.length = ls.length+1 := Seed.emit_length ..
  rw [len]
  apply Nat.mul_le_mul hL
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ha 2)

theorem ordinary_sites (source : Circuit.Program (Fin n)) (ord : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    (ActiveChain.generated source).sites ≤
      (source.length*(234*n)+12*n)*(widthBase*3746)^(2*(source.length+2)^2) := by
  have eq : ActiveChain.generated source = reducedChain (source.map Seed.ofPhysical) := by
    unfold ActiveChain.generated Seed.fromCircuit reducedChain
    cases Seed.reduce (source.map Seed.ofPhysical) <;> rfl
  rw [eq]
  simpa only [List.length_map] using reduced_sites (source.map Seed.ofPhysical) _ 3744
    (Seed.ordinary_sites source ord) (Seed.ordinary_degree source ord)

theorem spread_sites (ls : List (Seed.Layer n)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ ls, ∀ i, (Seed.column l i).length ≤ b) :
    (reducedChain ls).sites ≤ (ls.length*(2*n*((1+6*b)*9))+12*n) *
      (widthBase*(8*max 12 (2*(1+2*b)*((1+6*b)*9))+2))^(2*(ls.length+2)^2) :=
  reduced_sites ls _ _ (Seed.initial_sites ls b rows) (Seed.spread_degree ls b rows cols)

open Circuit TerminalChain

/-- Source-dependent total register width for the exact native middle operator
in the ordinary-depth version of the paper construction. -/
theorem ordinary_middle (source : Circuit.Program (Fin n)) (ord : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    let c := ActiveChain.generated source
    Clean (compile c.steps) (execute c.steps) ∧ depth (compile c.steps) ≤ 208 ∧
      Fintype.card (c.Register ⊕ Aux c.steps) ≤
        37*((source.length*(234*n)+12*n)*(widthBase*3746)^(2*(source.length+2)^2)) := by
  obtain ⟨act,dep,wid⟩ := ActiveChain.generated_middle source
  exact ⟨act,dep,wid.trans (Nat.mul_le_mul_left _ (ordinary_sites source ord))⟩

/-- Row- and column-spread variant for the same verified native backend. -/
theorem spread_middle (ls : List (Seed.Layer n)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ ls, ∀ i, (Seed.column l i).length ≤ b) :
    let c := reducedChain ls
    Clean (compile c.steps) (execute c.steps) ∧ depth (compile c.steps) ≤ 208 ∧
      Fintype.card (c.Register ⊕ Aux c.steps) ≤ 37*((ls.length*(2*n*((1+6*b)*9))+12*n) *
        (widthBase*(8*max 12 (2*(1+2*b)*((1+6*b)*9))+2))^(2*(ls.length+2)^2)) := by
  have bounded : (reducedChain ls).Bounded := by
    have h := Seed.reduction ls
    unfold reducedChain
    split <;> rename_i ps eq <;> rw [eq] at h
    · exact ⟨h.1,fun p hp => degree_mono (h.2 p hp) (by decide)⟩
    · exact h
  obtain ⟨act,dep,wid⟩ := (reducedChain ls).bounded_middle bounded
  exact ⟨act,dep,wid.trans (Nat.mul_le_mul_left _ (spread_sites ls b rows cols))⟩

end DepthReduction.Paper
