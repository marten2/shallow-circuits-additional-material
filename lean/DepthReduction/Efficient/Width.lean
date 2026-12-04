module

public import DepthReduction.Efficient.Incidence
public import DepthReduction.SeedIncidence

/-! # Iterating optimized site bounds

The actual graph degree bounds the cost of the next pairing round. At fixed
initial incidence the full estimate is linear in the initial site count.
-/

@[expose] public section
namespace DepthReduction.Efficient
open Bank Pairing OccurrenceGraph

def resultSites {α : Type} : List (Poly α) ⊕ List (Poly Wire) → ℕ
  | .inl ps => (ps.map List.length).sum
  | .inr ps => (ps.map List.length).sum

/-- One extra pass on four banks reaches the optimized stopping point. -/
def passCount (m : ℕ) := if m ≤ 3 then 0 else passes m + 1

private theorem passCount_step (h : 3 < m) : passCount m = passCount (pairCount m)+1 := by
  by_cases four : m ≤ 4
  · obtain rfl : m = 4 := by omega
    simp [passCount,passes,pairCount]
  · have next : ¬pairCount m ≤ 3 := by unfold pairCount; omega
    simp only [passCount,ite_eq_right (Nat.not_le.mpr h),ite_eq_right next]
    rw [passes, ite_eq_right four]

theorem passCount_square (m : ℕ) : 4^passCount m ≤ 4*(m+1)^2 := by
  have hp : passCount m ≤ passes m + 1 := by simp [passCount]; split <;> omega
  calc
    _ ≤ 4^(passes m+1) := Nat.pow_le_pow_right (by decide) hp
    _ = 4*(4^passes m) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 4 (passes_square _)

def widthBase := max (20*incidenceConstant 10) (blockConstant 10) + 1

private noncomputable def scaledDegree {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α)) :=
  widthBase*((graph ps cut).degree+1)

private theorem scaledDegree_pos {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α)) :
    0 < scaledDegree cut ps := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem scaled_step {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α))
    (arity : ∀ p ∈ ps, degreeLE p 10) :
    scaledDegree nextCut (rewrite cut ps) ≤ (scaledDegree cut ps)^4 ∧
    ((rewrite cut ps).map List.length).sum ≤ (ps.map List.length).sum*(scaledDegree cut ps)^5 := by
  let A := (graph ps cut).degree+1
  have hp : 0 < A := Nat.succ_pos _
  have hK : 1 ≤ widthBase := Nat.succ_pos _
  have hc : 20*incidenceConstant 10+1 ≤ widthBase := Nat.add_le_add_right (Nat.le_max_left ..) 1
  have ha : (graph (rewrite cut ps) nextCut).degree+1 ≤ widthBase*A^4 := by
    apply (Nat.add_le_add_right (rewrite_degree ps cut 10 arity) 1).trans
    calc
      _ ≤ (20*incidenceConstant 10+1)*A^4 := by
        rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ hp) _
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  constructor
  · apply (Nat.mul_le_mul_left widthBase ha).trans
    change widthBase*(widthBase*A^4) ≤ (widthBase*A)^4
    rw [mul_pow,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    simpa [pow_two] using (Nat.pow_le_pow_right hK (show 2 ≤ 4 by decide))
  · apply (rewrite_sites ps cut 10 arity).trans (Nat.mul_le_mul_left _ ?_)
    change blockConstant 10*A^5 ≤ (widthBase*A)^5
    rw [mul_pow]
    apply Nat.mul_le_mul_right
    exact ((Nat.le_max_right ..).trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) widthBase)

private theorem reduce_envelope {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α))
    (arity : ∀ p ∈ ps, degreeLE p 10) :
    resultSites (reduce cut ps) ≤
      (ps.map List.length).sum*(scaledDegree cut ps)^(2*(4^passCount ps.length-1)) := by
  by_cases short : ps.length ≤ 3
  · rw [reduce,ite_eq_left short]; simp [resultSites,passCount,short]
  · let next := rewrite cut ps
    have ih := reduce_envelope nextCut next (rewrite_bounds cut ps).2
    have step := scaled_step cut ps arity
    rw [reduce,ite_eq_right short]
    dsimp only
    convert_to resultSites (reduce nextCut next) ≤
      (ps.map List.length).sum*(scaledDegree cut ps)^(2*(4^passCount ps.length-1))
    · cases reduce nextCut (rewrite cut ps) <;> rfl
    apply ih.trans
    apply (Nat.mul_le_mul step.2 (Nat.pow_le_pow_left step.1 _)).trans
    rw [show next.length = pairCount ps.length from (rewrite_bounds cut ps).1]
    simp only [Nat.mul_assoc, ← pow_mul, ← pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (scaledDegree_pos cut ps)
    rw [passCount_step (Nat.lt_of_not_ge short),pow_succ]
    have := Nat.one_le_pow (passCount (pairCount ps.length)) 4 (by decide); omega
termination_by ps.length
decreasing_by have := (rewrite_bounds cut ps).1; unfold pairCount at this; omega

theorem reduce_sites {α : Type} [DecidableEq α] (cut : ℕ → α → Bool) (ps : List (Poly α))
    (arity : ∀ p ∈ ps, degreeLE p 10) :
    resultSites (reduce cut ps) ≤ (ps.map List.length).sum*
      (widthBase*((graph ps cut).degree+1))^(8*(ps.length+1)^2) := by
  apply (reduce_envelope cut ps arity).trans (Nat.mul_le_mul_left _ ?_)
  apply Nat.pow_le_pow_right (scaledDegree_pos cut ps)
  have := passCount_square ps.length; omega

private theorem seed_sites (ls : List (Seed.Layer n)) (L A : ℕ)
    (hL : ((Seed.emit 0 (fun _ => []) ls).map List.length).sum ≤ L)
    (hA : (graph (Seed.emit 0 (fun _ => []) ls) Seed.cut).degree ≤ A) :
    resultSites (reduce Seed.cut (Seed.emit 0 (fun _ => []) ls)) ≤
      L*(widthBase*(A+1))^(8*(ls.length+2)^2) := by
  have h := reduce_sites Seed.cut (Seed.emit 0 (fun _ => []) ls)
    (fun p hp => degree_mono (Seed.emit_degree 0 (fun _ => []) ls (by simp [degreeLE]) p hp) (by decide))
  rw [Seed.emit_length] at h
  exact h.trans (Nat.mul_le_mul hL (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hA 1)) _))

theorem ordinary_sites (source : Circuit.Program (Fin n)) (ord : ∀ l ∈ source, ∀ g ∈ l.gates, Seed.ordinary g) :
    resultSites (fromCircuit source) ≤
      (source.length*(234*n)+12*n)*(widthBase*3745)^(8*(source.length+2)^2) := by
  simpa only [fromCircuit,List.length_map,Nat.reduceAdd] using seed_sites (source.map Seed.ofPhysical) _ 3744
    (Seed.ordinary_sites source ord) (Seed.ordinary_degree source ord)

theorem spread_sites (ls : List (Seed.Layer n)) (b : ℕ)
    (rows : ∀ l ∈ ls, ∀ i, (l.transfer i).length ≤ b)
    (cols : ∀ l ∈ ls, ∀ i, (Seed.column l i).length ≤ b) :
    resultSites (reduce Seed.cut (Seed.emit 0 (fun _ => []) ls)) ≤
      (ls.length*(2*n*((1+6*b)*9))+12*n)*
      (widthBase*(8*max 12 (2*(1+2*b)*((1+6*b)*9))+1))^(8*(ls.length+2)^2) :=
  seed_sites ls _ _ (Seed.initial_sites ls b rows) (Seed.spread_degree ls b rows cols)

end DepthReduction.Efficient
