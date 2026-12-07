module

public import DepthReduction.Uniform.TerminalMergeShallowStream

/-! # The cost of reserving a full address at every merge level -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Bank Manuscript TerminalSourceOrdinaryFrame TerminalOrdinaryElimination

private theorem actualRoundCount {n : ℕ} (p : Program (Fin n)) :
    ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 = max 1 (passes (p.length+1)) := by
  rw [ordinaryMergeRoundCount_eval]
  congr 2
  rw [show (ordinaryBodyState p).chain.banks.length = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,
    Elim.elim_length]
  exact tapeRelayBanks_length p

/-- Charging even a full vertex number per suspended level fits a
single logarithm on the shallow promise. The wide data addresses behave
differently. -/
theorem ordinaryCallerOrdinalBits {K n : ℕ} (p : Program (Fin n))
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    let j := ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0
    let s := 2*j+2
    (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1) ≤ 36*K*(n+2).log2 := by
  intro j s
  have pow := passes_power (p.length+1)
  have lower := (Nat.lt_two_pow_self (n := passes (p.length+1))).le
  have jBound : j ≤ p.length+1 := by rw [show j = _ from actualRoundCount p]; omega
  have less (x : ℕ) : Nat.clog 2 x ≤ x := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have b : s+2 ≤ 6*(p.length+1) := by dsimp [s]; omega
  calc
    _ ≤ (s+1)*s+(s+1) := Nat.add_le_add (Nat.mul_le_mul_left _ (less s)) (less _)
    _ ≤ (s+2)*(s+2) := by nlinarith
    _ ≤ (6*(p.length+1))*(6*(p.length+1)) := Nat.mul_le_mul b b
    _ = 36*(p.length+1)^2 := by ring
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 36 shallow

/-- The sum of the manuscript's incidence exponents over all actual
rounds fits a single input logarithm. This is the available budget for
relative indices if their origin and their restoration can be derived
from one shared source address. -/
theorem ordinaryRelativeRoundBudget {K n : ℕ} (p : Program (Fin n))
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    let j := ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0
    ∑ i ∈ Finset.range (j+1), 4^i ≤ 8*K*(n+2).log2 := by
  intro j
  have series (r : ℕ) : ∑ i ∈ Finset.range (r+1), 4^i ≤ 2*4^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,pow_succ]
      omega
  have depth : 4^j ≤ 4*(p.length+1)^2 := by
    rw [show j = _ from actualRoundCount p]
    rcases le_total (passes (p.length+1)) 1 with h|h
    · rw [max_eq_left h,pow_one]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    · rw [max_eq_right h]
      calc
        _ ≤ (p.length+1+1)^2 := passes_square _
        _ ≤ (2*(p.length+1))^2 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
  calc
    _ ≤ 2*4^j := series j
    _ ≤ 2*(4*(p.length+1)^2) := Nat.mul_le_mul_left 2 depth
    _ = 8*(p.length+1)^2 := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 shallow

/-- Doubling a bank count of the form 2^k+2 adds one actual pass. -/
theorem passes_dyadic (k : ℕ) : passes (2^(k+1)+2) = k := by
  induction k with
  | zero => rw [passes,ite_eq_left (by decide)]
  | succ k ih =>
    have two : 2 ≤ 2^(k+1) := Nat.le_self_pow (by omega) _
    have live : ¬ 2^(k+1+1)+2 ≤ 4 := by rw [pow_succ]; omega
    rw [passes,ite_eq_right live,show pairCount (2^(k+1+1)+2) = 2^(k+1)+2 by
      unfold pairCount; rw [pow_succ]; omega,ih]

/-- Every proposed constant is exceeded by the cost of reserving just
one input-sized address per round on an actual shallow ordinary source.
The family uses empty clocks. This is a layout lower bound only. -/
theorem fixedWidthRoundArray_exceeds (B : ℕ) :
    ∃ (n : ℕ) (p : Program (Fin n)),
      (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) ∧ (p.length+1)^2 ≤ (n+2).log2 ∧
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      B*Nat.clog 2 (root.length+2) < j*Nat.clog 2 (root.length+2) := by
  let d := 2^(B+1+1)+1
  let n := 2^((d+1)^2)
  let idle : Layer (Fin n) := ⟨[],by simp⟩
  let p : Program (Fin n) := List.replicate d idle
  have len : p.length = d := List.length_replicate
  refine ⟨n,p,?_,?_,?_⟩
  · intro l hl g hg
    have e : l = idle := (List.mem_replicate.mp hl).2
    subst l
    exact False.elim (List.not_mem_nil hg)
  · rw [len]
    exact (Nat.le_log2 (Nat.succ_ne_zero (n+1))).2 (Nat.le_add_right n 2)
  · intro root j
    have eq : j = B+1 := by
      rw [show j = _ from actualRoundCount p,len,show d+1 = 2^(B+1+1)+2 from rfl,
        passes_dyadic,max_eq_right (by omega)]
    have pos : 0 < Nat.clog 2 (root.length+2) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (show 2^0 < root.length+2 by omega)
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos

end DepthReduction.Uniform.TerminalMergeReceiver
