module

public import DepthReduction.Uniform.TerminalMergeVirtualBudget

/-! # The common tape capacity and round count on shallow ordinary input -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Circuit CircuitCode Manuscript Paper.Composition TerminalMergeReceiver TerminalOrdinaryElimination TerminalSourceOrdinaryFrame

/-- The input encoding starts with a unary width, so it bounds the
logical wire count even for an empty program. -/
theorem ordinaryInputWidth_le_tape {n : ℕ} (p : Program (Fin n)) :
    n ≤ (Input.ofList (encode p).bits).length := by
  simp [Input.ofList,CircuitCode.bits,CircuitCode.encode,putNat]

/-- A common polynomial capacity determined from just the original
encoding length covers both the seed and every compact successor. -/
theorem ordinaryCompactStack_envelope (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n)),
      (∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) →
      (p.length+1)^2 ≤ K*(n+2).log2 →
      let root := Input.ofList (encode p).bits
      ∀ j ≤ passes (ordinaryBodyState p).chain.banks.length,
        ((compactRoundEmitter ordinaryBodyOperand j).output root).length ≤ C*(root.length+2)^E := by
  obtain ⟨C,E,sizes⟩ := ordinaryCompactRoundEmitter_polynomial K
  let d := ordinaryBodyOperand.lengthQuery.outputDegree
  refine ⟨max C 1,max E d,?_⟩
  intro n p ord shallow root j fit
  cases j with
  | zero =>
    change (ordinaryBodyOperand.output root).length ≤ _
    calc
      _ ≤ (root.length+2)^d := (ordinaryBodyOperand.output_length_lt root).le
      _ ≤ (root.length+2)^(max E d) := Nat.pow_le_pow_right (by omega) (le_max_right ..)
      _ ≤ max C 1 * (root.length+2)^(max E d) := Nat.le_mul_of_pos_left _ (by have := le_max_right C 1; omega)
  | succ j =>
    have bound := sizes p ord shallow j fit
    calc
      _ ≤ C*(n+2)^E := by exact (Nat.le_add_right _ _).trans bound
      _ ≤ max C 1 * (root.length+2)^(max E d) := by
        apply Nat.mul_le_mul (le_max_left ..)
        have scale := Nat.add_le_add_right (ordinaryInputWidth_le_tape p) 2
        exact (Nat.pow_le_pow_left scale _).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))

/-- On the shallow-width promise, the number of live caller frames is
bounded by a logarithm of the input-width logarithm, plus a fixed constant. -/
theorem ordinaryCompactStack_rounds {n : ℕ} (p : Program (Fin n)) (K : ℕ)
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    passes (ordinaryBodyState p).chain.banks.length ≤
      Nat.clog 2 (K+1) + Nat.clog 2 ((n+2).log2+2) := by
  have banks : (ordinaryBodyState p).chain.banks.length = p.length+1 := by
    change (Elim.elimChain (orderedRelayChain p)).banks.length = _
    rw [Elim.elim_length]
    exact tapeRelayBanks_length p
  rw [banks]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_add]
  calc
    _ ≤ max 1 (p.length+1-3) := passes_power _
    _ ≤ p.length+1 := max_le (by omega) (Nat.sub_le ..)
    _ ≤ (p.length+1)^2 := Nat.le_self_pow (by decide) _
    _ ≤ K*(n+2).log2 := shallow
    _ ≤ (K+1)*((n+2).log2+2) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

end DepthReduction.Uniform.VirtualOperand.Local
