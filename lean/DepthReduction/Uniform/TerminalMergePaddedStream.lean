module

public import DepthReduction.Uniform.TerminalMergePaddedGraph
public import DepthReduction.Uniform.TerminalMergePaddedTables
public import DepthReduction.Uniform.TerminalMergePaddedDriver
public import DepthReduction.Uniform.TerminalMergeRoundStorage

/-! # The ordinary compiler with a single shared internal tape length -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def paddedViewBound (C E n : ℕ) := max n (3*paddingSize C E n+1)

def paddedInternalWord (C E n : ℕ) :
    Fin (paddedTableCapacity (paddedStage C E) (paddedViewBound C E n)) :=
  ⟨paddingSize C E n,
    (show paddingSize C E n ≤ 3*paddingSize C E n+1 by omega).trans_lt
      ((le_max_right ..).trans_lt (paddedTableSize_lt _ _))⟩

/-- All internal lengths are chosen from the original encoded input.
The machine writes the existing ordinary compiler's bytes. Its initial
state contains only a request for the final length and an empty stack. -/
theorem ordinaryPaddedCompiler_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      let code := paddedStage C E
      let size := paddedViewBound C E root.length
      Padded.Writes (Padded.tick (paddedTablePlan code j size) (paddedTableEnough code size) root
        (paddedInternalWord C E root.length) (compilerGraphTarget j))
        (some (Padded.initial (compilerGraphTarget j))) ((ordinaryFixedMergeCompiler j).output root).toList := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j code size
  let P := paddingSize C E root.length
  let target := compilerGraphTarget j
  let out := paddedCompilerGraphTape j P root
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have fits := paddedCompilerGraphFits_of_bound j C E root bound
  have inp := paddedCompilerGraphView_length j P root fits
  have room := paddedTableSize_lt code size
  have pSize : P ≤ size := (show P ≤ 3*P+1 by omega).trans (le_max_right ..)
  have payloadFits : C*(root.length+2)^E ≤ P := by unfold P paddingSize; omega
  have outFits (v : MergeVertex j) : (out v).length < paddedTableCapacity code size :=
    (paddedCompilerGraphTape_le j P root fits ((bound target).trans payloadFits) v).trans_lt
      (pSize.trans_lt room)
  have result := Padded.stream (paddedTablePlan code j size) (paddedTableStage code j)
    (fun _ input => input.length ≤ size) (paddedTablePlan_realizes code j size)
    (paddedTableEnough code size) root out (fun v => paddedCompilerGraphTape_step j C E root v fits)
    inp (fun v => (inp v).trans_lt room) outFits (paddedInternalWord C E root.length) target
    (paddedCompilerGraphTape_length j P root fits)
  rw [show out target = (ordinaryFixedMergeCompiler j).output root from paddedCompilerGraphTape_target_ordinary p P ord] at result
  exact result

/-- A fixed family exponent suffices for the actual padded machine words. -/
theorem paddedCapacity_wordBits (C E : ℕ) :
    ∃ A, ∀ N, Nat.clog 2 (paddedTableCapacity (paddedStage C E) (paddedViewBound C E N)) ≤
      A*Nat.clog 2 (N+2) := by
  let d := paddedTableDegree (paddedStage C E)+1
  let k := Nat.clog 2 (6*C+6)
  refine ⟨(k+E+1)*d,?_⟩
  intro N
  let x := N+2
  let h := Nat.clog 2 x
  have hx : 0 < x := by dsimp [x]; omega
  have hh : 1 ≤ h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < x by dsimp [x]; omega)
  have xh : x ≤ 2^h := Nat.le_pow_clog (by decide) _
  have xpow : x ≤ x^(E+1) := Nat.le_self_pow (Nat.succ_ne_zero _) x
  have small : x^E ≤ x^(E+1) := Nat.pow_le_pow_right hx (Nat.le_succ E)
  have one : 1 ≤ x^(E+1) := Nat.one_le_pow _ _ hx
  have env : paddedViewBound C E N+2 ≤ (6*C+6)*x^(E+1) := by
    have a : N+2 ≤ (6*C+6)*x^(E+1) :=
      xpow.trans (Nat.le_mul_of_pos_left _ (by omega))
    have b : 3*paddingSize C E N+1+2 ≤ (6*C+6)*x^(E+1) := by
      change 3*(2*(C*x^E)+1)+1+2 ≤ _
      have h₁ := Nat.mul_le_mul_left (6*C) small
      have h₂ := Nat.mul_le_mul_left 6 one
      rw [Nat.add_mul]
      calc
        _ = 6*C*x^E + 6 := by ring
        _ ≤ _ := Nat.add_le_add h₁ h₂
    unfold paddedViewBound
    omega
  have coeff : 6*C+6 ≤ 2^(k*h) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hh))
  apply Nat.clog_le_of_le_pow
  change (paddedViewBound C E N+2)^d ≤ 2^(((k+E+1)*d)*h)
  calc
    _ ≤ (2^(k*h)*(2^h)^(E+1))^d :=
      Nat.pow_le_pow_left (env.trans (Nat.mul_le_mul coeff (Nat.pow_le_pow_left xh _))) _
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]; congr 1; ring

end

end DepthReduction.Uniform.TerminalMergeReceiver
