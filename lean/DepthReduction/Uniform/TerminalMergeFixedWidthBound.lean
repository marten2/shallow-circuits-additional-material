module

public import DepthReduction.Uniform.TerminalMergeFixedCompiler
public import DepthReduction.Uniform.TerminalMergeCompactRun
public import DepthReduction.HadamardFree

/-! # Uniform width of the serial recursive circuit on shallow ordinary input -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalOrdinaryElimination
  TerminalSourceOrdinaryFrame

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def fixedMergeChargeDegree : ℕ :=
  max (declaredCircuitWidth (rawNativeTerminal exteriorOldCount)).outputDegree
    (max (declaredCircuitWidth (rawNativeMergePrefix 12 exteriorOldCount)).outputDegree
      (successorFramedWidth 12 exteriorOldCount).outputDegree)

private theorem localCharge_le (q : Query) (t : Input) (B : ℕ)
    (degree : q.outputDegree ≤ fixedMergeChargeDegree) (length : t.length+2 ≤ B) :
    q.eval t 0 ≤ B^fixedMergeChargeDegree := by
  calc
    _ ≤ (t.length+2)^q.outputDegree := (q.eval_lt t 0).le
    _ ≤ B^q.outputDegree := Nat.pow_le_pow_left length _
    _ ≤ B^fixedMergeChargeDegree := Nat.pow_le_pow_right (by omega) degree

private theorem compactRoundEmitter_succ_seed (seed : Transducer) (j : ℕ) :
    compactRoundEmitter ((rawCompactMergeSuccessor 12).comp seed) j = compactRoundEmitter seed (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [compactRoundEmitter,compactRoundEmitter,ih]

/-- At the terminal round there is one local width charge. Each preceding
round adds two local charges evaluated on its own compact operand. -/
theorem fixedMergeWidthBudget_of_tape_bound (seed : Transducer) (t : Input) (j B : ℕ)
    (size : ∀ i ≤ j, ((compactRoundEmitter seed i).output t).length+2 ≤ B) :
    fixedMergeWidthBudget j (seed.output t) ≤ (2*j+1)*B^fixedMergeChargeDegree := by
  have here : (seed.output t).length+2 ≤ B := size 0 (Nat.zero_le _)
  induction j generalizing seed with
  | zero =>
    simp only [fixedMergeWidthBudget,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact localCharge_le _ _ _ (le_max_left ..) here
  | succ j ih =>
    let next := (rawCompactMergeSuccessor 12).comp seed
    have sizes : ∀ i ≤ j, ((compactRoundEmitter next i).output t).length+2 ≤ B := by
      intro i fit
      rw [show next = _ from rfl,compactRoundEmitter_succ_seed]
      exact size (i+1) (Nat.succ_le_succ fit)
    have later := ih next sizes (sizes 0 (Nat.zero_le _))
    have pre := localCharge_le (declaredCircuitWidth (rawNativeMergePrefix 12 exteriorOldCount)) (seed.output t) B
      ((le_max_left ..).trans (le_max_right ..)) here
    have boundary := localCharge_le (successorFramedWidth 12 exteriorOldCount) (seed.output t) B
      ((le_max_right ..).trans (le_max_right ..)) here
    change fixedMergeWidthBudget j ((rawCompactMergeSuccessor 12).output (seed.output t)) ≤ _ at later
    rw [fixedMergeWidthBudget]
    rw [show (2*(j+1)+1)*B^fixedMergeChargeDegree = (2*j+1)*B^fixedMergeChargeDegree+2*B^fixedMergeChargeDegree by ring]
    omega

theorem ordinaryShallow_encode_length {n K : ℕ} (p : Program (Fin n))
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    (Input.ofList (encode p).bits).length+2 ≤ (5*K+2)*(n+2)^4 := by
  let L := n+2
  have depthFit : p.length+1 ≤ K*L := by
    calc
      _ ≤ (p.length+1)^2 := by nlinarith
      _ ≤ K*(n+2).log2 := shallow
      _ ≤ K*L := Nat.mul_le_mul_left _ (Nat.log2_le_self _)
  have gates : (p.map fun l => l.gates.length).sum ≤ K*L^2 := by
    have count := HadamardFree.gate_count p
    have sum : (p.flatMap Layer.gates).length = (p.map fun l => l.gates.length).sum := by
      induction p with
      | nil => rfl
      | cons l p ih => simp [List.flatMap_cons]
    rw [sum,Fintype.card_fin] at count
    exact count.trans (by
      calc
        p.length*n ≤ (K*L)*L := Nat.mul_le_mul (by omega) (by omega)
        _ = K*L^2 := by ring)
  have powFit : L ≤ L^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) (by decide : 1 ≤ 4)
  have fine : n*n+2*n+7 ≤ 3*L^2 := by dsimp [L]; nlinarith
  have total := bits_encode_length_le p
  calc
    _ = (encode p).bits.length+2 := by rfl
    _ ≤ n + 4 + 2*p.length + (p.map fun l => l.gates.length).sum*(n*n+2*n+7) := by omega
    _ ≤ 2*L^4 + 2*(K*L^4) + (K*L^2)*(3*L^2) := by
      apply Nat.add_le_add (Nat.add_le_add (by omega) ?_) (Nat.mul_le_mul gates fine)
      exact Nat.mul_le_mul_left _ (Nat.le_trans (by omega : p.length ≤ K*L) (Nat.mul_le_mul_left _ powFit))
    _ = (5*K+2)*(n+2)^4 := by dsimp [L]; ring

/-- Uniform polynomial width in the number of input wires at the
manuscript cutoff, regardless of how many rounds the source selects.
The proof prices physical workspace using the same actual successor tapes
as the semantic compiler. -/
theorem ordinaryFixedMergeCompiler_shallow_width (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2)
      {N : ℕ} (q : Program (Fin N))
      (_ : read ((ordinaryFixedMergeCompiler (max 1 (passes (ordinaryBodyState p).chain.banks.length))).output
        (Input.ofList (encode p).bits)).toList = some ⟨N,q⟩),
      N ≤ C*(n+2)^E := by
  obtain ⟨C,E,tapes⟩ := ordinaryCompactRoundEmitter_polynomial K
  let D := ordinaryBodyOperand.lengthQuery.outputDegree
  let R := (5*K+2)^D+2
  let S := max (4*D) E
  let A := R+C
  let d := (ordinaryFixedMergeCompiler 1).lengthQuery.outputDegree
  let F := S*fixedMergeChargeDegree+1
  refine ⟨(2*K+1)*A^fixedMergeChargeDegree+(5*K+2)^d,max F (4*d),?_⟩
  intro n p ord shallow N q readQ
  let j := passes (ordinaryBodyState p).chain.banks.length
  let t := Input.ofList (encode p).bits
  let L := n+2
  have Lpos : 0 < L := by dsimp [L]; omega
  have encoded : t.length+2 ≤ (5*K+2)*L^4 := ordinaryShallow_encode_length p shallow
  by_cases zero : j = 0
  · have eq : max 1 (passes (ordinaryBodyState p).chain.banks.length) = 1 := by
      change max 1 j = 1
      rw [zero,max_eq_left (by decide : 0 ≤ 1)]
    rw [eq] at readQ
    calc
      N ≤ (t.length+2)^d := (ordinaryFixedMergeCompiler_width 1 q readQ).le
      _ ≤ ((5*K+2)*L^4)^d := Nat.pow_le_pow_left encoded _
      _ = (5*K+2)^d*L^(4*d) := by rw [mul_pow,← pow_mul]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right Lpos (le_max_right ..))
  · have positive : 0 < j := by omega
    have eq : max 1 (passes (ordinaryBodyState p).chain.banks.length) = j := by
      change max 1 j = j
      exact max_eq_right positive
    rw [eq] at readQ
    let s := ordinaryBodyState p
    let source := ordinaryBodyOperand.output t
    let B := A*L^S
    have rootSize : source.length+2 ≤ B := by
      have b : source.length ≤ (t.length+2)^D := (ordinaryBodyOperand.output_length_lt t).le
      have scale : (t.length+2)^D ≤ (5*K+2)^D*L^(4*D) := by
        rw [pow_mul,← mul_pow]
        exact Nat.pow_le_pow_left encoded _
      have one : 1 ≤ L^(4*D) := Nat.one_le_pow _ _ Lpos
      calc
        _ ≤ R*L^(4*D) := by
          have small := Nat.mul_le_mul_left 2 one
          unfold R
          rw [Nat.add_mul]
          omega
        _ ≤ B := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right Lpos (le_max_left ..))
    have sizes (i : ℕ) (fit : i ≤ j) :
        ((compactRoundEmitter ordinaryBodyOperand i).output t).length+2 ≤ B := by
      cases i with
      | zero => exact rootSize
      | succ i =>
        exact (tapes p ord shallow i fit).trans
          (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right Lpos (le_max_right ..)))
    have width := rawFixedMergeCompiler_widthBudget j s.chain (ordinaryBodyName p) (ordinaryBodyName_injective p)
      (emittedEliminatedCuts p) (emittedEliminatedCuts_valid p ord) (orderedEliminated_isHD p ord)
      (orderedEliminated_noReadOnly p)
      (fun a ha u hu => (ordinaryEliminated_degree p ord a ha u hu).trans (by decide)) (final_banks _)
    have seed : source = mergeTape (emittedEliminatedCuts p) (encodedBanks s.chain (ordinaryBodyName p)) :=
      ordinaryEliminatedRaw_output p ord
    change (declaredCircuitWidth (rawFixedMergeCompiler j)).eval
      (mergeTape (emittedEliminatedCuts p) (encodedBanks s.chain (ordinaryBodyName p))) 0 ≤ _ at width
    rw [← seed] at width
    have dec : read ((rawFixedMergeCompiler j).output source).toList = some ⟨N,q⟩ := by
      rwa [ordinaryFixedMergeCompiler_output] at readQ
    rw [declaredCircuitWidth_eval _ _ q dec 0] at width
    have interim := width.trans (fixedMergeWidthBudget_of_tape_bound ordinaryBodyOperand t j B sizes)
    have count : j ≤ p.length+1 := by
      have bankCount : s.chain.banks.length = p.length+1 := by
        rw [show s.chain.banks.length = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,
          Elim.elim_length]
        exact tapeRelayBanks_length p
      have height := passes_power s.chain.banks.length
      change 2^j ≤ _ at height
      rw [bankCount] at height
      exact (Nat.lt_two_pow_self (n := j)).le.trans (height.trans (by omega))
    have dep : p.length+1 ≤ K*L :=
      (show p.length+1 ≤ (p.length+1)^2 by nlinarith).trans
        (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
    have clockCount : 2*j+1 ≤ (2*K+1)*L := by
      have h := count.trans dep
      rw [Nat.add_mul,one_mul,Nat.mul_assoc]
      omega
    calc
      N ≤ (2*j+1)*B^fixedMergeChargeDegree := interim
      _ ≤ ((2*K+1)*L)*B^fixedMergeChargeDegree := Nat.mul_le_mul_right _ clockCount
      _ = ((2*K+1)*A^fixedMergeChargeDegree)*L^F := by
        unfold B F
        rw [mul_pow,← pow_mul,pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right Lpos (le_max_left ..))

end

end DepthReduction.Uniform.TerminalMergeReceiver
