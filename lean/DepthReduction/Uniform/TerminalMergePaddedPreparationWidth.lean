module

public import DepthReduction.Uniform.TerminalMergePaddedObserver
public import DepthReduction.Uniform.TerminalMergePreparationRouting

/-! # Runtime queries for the three actual preparation widths -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalSeedSerialize MergeViewDriver VirtualOperand
  TerminalOrdinaryElimination TerminalSourceOrdinaryFrame TerminalMergeBanks TerminalMergeSchedule
  TerminalMergeRecords TerminalNameFlatten TerminalNamedCut TerminalSerializedChain

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The caller selects one of three fixed numeric routines. -/
inductive PreparationWidthField where
  | exteriorOld
  | fresh
  | declared

def PreparationWidthField.query : PreparationWidthField → Query
  | .exteriorOld => exteriorOldCount
  | .fresh => rawExteriorFreshWidth 12
  | .declared => declaredCircuitWidth (rawMergePrepareOnly 12 exteriorOldCount)

def PreparationWidthField.width (field : PreparationWidthField)
    (a : PreparationOperand 12 exteriorOldCount) : ℕ :=
  match field with
  | .exteriorOld => a.localOldWidth
  | .fresh => a.freshWidth
  | .declared => a.decoded.width

/-- Compare the fixed local query at the selected compact tape with the
number allocated by the corresponding physical preparation. -/
theorem PreparationWidthField.eval_operand {n k : ℕ} (p : Program (Fin n))
    (ordinary : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    (field : PreparationWidthField) :
    field.query.eval (operandTapeAt (Input.ofList (encode p).bits) i.val) 0 =
      field.width (ordinaryPreparationSet p ordinary k i) := by
  let root := Input.ofList (encode p).bits
  let a := ordinaryPreparationSet p ordinary k i
  have same : operandTapeAt root i.val = a.tape := ordinaryCompactRoundEmitter_output p ordinary i.val
  cases field with
  | exteriorOld =>
    change exteriorOldCount.eval (operandTapeAt root i.val) 0 = a.localOldWidth
    exact (congrArg (fun t => exteriorOldCount.eval t 0) same).trans a.widthExact
  | fresh =>
    change (rawExteriorFreshWidth 12).eval (operandTapeAt root i.val) 0 = a.freshWidth
    rw [same]
    obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
    dsimp only at trace
    have symbolic := trace.1
    let old := fun w : a.state.chain.Register => a.name w.val
    have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
    have bank : (rawExteriorBanks 12).output a.tape =
        nestedNameTape (encodedBanks (factorChildChain (factorExpandedBanks h)) (factorPositionCode old)) := by
      rw [rawExteriorBanks,Transducer.comp_output,symbolic]
      exact factorPhysicalBanks_output old oldInj h
    exact rawExteriorFreshWidth_eval 12 a.state.chain a.name a.injectiveName a.cuts a.cutTable
      a.hadamard a.noReadOnly a.degree h bank
  | declared =>
    change (declaredCircuitWidth (rawMergePrepareOnly 12 exteriorOldCount)).eval
      (operandTapeAt root i.val) 0 = a.decoded.width
    rw [same]
    exact a.decoded_width 0

/-- On the encoded source, one fixed selector and the runtime operand
index suffice to read the physical width. This is a bounded-stack
observer with a round-dependent workspace budget. -/
theorem ordinaryPaddedPreparationWidth (K : ℕ) (field : PreparationWidthField) :
    ∃ C E B : ℕ, ∀ {n k : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ (i : Fin k) (valid : i.val ≤ j),
        let target := compilerGraphTarget j
        let code := paddedObserverCode field.query C E
        let size := paddedViewBound C E root.length
        let plan := paddedObserverPlan field.query C E j i.val size valid
        let enough := paddedTableEnough code size
        let pad : Fin (paddedTableCapacity code size) := ⟨paddingSize C E root.length,
          ((show paddingSize C E root.length ≤ 3*paddingSize C E root.length+1 by omega).trans
            (le_max_right ..)).trans_lt (paddedTableSize_lt code size)⟩
        (∃ value : Fin (paddedTableCapacity code size),
          value.val = field.width (ordinaryPreparationSet p ord k i) ∧
          Runs (step plan enough root (fun _ => pad))
            (State.enter target .length (.empty target)) ⟨target,.answered value,.empty target⟩) ∧
        paddedObserverBits field.query C E root.length j ≤ B*(j+1)*Nat.clog 2 (root.length+2) := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  obtain ⟨B,space⟩ := paddedOperandObserver_space field.query C E
  refine ⟨C,E,B,?_⟩
  intro n k p ord shallow root j i valid target code size plan enough pad
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have len : p.length ≤ root.length := by
    change p.length ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]; omega
  have small : j ≤ root.length+1 := by
    have banks : (ordinaryBodyState p).chain.banks.length = p.length+1 := by
      rw [show (ordinaryBodyState p).chain.banks.length =
        (Manuscript.Elim.elimChain (orderedRelayChain p)).banks.length from rfl,Manuscript.Elim.elim_length]
      exact tapeRelayBanks_length p
    change ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 ≤ _
    rw [ordinaryMergeRoundCount_eval,banks]
    have power := passes_power (p.length+1)
    have lower := (Nat.lt_two_pow_self (n := passes (p.length+1))).le
    omega
  refine ⟨?_,space root.length j small⟩
  obtain ⟨value,exactValue,trace⟩ := paddedOperandObserver_exact field.query C E j i.val valid root
    (paddedCompilerGraphFits_of_bound j C E root bound)
  exact ⟨value,exactValue.trans (field.eval_operand p ord i),trace⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver
