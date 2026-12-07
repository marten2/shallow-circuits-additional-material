module

public import DepthReduction.Uniform.TerminalMergeShallowBounds
public import DepthReduction.Uniform.TerminalMergeSuccessorAction

/-! # Exact operands of the iterated compact merge

The proof witness describes the tape emitted by each round. The numerical
compiler reads the ordinary source encoding at the root and recomputes
each successive tape with the checked local transducer.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalOrdinaryElimination TerminalNamedBankEmit
  TerminalNameFlatten TerminalMergeBanks

noncomputable section

set_option maxHeartbeats 850000

/-- A decoded operand together with the premises needed for another local pass. -/
structure CompactMergeOperand where
  state : RoundState
  name : state.chain.Name → ℕ
  injective : Function.Injective name
  cuts : List (List ℕ)
  cutTable : CutTable state.chain name cuts
  hadamard : IsHD state.chain
  noReadOnly : NoReadOnly state.chain
  degree : DegreeLE state.chain 12

def CompactMergeOperand.tape (a : CompactMergeOperand) : Input :=
  mergeTape a.cuts (encodedBanks a.state.chain a.name)

private theorem nextCompactMergeOperand (a : CompactMergeOperand) :
    ∃ b : CompactMergeOperand,
      (rawCompactMergeSuccessor 12).output a.tape = b.tape ∧ EmittedMergeStep a.state.chain b.state.chain ∧
        (b.cuts = encodedCuts b.state.chain b.name ∧
          ∀ w : b.state.chain.Register, b.name w.val < Fintype.card b.state.chain.Register) ∧
        ∃ (bs : List (Poly (Merge.Sym a.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks a.state.chain)),
          (rawMergedBanks 12).output a.tape =
            nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun w : a.state.chain.Register => a.name w.val))))) ∧
          b.state = Elim.elimEmitter.advance (factorChildState a.state (factorExpandedBanks h)) := by
  obtain ⟨bs,h,symbolic⟩ :=
    rawMergedBanks_output 12 a.state.chain a.name a.injective a.cuts a.cutTable a.hadamard a.noReadOnly a.degree
  let child := Elim.elimEmitter.advance (factorChildState a.state (factorExpandedBanks h))
  let source := fun w : a.state.chain.Register => a.name w.val
  let rawName := eliminatedName (c := factorChildChain (factorExpandedBanks h)) (factorPositionCode source)
  let name := compactMergeName child.chain rawName
  obtain ⟨output,table,hd,hro,degree,injective,_⟩ :=
    rawCompactMergeSuccessor_output 12 a.state a.name a.injective a.cuts h symbolic
  let b : CompactMergeOperand := {
    state := child
    name := name
    injective := injective
    cuts := encodedCuts child.chain name
    cutTable := table
    hadamard := hd
    noReadOnly := hro
    degree := fun _ hbank _ hterm => (degree _ hbank _ hterm).trans (by decide) }
  exact ⟨b,output,⟨bs,h,rfl⟩,⟨rfl,compactMergeName_lt_card child.chain rawName⟩,bs,h,symbolic,rfl⟩

/-- The state and names of the exact operand after each pass. Choice is
used for decoding witnesses only. The emitting transducer is fixed. -/
@[no_expose] def compactMergeRun (seed : CompactMergeOperand) : ℕ → CompactMergeOperand
  | 0 => seed
  | j+1 => Classical.choose (nextCompactMergeOperand (compactMergeRun seed j))

theorem compactMergeRun_zero (seed : CompactMergeOperand) : compactMergeRun seed 0 = seed := by
  rw [compactMergeRun.eq_1]

/-- The symbolic records and full next state come from the same
occurrence order, including the read-only elimination of that order. -/
theorem compactMergeRun_succ_source (seed : CompactMergeOperand) (j : ℕ) :
    let a := compactMergeRun seed j
    ∃ (bs : List (Poly (Merge.Sym a.state.chain))) (h : List.Forall₂ List.Perm bs (symBanks a.state.chain)),
      (rawMergedBanks 12).output a.tape =
        nestedNameTape (bs.map (List.map (List.map (factorSymbolicName (fun w : a.state.chain.Register => a.name w.val))))) ∧
      (compactMergeRun seed (j+1)).state =
        Elim.elimEmitter.advance (factorChildState a.state (factorExpandedBanks h)) :=
  (Classical.choose_spec (nextCompactMergeOperand (compactMergeRun seed j))).2.2.2

/-- The actual successor transducers composed at a fixed number of rounds. -/
def compactRoundEmitter (seed : Transducer) : ℕ → Transducer
  | 0 => seed
  | j+1 => (rawCompactMergeSuccessor 12).comp (compactRoundEmitter seed j)

theorem compactRoundEmitter_output (seed : CompactMergeOperand) (initial : Transducer)
    (t : Input) (init : initial.output t = seed.tape) (j : ℕ) :
    (compactRoundEmitter initial j).output t = (compactMergeRun seed j).tape := by
  induction j with
  | zero => exact init
  | succ j ih =>
    rw [compactRoundEmitter,Transducer.comp_output,ih]
    exact (Classical.choose_spec (nextCompactMergeOperand (compactMergeRun seed j))).1

theorem compactMergeRun_valid (seed : CompactMergeOperand) (J : ℕ) :
    EmittedMergeRun (fun j => (compactMergeRun seed j).state.chain) J := by
  intro j _
  exact ⟨(compactMergeRun seed j).hadamard, (compactMergeRun seed j).noReadOnly,
    (compactMergeRun seed j).degree, (Classical.choose_spec (nextCompactMergeOperand (compactMergeRun seed j))).2.1⟩

/-- The seed operand uses the exact cut row order emitted by the ordinary
initialization. Ranks and canonical cut rows begin at the first successor. -/
def ordinaryCompactSeed {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) : CompactMergeOperand where
  state := ordinaryBodyState p
  name := ordinaryBodyName p
  injective := ordinaryBodyName_injective p
  cuts := emittedEliminatedCuts p
  cutTable := emittedEliminatedCuts_valid p ord
  hadamard := orderedEliminated_isHD p ord
  noReadOnly := orderedEliminated_noReadOnly p
  degree := fun bank hbank term hterm => (ordinaryEliminated_degree p ord bank hbank term hterm).trans (by decide)

theorem ordinaryCompactOperand_output {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ordinaryBodyOperand.output (Input.ofList (encode p).bits) = (ordinaryCompactSeed p ord).tape :=
  ordinaryEliminatedRaw_output p ord

/-- The input determines the exact entire operand stream. This theorem
does not give a single space bound uniform in the number of passes. -/
theorem ordinaryCompactRoundEmitter_output {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (j : ℕ) :
    (compactRoundEmitter ordinaryBodyOperand j).output (Input.ofList (encode p).bits) =
      (compactMergeRun (ordinaryCompactSeed p ord) j).tape :=
  compactRoundEmitter_output _ _ _ (ordinaryCompactOperand_output p ord) j

theorem ordinaryCompactRoundEmitter_final {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    (compactMergeRun (ordinaryCompactSeed p ord)
      (passes (ordinaryBodyState p).chain.banks.length)).state.chain.banks.length ≤ 4 :=
  emittedRun_final (compactMergeRun_valid (ordinaryCompactSeed p ord) _)

/-- Uniform polynomial size bounds on the concrete tapes generated by the
ordinary shallow source, without making a workspace claim about iteration. -/
theorem ordinaryCompactRoundEmitter_polynomial (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2)
      (j : ℕ) (_ : j+1 ≤ passes (ordinaryBodyState p).chain.banks.length),
      ((compactRoundEmitter ordinaryBodyOperand (j+1)).output (Input.ofList (encode p).bits)).length+2 ≤ C*(n+2)^E := by
  obtain ⟨C,E,h⟩ := ordinaryEmittedRun_tape_polynomial K
  refine ⟨C,E,fun p ord shallow j fit => ?_⟩
  let seed := ordinaryCompactSeed p ord
  let a := compactMergeRun seed (j+1)
  have shape := (Classical.choose_spec (nextCompactMergeOperand (compactMergeRun seed j))).2.2.1
  rw [ordinaryCompactRoundEmitter_output p ord (j+1)]
  change a.tape.length+2 ≤ _
  rw [CompactMergeOperand.tape,show a.cuts = _ from shape.1]
  exact h p ord shallow (fun i => (compactMergeRun seed i).state.chain) (j+1) (j+1) rfl
    (compactMergeRun_valid seed (j+1)) fit le_rfl a.name a.degree shape.2

/-- At each fixed round index, the concrete operand emitter has a
logarithmic workspace bound with a coefficient depending on that index. -/
theorem ordinaryCompactRoundEmitter_workspace (j : ℕ) :
    ∃ C, ∀ n, (compactRoundEmitter ordinaryBodyOperand j).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(compactRoundEmitter ordinaryBodyOperand j).workspaceBits_le⟩


end

end DepthReduction.Uniform.TerminalMergeReceiver
