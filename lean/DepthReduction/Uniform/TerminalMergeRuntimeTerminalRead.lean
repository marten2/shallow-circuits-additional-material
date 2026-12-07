module

public import DepthReduction.Uniform.TerminalMergeSuccessorTerminal
public import DepthReduction.Uniform.TerminalMergeRuntimeAddress
public import DepthReduction.Uniform.TerminalMergeExitByteJoin

/-! # The native terminal circuit from the runtime-selected ordinary operand -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Circuit.TerminalChain CircuitCode Manuscript Manuscript.Merge Paper.Composition
  TerminalCompose TerminalInput TerminalRetainedChain TerminalMergeRecords TerminalMergeSchedule
  TerminalNamedCut MergeViewDriver

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Ordinary

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)

theorem ordinaryTerminalRound_banks (i : ℕ) :
    (ordinaryRoundOriginOperand p ord i).state.chain.banks.length =
      pairCount^[i] (ordinaryBodyState p).chain.banks.length := by
  induction i with
  | zero =>
      rw [Function.iterate_zero_apply]
      change (compactMergeRun (ordinaryCompactSeed p ord) 0).state.chain.banks.length = _
      rw [compactMergeRun_zero]
      rfl
  | succ i previous =>
      let step := ordinaryRoundOriginStep p ord i
      rw [step.sameChain,(rawSuccessor_counts step.permutation).2.2,previous,Function.iterate_succ_apply']

theorem ordinaryTerminalCutoff_pos :
    0 < ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 := by
  rw [ordinaryMergeRoundCount_eval]
  omega

theorem ordinaryTerminalCutoff_bounded :
    (ordinaryRoundOriginOperand p ord
      (ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0)).state.chain.banks.length ≤ 4 := by
  rw [ordinaryTerminalRound_banks,ordinaryMergeRoundCount_eval]
  let m := (ordinaryBodyState p).chain.banks.length
  obtain h | h := Nat.eq_zero_or_pos (passes m)
  · have fit := final_banks m
    rw [h,Function.iterate_zero_apply] at fit
    change pairCount^[max 1 (passes m)] m ≤ 4
    rw [h,max_eq_left (by decide : 0 ≤ 1),Function.iterate_one]
    unfold pairCount
    omega
  · change pairCount^[max 1 (passes m)] m ≤ 4
    rw [max_eq_right h]
    exact final_banks m

/-- The selected predecessor yields an exact native program with clean work. -/
def TerminalProgramWitness (t : Input) (c : ActiveChain) : Prop :=
  let M := (activeNames c).length
  ∃ (A : ℕ) (src : Program (Fin (M+A))),
    (rawSuccessorTerminal 12).output t = Input.ofList (encode src).bits ∧
    read (encode src).bits = some ⟨M+A,src⟩ ∧ depth src ≤ 4*bankDepthBound ∧
    ∀ ψ : Ket c.Register,
      run src (cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) ψ)) =
        cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) (execute c.steps ψ))

theorem ordinaryTerminalProgram_exact (i : ℕ)
    (base : (ordinaryRoundOriginOperand p ord (i+1)).state.chain.banks.length ≤ 4) :
    TerminalProgramWitness (operandTapeAt (Input.ofList (encode p).bits) i)
      (ordinaryRoundOriginOperand p ord (i+1)).state.chain := by
  let a := ordinaryRoundOriginOperand p ord i
  let step := ordinaryRoundOriginStep p ord i
  have base' : (Elim.elimChain (factorChildChain (factorExpandedBanks step.permutation))).banks.length ≤ 4 :=
    step.sameChain ▸ base
  have tape : operandTapeAt (Input.ofList (encode p).bits) i = a.tape :=
    ordinaryCompactRoundEmitter_output p ord i
  rw [tape,step.sameChain]
  obtain ⟨A,src,bytes,_,dep,act⟩ := rawSuccessorTerminal_exact 12 a.state a.name
    a.injectiveName a.cuts step.permutation step.symbolic base'
  exact ⟨A,src,bytes,read_encode_bits _,dep,act⟩

end Ordinary

namespace RuntimeTerminalRead

def emitter := rawSuccessorTerminal 12

def selected (j : ℕ) : Fin (j+1) := ⟨j-1,by omega⟩

def byteCode := paddedLocalOutputCode emitter

def byteCapacity (C E N : ℕ) : ℕ :=
  paddedTableCapacity (byteCode C E) (paddedViewBound C E N)

abbrev Writer (C E N j : ℕ) :=
  Padded.Phase (paddedTableSlots (byteCode C E)) (byteCapacity C E N) (2*j+2)

def writerTick (C E j : ℕ) (root : Input) :=
  paddedLocalOutputTick emitter C E j root (selected j)

def initial (C E N j : ℕ) : Option (Writer C E N j) := some (Padded.initial (compilerGraphTarget j))

theorem output_lt (C E j : ℕ) (root : Input)
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    (emitter.output (operandTapeAt root (selected j).val)).length < byteCapacity C E root.length := by
  let code := byteCode C E
  let size := paddedViewBound C E root.length
  let P := paddingSize C E root.length
  let v : MergeVertex j := ⟨(selected j).val,by have := (selected j).isLt; omega⟩
  have earlier : v ≠ compilerGraphTarget j := by
    intro eq
    have e := congrArg Fin.val eq
    change j-1 = 2*j+1 at e
    omega
  have live := fits v earlier
  rw [compilerGraphTape,ite_eq_left (show v.val ≤ j from by dsimp [v,selected]; omega)] at live
  let t := operandTapeAt root (selected j).val
  have len : (paddedTape P t).length ≤ size := by
    rw [paddedTape_length_of_fit P t live]
    exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
  have degree := paddedTableDegree_le code .terminal true
  change VirtualOperand.Local.transducerDegree (emitter.comp TerminalMergeVirtualPair.left) ≤
    paddedTableDegree code at degree
  change (emitter.output t).length < (size+2)^(paddedTableDegree code+1)
  rw [← paddedTape_left_output P t,← Transducer.comp_output]
  change (emitter.comp TerminalMergeVirtualPair.left).lengthQuery.eval (paddedTape P t) 0 < _
  apply (Query.eval_lt ..).trans_le
  exact ((Nat.pow_le_pow_left (Nat.add_le_add_right len 2) _).trans
    (Nat.pow_le_pow_right (by omega) ((Query.outputDegree_le_workDegree _).trans
      ((le_max_left ..).trans (degree.trans (Nat.le_succ _))))))

/-- The simulated writer starts on the ordinary circuit encoding. Its
trace, capacity, physical depth, and clean action describe the same program. -/
theorem exact_at {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E j : ℕ)
    (jpos : 0 < j) (terminal : (ordinaryRoundOriginOperand p ord j).state.chain.banks.length ≤ 4)
    (fits : let root := Input.ofList (encode p).bits
      PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let c := (ordinaryRoundOriginOperand p ord j).state.chain
    let M := (activeNames c).length
    ∃ (A : ℕ) (src : Program (Fin (M+A))),
      Padded.Writes (writerTick C E j root) (initial C E root.length j) (encode src).bits ∧
      (encode src).bits.length < byteCapacity C E root.length ∧
      read (encode src).bits = some ⟨M+A,src⟩ ∧ depth src ≤ 4*bankDepthBound ∧
      ∀ ψ : Ket c.Register,
        run src (cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) ψ)) =
          cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) (execute c.steps ψ)) := by
  intro root c M
  have jEq : j-1+1 = j := by omega
  have b : (ordinaryRoundOriginOperand p ord (j-1+1)).state.chain.banks.length ≤ 4 := by
    rw [jEq]
    exact terminal
  have program := ordinaryTerminalProgram_exact p ord (j-1) b
  have trace := paddedLocalOutput_stream emitter C E j root (selected j) fits
  have room := output_lt C E j root fits
  rw [jEq] at program
  obtain ⟨A,src,bytes,readBack,dep,act⟩ := program
  change emitter.output (operandTapeAt root (selected j).val) =
    Input.ofList (encode src).bits at bytes
  rw [bytes,Input.toList_ofList] at trace
  rw [bytes] at room
  exact ⟨A,src,trace,room,readBack,dep,act⟩

theorem exact_of_fits {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (C E : ℕ)
    (fits : let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    let root := Input.ofList (encode p).bits
    let j := ordinaryMergeRoundCount.eval root 0
    let c := (ordinaryRoundOriginOperand p ord j).state.chain
    let M := (activeNames c).length
    ∃ (A : ℕ) (src : Program (Fin (M+A))),
      Padded.Writes (writerTick C E j root) (initial C E root.length j) (encode src).bits ∧
      (encode src).bits.length < byteCapacity C E root.length ∧
      read (encode src).bits = some ⟨M+A,src⟩ ∧ depth src ≤ 4*bankDepthBound ∧
      ∀ ψ : Ket c.Register,
        run src (cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) ψ)) =
          cleanPrefix (Nat.le_add_right M A) (relabel (activeDepthLayout c) (execute c.steps ψ)) :=
  exact_at p ord C E _ (ordinaryTerminalCutoff_pos p) (ordinaryTerminalCutoff_bounded p ord) fits

/-- Embed the selected operand's evaluator in the native byte-stream
interface. A finished evaluator has no remaining pending output. -/
def byteTick {slots cap stages : ℕ}
    (tick : Padded.Phase slots cap stages → Option (Padded.Event slots cap stages)) :
    Option (Padded.Phase slots cap stages) → Option (Option Bool × Option (Padded.Phase slots cap stages))
  | none => none
  | some s =>
    match tick s with
    | none | some .finish => none
    | some (.next t) => some (none,some t)
    | some (.emit bit t) => some (some bit,t)

theorem byteTick_complete {slots cap stages : ℕ}
    {tick : Padded.Phase slots cap stages → Option (Padded.Event slots cap stages)}
    {start : Option (Padded.Phase slots cap stages)} {bytes : List Bool}
    (trace : Padded.Writes tick start bytes) :
    ∃ last, ExitCompile.ByteJoin.Writes (byteTick tick) start bytes last ∧ byteTick tick last = none := by
  induction trace with
  | done => exact ⟨none,.stop _,rfl⟩
  | @finish s h => exact ⟨some s,.stop _,by simp [byteTick,h]⟩
  | @more s t bs h _ result =>
      obtain ⟨last,replay,finished⟩ := result
      exact ⟨last,.more (s := some s) (bit := none) (by simp [byteTick,h]) replay,finished⟩
  | @emit s t b bs h _ result =>
      obtain ⟨last,replay,finished⟩ := result
      exact ⟨last,.more (s := some s) (bit := some b) (by simp [byteTick,h]) replay,finished⟩

/-- An encoded width is literally a unary field in the output, so the
evaluator's polynomial byte capacity also bounds terminal ancillas. -/
theorem width_lt_of_bytes {w : ℕ} (p : Program (Fin w)) {cap : ℕ}
    (bytes : (encode p).bits.length < cap) : w < cap := by
  apply lt_of_le_of_lt _ bytes
  simp [bits,encode,putNat,putList]

end RuntimeTerminalRead
end
end DepthReduction.Uniform.TerminalMergeReceiver
