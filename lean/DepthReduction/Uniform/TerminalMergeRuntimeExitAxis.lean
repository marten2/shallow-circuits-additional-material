module

public import DepthReduction.Uniform.TerminalMergePaddedCompactEntry
public import DepthReduction.Uniform.TerminalMergeExitAxisCount
public import DepthReduction.Uniform.TerminalMergeCollectedRoundOrigins

/-! # Replay and query controlled axes for a runtime-selected round -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode MergeViewDriver TransferExecutor Manuscript Manuscript.Pair Merge Paper.Composition ExtractionClifford
  TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
  TerminalNamedCut TerminalSerializedChain VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Merge.decRes

namespace RuntimeExitAxis

inductive Request where
  | count (round : ℕ)
  | field (round axis : ℕ) (which : ExitAxisField)

def Request.round : Request → ℕ
  | .count r | .field r _ _ => r

def Request.query : Request → Query
  | .count _ => exitAxisCountQuery
  | .field _ _ f => exitAxisFieldQuery f

def Request.position : Request → ℕ
  | .count _ => 0
  | .field _ i _ => i

/-- The selected extraction emitted by the actual source before global
relocation. The byte view is reconstructed for each indexed read. -/
def emitter : Transducer :=
  let banks := rawExteriorBanks 12
  rawExtractionClockList banks exteriorOldCount retiredWidthQuery
    (selectedExtractionHeadQuery 12 banks exteriorOldCount retiredWidthQuery)

def byteCode := paddedLocalOutputCode emitter

def byteCapacity (C E N : ℕ) : ℕ :=
  paddedTableCapacity (byteCode C E) (paddedViewBound C E N)

theorem output_lt (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    (emitter.output (operandTapeAt root i.val)).length <
      byteCapacity C E root.length := by
  let emit := emitter
  let code := byteCode C E
  let size := paddedViewBound C E root.length
  let P := paddingSize C E root.length
  let v : MergeVertex j := ⟨i.val,by omega⟩
  have earlier : v ≠ compilerGraphTarget j := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val = 2*j+1 at e
    omega
  have live := fits v earlier
  rw [compilerGraphTape,ite_eq_left (show v.val ≤ j from by dsimp [v]; omega)] at live
  let t := operandTapeAt root i.val
  have len : (paddedTape P t).length ≤ size := by
    rw [paddedTape_length_of_fit P t live]
    exact (by omega : P ≤ 3*P+1).trans (le_max_right ..)
  have degree := paddedTableDegree_le code .terminal true
  change transducerDegree (emit.comp TerminalMergeVirtualPair.left) ≤ paddedTableDegree code at degree
  change (emit.output t).length < (size+2)^(paddedTableDegree code+1)
  rw [← paddedTape_left_output P t,← Transducer.comp_output]
  change (emit.comp TerminalMergeVirtualPair.left).lengthQuery.eval (paddedTape P t) 0 < _
  apply (Query.eval_lt ..).trans_le
  exact ((Nat.pow_le_pow_left (Nat.add_le_add_right len 2) _).trans
    (Nat.pow_le_pow_right (by omega) ((Query.outputDegree_le_workDegree _).trans
      ((le_max_left ..).trans (degree.trans (Nat.le_succ _))))))

abbrev Writer (C E N j : ℕ) :=
  Padded.Phase (paddedTableSlots (byteCode C E)) (byteCapacity C E N) (2*j+2)

abbrev ReadRoom (r : Request) (C E N : ℕ) :=
  compactEntryReadCapacity r.query (byteCapacity C E N)

abbrev Scalar (r : Request) (C E N : ℕ) :=
  queryRoutine (compactEntryReadEnough r.query (byteCapacity C E N)) r.query

inductive State (C E N j : ℕ) where
  | start (r : Request)
  | measure (r : Request) (i : Fin (j+1)) (writer : Option (Writer C E N j)) (length : ℕ)
  | scalar (r : Request) (i : Fin (j+1))
      (state : PaddedQueryState (Writer C E N j) (Scalar r C E N).State)

def writerTick (C E j : ℕ) (root : Input) (i : Fin (j+1)) :=
  paddedLocalOutputTick emitter C E j root i

def initial (C E N j : ℕ) : Option (Writer C E N j) := some (Padded.initial (compilerGraphTarget j))

/-- The selected exit round is runtime data. The handler first computes the tape
length, packs the requested indices, then replays individual byte reads. -/
def step (C E j : ℕ) (root : Input) : State C E root.length j → Call (State C E root.length j)
  | .start r =>
    if hr : r.round < j+1 then .continue (.measure r ⟨r.round,hr⟩ (initial C E root.length j) 0)
    else .stuck
  | .measure r i writer n =>
    match paddedByteLengthStep (writerTick C E j root i) (writer,n) with
    | .continue (next,m) => .continue (.measure r i next m)
    | .return m =>
      if hl : m < ReadRoom r C E root.length then
        if hp : r.position < ReadRoom r C E root.length then
          .continue (.scalar r i (.run ((Scalar r C E root.length).start (⟨m,hl⟩,⟨r.position,hp⟩))))
        else .stuck
      else .stuck
    | .stuck => .stuck
  | .scalar r i s =>
    match paddedQueryStep (Scalar r C E root.length) (writerTick C E j root i) (initial C E root.length j) s with
    | .continue next => .continue (.scalar r i next)
    | .return value => .return value
    | .stuck => .stuck

def handler (C E j : ℕ) (root : Input) : Handler Request (State C E root.length j) :=
  ⟨.start,step C E j root⟩

private theorem scalar_run (C E j : ℕ) (root : Input) (r : Request) (i : Fin (j+1))
    {s : PaddedQueryState (Writer C E root.length j) (Scalar r C E root.length).State} {value : ℕ}
    (runs : CallRuns (paddedQueryStep (Scalar r C E root.length) (writerTick C E j root i)
      (initial C E root.length j)) s value) :
    CallRuns (step C E j root) (.scalar r i s) value := by
  induction runs with
  | ret h => exact .ret (by simp only [step,h])
  | more h _ ih => exact .more (by simp only [step,h]) ih

private theorem measure_run (C E j : ℕ) (root : Input) (r : Request) (i : Fin (j+1))
    {m : Option (Writer C E root.length j) × ℕ} {len value : ℕ}
    (runs : CallRuns (paddedByteLengthStep (writerTick C E j root i)) m len)
    (hLen : len < ReadRoom r C E root.length) (hPos : r.position < ReadRoom r C E root.length)
    (tail : CallRuns (step C E j root) (.scalar r i (.run ((Scalar r C E root.length).start
      (⟨len,hLen⟩,⟨r.position,hPos⟩)))) value) :
    CallRuns (step C E j root) (.measure r i m.1 m.2) value := by
  induction runs with
  | @ret a _ h =>
    rcases a with ⟨writer,n⟩
    exact .more (by simp only [step,h,dite_eq_left hLen,dite_eq_left hPos]) tail
  | @more a b _ h _ ih =>
    rcases a with ⟨writer,n⟩
    rcases b with ⟨next,m⟩
    exact .more (by simp only [step,h]) (ih hLen tail)

/-- The source handler measures its own length and computes the bounded
position from the request. The emitted tape appears only in the proof. -/
theorem handler_exact (C E j : ℕ) (root : Input) (r : Request) (i : Fin (j+1))
    (round : r.round = i.val) {bs : List Bool}
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) bs)
    (size : bs.length < byteCapacity C E root.length) (pos : r.position < (bs.length+2)^4) :
    CallRuns (handler C E j root).step ((handler C E j root).start r)
      (r.query.eval (Input.ofList bs) (r.position)) := by
  have live : r.round < j+1 := round ▸ i.isLt
  have atRound : (⟨r.round,live⟩ : Fin (j+1)) = i := Fin.ext round
  change CallRuns (step C E j root) (.start r) _
  have hLen : bs.length < ReadRoom r C E root.length :=
    size.trans_le ((by omega : byteCapacity C E root.length ≤ byteCapacity C E root.length+2).trans
      (Nat.le_self_pow (by omega) _))
  have hPos : r.position < ReadRoom r C E root.length := compactEntryRead_pos_lt r.query size pos
  refine .more ?_ (measure_run C E j root r i
    (by simpa only [Nat.zero_add] using paddedByteLength_exact trace 0) hLen hPos ?_)
  · simp only [step,dite_eq_left live,atRound]
  · exact scalar_run C E j root r i (paddedCompactEntryScalar_exact trace r.query size _ pos)

/-- The semantic local records, in the actual source's rectangle order,
with the selected receiver numbering of this round. -/
def codes {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (r : ℕ) :
    List ExitAxisCode :=
  let a := ordinaryRoundOriginOperand p ord r
  let h := (ordinaryRoundOriginStep p ord r).permutation
  let old := fun w : a.state.chain.Register => a.name w.val
  let oldInj := a.injectiveName.comp Subtype.val_injective
  let es := selectedExtractionAmbient a.state h (factorExpandedBanks h) (factorExpandedBanks_perm h) old oldInj
  ((List.finRange _).flatMap (extractionSiteAxes a.state.chain a.state.spectators.Wire)).map fun x =>
    ⟨x.x,(es (.inr x.port)).val,(es (.inl x.data)).val⟩

/-- Both ports returned by the reader are valid addresses of the same
physical local extraction frame. -/
theorem codes_ports_lt {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (r : ℕ) (i : Fin (codes p ord r).length) :
    let width := CanonicalMergeOldWidth (ordinaryRoundOriginOperand p ord r).state
    let axis := (codes p ord r)[i.val]
    axis.control < width ∧ axis.target < width := by
  dsimp only [codes]
  simp only [List.getElem_map]
  exact ⟨Fin.isLt _,Fin.isLt _⟩

private theorem emitter_output {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (r : ℕ) :
    ∃ header, emitter.output (operandTapeAt (Input.ofList (encode p).bits) r) =
      Input.ofList (putNat header ++ (codes p ord r).flatMap ExitAxisCode.bits) := by
  let a := ordinaryRoundOriginOperand p ord r
  let source := ordinaryRoundOriginStep p ord r
  let h := source.permutation
  let rows := factorExpandedBanks h
  let old := fun w : a.state.chain.Register => a.name w.val
  have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  let es := selectedExtractionAmbient a.state h rows (factorExpandedBanks_perm h) old oldInj
  let axes := (List.finRange _).flatMap (extractionSiteAxes a.state.chain a.state.spectators.Wire)
  let banks := rawExteriorBanks 12
  have bank : banks.output a.tape =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode old)) := by
    rw [show banks = rawExteriorBanks 12 from rfl,rawExteriorBanks,Transducer.comp_output,source.symbolic]
    exact factorPhysicalBanks_output old oldInj h
  have ret := retiredWidthQuery_eval a.state.chain a.name a.injectiveName a.cuts a.cutTable
  have bytes := rawSelectedExtractionClockList_output 12 banks exteriorOldCount retiredWidthQuery
    a.state a.name a.injectiveName a.cuts a.cutTable a.hadamard a.noReadOnly a.degree h rows
    (factorExpandedBanks_perm h) bank a.widthExact ret
  refine ⟨(numberedExtractionClocks es axes).length,?_⟩
  have operand : operandTapeAt (Input.ofList (encode p).bits) r = a.tape :=
    ordinaryCompactRoundEmitter_output p ord r
  change emitter.output a.tape = Input.ofList (putList (putList putGate) (numberedExtractionClocks es axes)) at bytes
  rw [operand,bytes]
  simp only [putList,codes,axes,numberedExtractionClocks,List.flatMap_map,List.flatMap_assoc,ExitAxisCode.bits]
  rfl

private theorem selectedBytes (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (i : Fin (j+1)) :
    let root := Input.ofList (encode p).bits
    ∃ h, let bits := putNat h ++ (codes p ord i.val).flatMap ExitAxisCode.bits
      Padded.Writes (writerTick C E j root i) (initial C E root.length j) bits ∧
        bits.length < byteCapacity C E root.length := by
  intro root
  obtain ⟨head,bytes⟩ := emitter_output p ord i.val
  have stream := paddedLocalOutput_stream emitter C E j root i fits
  have width := output_lt C E j root i fits
  rw [bytes,Input.toList_ofList] at stream
  rw [bytes] at width
  exact ⟨head,stream,width⟩

/-- The selected axis cardinality, and hence any valid axis ordinal, fits
one writer word. -/
theorem codes_length_lt (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (i : Fin (j+1)) :
    (codes p ord i.val).length < byteCapacity C E (Input.ofList (encode p).bits).length := by
  obtain ⟨head,_,size⟩ := selectedBytes C E j p ord fits i
  exact ((exitAxisBits_length _).trans (by simp : ((codes p ord i.val).flatMap ExitAxisCode.bits).length ≤
    (putNat head ++ (codes p ord i.val).flatMap ExitAxisCode.bits).length)).trans_lt size

/-- Count the actual controlled axes of the selected round. -/
theorem count_runs (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (i : Fin (j+1)) :
    let root := Input.ofList (encode p).bits
    CallRuns (handler C E j root).step ((handler C E j root).start (.count i.val))
      (codes p ord i.val).length := by
  intro root
  obtain ⟨head,trace,size⟩ := selectedBytes C E j p ord fits i
  have pos : 0 < ((putNat head ++ (codes p ord i.val).flatMap ExitAxisCode.bits).length+2)^4 :=
    Nat.pow_pos (by omega)
  simpa only [Request.query,Request.position,exitAxisCountQuery_eval] using
    handler_exact C E j root (.count i.val) i rfl trace size pos

/-- Read one field of a controlled axis of the selected round, on the
same extraction-numbered chart as its physical circuit. -/
theorem field_runs (C E j : ℕ) {n : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
    (fits : PaddedCompilerGraphFits j (paddingSize C E (Input.ofList (encode p).bits).length)
      (Input.ofList (encode p).bits)) (i : Fin (j+1))
    (axis : Fin (codes p ord i.val).length) (f : ExitAxisField) :
    let root := Input.ofList (encode p).bits
    CallRuns (handler C E j root).step ((handler C E j root).start (.field i.val axis.val f))
      (f.value ((codes p ord i.val)[axis.val])) := by
  intro root
  obtain ⟨head,trace,size⟩ := selectedBytes C E j p ord fits i
  let bs := putNat head ++ (codes p ord i.val).flatMap ExitAxisCode.bits
  have encoded : (codes p ord i.val).length ≤ bs.length :=
    (exitAxisBits_length _).trans (by simp [bs])
  have pos : axis.val < (bs.length+2)^4 :=
    (axis.isLt.trans_le encoded).trans_le ((by omega : bs.length ≤ bs.length+2).trans (Nat.le_self_pow (by decide) _))
  simpa only [Request.query,Request.position,exitAxisFieldQuery_eval f head _ axis] using
    handler_exact C E j root (.field i.val axis.val f) i rfl trace size pos

end RuntimeExitAxis

end

end DepthReduction.Uniform.TerminalMergeReceiver
