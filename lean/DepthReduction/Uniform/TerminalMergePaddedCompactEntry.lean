module

public import DepthReduction.Uniform.TerminalMergeCompactEntrySource
public import DepthReduction.Uniform.TerminalMergeOriginCursor
public import DepthReduction.Uniform.ShorCountTreeGateFields

/-! # Runtime-selected compact entry rows -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Circuit.TerminalChain Manuscript Merge Manuscript.Pair Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
open MergeViewDriver VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The selected operand's actual serialized entry is the canonical encoding
of its three physical rows. The same program acts on the extraction chart. -/
theorem PreparationOperand.compactEntry_encoded {b : ℕ} {w : Query} (a : PreparationOperand b w) :
    ∃ p : Program (Fin (CanonicalMergeOldWidth a.state)),
      (rawCompactPhysicalEnterCode b w).output a.tape = Input.ofList (encode p).bits ∧ depth p = 3 ∧
      ∀ ξ : Ket (a.state.old.Wire ⊕ a.resource),
        run p (relabel (a.extractionBase a.extracted.fresh) ξ) =
          relabel (a.extractionBase a.extracted.fresh)
            (run (ι := Wl a.state.chain a.state.spectators.Wire)
              (enterProg a.state.chain a.state.spectators.Wire) ξ) := by
  let c := a.state.chain
  let old := fun v : c.Register => a.name v.val
  have inj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  obtain ⟨bs,h,trace⟩ := a.extracted.source_numbering
  dsimp only at trace
  let rows := factorExpandedBanks h
  let p := physicalCompactEnter a.state h rows old inj a.hadamard a.noReadOnly
  have bytes := rawCompactPhysicalEnterCode_output b w a.state a.name a.injectiveName a.cuts a.cutTable
    a.hadamard a.noReadOnly a.degree a.widthExact h trace.1
  have clocks : compactExteriorInputClocks a.state h old inj = (encode p).clocks :=
    (physicalCompactEnter_clocks a.state h rows old inj a.hadamard a.noReadOnly).symm
  change (rawCompactPhysicalEnterCode b w).output a.tape = _ at bytes
  rw [clocks] at bytes
  refine ⟨p,bytes,rfl,?_⟩
  intro ξ
  rw [trace.2]
  exact (physicalCompactEnter_run a.state h rows old inj a.hadamard a.noReadOnly _).trans
    (exteriorEnterOnExtractionChart_action a.state h rows (factorExpandedBanks_perm h) old inj ξ)

/-- The streamer's word capacity also bounds the selected output tape. -/
def compactEntryByteCode := paddedLocalOutputCode (rawCompactPhysicalEnterCode 12 exteriorOldCount)

def compactEntryByteCapacity (C E N : ℕ) : ℕ :=
  paddedTableCapacity (compactEntryByteCode C E) (paddedViewBound C E N)

theorem compactEntry_output_lt (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (fits : PaddedCompilerGraphFits j (paddingSize C E root.length) root) :
    ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output (operandTapeAt root i.val)).length <
      compactEntryByteCapacity C E root.length := by
  let emit := rawCompactPhysicalEnterCode 12 exteriorOldCount
  let code := compactEntryByteCode C E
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

/-- The program is selected by a runtime round on the original ordinary tape.
The output, width, row count, and arbitrary-ket action use the same witness. -/
theorem ordinaryPaddedCompactEntry_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ (i : Fin (j+1)),
        let a := (ordinaryPreparationSet p ord (j+1)) i
        ∃ q : Program (Fin (CanonicalMergeOldWidth a.state)),
          Padded.Writes (paddedLocalOutputTick (rawCompactPhysicalEnterCode 12 exteriorOldCount) C E j root i)
            (some (Padded.initial (compilerGraphTarget j))) (encode q).bits ∧
          read (encode q).bits = some ⟨CanonicalMergeOldWidth a.state,q⟩ ∧ depth q = 3 ∧
          (∀ ξ : Ket (a.state.old.Wire ⊕ a.resource),
            run q (relabel (a.extractionBase a.extracted.fresh) ξ) =
              relabel (a.extractionBase a.extracted.fresh)
                (run (ι := Wl a.state.chain a.state.spectators.Wire)
                  (enterProg a.state.chain a.state.spectators.Wire) ξ)) ∧
          (encode q).bits.length < compactEntryByteCapacity C E root.length := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root j i a
  obtain ⟨q,bytes,rows,act⟩ := a.compactEntry_encoded
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have fits := paddedCompilerGraphFits_of_bound j C E root bound
  have trace := paddedLocalOutput_stream (rawCompactPhysicalEnterCode 12 exteriorOldCount) C E j root i fits
  have room := compactEntry_output_lt C E j root i fits
  change Padded.Writes _ _ ((rawCompactPhysicalEnterCode 12 exteriorOldCount).output
    (operandTapeAt root i.val)).toList at trace
  rw [show operandTapeAt root i.val = a.tape from ordinaryCompactRoundEmitter_output p ord i.val,
    bytes,Input.toList_ofList] at trace
  rw [show operandTapeAt root i.val = a.tape from ordinaryCompactRoundEmitter_output p ord i.val,
    bytes] at room
  exact ⟨q,trace,read_encode_bits _,rows,act,room⟩


open TransferExecutor VirtualOperand.Local

/-- The selected byte length is measured on the runtime writer without saving
any records. Empty outputs and an emit that also ends the writer are covered. -/
def paddedByteLengthStep {s c j : ℕ}
    (tick : Padded.Phase s c j → Option (Padded.Event s c j)) :
    Option (Padded.Phase s c j) × ℕ → Call (Option (Padded.Phase s c j) × ℕ)
  | (none,n) => .return n
  | (some p,n) =>
    match tick p with
    | some .finish => .return n
    | some (.next q) => .continue (some q,n)
    | some (.emit _ q) => .continue (q,n+1)
    | none => .stuck

theorem paddedByteLength_exact {s c j : ℕ} {tick : Padded.Phase s c j → Option (Padded.Event s c j)}
    {p : Option (Padded.Phase s c j)} {bs : List Bool} (trace : Padded.Writes tick p bs) (n : ℕ) :
    CallRuns (paddedByteLengthStep tick) (p,n) (n+bs.length) := by
  induction trace generalizing n with
  | done => exact .ret rfl
  | finish h => exact .ret (by simp [paddedByteLengthStep,h])
  | more h _ ih => exact .more (by simp only [paddedByteLengthStep,h]) (ih n)
  | emit h _ ih =>
    refine .more ?_ (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using ih (n+1))
    simp only [paddedByteLengthStep,h]

/-- Between local instructions there is no writer state. An input read restarts
one writer and consumes only the requested bit. -/
inductive PaddedQueryState (Phase State : Type) where
  | run (state : State)
  | seek (state : State) (phase : Option Phase) (remaining : ℕ)

def paddedQueryStep {s c j cap : ℕ} {A : Type} (q : Routine cap A (Fin cap))
    (tick : Padded.Phase s c j → Option (Padded.Event s c j)) (initial : Option (Padded.Phase s c j)) :
    PaddedQueryState (Padded.Phase s c j) q.State → Call (PaddedQueryState (Padded.Phase s c j) q.State)
  | .run state =>
    match q.step state with
    | .done v => .return v.val
    | .internal next => .continue (.run next)
    | .read i next => .continue (.seek next initial i.val)
  | .seek state none _ => .continue (.run (q.answer state false))
  | .seek state (some p) offset =>
    match tick p with
    | some .finish => .continue (.run (q.answer state false))
    | some (.next t) => .continue (.seek state (some t) offset)
    | some (.emit b t) =>
      match offset with
      | 0 => .continue (.run (q.answer state b))
      | i+1 => .continue (.seek state t i)
    | none => .stuck

private theorem paddedQuery_seek {s c j cap : ℕ} {A : Type} (q : Routine cap A (Fin cap))
    {tick : Padded.Phase s c j → Option (Padded.Event s c j)} (initial : Option (Padded.Phase s c j))
    {p : Option (Padded.Phase s c j)} {bs : List Bool} (trace : Padded.Writes tick p bs)
    (state : q.State) (offset v : ℕ)
    (returned : CallRuns (paddedQueryStep q tick initial)
      (.run (q.answer state (bs[offset]?.getD false))) v) :
    CallRuns (paddedQueryStep q tick initial) (.seek state p offset) v := by
  induction trace generalizing offset with
  | done => exact .more rfl returned
  | finish h => exact .more (by simp [paddedQueryStep,h]) returned
  | more h _ ih => exact .more (by simp only [paddedQueryStep,h]) (ih offset returned)
  | emit h _ ih =>
    cases offset with
    | zero => exact .more (by simp [paddedQueryStep,h]) returned
    | succ i => exact .more (by simp only [paddedQueryStep,h]) (ih i returned)

private theorem ofList_read_getElemD (bs : List Bool) (i : ℕ) :
    (Input.ofList bs).read i = bs[i]?.getD false := by
  by_cases h : i < bs.length <;> simp [Input.read,Input.ofList,h]

/-- Interpret the existing fixed local query routine on the writer's bit view.
Its path depends on the scalar query input and each requested bit is obtained
by restarting the same source-driven writer. -/
theorem paddedQuery_exact {s c j cap : ℕ} {A : Type} (q : Routine cap A (Fin cap))
    {tick : Padded.Phase s c j → Option (Padded.Event s c j)}
    {initial : Option (Padded.Phase s c j)} {bs : List Bool} (trace : Padded.Writes tick initial bs)
    {state : q.State} {value : Fin cap} (run : q.Runs (Input.ofList bs) state value) :
    CallRuns (paddedQueryStep q tick initial) (.run state) value.val := by
  induction run with
  | done h => exact .ret (by simp only [paddedQueryStep,h])
  | internal h _ ih => exact .more (by simp only [paddedQueryStep,h]) ih
  | read h _ ih =>
    rw [ofList_read_getElemD] at ih
    refine .more ?_ (paddedQuery_seek q initial trace _ _ _ ih)
    simp only [paddedQueryStep,h]

/-- Run a query at a runtime position on the emitted byte tape. -/
theorem paddedByteQuery_exact {s c j cap : ℕ}
    {tick : Padded.Phase s c j → Option (Padded.Event s c j)}
    {initial : Option (Padded.Phase s c j)} {bs : List Bool} (trace : Padded.Writes tick initial bs)
    (q : Query) (enough : 2 ≤ cap) (n i : Fin cap) (len : n.val = bs.length)
    (fits : (bs.length+2)^q.workDegree < cap) :
    CallRuns (paddedQueryStep (queryRoutine enough q) tick initial)
      (.run ((queryRoutine enough q).start (n,i))) (q.eval (Input.ofList bs) i.val) := by
  obtain ⟨value,run,eq⟩ := queryRoutine_exact enough q (Input.ofList bs) n i len fits
  rw [← eq]
  exact paddedQuery_exact _ trace run


open TerminalSeedSerialize NativeTransferScan ShorCountTree

/-- The gate-count query takes the clock ordinal as its runtime position. -/
def compactEntryGateCountQuery : Query := gateCountAt positionValue

theorem compactEntryGateCountQuery_eval (c : CircuitCode) (i : Fin c.clocks.length) :
    compactEntryGateCountQuery.eval (Input.ofList c.bits) i.val = c.clocks[i.val].length := by
  apply gateCountAt_eval
  have short : c.clocks.length < c.bits.length := by
    simp only [bits,putList,putNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  change i.val % (c.bits.length+2)^4 = i.val
  apply Nat.mod_eq_of_lt
  have one := Nat.pow_le_pow_right (by omega : 0 < c.bits.length+2) (by decide : 1 ≤ (4 : ℕ))
  rw [pow_one] at one
  omega

private def compactEntryGatePair : Query := .arithAt .div positionValue (smallQuery 3)
private def compactEntryGateClock : Query := .arithAt .div compactEntryGatePair strideValue
private def compactEntryGateSlot : Query := .arithAt .mod compactEntryGatePair strideValue
private def compactEntryGateField : Query := .arithAt .mod positionValue (smallQuery 3)

/-- A runtime request for the opcode or either of the first two data fields. -/
def compactEntryGateRequest (length clock gate field : ℕ) : ℕ :=
  3*(clock*(length+1)+gate)+field

@[no_expose] def compactEntryGateFieldQuery : Query :=
  nativeGateFieldAt compactEntryGateClock compactEntryGateSlot compactEntryGateField

/-- Every valid pair of clock and gate ordinals fits the same byte-length
radix, including clocks with an empty gate row. -/
theorem compactEntryOrdinals_lt (c : CircuitCode) (i : Fin c.clocks.length)
    (g : Fin c.clocks[i.val].length) : i.val < c.bits.length ∧ g.val < c.bits.length := by
  have clock : c.clocks.length < c.bits.length := by
    simp only [bits,putList,putNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have row : (putList putGate c.clocks[i.val]).length ≤ (c.clocks.flatMap (putList putGate)).length := by
    have inside := List.getElem_mem (l := c.clocks) i.isLt
    generalize c.clocks[i.val] = row at inside ⊢
    generalize c.clocks = rows at inside ⊢
    induction rows with
    | nil => simp at inside
    | cons h t ih =>
      simp only [List.mem_cons] at inside
      simp only [List.flatMap_cons,List.length_append]
      rcases inside with rfl | hl
      · omega
      · exact (ih hl).trans (Nat.le_add_left _ _)
  have gate : c.clocks[i.val].length < (putList putGate c.clocks[i.val]).length := by
    simp [putList,putNat]
  have body : (c.clocks.flatMap (putList putGate)).length ≤ c.bits.length := by
    simp only [bits,putList,List.length_append]; omega
  exact ⟨i.isLt.trans clock,g.isLt.trans (gate.trans_le (row.trans body))⟩

theorem compactEntryGateRequest_lt (L c g f : ℕ) (clock : c < L+1) (gate : g < L+1)
    (field : f < 3) : compactEntryGateRequest L c g f < (L+2)^4 := by
  have pair : c*(L+1)+g < (L+1)^2 := by
    rw [pow_two]
    have h : c*(L+1)+g < (c+1)*(L+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ clock)
  have threeFit : 3 ≤ (L+2)^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  unfold compactEntryGateRequest
  calc
    _ < 3*((L+1)^2) := by omega
    _ ≤ (L+2)^2*(L+2)^2 := Nat.mul_le_mul threeFit (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← Nat.pow_add]

theorem compactEntryGateFieldQuery_eval (c : CircuitCode) (i : Fin c.clocks.length)
    (g : Fin c.clocks[i.val].length) (f : Fin (nativeGateFields c.clocks[i.val][g.val]).length)
    (small : f.val < 3) :
    compactEntryGateFieldQuery.eval (Input.ofList c.bits) (compactEntryGateRequest c.bits.length i.val g.val f.val) =
      (nativeGateFields c.clocks[i.val][g.val])[f.val] := by
  let t := Input.ofList c.bits
  let L := c.bits.length
  let address := compactEntryGateRequest L i.val g.val f.val
  have size := compactEntryOrdinals_lt c i g
  have req : positionValue.eval t address = address :=
    Nat.mod_eq_of_lt (compactEntryGateRequest_lt L i.val g.val f.val (by dsimp [L]; omega)
      (by dsimp [L]; omega) small)
  have pair : compactEntryGatePair.eval t address = i.val*(L+1)+g.val := by
    change positionValue.eval t address / (smallQuery 3).eval t address = _
    rw [req,smallQuery_eval]
    dsimp [address,compactEntryGateRequest]
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide : 0 < 3),Nat.div_eq_of_lt small,Nat.zero_add]
  have ci : compactEntryGateClock.eval t address = i.val := by
    change compactEntryGatePair.eval t address / strideValue.eval t address = _
    rw [pair,strideValue_eval]
    change (i.val*(L+1)+g.val)/(L+1) = i.val
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show g.val < L+1 from by dsimp [L]; omega),Nat.zero_add]
  have gi : compactEntryGateSlot.eval t address = g.val := by
    change compactEntryGatePair.eval t address % strideValue.eval t address = _
    rw [pair,strideValue_eval]
    change (i.val*(L+1)+g.val)%(L+1) = g.val
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show g.val < L+1 from by dsimp [L]; omega)]
  have fi : compactEntryGateField.eval t address = f.val := by
    change positionValue.eval t address % (smallQuery 3).eval t address = _
    rw [req,smallQuery_eval]
    dsimp [address,compactEntryGateRequest]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact nativeGateFieldAt_eval c i g _ _ _ address ci gi f fi


/-- A fixed polynomial enlargement of the writer word holds the local query
workspace and its packed runtime request. -/
def compactEntryReadCapacity (q : Query) (byteCapacity : ℕ) : ℕ :=
  (byteCapacity+2)^(q.workDegree+5)

theorem compactEntryReadEnough (q : Query) (byteCapacity : ℕ) :
    2 ≤ compactEntryReadCapacity q byteCapacity :=
  (by omega : 2 ≤ byteCapacity+2).trans (Nat.le_self_pow (by omega) _)

theorem compactEntryRead_pos_lt (q : Query) {B L i : ℕ} (size : L < B)
    (pos : i < (L+2)^4) : i < compactEntryReadCapacity q B := by
  exact pos.trans_le ((Nat.pow_le_pow_left (by omega : L+2 ≤ B+2) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem paddedCompactEntryScalar_exact {s B j : ℕ}
    {tick : Padded.Phase s B j → Option (Padded.Event s B j)}
    {initial : Option (Padded.Phase s B j)} {bs : List Bool} (trace : Padded.Writes tick initial bs)
    (q : Query) (size : bs.length < B) (i : ℕ) (pos : i < (bs.length+2)^4) :
    let enough := compactEntryReadEnough q B
    let n : Fin (compactEntryReadCapacity q B) := ⟨bs.length,by
      exact size.trans_le ((by omega : B ≤ B+2).trans (Nat.le_self_pow (by omega) _))⟩
    let request : Fin (compactEntryReadCapacity q B) := ⟨i,compactEntryRead_pos_lt q size pos⟩
    CallRuns (paddedQueryStep (queryRoutine enough q) tick initial)
      (.run ((queryRoutine enough q).start (n,request))) (q.eval (Input.ofList bs) i) := by
  intro enough n request
  apply paddedByteQuery_exact trace q enough n request rfl
  exact (Nat.pow_le_pow_left (by omega : bs.length+2 ≤ B+2) _).trans_lt
    (Nat.pow_lt_pow_right (by omega) (by omega))

/-- Count a selected compact entry clock directly from the runtime stream. -/
theorem paddedCompactEntryGateCount {s B j : ℕ}
    {tick : Padded.Phase s B j → Option (Padded.Event s B j)}
    {initial : Option (Padded.Phase s B j)} (c : CircuitCode) (i : Fin c.clocks.length)
    (trace : Padded.Writes tick initial c.bits) (size : c.bits.length < B) :
    let q := compactEntryGateCountQuery
    let enough := compactEntryReadEnough q B
    ∃ n request : Fin (compactEntryReadCapacity q B),
      n.val = c.bits.length ∧ request.val = i.val ∧
      CallRuns (paddedQueryStep (queryRoutine enough q) tick initial)
        (.run ((queryRoutine enough q).start (n,request))) c.clocks[i.val].length := by
  intro q enough
  have short : c.clocks.length < c.bits.length := by
    simp only [bits,putList,putNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have pos : i.val < (c.bits.length+2)^4 := i.isLt.trans (short.trans_le
    ((by omega : c.bits.length ≤ c.bits.length+2).trans (Nat.le_self_pow (by decide) _)))
  have exact_ := paddedCompactEntryScalar_exact trace q size i.val pos
  rw [compactEntryGateCountQuery_eval] at exact_
  exact ⟨_,_,rfl,rfl,exact_⟩

/-- Read the opcode or a first/second field of a selected source gate by a
bounded scalar replay of the actual writer. -/
theorem paddedCompactEntryGateField {s B j : ℕ}
    {tick : Padded.Phase s B j → Option (Padded.Event s B j)}
    {initial : Option (Padded.Phase s B j)} (c : CircuitCode) (i : Fin c.clocks.length)
    (g : Fin c.clocks[i.val].length) (f : Fin (nativeGateFields c.clocks[i.val][g.val]).length)
    (small : f.val < 3) (trace : Padded.Writes tick initial c.bits) (size : c.bits.length < B) :
    let q := compactEntryGateFieldQuery
    let enough := compactEntryReadEnough q B
    ∃ n request : Fin (compactEntryReadCapacity q B),
      n.val = c.bits.length ∧ request.val = compactEntryGateRequest c.bits.length i.val g.val f.val ∧
      CallRuns (paddedQueryStep (queryRoutine enough q) tick initial)
        (.run ((queryRoutine enough q).start (n,request))) (nativeGateFields c.clocks[i.val][g.val])[f.val] := by
  intro q enough
  let r := compactEntryGateRequest c.bits.length i.val g.val f.val
  have valid := compactEntryOrdinals_lt c i g
  have pos := compactEntryGateRequest_lt c.bits.length i.val g.val f.val (by omega) (by omega) small
  have exact_ := paddedCompactEntryScalar_exact trace q size r pos
  change CallRuns _ _ (compactEntryGateFieldQuery.eval (Input.ofList c.bits) r) at exact_
  exact ⟨_,_,rfl,rfl,by simpa only [r,compactEntryGateFieldQuery_eval c i g f small] using exact_⟩


/-- The writer and its enlarged scalar-lookup word sizes are themselves fixed
queries on the original input length. -/
def compactEntryByteCapacityQuery (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (paddedViewBoundQuery C E) (smallQuery 2))
    (paddedTableDegree (compactEntryByteCode C E)+1)

def compactEntryReadCapacityQuery (q : Query) (C E : ℕ) : Query :=
  paddedPowerQuery (.arithAt .add (compactEntryByteCapacityQuery C E) (smallQuery 2)) (q.workDegree+5)

theorem compactEntryByteCapacityQuery_eval (C E : ℕ) (root : Input) (i : ℕ) :
    (compactEntryByteCapacityQuery C E).eval root i = compactEntryByteCapacity C E root.length := by
  rw [compactEntryByteCapacityQuery,paddedPowerQuery_eval]
  change ((paddedViewBoundQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [paddedViewBoundQuery_eval,smallQuery_eval]
  rfl

theorem compactEntryReadCapacityQuery_eval (q : Query) (C E : ℕ) (root : Input) (i : ℕ) :
    (compactEntryReadCapacityQuery q C E).eval root i =
      compactEntryReadCapacity q (compactEntryByteCapacity C E root.length) := by
  rw [compactEntryReadCapacityQuery,paddedPowerQuery_eval]
  change ((compactEntryByteCapacityQuery C E).eval root i+(smallQuery 2).eval root i)^_ = _
  rw [compactEntryByteCapacityQuery_eval,smallQuery_eval]
  rfl

/-- One runtime packet, one local query configuration, setup and scalar
counters. The query configuration is fixed-size at every word capacity. -/
def compactEntryReadBits (q : Query) (C E N j : ℕ) : ℕ :=
  let W := compactEntryByteCapacity C E N
  let Q := compactEntryReadCapacity q W
  let M := (transducerRoutine (show 2 ≤ 2 by decide) ⟨q,q⟩).layout.slots
  Padded.Packet.bits (paddedTableSlots (compactEntryByteCode C E)) W (2*j+2) +
    (M+8)*(Nat.clog 2 Q+1) + 2*Nat.clog 2 (2*j+3) +
    ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
    (compactEntryByteCapacityQuery C E).workspaceBits N + (compactEntryReadCapacityQuery q C E).workspaceBits N

theorem compactEntryRead_slots (q : Query) (W : ℕ) :
    (queryRoutine (compactEntryReadEnough q W) q).layout.slots ≤
      (transducerRoutine (show 2 ≤ 2 by decide) ⟨q,q⟩).layout.slots := by
  rw [← transducerSlots (compactEntryReadEnough q W) (by decide : 2 ≤ 2) ⟨q,q⟩]
  simp only [transducerRoutine,Routine.mapInput,Routine.mapOutput,Routine.select,Layout.sum]
  omega

/-- The scalar replay charges O((j+1) log N) bits for the padded driver and
local query state, including setup and bounded request registers. -/
theorem compactEntryReadBits_le (q : Query) (C E : ℕ) :
    ∃ B, ∀ N j, j ≤ N+1 → compactEntryReadBits q C E N j ≤ B*(j+1)*Nat.clog 2 (N+2) := by
  obtain ⟨A,capacity⟩ := paddedCapacity_wordBits C E
  let code := compactEntryByteCode C E
  let d := paddedTableDegree code+1
  let D := A*d
  let m := paddedTableSlots code
  let M := (transducerRoutine (show 2 ≤ 2 by decide) ⟨q,q⟩).layout.slots
  let e := q.workDegree+5
  let charge := fun a : Query => a.workWords*a.workDegree
  let setup := charge ordinaryMergeRoundCount + charge (paddedSizeQuery C E) +
    charge (compactEntryByteCapacityQuery C E) + charge (compactEntryReadCapacityQuery q C E)
  refine ⟨21+(3*m+3)*D+(M+8)*(e*(D+1)+1)+setup,?_⟩
  intro N j rounds
  let H := Nat.clog 2 (N+2)
  let L := j+1
  let s := 2*j+2
  let size := paddedViewBound C E N
  let W := compactEntryByteCapacity C E N
  let Q := compactEntryReadCapacity q W
  let w := Nat.clog 2 W
  have hpos : 1 ≤ H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    (show 2^0 < N+2 by omega)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have wbound : w ≤ D*H := by
    let old := paddedTableCapacity (paddedStage C E) size
    have big : size+2 ≤ old := Nat.le_self_pow (Nat.succ_ne_zero (paddedTableDegree (paddedStage C E))) _
    apply Nat.clog_le_of_le_pow
    calc
      W = (size+2)^d := rfl
      _ ≤ old^d := Nat.pow_le_pow_left big _
      _ ≤ (2^(A*H))^d := Nat.pow_le_pow_left
        ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (capacity N))) _
      _ = 2^(D*H) := by rw [← Nat.pow_mul]; congr 1; dsimp [D]; ring
  have qbound : Nat.clog 2 Q ≤ e*(w+1) := by
    have wpos : 2 ≤ W := paddedTableEnough code size
    have base : W+2 ≤ 2^(w+1) := by
      rw [pow_succ]
      exact (by omega : W+2 ≤ W*2).trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
    apply Nat.clog_le_of_le_pow
    change (W+2)^e ≤ _
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left base _
  have address : Nat.clog 2 (s+1) ≤ 3*H := by
    have total : s+1 ≤ (N+2)^3 := by
      have twice := Nat.mul_le_mul_right (N+2) (show 2 ≤ N+2 by omega)
      have thrice := Nat.mul_le_mul_right (N+2) twice
      dsimp [s]
      nlinarith
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,Nat.pow_mul]
    exact total.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have graph : Nat.clog 2 s ≤ 3*H := (Nat.clog_mono_right 2 (Nat.le_succ s)).trans address
  have num : s+1 ≤ 3*L := by dsimp [s,L]; omega
  have addrCost : (s+1)*Nat.clog 2 s + 3*Nat.clog 2 (s+1)+3 ≤ 21*L*H := by
    calc
      _ ≤ (3*L)*(3*H)+3*(3*H)+3 := Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul num graph) (Nat.mul_le_mul_left _ address)) _
      _ ≤ _ := by nlinarith [Nat.mul_le_mul hL hpos,Nat.mul_le_mul_right H hL]
  have rows : (s+1)*m+3 ≤ (3*m+3)*L := by nlinarith [Nat.mul_le_mul_right m num]
  have readCost : Nat.clog 2 Q+1 ≤ (e*(D+1)+1)*H := by
    calc
      _ ≤ e*(w+1)+1 := Nat.add_le_add_right qbound _
      _ ≤ e*((D+1)*H)+H := Nat.add_le_add (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,Nat.one_mul]; omega)) hpos
      _ = _ := by ring
  have setupCost : ordinaryMergeRoundCount.workspaceBits N + (paddedSizeQuery C E).workspaceBits N +
      (compactEntryByteCapacityQuery C E).workspaceBits N + (compactEntryReadCapacityQuery q C E).workspaceBits N ≤
      setup*H := by
    simp only [setup,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Query.workspaceBits_le _ _) (Query.workspaceBits_le _ _))
      (Query.workspaceBits_le _ _)) (Query.workspaceBits_le _ _)
  change (s+1)*Nat.clog 2 s + Nat.clog 2 (s+1) + 3 + ((s+1)*m+3)*w +
    (M+8)*(Nat.clog 2 Q+1) + 2*Nat.clog 2 (s+1) + ordinaryMergeRoundCount.workspaceBits N +
    (paddedSizeQuery C E).workspaceBits N + (compactEntryByteCapacityQuery C E).workspaceBits N +
    (compactEntryReadCapacityQuery q C E).workspaceBits N ≤ _
  calc
    _ = ((s+1)*Nat.clog 2 s+3*Nat.clog 2 (s+1)+3)+((s+1)*m+3)*w +
        (M+8)*(Nat.clog 2 Q+1) + (ordinaryMergeRoundCount.workspaceBits N+(paddedSizeQuery C E).workspaceBits N+
        (compactEntryByteCapacityQuery C E).workspaceBits N+(compactEntryReadCapacityQuery q C E).workspaceBits N) := by ring
    _ ≤ 21*L*H + ((3*m+3)*L)*(D*H) + (M+8)*((e*(D+1)+1)*H) + setup*H :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add addrCost (Nat.mul_le_mul rows wbound))
        (Nat.mul_le_mul_left _ readCost)) setupCost
    _ ≤ _ := by
      have push : (M+8)*((e*(D+1)+1)*H)+setup*H ≤
          ((M+8)*((e*(D+1)+1)*H)+setup*H)*L := by simpa using Nat.mul_le_mul_left _ hL
      calc
        _ ≤ 21*L*H + ((3*m+3)*L)*(D*H) + (((M+8)*((e*(D+1)+1)*H)+setup*H)*L) := by omega
        _ = _ := by ring


namespace RuntimeCompactEntry

inductive Request where
  | count (round clock : ℕ)
  | field (round clock gate field : ℕ)

def Request.round : Request → ℕ
  | .count r _ | .field r _ _ _ => r

def Request.query : Request → Query
  | .count .. => compactEntryGateCountQuery
  | .field .. => compactEntryGateFieldQuery

def Request.position : Request → ℕ → ℕ
  | .count _ c, _ => c
  | .field _ c g f, L => compactEntryGateRequest L c g f

abbrev Writer (C E N j : ℕ) :=
  Padded.Phase (paddedTableSlots (compactEntryByteCode C E)) (compactEntryByteCapacity C E N) (2*j+2)

abbrev ReadRoom (r : Request) (C E N : ℕ) :=
  compactEntryReadCapacity r.query (compactEntryByteCapacity C E N)

abbrev Scalar (r : Request) (C E N : ℕ) :=
  queryRoutine (compactEntryReadEnough r.query (compactEntryByteCapacity C E N)) r.query

inductive State (C E N j : ℕ) where
  | start (r : Request)
  | measure (r : Request) (i : Fin (j+1)) (writer : Option (Writer C E N j)) (length : ℕ)
  | scalar (r : Request) (i : Fin (j+1))
      (state : PaddedQueryState (Writer C E N j) (Scalar r C E N).State)

def writerTick (C E j : ℕ) (root : Input) (i : Fin (j+1)) :=
  paddedLocalOutputTick (rawCompactPhysicalEnterCode 12 exteriorOldCount) C E j root i

def initial (C E N j : ℕ) : Option (Writer C E N j) := some (Padded.initial (compilerGraphTarget j))

/-- The selected round is runtime data. The handler first computes the tape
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
        if hp : r.position m < ReadRoom r C E root.length then
          .continue (.scalar r i (.run ((Scalar r C E root.length).start (⟨m,hl⟩,⟨r.position m,hp⟩))))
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
    (hLen : len < ReadRoom r C E root.length) (hPos : r.position len < ReadRoom r C E root.length)
    (tail : CallRuns (step C E j root) (.scalar r i (.run ((Scalar r C E root.length).start
      (⟨len,hLen⟩,⟨r.position len,hPos⟩)))) value) :
    CallRuns (step C E j root) (.measure r i m.1 m.2) value := by
  induction runs with
  | @ret a _ h =>
    rcases a with ⟨writer,n⟩
    exact .more (by simp only [step,h,dite_eq_left hLen,dite_eq_left hPos]) tail
  | @more a b _ h _ ih =>
    rcases a with ⟨writer,n⟩
    rcases b with ⟨next,m⟩
    exact .more (by simp only [step,h]) (ih hLen hPos tail)

/-- The source handler measures its own length and computes the bounded
position from the request. The emitted tape appears only in the proof. -/
theorem handler_exact (C E j : ℕ) (root : Input) (r : Request) (i : Fin (j+1))
    (round : r.round = i.val) {bs : List Bool}
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) bs)
    (size : bs.length < compactEntryByteCapacity C E root.length) (pos : r.position bs.length < (bs.length+2)^4) :
    CallRuns (handler C E j root).step ((handler C E j root).start r)
      (r.query.eval (Input.ofList bs) (r.position bs.length)) := by
  have live : r.round < j+1 := round ▸ i.isLt
  have atRound : (⟨r.round,live⟩ : Fin (j+1)) = i := Fin.ext round
  change CallRuns (step C E j root) (.start r) _
  have hLen : bs.length < ReadRoom r C E root.length :=
    size.trans_le ((by omega : compactEntryByteCapacity C E root.length ≤ compactEntryByteCapacity C E root.length+2).trans
      (Nat.le_self_pow (by omega) _))
  have hPos : r.position bs.length < ReadRoom r C E root.length := compactEntryRead_pos_lt r.query size pos
  refine .more ?_ (measure_run C E j root r i
    (by simpa only [Nat.zero_add] using paddedByteLength_exact trace 0) hLen hPos ?_)
  · simp only [step,dite_eq_left live,atRound]
  · exact scalar_run C E j root r i (paddedCompactEntryScalar_exact trace r.query size _ pos)

theorem handler_count_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode) (clock : Fin c.clocks.length)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < compactEntryByteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.count i.val clock.val))
      c.clocks[clock.val].length := by
  have bound : c.clocks.length < c.bits.length := by
    simp only [bits,putList,putNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have pos : clock.val < (c.bits.length+2)^4 := clock.isLt.trans (bound.trans_le
    ((by omega : c.bits.length ≤ c.bits.length+2).trans (Nat.le_self_pow (by decide) _)))
  simpa only [Request.query,Request.position,compactEntryGateCountQuery_eval] using
    handler_exact C E j root (.count i.val clock.val) i rfl trace size pos

theorem handler_field_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode) (clock : Fin c.clocks.length) (g : Fin c.clocks[clock.val].length)
    (f : Fin (nativeGateFields c.clocks[clock.val][g.val]).length) (small : f.val < 3)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < compactEntryByteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.field i.val clock.val g.val f.val))
      (nativeGateFields c.clocks[clock.val][g.val])[f.val] := by
  have valid := compactEntryOrdinals_lt c clock g
  have pos := compactEntryGateRequest_lt c.bits.length clock.val g.val f.val (by omega) (by omega) small
  simpa only [Request.query,Request.position,compactEntryGateFieldQuery_eval c clock g f small] using
    handler_exact C E j root (.field i.val clock.val g.val f.val) i rfl trace size pos

end RuntimeCompactEntry

end

end DepthReduction.Uniform.TerminalMergeReceiver
