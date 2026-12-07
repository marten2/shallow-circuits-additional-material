module

public import DepthReduction.Uniform.TerminalMergePaddedCompactEntry
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Replay and query the emitted physical exit of a runtime round -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open CircuitCode MergeViewDriver TransferExecutor SerializedCircuitRoute ShorCountTree
open TerminalNamedCut TerminalSerializedChain VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace RuntimeExitRead

inductive Request where
  | clocks (round : ℕ)
  | count (round clock : ℕ)
  | field (round clock gate field : ℕ)

def Request.round : Request → ℕ
  | .clocks r | .count r _ | .field r _ _ _ => r

def Request.query : Request → Query
  | .clocks .. => clockCountQuery
  | .count .. => compactEntryGateCountQuery
  | .field .. => compactEntryGateFieldQuery

def Request.position : Request → ℕ → ℕ
  | .clocks _, _ => 0
  | .count _ c, _ => c
  | .field _ c g f, L => compactEntryGateRequest L c g f

/-- Actual selected-merge exit serializer, before global relocation. -/
def emitter := rawPhysicalExteriorCode true 12 exteriorOldCount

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
    (size : bs.length < byteCapacity C E root.length) (pos : r.position bs.length < (bs.length+2)^4) :
    CallRuns (handler C E j root).step ((handler C E j root).start r)
      (r.query.eval (Input.ofList bs) (r.position bs.length)) := by
  have live : r.round < j+1 := round ▸ i.isLt
  have atRound : (⟨r.round,live⟩ : Fin (j+1)) = i := Fin.ext round
  change CallRuns (step C E j root) (.start r) _
  have hLen : bs.length < ReadRoom r C E root.length :=
    size.trans_le ((by omega : byteCapacity C E root.length ≤ byteCapacity C E root.length+2).trans
      (Nat.le_self_pow (by omega) _))
  have hPos : r.position bs.length < ReadRoom r C E root.length := compactEntryRead_pos_lt r.query size pos
  refine .more ?_ (measure_run C E j root r i
    (by simpa only [Nat.zero_add] using paddedByteLength_exact trace 0) hLen hPos ?_)
  · simp only [step,dite_eq_left live,atRound]
  · exact scalar_run C E j root r i (paddedCompactEntryScalar_exact trace r.query size _ pos)

theorem handler_clocks_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < byteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.clocks i.val)) c.clocks.length := by
  have pos : 0 < (c.bits.length+2)^4 := Nat.pow_pos (by omega)
  simpa only [Request.query, Request.position, clockCountQuery_eval] using
    handler_exact C E j root (.clocks i.val) i rfl trace size pos

theorem handler_count_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode) (clock : Fin c.clocks.length)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < byteCapacity C E root.length) :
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
    (size : c.bits.length < byteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.field i.val clock.val g.val f.val))
      (nativeGateFields c.clocks[clock.val][g.val])[f.val] := by
  have valid := compactEntryOrdinals_lt c clock g
  have pos := compactEntryGateRequest_lt c.bits.length clock.val g.val f.val (by omega) (by omega) small
  simpa only [Request.query,Request.position,compactEntryGateFieldQuery_eval c clock g f small] using
    handler_exact C E j root (.field i.val clock.val g.val f.val) i rfl trace size pos

end RuntimeExitRead

end

end DepthReduction.Uniform.TerminalMergeReceiver
