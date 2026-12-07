module

public import DepthReduction.Uniform.TerminalMergeRuntimePreparationRead
public import DepthReduction.Uniform.TerminalMergePaddedCompactEntry
public import DepthReduction.Uniform.TerminalMergeVirtualQuery
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # Read full native gate records of selected preparations, including fanout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationRead

open CircuitCode MergeViewDriver TransferExecutor SerializedCircuitRoute ShorCountTree
open TerminalNamedCut TerminalSerializedChain TerminalMergeRecords VirtualOperand.Local

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- All indices share the byte-length radix, including fanout targets
after the fixed opcode, control and length fields. -/
def packet (l clock gate field : ℕ) : ℕ :=
  (clock*(l+1)+gate)*(l+1)+field

private def gatePair : Query := .arithAt .div positionValue strideValue
private def gateClock : Query := .arithAt .div gatePair strideValue
private def gateSlot : Query := .arithAt .mod gatePair strideValue
private def gateField : Query := .arithAt .mod positionValue strideValue

private theorem packet_lt (l c g f : ℕ) (hc : c < l+1) (hg : g < l+1) (hf : f < l+1) :
    packet l c g f < (l+2)^4 := by
  let b := l+1
  have pair : c*b+g < b^2 := by
    rw [pow_two]
    have h : c*b+g < (c+1)*b := by rw [Nat.add_mul,Nat.one_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ hc)
  have size : packet l c g f < b^3 := by
    rw [pow_succ]
    have h : packet l c g f < (c*b+g+1)*b := by
      change (c*b+g)*b+f < _
      rw [Nat.succ_mul]
      omega
    exact h.trans_le (Nat.mul_le_mul_right _ pair)
  exact size.trans_le ((Nat.pow_le_pow_left (by omega : b ≤ l+2) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem packet_exact (t : Input) (c g f : ℕ)
    (hc : c < t.length+1) (hg : g < t.length+1) (hf : f < t.length+1) :
    let a := packet t.length c g f
    gateClock.eval t a = c ∧ gateSlot.eval t a = g ∧ gateField.eval t a = f := by
  let b := t.length+1
  let a := packet t.length c g f
  have addr : positionValue.eval t a = a := Nat.mod_eq_of_lt (packet_lt _ _ _ _ hc hg hf)
  have pair : gatePair.eval t a = c*b+g := by
    change positionValue.eval t a / strideValue.eval t a = _
    rw [addr,strideValue_eval]
    change ((c*b+g)*b+f)/b = _
    rw [Nat.mul_comm (c*b+g),Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hf,Nat.zero_add]
  refine ⟨?_,?_,?_⟩
  · change gatePair.eval t a / strideValue.eval t a = c
    rw [pair,strideValue_eval]
    change (c*b+g)/b = c
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hg,Nat.zero_add]
  · change gatePair.eval t a % strideValue.eval t a = g
    rw [pair,strideValue_eval]
    change (c*b+g)%b = g
    rw [Nat.mul_comm c,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]
  · change positionValue.eval t a % strideValue.eval t a = f
    rw [addr,strideValue_eval]
    change ((c*b+g)*b+f)%b = f
    rw [Nat.mul_comm (c*b+g),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]

inductive Request where
  | clocks (round : ℕ)
  | count (round clock : ℕ)
  | fieldCount (round clock gate : ℕ)
  | field (round clock gate field : ℕ)

def Request.round : Request → ℕ
  | .clocks r | .count r _ | .fieldCount r _ _ | .field r _ _ _ => r

@[no_expose] def Request.query : Request → Query
  | .clocks .. => clockCountQuery
  | .count .. => compactEntryGateCountQuery
  | .fieldCount .. => nativeGateLengthAt gateClock gateSlot
  | .field .. => nativeGateFieldAt gateClock gateSlot gateField

def Request.position : Request → ℕ → ℕ
  | .clocks _, _ => 0
  | .count _ c, _ => c
  | .fieldCount _ c g, l => packet l c g 0
  | .field _ c g f, l => packet l c g f

abbrev ReadRoom (r : Request) (C E N : ℕ) :=
  compactEntryReadCapacity r.query (byteCapacity C E N)

abbrev Scalar (r : Request) (C E N : ℕ) :=
  queryRoutine (compactEntryReadEnough r.query (byteCapacity C E N)) r.query

inductive State (C E N j : ℕ) where
  | start (r : Request)
  | measure (r : Request) (i : Fin (j+1)) (writer : Option (Writer C E N j)) (length : ℕ)
  | scalar (r : Request) (i : Fin (j+1))
      (state : PaddedQueryState (Writer C E N j) (Scalar r C E N).State)

/-- The selected preparation round is runtime data. The handler first computes the tape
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

theorem handler_fieldCount_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode) (clock : Fin c.clocks.length) (g : Fin c.clocks[clock.val].length)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < byteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.fieldCount i.val clock.val g.val))
      (nativeGateFields c.clocks[clock.val][g.val]).length := by
  let t := Input.ofList c.bits
  have valid := compactEntryOrdinals_lt c clock g
  have clockFit : clock.val < c.bits.length+1 := by omega
  have gateFit : g.val < c.bits.length+1 := by omega
  have fieldFit : 0 < c.bits.length+1 := by omega
  have pos := packet_lt c.bits.length clock.val g.val 0 clockFit gateFit fieldFit
  have unpack := packet_exact t clock.val g.val 0 clockFit gateFit fieldFit
  have parsed := nativeGateLengthAt_eval c clock g gateClock gateSlot _ unpack.1 unpack.2.1
  dsimp only [t,Input.ofList] at parsed
  simpa only [Request.query,Request.position,Input.ofList,parsed] using
    handler_exact C E j root (.fieldCount i.val clock.val g.val) i rfl trace size pos

theorem handler_field_exact (C E j : ℕ) (root : Input) (i : Fin (j+1))
    (c : CircuitCode) (clock : Fin c.clocks.length) (g : Fin c.clocks[clock.val].length)
    (f : Fin (nativeGateFields c.clocks[clock.val][g.val]).length)
    (trace : Padded.Writes (writerTick C E j root i) (initial C E root.length j) c.bits)
    (size : c.bits.length < byteCapacity C E root.length) :
    CallRuns (handler C E j root).step ((handler C E j root).start (.field i.val clock.val g.val f.val))
      (nativeGateFields c.clocks[clock.val][g.val])[f.val] := by
  let t := Input.ofList c.bits
  have valid := compactEntryOrdinals_lt c clock g
  have clockFit : clock.val < c.bits.length+1 := by omega
  have gateFit : g.val < c.bits.length+1 := by omega
  have fieldFit : f.val < c.bits.length+1 := f.isLt.trans (Nat.lt_succ_of_lt (fieldSize c clock g))
  have pos := packet_lt c.bits.length clock.val g.val f.val clockFit gateFit fieldFit
  have unpack := packet_exact t clock.val g.val f.val clockFit gateFit fieldFit
  have parsed := nativeGateFieldAt_eval c clock g gateClock gateSlot gateField _
    unpack.1 unpack.2.1 f unpack.2.2
  dsimp only [t,Input.ofList] at parsed
  simpa only [Request.query,Request.position,Input.ofList,parsed] using
    handler_exact C E j root (.field i.val clock.val g.val f.val) i rfl trace size pos

end

end DepthReduction.Uniform.TerminalMergeReceiver.RuntimePreparationRead
