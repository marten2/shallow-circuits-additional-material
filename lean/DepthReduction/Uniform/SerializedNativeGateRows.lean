module

public import DepthReduction.Uniform.TerminalSeedSerializeSource

/-! # Indexed access to the complete native gate fields

The ordinary two-wire queries skip a fanout's target list. These queries
retain the start of that list and decode only the requested unary field.
They also read the actual number of gates in a clock, including empty clocks. -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedNativeGateRows

open CircuitCode SerializedScan TerminalSeedSerialize

private def seekClock : Code 8 :=
  .seq (unary 0 7) (.seq (unary 0 5) (.repeat clockIndex row))

private def readClockCount : Code 8 := .seq seekClock (unary 0 6)

/-- Read the gate count at the selected clock. -/
@[no_expose] def gateCountQuery : Query := .counter ⟨7,2,.seq readClockCount (.set 0 (.reg 6))⟩

private def seekExtra : Code 8 :=
  .seq readClockCount (.seq (.repeat slotIndex gate) (.seq (unary 0 1) (unary 0 2)))

/-- Bit offset of the target field of a CNOT or the target count of a fanout. -/
@[no_expose] def extraCursorQuery : Query := .counter ⟨7,2,seekExtra⟩

private theorem cap_fits (t : Input) : t.length+2 ≤ (t.length+2)^3 := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t.length+2) (by decide : 1 ≤ 3)

private theorem row_bytes_bound (l : List GateCode) :
    l.length < (putList putGate l).length := by
  simp [putList,putNat]

private theorem bytes_bound (p : CircuitCode) (l : List GateCode) (inside : l ∈ p.clocks) :
    (putList putGate l).length ≤ p.bits.length := by
  have sub : (putList putGate l).length ≤ (p.clocks.flatMap (putList putGate)).length := by
    let rows := p.clocks
    change l ∈ rows at inside
    change _ ≤ (rows.flatMap _).length
    clear_value rows
    induction rows with
    | nil => simp at inside
    | cons h t ih =>
      simp only [List.mem_cons] at inside
      simp only [List.flatMap_cons,List.length_append]
      rcases inside with rfl | inside
      · omega
      · exact (ih inside).trans (Nat.le_add_left _ _)
  apply sub.trans
  simp only [bits,putList,List.length_append]
  omega

private theorem rowCount_bound (c : CircuitCode) : c.clocks.length < c.bits.length := by
  simp only [bits,putList,putNat,List.length_append,List.length_replicate,List.length_singleton]
  omega

private theorem cap_four (t : Input) : 4 < (t.length+2)^3 :=
  (by decide : 4 < 2^3).trans_le (Nat.pow_le_pow_left (by omega) _)

private theorem packed_lt (t : Input) (c s : ℕ) (hc : c < t.length+1) (hs : s < t.length+1) :
    c*(t.length+1)+s < (t.length+2)^3 := by
  calc
    _ < c*(t.length+1)+(t.length+1) := Nat.add_lt_add_left hs _
    _ ≤ (t.length+2)^2 := by
      rw [← Nat.succ_mul, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem seekClock_correct (c : CircuitCode) (first last : List (List GateCode))
    (current : List GateCode) (split : c.clocks = first ++ current :: last)
    (slot : ℕ) (slotFit : slot < c.bits.length+1) :
    let t := Input.ofList c.bits
    let pos := gatePosition c first.length slot
    let cap := (t.length+2)^3
    let positive : 0 < cap := by dsimp [cap]; positivity
    let st := seekClock.run positive t pos (fun _ => ⟨0,positive⟩)
    (st 0).val = (putNat c.width ++ putNat c.clocks.length ++ first.flatMap (putList putGate)).length := by
  let t := Input.ofList c.bits
  let pos := gatePosition c first.length slot
  let cap := (t.length+2)^3
  have room := cap_fits t
  have hi : 4 < cap := cap_four t
  let positive : 0 < cap := by omega
  let st : Fin 8 → Fin cap := fun _ => ⟨0,positive⟩
  let a := (unary 0 7).run positive t pos st
  let b := (unary 0 5).run positive t pos a
  let pre := putNat c.width ++ putNat c.clocks.length
  have atWidth := (unary_correct t pos (by omega : 1 < cap) st 0 7 (by decide) []
    (putList (putList putGate) c.clocks) c.width (by simp [t,bits]) (by omega) rfl).1
  have form : t = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
      c.clocks.flatMap (putList putGate)) := by simp [t,bits,putList,List.append_assoc]
  have afterHeader : (b 0).val = pre.length := by
    simpa only [pre,List.length_append] using (unary_correct t pos (by omega : 1 < cap) a 0 5 (by decide)
      (putNat c.width) (c.clocks.flatMap (putList putGate)) c.clocks.length form (by omega)
      (by simpa only [List.length_nil,Nat.zero_add] using atWidth)).1
  have form' : t = Input.ofList (pre ++ first.flatMap (putList putGate) ++
      (putList putGate current ++ last.flatMap (putList putGate))) := by
    have rows : c.clocks.flatMap (putList putGate) = first.flatMap (putList putGate) ++
        (putList putGate current ++ last.flatMap (putList putGate)) := by
      rw [split,List.flatMap_append,List.flatMap_cons]
    rw [form,rows]
    simp [pre,List.append_assoc]
  have clockFit : first.length < t.length+1 := by
    have bound : c.clocks.length < t.length := rowCount_bound c
    rw [split,List.length_append,List.length_cons] at bound
    omega
  have index : pos < cap := packed_lt t first.length slot clockFit slotFit
  have count := (packedIndices t first.length slot positive b (by omega) slotFit index).1
  change (clockIndex.eval positive t pos b).val = _ at count
  simp only [seekClock,Code.run]
  change (((row.run positive t pos)^[((clockIndex.eval positive t pos b).val)]) b 0).val = _
  rw [count]
  exact (repeat_correct t pos positive row 0 (fun _ => False) (putList putGate)
    (fun gs front tail init h begin_ => by
      obtain ⟨next,_,_,_⟩ := row_correct t pos hi init gs front tail h (by omega) begin_
      exact ⟨next,fun _ bad => bad.elim⟩)
    first pre (putList putGate current ++ last.flatMap (putList putGate)) b form' afterHeader).1.trans
    (List.length_append ..).symm

private theorem readClock_correct (c : CircuitCode) (first last : List (List GateCode))
    (current : List GateCode) (split : c.clocks = first ++ current :: last)
    (slot : ℕ) (slotFit : slot < c.bits.length+1) :
    let t := Input.ofList c.bits
    let pos := gatePosition c first.length slot
    let cap := (t.length+2)^3
    let positive : 0 < cap := by dsimp [cap]; positivity
    let st := readClockCount.run positive t pos (fun _ => ⟨0,positive⟩)
    (st 0).val = (putNat c.width ++ putNat c.clocks.length ++ first.flatMap (putList putGate) ++ putNat current.length).length ∧
      (st 6).val = current.length := by
  let t := Input.ofList c.bits
  let pos := gatePosition c first.length slot
  let cap := (t.length+2)^3
  have room := cap_fits t
  let positive : 0 < cap := by omega
  let st := seekClock.run positive t pos (fun _ => ⟨0,positive⟩)
  let pre := putNat c.width ++ putNat c.clocks.length ++ first.flatMap (putList putGate)
  have form : t = Input.ofList (pre ++ putNat current.length ++
      (current.flatMap putGate ++ last.flatMap (putList putGate))) := by
    have rows : c.clocks.flatMap (putList putGate) = first.flatMap (putList putGate) ++
        (putList putGate current ++ last.flatMap (putList putGate)) := by
      rw [split,List.flatMap_append,List.flatMap_cons]
    simp [t,bits,putList,pre,rows,List.append_assoc]
  have clock := seekClock_correct c first last current split slot slotFit
  obtain ⟨cursor,n,_⟩ := unary_correct t pos (by omega : 1 < cap) st 0 6 (by decide) pre
    (current.flatMap putGate ++ last.flatMap (putList putGate)) current.length form (by omega) clock
  exact ⟨cursor.trans (List.length_append ..).symm,n⟩

theorem gateCountQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length) :
    gateCountQuery.eval (Input.ofList c.bits) (gatePosition c clock.val 0) = c.clocks[clock.val].length := by
  have shape := (List.take_append_drop clock.val c.clocks).symm
  rw [List.drop_eq_getElem_cons clock.isLt] at shape
  have found := readClock_correct c (c.clocks.take clock.val) (c.clocks.drop (clock.val+1))
    c.clocks[clock.val] shape 0 (by omega)
  simpa only [gateCountQuery,Query.eval,CounterMachine.eval,CounterMachine.capacity,Code.run,
    Expr.eval,Function.update_self,List.length_take,Nat.min_eq_left clock.isLt.le] using found.2

/-- Exact location of the suffix of one chronologically addressed gate. -/
theorem extraCursorQuery_eval_of_shape (c : CircuitCode) (priorRows laterRows : List (List GateCode))
    (priorGates laterGates : List GateCode) (g : GateCode)
    (shape : c.clocks = priorRows ++ (priorGates ++ g :: laterGates) :: laterRows) :
    let t := Input.ofList c.bits
    let pos := gatePosition c priorRows.length priorGates.length
    extraCursorQuery.eval t pos =
      (putNat c.width ++ putNat c.clocks.length ++ priorRows.flatMap (putList putGate) ++
        putNat (priorGates.length+1+laterGates.length) ++ priorGates.flatMap putGate ++
        putNat (opcode g) ++ putNat (primary g)).length := by
  let t := Input.ofList c.bits
  let pos := gatePosition c priorRows.length priorGates.length
  let cap := (t.length+2)^3
  have room := cap_fits t
  have large : 4 < cap := cap_four t
  let positive : 0 < cap := by omega
  let current := priorGates ++ g :: laterGates
  have mem : current ∈ c.clocks := by simp [current,shape]
  have slots := (row_bytes_bound current).trans_le (bytes_bound c current mem)
  have size : current.length = priorGates.length+1+laterGates.length := by simp [current]; omega
  have slotFit : priorGates.length < t.length+1 := by change _ < c.bits.length+1; omega
  have clockFit : priorRows.length < t.length+1 := by
    have bound : c.clocks.length < t.length := rowCount_bound c
    rw [shape,List.length_append,List.length_cons] at bound
    omega
  have index := packed_lt t priorRows.length priorGates.length clockFit slotFit
  let st := readClockCount.run positive t pos (fun _ => ⟨0,positive⟩)
  let pre := putNat c.width ++ putNat c.clocks.length ++ priorRows.flatMap (putList putGate) ++ putNat current.length
  let suffix := laterGates.flatMap putGate ++ laterRows.flatMap (putList putGate)
  have offset : (st 0).val = pre.length :=
    (readClock_correct c priorRows laterRows current shape priorGates.length slotFit).1
  have form : t = Input.ofList (pre ++ priorGates.flatMap putGate ++ putGate g ++ suffix) := by
    have rows : c.clocks.flatMap (putList putGate) = priorRows.flatMap (putList putGate) ++
        (putList putGate current ++ laterRows.flatMap (putList putGate)) := by
      rw [shape,List.flatMap_append,List.flatMap_cons]
    simp [t,bits,putList,pre,current,suffix,rows,List.flatMap_append,List.append_assoc]
  let mid := ((gate.run positive t pos)^[priorGates.length]) st
  have new : (mid 0).val = pre.length+(priorGates.flatMap putGate).length :=
    (repeat_correct t pos positive gate 0 (fun _ => False) putGate
      (fun q ready tail init h start => by
        obtain ⟨next,_,_,_⟩ := gate_correct t pos large init q ready tail h (by omega) start
        exact ⟨next,fun _ bad => bad.elim⟩)
      priorGates pre (putGate g ++ suffix) st (by simpa only [List.append_assoc] using form) offset).1
  let first := pre ++ priorGates.flatMap putGate
  have head : t = Input.ofList (first ++ putNat (opcode g) ++ (putNat (primary g) ++ extra g ++ suffix)) := by
    simpa [first,putGate_fields,List.append_assoc] using form
  let a := (unary 0 1).run positive t pos mid
  have advance := (unary_correct t pos (by omega : 1 < cap) mid 0 1 (by decide) first
    (putNat (primary g) ++ extra g ++ suffix) (opcode g) head (by omega)
    (by simpa only [first,List.length_append] using new)).1
  have second : t = Input.ofList ((first ++ putNat (opcode g)) ++ putNat (primary g) ++ (extra g ++ suffix)) := by
    simpa only [List.append_assoc] using head
  have endAt := (unary_correct t pos (by omega : 1 < cap) a 0 2 (by decide)
    (first ++ putNat (opcode g)) (extra g ++ suffix) (primary g) second (by omega)
    (by simpa only [List.length_append] using advance)).1
  have digit := (packedIndices t priorRows.length priorGates.length positive st (by omega) slotFit index).2
  change (slotIndex.eval positive t pos st).val = _ at digit
  change (((unary 0 2).run positive t pos ((unary 0 1).run positive t pos
    (((gate.run positive t pos)^[((slotIndex.eval positive t pos st).val)]) st))) 0).val = _
  rw [digit]
  simpa only [pre,first,size,List.length_append] using endAt

/-- Read one unary field at a packed bit cursor and field ordinal. -/
@[no_expose] def unaryFieldQuery : Query := .counter ⟨7,2,
  .seq (.set 0 clockIndex) (.seq (.repeat slotIndex (unary 0 1))
    (.seq (unary 0 1) (.set 0 (.reg 1))))⟩

theorem unaryFieldQuery_eval (front tail : List Bool) (fields : List ℕ) (v : ℕ) :
    let t := Input.ofList (front ++ fields.flatMap putNat ++ putNat v ++ tail)
    unaryFieldQuery.eval t (front.length*(t.length+1)+fields.length) = v := by
  let t := Input.ofList (front ++ fields.flatMap putNat ++ putNat v ++ tail)
  let pos := front.length*(t.length+1)+fields.length
  let cap := (t.length+2)^3
  have room := cap_fits t
  let positive : 0 < cap := by omega
  let st : Fin 8 → Fin cap := fun _ => ⟨0,positive⟩
  have frontFit : front.length < t.length+1 := by
    simp only [t,Input.ofList,List.length_append]
    omega
  have fieldLength (fields' : List ℕ) : fields'.length ≤ (fields'.flatMap putNat).length := by
    induction fields' with
    | nil => simp
    | cons h ts ih =>
      simp only [List.flatMap_cons,List.length_cons,List.length_append,putNat,List.length_replicate]
      omega
  have fieldsFit : fields.length < t.length+1 := by
    simp only [t,Input.ofList,List.length_append]
    have h := fieldLength fields
    omega
  have req := packed_lt t _ _ frontFit fieldsFit
  have address (s : Fin 8 → Fin cap) :
      (clockIndex.eval positive t pos s).val = front.length ∧
      (slotIndex.eval positive t pos s).val = fields.length :=
    packedIndices t _ _ positive s (by omega) fieldsFit req
  let a := Code.run positive t pos (.set 0 clockIndex) st
  have start : (a 0).val = front.length := (address st).1
  let mid := ((unary 0 1).run positive t pos)^[fields.length] a
  have cursor : (mid 0).val = (front ++ fields.flatMap putNat).length := by
    rw [List.length_append]
    exact (repeat_correct t pos positive (unary 0 1) 0 (fun _ => False) putNat
      (fun z ready rest init h begin_ => by
        obtain ⟨next,_,_⟩ := unary_correct t pos (by omega : 1 < cap) init 0 1 (by decide)
          ready rest z h (by omega) begin_
        exact ⟨next,fun _ bad => bad.elim⟩)
      fields front (putNat v ++ tail) a (by simp [t,List.append_assoc]) start).1
  have found := (unary_correct t pos (by omega : 1 < cap) mid 0 1 (by decide)
    (front ++ fields.flatMap putNat) tail v rfl (by omega) cursor).2.1
  change (((unary 0 1).run positive t pos
    ((((unary 0 1).run positive t pos)^[((slotIndex.eval positive t pos a).val)]) a)) 1).val = _
  rw [(address a).2]
  exact found

def extraFields : GateCode → List ℕ
  | .cnot _ target => [target]
  | .fanout _ targets => targets.length :: targets
  | _ => []

theorem extraFields_bytes (g : GateCode) : (extraFields g).flatMap putNat = extra g := by
  cases g <;> simp [extraFields,extra,putList]

@[no_expose] def extraFieldQuery (clock gateSlot fieldSlot : Query) : Query :=
  .reindex unaryFieldQuery
    (clockWireAddress (.reindex extraCursorQuery (clockWireAddress clock gateSlot)) fieldSlot)

theorem extraFieldQuery_eval {c : CircuitCode} (clock : Fin c.clocks.length)
    (slot : Fin c.clocks[clock.val].length) (field : Fin (extraFields c.clocks[clock.val][slot.val]).length)
    (clockQuery gateSlot fieldSlot : Query) (request : ℕ)
    (hc : clockQuery.eval (Input.ofList c.bits) request = clock.val)
    (hs : gateSlot.eval (Input.ofList c.bits) request = slot.val)
    (hf : fieldSlot.eval (Input.ofList c.bits) request = field.val) :
    (extraFieldQuery clockQuery gateSlot fieldSlot).eval (Input.ofList c.bits) request =
      (extraFields c.clocks[clock.val][slot.val])[field.val] := by
  let t := Input.ofList c.bits
  let j := clock.val
  let row := c.clocks[j]
  let s := slot.val
  let g := row[s]
  let first := c.clocks.take j
  let last := c.clocks.drop (j+1)
  let lead := row.take s
  let rest := row.drop (s+1)
  have rowBound : j < c.clocks.length := clock.isLt
  have slotBound : s < row.length := slot.isLt
  have all := (List.take_append_drop j c.clocks).symm
  have this := (List.take_append_drop s row).symm
  rw [List.drop_eq_getElem_cons rowBound] at all
  rw [List.drop_eq_getElem_cons slotBound] at this
  have shape : c.clocks = first ++ (lead ++ g :: rest) :: last := by
    rw [← this]
    exact all
  let pre := putNat c.width ++ putNat c.clocks.length ++ first.flatMap (putList putGate) ++
    putNat (lead.length+1+rest.length) ++ lead.flatMap putGate ++ putNat (opcode g) ++ putNat (primary g)
  have cursor := extraCursorQuery_eval_of_shape c first last lead rest g shape
  have firstLen : first.length = j := by simp [first, Nat.min_eq_left rowBound.le]
  have leadLen : lead.length = s := by simp [lead, Nat.min_eq_left slotBound.le]
  change extraCursorQuery.eval t (gatePosition c first.length lead.length) = pre.length at cursor
  rw [firstLen,leadLen] at cursor
  let fields := extraFields g
  let k := field.val
  let tail := (fields.drop (k+1)).flatMap putNat ++ rest.flatMap putGate ++ last.flatMap (putList putGate)
  have inside : k < fields.length := field.isLt
  have fieldsEq := (List.take_append_drop k fields).symm
  rw [List.drop_eq_getElem_cons inside] at fieldsEq
  have bytes : t = Input.ofList (pre ++ (fields.take k).flatMap putNat ++ putNat fields[k] ++ tail) := by
    have count : (lead ++ g :: rest).length = lead.length+1+rest.length := by simp; omega
    have rows : c.clocks.flatMap (putList putGate) = first.flatMap (putList putGate) ++
        (putList putGate (lead ++ g :: rest) ++ last.flatMap (putList putGate)) := by
      rw [shape,List.flatMap_append,List.flatMap_cons]
    have extraBytes : extra g = (fields.take k).flatMap putNat ++ putNat fields[k] ++
        (fields.drop (k+1)).flatMap putNat := by
      rw [← extraFields_bytes]
      change fields.flatMap putNat = _
      conv_lhs => rw [fieldsEq,List.flatMap_append,List.flatMap_cons]
      simp [List.append_assoc]
    simp [t,bits,putList,rows,pre,tail,putGate_fields,extraBytes,count,List.flatMap_append,List.append_assoc]
  simp only [extraFieldQuery,Query.eval,clockWireAddress_eval,hc,hs,hf]
  change unaryFieldQuery.eval t (TerminalSeedBank.position t
    (extraCursorQuery.eval t (gatePosition c j s)) k) = fields[k]
  rw [cursor]
  have len : (fields.take k).length = k := by simp [Nat.min_eq_left inside.le]
  have h := unaryFieldQuery_eval pre tail (fields.take k) fields[k]
  rwa [← bytes,len] at h

end DepthReduction.Uniform.SerializedNativeGateRows
