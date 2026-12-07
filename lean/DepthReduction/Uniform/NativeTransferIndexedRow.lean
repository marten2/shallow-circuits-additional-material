module

public import DepthReduction.Uniform.NativeTransferGate

/-! # Ordered transfer row length and entry queries

A row starts at its original coordinate or its Hadamard swap. The only
unbounded suffix is the target list of a control Z row. Its order matches
the target fields in the raw fanout gate, so no additional sorting is needed. -/

@[expose] public section

namespace DepthReduction.Uniform.NativeTransferIndexedRow

open Circuit Seed CircuitCode SerializedScan TerminalSeedSerialize TerminalSeedTransfer
  NativePhysicalTransferRows NativeTransferScan SerializedNativeGateRows NativeTransferGate

/-- The suffix after the first coordinate in an encoded single-gate row. -/
def tailCodes (g : GateCode) (q : ℕ) (a : Axis) : List ℕ :=
  match a,g with
  | .X,.cnot c t => if q = t then [coordinate c 0] else []
  | .X,.fanout c ts => if q ∈ ts then [coordinate c 0] else []
  | .Z,.S j => if q = j then [coordinate q 0] else []
  | .Z,.cnot c t => if q = c then [coordinate t 1] else []
  | .Z,.fanout c ts => if q = c then ts.map (coordinate · 1) else []
  | _,_ => []

def headCode (g : GateCode) (q : ℕ) (a : Axis) : ℕ :=
  match g with
  | .H j => coordinate q (if q = j then 1-axisBit a else axisBit a)
  | _ => coordinate q (axisBit a)

def rowCodes (g : GateCode) (q : ℕ) (a : Axis) : List ℕ := headCode g q a :: tailCodes g q a

private theorem target_members {n : ℕ} (ts : Finset (Fin n)) (q : Fin n) :
    q.val ∈ ((List.finRange n).filter (· ∈ ts)).map Fin.val ↔ q ∈ ts := by
  simp [List.mem_map,Fin.val_inj]

private theorem filtered_target_row {n : ℕ} (ts : Finset (Fin n)) (qs : List (Fin n)) :
    (qs.flatMap fun q => if q ∈ ts then [(q,Axis.Z)] else []).map coordCode =
      (qs.filter (· ∈ ts)).map (fun q => coordinate q.val 1) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => by_cases h : q ∈ ts <;> simp [h,ih,coordCode,axisBit]

theorem rowCodes_eq_localRow {n : ℕ} (g : Gate (Fin n)) (q : Fin n) (a : Axis) :
    rowCodes (GateCode.encode g) q.val a = (localRow g (q,a)).map coordCode := by
  cases g with
  | H j => cases a <;> by_cases he : q = j <;>
      simp_all [Fin.val_inj,rowCodes,headCode,tailCodes,GateCode.encode,localRow,transferGate,coordCode,axisBit]
  | S j => cases a <;> by_cases he : q = j <;>
      simp_all [Fin.val_inj,rowCodes,headCode,tailCodes,GateCode.encode,localRow,transferGate,coordCode,axisBit]
  | T j => cases a <;> rfl
  | cnot c t apart =>
    cases a with
    | X => by_cases same : q = t <;> simp [same,Fin.val_inj,rowCodes,headCode,tailCodes,
        GateCode.encode,localRow,transferGate,coordCode,axisBit]
    | Z => by_cases same : q = c <;> simp [same,Fin.val_inj,rowCodes,headCode,tailCodes,
        GateCode.encode,localRow,transferGate,coordCode,axisBit]
  | fanout c ts apart =>
    cases a with
    | X => by_cases inside : q ∈ ts <;> simp [rowCodes,headCode,tailCodes,GateCode.encode,
        localRow,transferGate,target_members,inside,coordCode,axisBit]
    | Z => by_cases same : q = c <;> simp [Fin.val_inj,same,rowCodes,headCode,tailCodes,
        GateCode.encode,localRow,transferGate,List.map_map,Function.comp_def,filtered_target_row,coordCode,axisBit]

@[no_expose] def headAt (clock slot wire : Query) (a : Axis) : Query :=
  let root := gateAt 2 clock slot
  let opcode := gateAt 1 clock slot
  let axis := ifEq opcode (smallQuery 0)
    (ifEq wire root (smallQuery (1-axisBit a)) (smallQuery (axisBit a))) (smallQuery (axisBit a))
  .arithAt .add (.arithAt .mul (smallQuery 2) wire) axis

@[no_expose] def tailLengthAt (degree : ℕ) (clock slot wire : Query) (a : Axis) : Query :=
  match a with
  | .X => targetAt degree clock slot wire
  | .Z =>
    let op := gateAt 1 clock slot
    let rootCase := ifEq op (smallQuery 4) (extraFieldQuery clock slot (smallQuery 0))
      (ifEq op (smallQuery 3) (smallQuery 1) (eqQuery op (smallQuery 1)))
    ifEq wire (gateAt 2 clock slot) rootCase (smallQuery 0)

/-- The complete length of the row for this gate. -/
@[no_expose] def gateRowLengthAt (degree : ℕ) (clock slot wire : Query) (a : Axis) : Query :=
  .arithAt .add (smallQuery 1) (tailLengthAt degree clock slot wire a)

@[no_expose] def tailAt (clock slot wire index : Query) (a : Axis) : Query :=
  match a with
  | .X => .arithAt .mul (smallQuery 2) (gateAt 2 clock slot)
  | .Z =>
    let op := gateAt 1 clock slot
    let read := extraFieldQuery clock slot (ifEq op (smallQuery 4) index (smallQuery 0))
    ifEq op (smallQuery 1) (.arithAt .mul (smallQuery 2) wire)
      (.arithAt .add (.arithAt .mul (smallQuery 2) read) (smallQuery 1))

/-- One complete row entry. Index zero is the first coordinate. A
positive index is also the raw field number for a fanout target. -/
@[no_expose] def gateRowValueAt (clock slot wire index : Query) (a : Axis) : Query :=
  ifEq index (smallQuery 0) (headAt clock slot wire a) (tailAt clock slot wire index a)

private theorem extra_zero {c : CircuitCode} (j : Fin c.clocks.length) (k : Fin c.clocks[j.val].length)
    (clock slot : Query) (r : ℕ) (xs : List ℕ) (v : ℕ)
    (shape : extraFields c.clocks[j.val][k.val] = v :: xs)
    (hj : clock.eval (Input.ofList c.bits) r = j.val) (hk : slot.eval (Input.ofList c.bits) r = k.val) :
    (extraFieldQuery clock slot (smallQuery 0)).eval (Input.ofList c.bits) r = v := by
  have inside : 0 < (extraFields c.clocks[j.val][k.val]).length := by simp [shape]
  have query := extraFieldQuery_eval j k ⟨0,inside⟩ clock slot (smallQuery 0) r hj hk (smallQuery_eval ..)
  simpa only [shape,List.getElem_cons_zero] using query

theorem gateRowLengthAt_eval (degree : ℕ) (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire : Query) (a : Axis) (r q : ℕ)
    (ok : r < (c.bits.length+2)^degree) (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val) (hw : wire.eval (Input.ofList c.bits) r = q) :
    (gateRowLengthAt degree clock slot wire a).eval (Input.ofList c.bits) r =
      (rowCodes c.clocks[j.val][k.val] q a).length := by
  let t := Input.ofList c.bits
  let g := c.clocks[j.val][k.val]
  have tag : (gateAt 1 clock slot).eval t r = opcode g := (gateAt_eval c j k clock slot r hj hk).1
  have root : (gateAt 2 clock slot).eval t r = primary g := (gateAt_eval c j k clock slot r hj hk).2
  change wire.eval t r = q at hw
  change (smallQuery 1).eval t r + (tailLengthAt degree clock slot wire a).eval t r =
    (rowCodes g q a).length
  rw [smallQuery_eval]
  cases a with
  | X =>
    change 1 + (targetAt degree clock slot wire).eval t r = _
    rw [targetAt_eval degree c j k clock slot wire r q ok hj hk hw]
    change 1 + (decide (q ∈ targets g)).toNat = _
    cases g <;> simp [targets,rowCodes,tailCodes] <;> split <;> simp_all
  | Z =>
    simp only [tailLengthAt,ifEq_eval,smallQuery_eval,eqQuery_eval,tag,root,hw]
    cases shape : g with
    | H p | S p | T p | cnot p u =>
      by_cases eq : q = p <;> simp [opcode,primary,rowCodes,tailCodes,eq]
    | fanout p ts =>
      have count : (extraFieldQuery clock slot (smallQuery 0)).eval t r = ts.length :=
        extra_zero j k clock slot r ts ts.length (by simp [g,shape,extraFields]) hj hk
      by_cases eq : q = p <;> simp [opcode,primary,rowCodes,tailCodes,eq,count,Nat.add_comm]

theorem gateRowValueAt_lookup (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire index : Query) (a : Axis) (r q i value : ℕ)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val) (hw : wire.eval (Input.ofList c.bits) r = q)
    (hi : index.eval (Input.ofList c.bits) r = i)
    (found : (rowCodes c.clocks[j.val][k.val] q a)[i]? = some value) :
    (gateRowValueAt clock slot wire index a).eval (Input.ofList c.bits) r = value := by
  let t := Input.ofList c.bits
  let g := c.clocks[j.val][k.val]
  have tag : (gateAt 1 clock slot).eval t r = opcode g := (gateAt_eval c j k clock slot r hj hk).1
  have root : (gateAt 2 clock slot).eval t r = primary g := (gateAt_eval c j k clock slot r hj hk).2
  change wire.eval t r = q at hw
  change index.eval t r = i at hi
  change (rowCodes g q a)[i]? = some value at found
  change (gateRowValueAt clock slot wire index a).eval t r = value
  rw [gateRowValueAt,ifEq_eval,hi,smallQuery_eval]
  cases i with
  | zero =>
    simp only [rowCodes,List.getElem?_cons_zero,Option.some.injEq] at found
    rw [← found]
    simp only [ite_true,headAt,Query.eval,Arith.eval,smallQuery_eval,ifEq_eval,tag,root,hw]
    cases g <;> simp [headCode,coordinate,opcode,primary] <;> rfl
  | succ i =>
    simp only [Nat.succ_ne_zero,ite_false]
    simp only [rowCodes,List.getElem?_cons_succ] at found
    cases a with
    | X =>
      change (smallQuery 2).eval t r * (gateAt 2 clock slot).eval t r = _
      rw [smallQuery_eval,root]
      cases shape : g with
      | H p | S p | T p => simp [shape,tailCodes] at found
      | cnot p z =>
        by_cases hit : q = z <;> cases i <;> simp [shape,tailCodes,hit] at found
        simp [← found,primary,coordinate]
      | fanout p ts =>
        by_cases hit : q ∈ ts <;> cases i <;> simp [shape,tailCodes,hit] at found
        simp [← found,primary,coordinate]
    | Z =>
      simp only [tailAt,ifEq_eval,smallQuery_eval,tag]
      cases shape : g with
      | H p | T p => simp [shape,tailCodes] at found
      | S p =>
        by_cases hit : q = p <;> cases i <;> simp [shape,tailCodes,hit] at found
        simp [shape,opcode,Query.eval,Arith.eval,hw,smallQuery_eval,← found,coordinate,hit]
      | cnot p z =>
        by_cases hit : q = p <;> cases i <;> simp [shape,tailCodes,hit] at found
        have target : (extraFieldQuery clock slot
            (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0))).eval t r = z := by
          have fields : extraFields c.clocks[j.val][k.val] = [z] := by
            change extraFields g = _
            simp [shape,extraFields]
          have fit : 0 < (extraFields c.clocks[j.val][k.val]).length := by simp [fields]
          have h := extraFieldQuery_eval j k ⟨0,fit⟩ clock slot
            (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0)) r hj hk
            (by
              change (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0)).eval t r = 0
              simp [ifEq_eval,tag,shape,opcode,smallQuery_eval])
          simpa only [fields,List.getElem_cons_zero] using h
        simp [shape,opcode,Query.eval,Arith.eval,smallQuery_eval,target,← found,coordinate]
      | fanout p ts =>
        by_cases hit : q = p <;> simp [shape,tailCodes,hit] at found
        obtain ⟨y,at_y,val⟩ : ∃ y, ts[i]? = some y ∧ coordinate y 1 = value := by
          cases at_y : ts[i]? with
          | none => simp [List.getElem?_map,at_y] at found
          | some y => exact ⟨y,rfl,by simpa [List.getElem?_map,at_y] using found⟩
        obtain ⟨there,at_value⟩ := List.getElem?_eq_some_iff.mp at_y
        have fields : extraFields c.clocks[j.val][k.val] = ts.length :: ts := by
          change extraFields g = _
          simp [shape,extraFields]
        have fit : i+1 < (extraFields c.clocks[j.val][k.val]).length := by simp [fields,there]
        have target : (extraFieldQuery clock slot
            (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0))).eval t r = y := by
          have h := extraFieldQuery_eval j k ⟨i+1,fit⟩ clock slot
            (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0)) r hj hk
            (by
              change (ifEq (gateAt 1 clock slot) (smallQuery 4) index (smallQuery 0)).eval t r = i+1
              simp [ifEq_eval,tag,shape,opcode,smallQuery_eval,hi])
          simpa only [fields,List.getElem_cons_succ,at_value] using h
        simpa [shape,opcode,Query.eval,Arith.eval,smallQuery_eval,target,coordinate] using val

theorem gateRowValueAt_eval (c : CircuitCode) (j : Fin c.clocks.length)
    (k : Fin c.clocks[j.val].length) (clock slot wire index : Query) (a : Axis) (r q i : ℕ)
    (hj : clock.eval (Input.ofList c.bits) r = j.val)
    (hk : slot.eval (Input.ofList c.bits) r = k.val) (hw : wire.eval (Input.ofList c.bits) r = q)
    (hi : index.eval (Input.ofList c.bits) r = i) (inside : i < (rowCodes c.clocks[j.val][k.val] q a).length) :
    (gateRowValueAt clock slot wire index a).eval (Input.ofList c.bits) r =
      (rowCodes c.clocks[j.val][k.val] q a)[i] :=
  gateRowValueAt_lookup c j k clock slot wire index a r q i _ hj hk hw hi (List.getElem?_eq_getElem inside)

end DepthReduction.Uniform.NativeTransferIndexedRow
