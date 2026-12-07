module

public import DepthReduction.Uniform.SerializedSource

/-! # An in-machine T-occupancy scan for one encoded clock

The query skips preceding clock rows and scans the requested row once.
Register 7 records whether a T on the requested wire has been seen.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

/-- Update the found bit if both the current opcode and primary wire
match. Registers 1 and 2 hold the fields from the checked gate scan. -/
def markT : Code 8 :=
  .branch (.arith .less (.reg 1) (.const 2)) .skip
    (.branch (.arith .less (.const 2) (.reg 1)) .skip
      (.branch (.arith .less (.reg 2) slotIndex) .skip
        (.branch (.arith .less slotIndex (.reg 2)) .skip (.set 7 (.const 1)))))

private theorem less_eval {r cap : ℕ} (input : Input) (pos : ℕ) (hp : 0 < cap)
    (s : Fin r → Fin cap) (hcap : 1 < cap) (a b : Expr r) :
    ((Expr.arith .less a b).eval hp input pos s).val =
      if (a.eval hp input pos s).val < (b.eval hp input pos s).val then 1 else 0 := by
  change (Arith.eval .less (a.eval hp input pos s).val (b.eval hp input pos s).val) % cap = _
  simp only [Arith.eval]
  split <;> simp [Nat.mod_eq_of_lt hcap]

private theorem markT_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (wire : ℕ) (seen : Bool)
    (hopcode : (s 1).val = opcode g) (hport : (s 2).val = primary g)
    (hwire : (slotIndex.eval (by omega : 0 < cap) input pos s).val = wire)
    (found : (s 7).val = seen.toNat) :
    let t := markT.run (by omega : 0 < cap) input pos s
    t 0 = s 0 ∧ (t 7).val = ((g.tWire == some wire) || seen).toNat := by
  have hp : 0 < cap := by omega
  have hsmall : 1 < cap := by omega
  have tests (a b : Expr 8) := less_eval input pos hp s hsmall a b
  have tag : ((Expr.reg 1).eval hp input pos s).val = opcode g := hopcode
  have port : ((Expr.reg 2).eval hp input pos s).val = primary g := hport
  have two : ((Expr.const 2 : Expr 8).eval hp input pos s).val = 2 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [markT, Code.run, tests, tag, port, two, hwire]
  cases g with
  | H i | S i | cnot i j | fanout i ts => simp [opcode, GateCode.tWire, found]
  | T i =>
    by_cases h : i = wire
    · simp [opcode, primary, GateCode.tWire, h, Expr.eval, Nat.mod_eq_of_lt hsmall]
    · by_cases hlt : i < wire
      · simp [opcode, primary, GateCode.tWire, Bool.beq_eq_decide_eq, h, hlt, found]
      · have hgt : wire < i := by omega
        simp [opcode, primary, GateCode.tWire, Bool.beq_eq_decide_eq, h, hlt, hgt, found]

def measureGate : Code 8 := .seq gate markT

private theorem measureGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (wire : ℕ) (seen : Bool) (found : (s 7).val = seen.toNat)
    (hwire : ∀ u : Fin 8 → Fin cap, (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := measureGate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putGate g).length ∧
      (t 7).val = ((g.tWire == some wire) || seen).toNat := by
  obtain ⟨cur, code, port, frame⟩ := gate_correct input pos hcap s g front suffix tape fits start
  let u := gate.run (by omega : 0 < cap) input pos s
  have uf : (u 7).val = seen.toNat := (congrArg Fin.val (frame 7 (by decide))).trans found
  obtain ⟨cur', result⟩ := markT_correct input pos hcap u g wire seen code port (hwire u) uf
  exact ⟨(congrArg Fin.val cur').trans cur, result⟩

private theorem measureGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ gs.flatMap putGate ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (wire : ℕ) (seen : Bool) (found : (s 7).val = seen.toNat)
    (hwire : ∀ u : Fin 8 → Fin cap, (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := (measureGate.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = front.length + (gs.flatMap putGate).length ∧
      (t 7).val = ((gs.any fun g => g.tWire == some wire) || seen).toNat := by
  induction gs generalizing s front seen with
  | nil => simp [start, found]
  | cons g gs ih =>
    let u := measureGate.run (by omega : 0 < cap) input pos s
    have gtape : input = Input.ofList (front ++ putGate g ++ (gs.flatMap putGate ++ suffix)) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨uc, uf⟩ := measureGate_correct input pos hcap s g front
      (gs.flatMap putGate ++ suffix) gtape fits start wire seen found hwire
    have rtape : input = Input.ofList ((front ++ putGate g) ++ gs.flatMap putGate ++ suffix) := by
      simpa only [List.flatMap_cons, List.append_assoc] using tape
    obtain ⟨cur, flag⟩ := ih u (front ++ putGate g) rtape
      (by simpa only [List.length_append] using uc) ((g.tWire == some wire) || seen) uf hwire
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.any_cons]
    refine ⟨?_, ?_⟩
    · simpa only [List.length_append, Nat.add_assoc] using cur
    · simpa only [← Bool.or_assoc, Bool.or_comm] using flag

def measureRow : Code 8 :=
  .seq (unary 0 6) (.seq (.set 7 (.const 0)) (.repeat (.reg 6) measureGate))

theorem measureRow_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 8 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (wire : ℕ)
    (hwire : ∀ u : Fin 8 → Fin cap, (slotIndex.eval (by omega : 0 < cap) input pos u).val = wire) :
    let t := measureRow.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length + (putList putGate gs).length ∧
      (t 7).val = (gs.any fun g => g.tWire == some wire).toNat := by
  let u := (unary 0 6).run (by omega : 0 < cap) input pos s
  let b := Function.update u 7 ⟨0, by omega⟩
  have head : input = Input.ofList (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList, List.append_assoc] using tape
  obtain ⟨uc, un, _⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length head fits start
  have tail : input = Input.ofList ((front ++ putNat gs.length) ++ gs.flatMap putGate ++ suffix) := by
    simpa only [putList, List.append_assoc] using tape
  have bc : (b 0).val = (front ++ putNat gs.length).length := by
    simpa only [b, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7), List.length_append] using uc
  have bf : (b 7).val = false.toNat := by simp [b]
  have n : (b 6).val = gs.length := by
    simpa only [b, Function.update_of_ne (by decide : (6 : Fin 8) ≠ 7)] using un
  obtain ⟨cur, flag⟩ := measureGates_correct input pos hcap b gs (front ++ putNat gs.length)
    suffix tail fits bc wire false bf hwire
  simp only [measureRow, Code.run, Expr.eval, Nat.zero_mod]
  change (((measureGate.run (by omega : 0 < cap) input pos)^[((b 6).val)] b 0).val =
    front.length + (putList putGate gs).length) ∧
    ((measureGate.run (by omega : 0 < cap) input pos)^[((b 6).val)] b 7).val =
      (gs.any fun g => g.tWire == some wire).toNat
  rw [n]
  exact ⟨by simpa only [putList, List.length_append, Nat.add_assoc] using cur,
    by simpa only [Bool.or_false] using flag⟩

/-- Input position packs the clock and wire indices. Only the requested
row is tested. Earlier rows are skipped as complete records. -/
def tBitQuery : Query := .counter ⟨7, 2, .seq (unary 0 7)
  (.seq (unary 0 5) (.seq (.repeat clockIndex row) (.seq measureRow (.set 0 (.reg 7)))))⟩

theorem tBitQuery_eval_of_shape (c : CircuitCode) (priorRows laterRows : List (List GateCode))
    (gs : List GateCode) (shape : c.clocks = priorRows ++ gs :: laterRows)
    (wire : ℕ) (wireBound : wire ≤ c.bits.length) :
    tBitQuery.eval (Input.ofList c.bits) (gatePosition c priorRows.length wire) =
      (gs.any fun g => g.tWire == some wire).toNat := by
  let t := Input.ofList c.bits
  let pos := gatePosition c priorRows.length wire
  let cap := (t.length+2)^3
  have cap4 : 4 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have hcap : 0 < cap := by omega
  have fits : t.length + 1 < cap := by
    have h : t.length + 2 ≤ cap := by
      dsimp [cap]
      simpa using Nat.pow_le_pow_right (by omega : 0 < t.length + 2) (by decide : 1 ≤ (3 : ℕ))
    omega
  have rowLt : priorRows.length < t.length + 1 := by
    have h : c.clocks.length < t.length := by
      simp [t, Input.ofList, bits, putList, putNat]
      omega
    rw [shape] at h
    simp only [List.length_append, List.length_cons] at h
    omega
  have wireLt : wire < t.length + 1 := by
    change wire < c.bits.length + 1
    omega
  have ibound : pos < cap := calc
    pos < priorRows.length*(t.length+1)+(t.length+1) := Nat.add_lt_add_left wireLt _
    _ = (priorRows.length+1)*(t.length+1) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (t.length+2)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have indices (s : Fin 8 → Fin cap) :
      (clockIndex.eval hcap t pos s).val = priorRows.length ∧
      (slotIndex.eval hcap t pos s).val = wire :=
    packedIndices t _ _ hcap s fits wireLt ibound
  let s : Fin 8 → Fin cap := fun _ => ⟨0, hcap⟩
  let a := (unary 0 7).run hcap t pos s
  let b := (unary 0 5).run hcap t pos a
  have aw : (a 0).val = (putNat c.width).length := by
    simpa only [List.length_nil, Nat.zero_add] using
      (unary_correct t pos (by omega : 1 < cap) s 0 7 (by decide) []
        (putList (putList putGate) c.clocks) c.width (by simp [t, bits]) (by omega) rfl).1
  let front := putNat c.width ++ putNat c.clocks.length
  have bc : (b 0).val = front.length := by
    have code : t = Input.ofList (putNat c.width ++ putNat c.clocks.length ++
        c.clocks.flatMap (putList putGate)) := by simp [t, bits, putList, List.append_assoc]
    simpa only [front, List.length_append] using
      (unary_correct t pos (by omega : 1 < cap) a 0 5 (by decide) (putNat c.width)
        (c.clocks.flatMap (putList putGate)) c.clocks.length code (by omega) aw).1
  let tail := laterRows.flatMap (putList putGate)
  let rowBytes := priorRows.flatMap (putList putGate)
  have tape : t = Input.ofList (front ++ rowBytes ++ (putList putGate gs ++ tail)) := by
    have rows : c.clocks.flatMap (putList putGate) = rowBytes ++ (putList putGate gs ++ tail) := by
      simp only [shape, List.flatMap_append, List.flatMap_cons, rowBytes, tail]
    simp [t, bits, putList, rows, front, List.append_assoc]
  let d := (row.run hcap t pos)^[priorRows.length] b
  have dc : (d 0).val = (front ++ rowBytes).length := by
    have h := repeat_correct t pos hcap row 0 (fun _ => False) (putList putGate)
      (fun gs pre rest init eq begin_ => by
        obtain ⟨done, _, _, _⟩ := row_correct t pos cap4 init gs pre rest eq (by omega) begin_
        exact ⟨done, fun _ bad => bad.elim⟩)
      priorRows front (putList putGate gs ++ tail) b tape bc
    simpa only [List.length_append, rowBytes] using h.1
  have found := (measureRow_correct t pos cap4 d gs (front ++ rowBytes) tail
    (by simpa only [List.append_assoc] using tape) (by omega) dc wire
    (fun u => (indices u).2)).2
  simp only [tBitQuery, Query.eval, CounterMachine.eval, CounterMachine.capacity, Code.run,
    Expr.eval, Function.update_self]
  have clock : (clockIndex.eval hcap t pos b).val = priorRows.length := (indices b).1
  change ((measureRow.run hcap t pos ((row.run hcap t pos)^[
    ((clockIndex.eval hcap t pos b).val)] b)) 7).val = _
  rw [clock]
  exact found

theorem tBitQuery_eval (c : CircuitCode) (clock : Fin c.clocks.length) (wire : ℕ)
    (wireBound : wire ≤ c.bits.length) :
    tBitQuery.eval (Input.ofList c.bits) (gatePosition c clock.val wire) =
      (c.ordinaryTBit clock.val wire).toNat := by
  have shape := List.take_append_drop clock.val c.clocks
  rw [List.drop_eq_getElem_cons clock.isLt] at shape
  have h := tBitQuery_eval_of_shape c (c.clocks.take clock.val) (c.clocks.drop (clock.val+1))
    c.clocks[clock.val] shape.symm wire wireBound
  simpa only [CircuitCode.ordinaryTBit, List.getElem?_eq_getElem clock.isLt, Option.getD_some,
    List.length_take, Nat.min_eq_left clock.isLt.le] using h

open Circuit Manuscript in
/-- The checked tape query reads the rotation bit of the actual
ordinary-source stage, including empty T layers. -/
theorem tBitQuery_ordinarySource {w : ℕ} (p : Program (Fin w))
    (clock : Fin p.length) (wire : Fin w) :
    tBitQuery.eval (Input.ofList (encode p).bits) (gatePosition (encode p) clock.val wire.val) =
      (decide (((ofOrdinary p).stage ⟨clock.val, by simp [ofOrdinary_tDepth]⟩).rot wire = .T)).toNat := by
  have width : w ≤ (encode p).bits.length := by
    simp [encode, bits, putNat]
  have bound : clock.val < (encode p).clocks.length := by simp [encode]
  exact (tBitQuery_eval (encode p) ⟨clock.val, bound⟩ wire.val (wire.isLt.le.trans width)).trans
    (congrArg Bool.toNat (CircuitCode.ordinaryTBit_encode p clock wire))

end DepthReduction.Uniform.SerializedScan
