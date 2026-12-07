module

public import DepthReduction.Uniform.CliffordFixedQueries
public import DepthReduction.Uniform.LinearExitEmit
public import DepthReduction.Uniform.ShorResidueNodeRelocate
public import DepthReduction.Uniform.TerminalMergeWidthEmit

/-! # Strict-logspace fixed-depth Clifford compiler

For every fixed depth bound `D : ℕ`, `compileFixedClifford D : Transducer` is a
strict-logspace compiler that maps any encoded native Clifford program
`p : Program (Fin n)` with `p.length ≤ D` (including unbounded `Gate.fanout`,
`n = 0`, `p.length < D`, and `D = 0`) to a validated native circuit of depth at
most `cliffordFixedDepth = 20` with exact clean-ancilla semantics.
-/

@[expose] public section

namespace DepthReduction.Uniform.CliffordFixedUniform

open Circuit CircuitCode Paper.Composition
open CliffordFixedPauli CliffordFixedCircuit CliffordFixedQueries
open TerminalSeedSerialize SerializedScan SerializedNativeGateRows NativeTransferScan
open ShorCountTree ShorResidueSource
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open ShorParityEmit (serialGen)
open SerializedCircuitSerial (serialGen_read)
open ShorProductExtensionPacking (indexedOutput)
open ShorProductCoefficientStream (addressOf packedOffset packedSplit_eval)
open TerminalSerializedChain (suffixSerializer stripUnary_output)
open TerminalMergeReceiver (cleanPrefix prefixCircuitEmitter prefixCircuitEmitter_read
  decodedWidthSource writePrefixLayout_numbered_clean)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Absolute constant output depth of `compileFixedClifford D` (independent of `D` and `n`). -/
def cliffordFixedDepth : ℕ := 20

/-! ## Local arithmetic query abbreviations -/

private def k := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod
private def ltQ := lessQuery
private def eqQ := eqQuery
private def choose := chooseQuery

private def byteLength : Query := .counter ⟨0, 0, .set 0 .length⟩

private theorem byteLength_eval (t : Input) (i : ℕ) : byteLength.eval t i = t.length := by
  change t.length % (t.length + 2) ^ 1 = _
  rw [pow_one, Nat.mod_eq_of_lt (by omega)]

private theorem choose_eval_bool (cond yes no : Query) (t : Input) (i : ℕ) (b : Bool)
    (hc : cond.eval t i = b.toNat) :
    (choose cond yes no).eval t i = if b then yes.eval t i else no.eval t i := by
  rw [choose, chooseQuery_eval t i cond yes no (hc ▸ Bool.toNat_le b), hc]
  cases b <;> simp

private theorem choose_lt_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose (ltQ a b) yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  rw [ltQ, choose_eval_bool _ _ _ _ _ (decide (a.eval t i < b.eval t i)) (lessQuery_eval a b t i)]
  simp

private theorem choose_eq_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (choose (eqQ a b) yes no).eval t i =
      if a.eval t i = b.eval t i then yes.eval t i else no.eval t i := by
  rw [eqQ, choose_eval_bool _ _ _ _ _ (decide (a.eval t i = b.eval t i)) (eqQuery_eval a b t i)]
  simp

private def emptyTransducer : Transducer := ⟨k 0, k 0⟩

private theorem emptyTransducer_output (t : Input) :
    emptyTransducer.output t = Input.ofList [] := by
  have hlen : (emptyTransducer.output t).toList.length = 0 := by
    simp only [Input.toList, List.length_ofFn]
    change (k 0).eval t 0 = 0
    exact smallQuery_eval 0 t 0
  exact (Input.ofList_toList (emptyTransducer.output t)).symm.trans
    (congrArg Input.ofList (List.eq_nil_of_length_eq_zero hlen))

/-! ## Generic single-clock row emitters -/

private def emitSingleClock (width : Query) (rowEmit : Transducer) : Transducer :=
  (emitUnary width).append ((emitUnary (k 1)).append rowEmit)

private theorem emitSingleClock_output (width : Query) (rowEmit : Transducer) (t : Input)
    (w : ℕ) (row : List GateCode)
    (hw : width.eval t 0 = w)
    (hrow : rowEmit.output t = Input.ofList (putList putGate row)) :
    (emitSingleClock width rowEmit).output t =
      Input.ofList (⟨w, [row]⟩ : CircuitCode).bits := by
  rw [emitSingleClock, Transducer.append_output, Transducer.append_output,
    emitUnary_output, emitUnary_output, hw, k, smallQuery_eval, hrow,
    Input.append_ofList, Input.append_ofList]
  simp [CircuitCode.bits, putList]

private theorem emitSingleClock_read (width : Query) (rowEmit : Transducer) (t : Input)
    (w : ℕ) (row : List GateCode) (l : Layer (Fin w))
    (hw : width.eval t 0 = w)
    (hrow : rowEmit.output t = Input.ofList (putList putGate row))
    (hdec : decodeClock w row = some l) :
    read ((emitSingleClock width rowEmit).output t).toList = some ⟨w, [l]⟩ := by
  rw [emitSingleClock_output width rowEmit t w row hw hrow, Input.toList_ofList, read_bits]
  change Option.map (@Sigma.mk ℕ (fun v => Program (Fin v)) w) ([row].mapM (decodeClock w)) = _
  simp [hdec]

/-- Emit a 1-clock Hadamard layer of `count` gates at `wireQ g`. -/
private def emitHClock (widthQ countQ : Query) (wireQ : Query → Query) : Transducer :=
  emitSingleClock widthQ <|
    emitGateRow countQ (k 2) (add widthQ (k 5)) (fun _ => k 2)
      (fun g f => choose (eqQ f (k 0)) (k 0) (wireQ g))

private theorem emitHClock_read (widthQ countQ : Query) (wireQ : Query → Query) (t : Input)
    (w m : ℕ) (wire : Fin m → Fin w) (l : Layer (Fin w))
    (hw : widthQ.eval t 0 = w) (hm : countQ.eval t 0 = m)
    (hl : l.gates = (List.finRange m).map fun j => Gate.H (wire j))
    (hwire : ∀ (j : Fin m) (g : Query) (i : ℕ), g.eval t i = j.val → (wireQ g).eval t i = (wire j).val) :
    read ((emitHClock widthQ countQ wireQ).output t).toList = some ⟨w, [l]⟩ := by
  let row : List GateCode := (List.finRange m).map fun j => GateCode.H (wire j).val
  have hrow_eq : l.gates.map GateCode.encode = row := by
    rw [hl, List.map_map]; rfl
  have hrow_out : (emitGateRow countQ (k 2) (add widthQ (k 5)) (fun _ => k 2)
      (fun g f => choose (eqQ f (k 0)) (k 0) (wireQ g))).output t =
      Input.ofList (putList putGate row) := by
    have hstride : (add widthQ (k 5)).eval t 0 = w + 5 := by
      simp [add, k, Query.eval, Arith.eval, hw, smallQuery_eval]
    apply emitGateRow_output _ _ _ _ _ t row 2
    · simpa [row] using hm
    · intro i; exact smallQuery_eval 2 t i
    · rw [hstride]; omega
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rfl
    · intro g hg f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rw [hstride]
      change f ∈ [0, (wire j).val] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · omega
      · exact lt_trans (wire j).isLt (by omega)
    · intro j g i _
      have hj : j.val < m := by simpa [row] using j.isLt
      have hget : row[j.val] = GateCode.H (wire ⟨j.val, hj⟩).val := by simp [row]
      rw [hget, k, smallQuery_eval]; rfl
    · intro j kk g f i hg hf
      have hj : j.val < m := by simpa [row] using j.isLt
      have hget : row[j.val] = GateCode.H (wire ⟨j.val, hj⟩).val := by simp [row]
      have hnf : nativeGateFields row[j.val] = [0, (wire ⟨j.val, hj⟩).val] := by
        rw [hget]; rfl
      have hklt : kk.val < 2 := by simpa [hnf] using kk.isLt
      rw [choose_eq_eval, hf, k, smallQuery_eval, List.getElem_of_eq hnf kk.isLt]
      rcases (show kk.val = 0 ∨ kk.val = 1 by omega) with hz | ho
      · simp [hz]
      · simp only [ho, Nat.one_ne_zero, ite_false, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hwire ⟨j.val, hj⟩ g i hg
  refine emitSingleClock_read widthQ _ t w row l hw hrow_out ?_
  rw [← hrow_eq]
  exact decodeClock_encode l

/-- Emit a 1-clock CNOT layer of `count` gates at `(ctrlQ g, targQ g)`. -/
private def emitCNOTClock (widthQ countQ : Query) (ctrlQ targQ : Query → Query) : Transducer :=
  emitSingleClock widthQ <|
    emitGateRow countQ (k 3) (add widthQ (k 5)) (fun _ => k 3)
      (fun g f => choose (eqQ f (k 0)) (k 3) (choose (eqQ f (k 1)) (ctrlQ g) (targQ g)))

private theorem emitCNOTClock_read (widthQ countQ : Query) (ctrlQ targQ : Query → Query) (t : Input)
    (w m : ℕ) (ctrl targ : Fin m → Fin w) (hne : ∀ j, ctrl j ≠ targ j) (l : Layer (Fin w))
    (hw : widthQ.eval t 0 = w) (hm : countQ.eval t 0 = m)
    (hl : l.gates = (List.finRange m).map fun j => Gate.cnot (ctrl j) (targ j) (hne j))
    (hctrl : ∀ (j : Fin m) (g : Query) (i : ℕ), g.eval t i = j.val → (ctrlQ g).eval t i = (ctrl j).val)
    (htarg : ∀ (j : Fin m) (g : Query) (i : ℕ), g.eval t i = j.val → (targQ g).eval t i = (targ j).val) :
    read ((emitCNOTClock widthQ countQ ctrlQ targQ).output t).toList = some ⟨w, [l]⟩ := by
  let row : List GateCode := (List.finRange m).map fun j => GateCode.cnot (ctrl j).val (targ j).val
  have hrow_eq : l.gates.map GateCode.encode = row := by
    rw [hl, List.map_map]; rfl
  have hrow_out : (emitGateRow countQ (k 3) (add widthQ (k 5)) (fun _ => k 3)
      (fun g f => choose (eqQ f (k 0)) (k 3) (choose (eqQ f (k 1)) (ctrlQ g) (targQ g)))).output t =
      Input.ofList (putList putGate row) := by
    have hstride : (add widthQ (k 5)).eval t 0 = w + 5 := by
      simp [add, k, Query.eval, Arith.eval, hw, smallQuery_eval]
    apply emitGateRow_output _ _ _ _ _ t row 3
    · simpa [row] using hm
    · intro i; exact smallQuery_eval 3 t i
    · rw [hstride]; omega
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rfl
    · intro g hg f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      rw [hstride]
      change f ∈ [3, (ctrl j).val, (targ j).val] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · omega
      · exact lt_trans (ctrl j).isLt (by omega)
      · exact lt_trans (targ j).isLt (by omega)
    · intro j g i _
      have hj : j.val < m := by simpa [row] using j.isLt
      have hget : row[j.val] = GateCode.cnot (ctrl ⟨j.val, hj⟩).val (targ ⟨j.val, hj⟩).val := by
        simp [row]
      rw [hget, k, smallQuery_eval]; rfl
    · intro j kk g f i hg hf
      have hj : j.val < m := by simpa [row] using j.isLt
      have hget : row[j.val] = GateCode.cnot (ctrl ⟨j.val, hj⟩).val (targ ⟨j.val, hj⟩).val := by
        simp [row]
      have hnf : nativeGateFields row[j.val] = [3, (ctrl ⟨j.val, hj⟩).val, (targ ⟨j.val, hj⟩).val] := by
        rw [hget]; rfl
      have hklt : kk.val < 3 := by simpa [hnf] using kk.isLt
      rw [choose_eq_eval, hf, k, smallQuery_eval, List.getElem_of_eq hnf kk.isLt]
      rcases (show kk.val = 0 ∨ kk.val = 1 ∨ kk.val = 2 by omega) with hz | ho | ht
      · simp [hz]
      · simp only [ho, Nat.one_ne_zero, ite_false, choose_eq_eval, hf, smallQuery_eval,
          ite_true, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hctrl ⟨j.val, hj⟩ g i hg
      · simp only [ht, (by decide : 2 ≠ 0), (by decide : 2 ≠ 1), ite_false, choose_eq_eval,
          hf, smallQuery_eval, List.getElem_cons_succ, List.getElem_cons_zero]
        exact htarg ⟨j.val, hj⟩ g i hg
  refine emitSingleClock_read widthQ _ t w row l hw hrow_out ?_
  rw [← hrow_eq]
  exact decodeClock_encode l

/-! ## Stage A emitter (5 clocks, width `baseWidth D n`) -/

private def stageCountQ (D : ℕ) : Query := mul (k D) nQuery

private theorem stageCountQ_eval (D : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (stageCountQ D).eval (Input.ofList (encode p).bits) i = D * n := by
  simp [stageCountQ, mul, k, Query.eval, Arith.eval, smallQuery_eval, nQuery_eval]

private def prevWireQ (g : Query) : Query :=
  add (mul (mul (k 2) (div g nQuery)) nQuery) (mod g nQuery)

private def inWireQ (g : Query) : Query :=
  add (mul (add (mul (k 2) (div g nQuery)) (k 1)) nQuery) (mod g nQuery)

private def outWireQ (g : Query) : Query :=
  add (mul (add (mul (k 2) (div g nQuery)) (k 2)) nQuery) (mod g nQuery)

private theorem prevWireQ_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (j : Fin (D * n)) (g : Query) (i : ℕ)
    (hg : g.eval (Input.ofList (encode p).bits) i = j.val) :
    (prevWireQ g).eval (Input.ofList (encode p).bits) i = (prevWire D n j).val := by
  simp [prevWireQ, prevWire, blockWire, flatStage, flatWire, add, mul, div, mod, k,
    Query.eval, Arith.eval, hg, nQuery_eval, smallQuery_eval]

private theorem inWireQ_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (j : Fin (D * n)) (g : Query) (i : ℕ)
    (hg : g.eval (Input.ofList (encode p).bits) i = j.val) :
    (inWireQ g).eval (Input.ofList (encode p).bits) i = (inWire D n j).val := by
  simp [inWireQ, inWire, blockWire, flatStage, flatWire, add, mul, div, mod, k,
    Query.eval, Arith.eval, hg, nQuery_eval, smallQuery_eval]

private theorem outWireQ_eval (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (j : Fin (D * n)) (g : Query) (i : ℕ)
    (hg : g.eval (Input.ofList (encode p).bits) i = j.val) :
    (outWireQ g).eval (Input.ofList (encode p).bits) i = (outWire D n j).val := by
  simp [outWireQ, outWire, blockWire, flatStage, flatWire, add, mul, div, mod, k,
    Query.eval, Arith.eval, hg, nQuery_eval, smallQuery_eval]

private def emitInH (D : ℕ) : Transducer :=
  emitHClock (baseWidthQuery D) (stageCountQ D) inWireQ

private def emitBellCNOT (D : ℕ) : Transducer :=
  emitCNOTClock (baseWidthQuery D) (stageCountQ D) inWireQ outWireQ

private def emitMeasCNOT (D : ℕ) : Transducer :=
  emitCNOTClock (baseWidthQuery D) (stageCountQ D) prevWireQ inWireQ

private def emitPrevH (D : ℕ) : Transducer :=
  emitHClock (baseWidthQuery D) (stageCountQ D) prevWireQ

/-! ### Clock 2 of Stage A: parallel shifted source layers `L_0, ..., L_{D-1}` -/

private def rowCountQ (t : ℕ) : Query :=
  choose (ltQ (k t) depthQuery) (gateCountAt (k t)) (k 0)

private def shiftedRowCode {n : ℕ} (p : Program (Fin n)) (t : ℕ) : List GateCode :=
  ((paddedLayer p t).gates.map GateCode.encode).map
    (GateCode.mapWires fun q => (2 * t + 2) * n + q)

private theorem rowCountQ_eval (t : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (rowCountQ t).eval (Input.ofList (encode p).bits) i = (shiftedRowCode p t).length := by
  rw [rowCountQ, choose_lt_eval, k, smallQuery_eval, depthQuery_eval]
  unfold shiftedRowCode paddedLayer
  by_cases ht : t < p.length
  · simp only [ht, ite_true, dite_true, List.length_map]
    have hcl : t < (encode p).clocks.length := by simpa [encode] using ht
    have hgc := gateCountAt_eval (encode p) ⟨t, hcl⟩ (k t) i (smallQuery_eval t _ i)
    dsimp only [k] at hgc
    simpa [encode] using hgc
  · simp [ht, smallQuery_eval]

private def emitShiftedRowBody (D t : ℕ) : Transducer :=
  let raw := emitGateRow (rowCountQ t) (add byteLength (k 1))
    (add (add (baseWidthQuery D) byteLength) (k 5))
    (fun g => nativeGateLengthAt (k t) g)
    (fun g f =>
      let tag := nativeGateFieldAt (k t) g (k 0)
      let val := nativeGateFieldAt (k t) g f
      placedField tag f val (add (mul (k (2 * t + 2)) nQuery) val))
  (suffixSerializer (unary 0 1)).comp raw

private theorem emitShiftedRowBody_output (D t : ℕ) (htD : t < D) {n : ℕ} (p : Program (Fin n)) :
    (emitShiftedRowBody D t).output (Input.ofList (encode p).bits) =
      Input.ofList ((shiftedRowCode p t).flatMap putGate) := by
  let tap := Input.ofList (encode p).bits
  let stride := add (add (baseWidthQuery D) byteLength) (k 5)
  have hstride : stride.eval tap 0 = baseWidth D n + (encode p).bits.length + 5 := by
    change ((baseWidthQuery D).eval tap 0 + byteLength.eval tap 0) + (k 5).eval tap 0 = _
    rw [baseWidthQuery_eval, byteLength_eval, k, smallQuery_eval]
    rfl
  have hraw : (emitGateRow (rowCountQ t) (add byteLength (k 1)) stride
      (fun g => nativeGateLengthAt (k t) g)
      (fun g f =>
        let tag := nativeGateFieldAt (k t) g (k 0)
        let val := nativeGateFieldAt (k t) g f
        placedField tag f val (add (mul (k (2 * t + 2)) nQuery) val))).output tap =
      Input.ofList (putList putGate (shiftedRowCode p t)) := by
    apply emitGateRow_output _ _ _ _ _ tap (shiftedRowCode p t) ((encode p).bits.length + 1)
    · exact rowCountQ_eval t p 0
    · intro i
      simp [add, k, Query.eval, Arith.eval, byteLength_eval, smallQuery_eval, tap, Input.ofList]
    · rw [hstride]; omega
    · intro g hg
      by_cases ht : t < p.length
      · have hcl : t < (encode p).clocks.length := by simpa [encode] using ht
        have hrow_eq : shiftedRowCode p t =
            (encode p).clocks[t].map (GateCode.mapWires fun q => (2 * t + 2) * n + q) := by
          simp [shiftedRowCode, paddedLayer, ht, encode]
        rw [hrow_eq] at hg
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hg
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem horig
        rw [nodeGateFields_length_map]
        exact (SerializedCircuitRoute.fieldSize (encode p) ⟨t, hcl⟩ ⟨u, hu⟩).le.trans (Nat.le_succ _)
      · simp [shiftedRowCode, paddedLayer, ht] at hg
    · intro g hg f hf
      by_cases ht : t < p.length
      · have hcl : t < (encode p).clocks.length := by simpa [encode] using ht
        have hrow_eq : shiftedRowCode p t =
            (encode p).clocks[t].map (GateCode.mapWires fun q => (2 * t + 2) * n + q) := by
          simp [shiftedRowCode, paddedLayer, ht, encode]
        rw [hrow_eq] at hg
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hg
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem horig
        obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hf
        have hv' : v < (nativeGateFields (encode p).clocks[t][u]).length := by
          rwa [nodeGateFields_length_map] at hv
        have hlt := SerializedCircuitRoute.originalField_lt (encode p) ⟨t, hcl⟩ ⟨u, hu⟩ ⟨v, hv'⟩
        change (nativeGateFields (encode p).clocks[t][u])[v]'hv' < (encode p).bits.length at hlt
        rw [hstride, nodeGateFields_map _ _ v hv']
        split_ifs
        · have hblk : (2 * t + 2) * n ≤ baseWidth D n :=
            Nat.mul_le_mul_right n (by omega)
          omega
        · omega
      · simp [shiftedRowCode, paddedLayer, ht] at hg
    · intro j g i hg
      have ht : t < p.length := by
        by_contra h
        have hlt := j.isLt
        simp [shiftedRowCode, paddedLayer, h] at hlt
      have hcl : t < (encode p).clocks.length := by simpa [encode] using ht
      have hrow_eq : shiftedRowCode p t =
          (encode p).clocks[t].map (GateCode.mapWires fun q => (2 * t + 2) * n + q) := by
        simp [shiftedRowCode, paddedLayer, ht, encode]
      have hj : j.val < (encode p).clocks[t].length := by simpa [hrow_eq] using j.isLt
      rw [List.getElem_of_eq hrow_eq j.isLt, List.getElem_map, nodeGateFields_length_map]
      exact nativeGateLengthAt_eval (encode p) ⟨t, hcl⟩ ⟨j.val, hj⟩ (k t) g i
        (smallQuery_eval t tap i) hg
    · intro j kk g f i hg hf
      have ht : t < p.length := by
        by_contra h
        have hlt := j.isLt
        simp [shiftedRowCode, paddedLayer, h] at hlt
      have hcl : t < (encode p).clocks.length := by simpa [encode] using ht
      have hrow_eq : shiftedRowCode p t =
          (encode p).clocks[t].map (GateCode.mapWires fun q => (2 * t + 2) * n + q) := by
        simp [shiftedRowCode, paddedLayer, ht, encode]
      have hj : j.val < (encode p).clocks[t].length := by simpa [hrow_eq] using j.isLt
      have hgate_eq : (shiftedRowCode p t)[j.val] =
          GateCode.mapWires (fun q => (2 * t + 2) * n + q) ((encode p).clocks[t][j.val]'hj) := by
        rw [List.getElem_of_eq hrow_eq j.isLt, List.getElem_map]
      have hk : kk.val < (nativeGateFields (encode p).clocks[t][j.val]).length := by
        have hlen_eq : (nativeGateFields (shiftedRowCode p t)[j.val]).length =
            (nativeGateFields (encode p).clocks[t][j.val]).length := by
          rw [hgate_eq, nodeGateFields_length_map]
        have := kk.isLt
        omega
      have h0 : 0 < (nativeGateFields (encode p).clocks[t][j.val]).length := by
        simp [nativeGateFields]
      have htag := nativeGateFieldAt_eval (encode p) ⟨t, hcl⟩ ⟨j.val, hj⟩ (k t) g (k 0) i
        (smallQuery_eval t tap i) hg ⟨0, h0⟩ (smallQuery_eval 0 tap i)
      have hval := nativeGateFieldAt_eval (encode p) ⟨t, hcl⟩ ⟨j.val, hj⟩ (k t) g f i
        (smallQuery_eval t tap i) hg ⟨kk.val, hk⟩ hf
      change (nativeGateFieldAt (k t) g (k 0)).eval tap i = opcode (encode p).clocks[t][j.val] at htag
      change (nativeGateFieldAt (k t) g f).eval tap i =
        (nativeGateFields (encode p).clocks[t][j.val])[kk.val]'hk at hval
      rw [placedField_eval, htag, hf]
      have harg_ev : (add (mul (k (2 * t + 2)) nQuery) (nativeGateFieldAt (k t) g f)).eval tap i =
          (2 * t + 2) * n + (nativeGateFields (encode p).clocks[t][j.val])[kk.val]'hk := by
        change (smallQuery (2 * t + 2)).eval tap i * nQuery.eval tap i +
          (nativeGateFieldAt (k t) g f).eval tap i = _
        rw [smallQuery_eval, nQuery_eval, hval]
      change (if isWireField (opcode (encode p).clocks[t][j.val]) kk.val then
          (add (mul (k (2 * t + 2)) nQuery) (nativeGateFieldAt (k t) g f)).eval tap i
        else (nativeGateFieldAt (k t) g f).eval tap i) = _
      rw [harg_ev, hval,
        ← nodeGateFields_map (encode p).clocks[t][j.val] (fun q => (2 * t + 2) * n + q) kk.val hk]
      exact (List.getElem_of_eq (congrArg nativeGateFields hgate_eq) kk.isLt).symm
  rw [emitShiftedRowBody, Transducer.comp_output, hraw]
  unfold putList
  exact stripUnary_output (shiftedRowCode p t).length ((shiftedRowCode p t).flatMap putGate)

private def sumRowCounts : ℕ → Query
  | 0 => k 0
  | m + 1 => add (sumRowCounts m) (rowCountQ m)

private def emitShiftedRowsBody (D : ℕ) : ℕ → Transducer
  | 0 => emptyTransducer
  | m + 1 => (emitShiftedRowsBody D m).append (emitShiftedRowBody D m)

private theorem sumRowCounts_eval (m : ℕ) {n : ℕ} (p : Program (Fin n)) (i : ℕ) :
    (sumRowCounts m).eval (Input.ofList (encode p).bits) i =
      ((List.finRange m).flatMap fun t => shiftedRowCode p t.val).length := by
  induction m with
  | zero => simp [sumRowCounts, k, smallQuery_eval]
  | succ m ih =>
    simp only [sumRowCounts, add, Query.eval, Arith.eval, ih, rowCountQ_eval]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
      List.length_append]
    rfl

private theorem emitShiftedRowsBody_output (D m : ℕ) (hm : m ≤ D) {n : ℕ} (p : Program (Fin n)) :
    (emitShiftedRowsBody D m).output (Input.ofList (encode p).bits) =
      Input.ofList (((List.finRange m).flatMap fun t => shiftedRowCode p t.val).flatMap putGate) := by
  induction m with
  | zero => exact emptyTransducer_output _
  | succ m ih =>
    rw [emitShiftedRowsBody, Transducer.append_output, ih (by omega),
      emitShiftedRowBody_output D m (by omega) p, Input.append_ofList]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
      List.flatMap_append]
    rfl

private def emitParallelLayers (D : ℕ) : Transducer :=
  emitSingleClock (baseWidthQuery D) ((emitUnary (sumRowCounts D)).append (emitShiftedRowsBody D D))

private theorem mapM_flatMap_some {α β γ : Type*} (f : α → List β) (g : β → Option γ)
    (h : α → List γ) (hok : ∀ a, (f a).mapM g = some (h a)) (xs : List α) :
    (xs.flatMap f).mapM g = some (xs.flatMap h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.mapM_append, hok a, ih]
    rfl

private theorem mapM_map_encode_shift {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (ok : ∀ i : Fin w, f i.val = (e i).val) (gs : List (Gate (Fin w))) :
    ((gs.map GateCode.encode).map (GateCode.mapWires f)).mapM (GateCode.decode v) =
      some (gs.map (Gate.rename e)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.mapM_cons, GateCode.decode_mapWires_encode f e ok g, ih]
    rfl

private theorem emitParallelLayers_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitParallelLayers D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [parallelLayersLayer D p]⟩ := by
  let row : List GateCode := (List.finRange D).flatMap fun t => shiftedRowCode p t.val
  have hrow_out : ((emitUnary (sumRowCounts D)).append (emitShiftedRowsBody D D)).output
      (Input.ofList (encode p).bits) = Input.ofList (putList putGate row) := by
    rw [Transducer.append_output, emitUnary_output, sumRowCounts_eval,
      emitShiftedRowsBody_output D D (le_refl D) p, Input.append_ofList]
    rfl
  refine emitSingleClock_read (baseWidthQuery D) _ _ (baseWidth D n) row
    (parallelLayersLayer D p) (baseWidthQuery_eval D p 0) hrow_out ?_
  have hmap : row.mapM (GateCode.decode (baseWidth D n)) = some (parallelLayersLayer D p).gates := by
    apply mapM_flatMap_some (fun t : Fin D => shiftedRowCode p t.val)
      (GateCode.decode (baseWidth D n))
      (fun t : Fin D => ((paddedLayer p t.val).rename (blockEmb D n (2 * t.val + 2) (by have := t.isLt; omega))).gates)
    intro t
    exact mapM_map_encode_shift (fun q => (2 * t.val + 2) * n + q)
      (blockEmb D n (2 * t.val + 2) (by have := t.isLt; omega)) (fun _ => rfl) (paddedLayer p t.val).gates
  unfold decodeClock
  rw [hmap]
  simp only [Option.bind_eq_bind, Option.bind_some, (parallelLayersLayer D p).disjoint, dite_true]

private def emitStageA (D : ℕ) : Transducer :=
  serialGen (emitInH D) <|
  serialGen (emitBellCNOT D) <|
  serialGen (emitParallelLayers D) <|
  serialGen (emitMeasCNOT D) (emitPrevH D)

private theorem emitStageA_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageA D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, stageAProgram D p⟩ := by
  have h1 : read ((emitInH D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [inHLayer D n]⟩ :=
    emitHClock_read _ _ _ _ _ _ (inWire D n) (inHLayer D n)
      (baseWidthQuery_eval D p 0) (stageCountQ_eval D p 0) rfl (inWireQ_eval D p)
  have h2 : read ((emitBellCNOT D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [bellCNOTLayer D n]⟩ :=
    emitCNOTClock_read _ _ _ _ _ _ _ (inWire D n) (outWire D n) (inWire_ne_outWire D n)
      (bellCNOTLayer D n) (baseWidthQuery_eval D p 0) (stageCountQ_eval D p 0) rfl
      (inWireQ_eval D p) (outWireQ_eval D p)
  have h3 := emitParallelLayers_read D p
  have h4 : read ((emitMeasCNOT D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [measCNOTLayer D n]⟩ :=
    emitCNOTClock_read _ _ _ _ _ _ _ (prevWire D n) (inWire D n) (prevWire_ne_inWire D n)
      (measCNOTLayer D n) (baseWidthQuery_eval D p 0) (stageCountQ_eval D p 0) rfl
      (prevWireQ_eval D p) (inWireQ_eval D p)
  have h5 : read ((emitPrevH D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [prevHLayer D n]⟩ :=
    emitHClock_read _ _ _ _ _ _ (prevWire D n) (prevHLayer D n)
      (baseWidthQuery_eval D p 0) (stageCountQ_eval D p 0) rfl (prevWireQ_eval D p)
  exact serialGen_read _ _ _ _ _ _ h1 <|
    serialGen_read _ _ _ _ _ _ h2 <|
    serialGen_read _ _ _ _ _ _ h3 <|
    serialGen_read _ _ _ _ _ _ h4 h5

/-! ## Stage B emitter (5 clocks, width `graphWidth D n`) -/

private def emitStageB (D : ℕ) : Transducer :=
  GraphPhaseEmit.emit (add (baseWidthQuery D) (k 1)) (graphCountQuery D)
    (graphUQuery D) (graphVQuery D)

private theorem graphPhase_sigma_eq {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (u₁ v₁ : Fin m₁ → Fin n₁) (u₂ v₂ : Fin m₂ → Fin n₂)
    (hu : ∀ i (hi : i < m₁), (u₁ ⟨i, hi⟩).val = (u₂ ⟨i, hm ▸ hi⟩).val)
    (hv : ∀ i (hi : i < m₁), (v₁ ⟨i, hi⟩).val = (v₂ ⟨i, hm ▸ hi⟩).val) :
    (⟨n₁ + m₁, GraphPhaseEmit.program u₁ v₁⟩ : Σ w, Program (Fin w)) =
      ⟨n₂ + m₂, GraphPhaseEmit.program u₂ v₂⟩ := by
  subst hn hm
  have eu : u₁ = u₂ := funext fun i => Fin.ext (hu i.val i.isLt)
  have ev : v₁ = v₂ := funext fun i => Fin.ext (hv i.val i.isLt)
  subst eu ev
  rfl

private theorem emitStageB_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageB D).output (Input.ofList (encode p).bits)).toList =
      some ⟨graphWidth D n, stageBProgram D p⟩ := by
  let tap := Input.ofList (encode p).bits
  let wQ := add (baseWidthQuery D) (k 1)
  let cQ := graphCountQuery D
  have hw : wQ.eval tap 0 = baseWidth D n + 1 := by
    simp [wQ, add, k, Query.eval, Arith.eval, baseWidthQuery_eval, smallQuery_eval, tap]
  have hc : cQ.eval tap 0 = bellWidth D n * baseWidth D n := graphCountQuery_eval D p 0
  let u₁ : Fin (cQ.eval tap 0) → Fin (wQ.eval tap 0) := fun i =>
    (graphU D p ⟨i.val, hc ▸ i.isLt⟩).cast hw.symm
  let v₁ : Fin (cQ.eval tap 0) → Fin (wQ.eval tap 0) := fun i =>
    (graphV D p ⟨i.val, hc ▸ i.isLt⟩).cast hw.symm
  have hread := GraphPhaseEmit.emit_read wQ cQ (graphUQuery D) (graphVQuery D) tap u₁ v₁
    (fun i => (graphUV_eval D p ⟨i.val, hc ▸ i.isLt⟩).1)
    (fun i => (graphUV_eval D p ⟨i.val, hc ▸ i.isLt⟩).2)
  rw [emitStageB, hread]
  congr 1
  exact graphPhase_sigma_eq hw hc u₁ v₁ (graphU D p) (graphV D p)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-! ## Stage C emitter (5 clocks, width `writeWidth D n`) -/

private def emitStageC (D : ℕ) : Transducer :=
  LinearExitEmit.emitWrite (bellWidthQuery D) (linearMatQuery D)

private theorem linearWrite_sigma_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (b₁ : LinearExitCircuit.Incidence m₁ → Bool)
    (b₂ : LinearExitCircuit.Incidence m₂ → Bool)
    (hb : ∀ i (hi : i < m₁ * m₁), b₁ ⟨i, hi⟩ = b₂ ⟨i, hm ▸ hi⟩) :
    (⟨LinearExitCircuit.width m₁, LinearExitCircuit.write b₁⟩ : Σ w, Program (Fin w)) =
      ⟨LinearExitCircuit.width m₂, LinearExitCircuit.write b₂⟩ := by
  subst hm
  have eb : b₁ = b₂ := funext fun i => hb i.val i.isLt
  subst eb
  rfl

private theorem emitStageC_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageC D).output (Input.ofList (encode p).bits)).toList =
      some ⟨writeWidth D n, stageCProgram D p⟩ := by
  let tap := Input.ofList (encode p).bits
  have hm : (bellWidthQuery D).eval tap 0 = bellWidth D n := bellWidthQuery_eval D p 0
  let castIdx : LinearExitCircuit.Incidence ((bellWidthQuery D).eval tap 0) →
      LinearExitCircuit.Incidence (bellWidth D n) :=
    Fin.cast (congrArg (fun m => m * m) hm)
  let b₁ : LinearExitCircuit.Incidence ((bellWidthQuery D).eval tap 0) → Bool := fun j =>
    linearMat D p (castIdx j)
  have hread := LinearExitEmit.emitWrite_read (bellWidthQuery D) (linearMatQuery D) tap b₁
    (fun j => linearMatQuery_eval D p (castIdx j))
  rw [emitStageC, hread]
  congr 1
  exact linearWrite_sigma_eq hm b₁ (linearMat D p) (fun _ _ => rfl)

/-! ## Stage D emitter (1 clock `S` layer, width `baseWidth D n`) -/

private def stageDCountQ (D : ℕ) : Query :=
  scanCount 0 (bellWidthQuery D) fun _ kQ => eqQ (mod (framePhaseQuery D kQ) (k 2)) (k 1)

private def stageDSlotsQ (D : ℕ) : Query := mul (k 2) (bellWidthQuery D)

private def emitStageDBody (D : ℕ) : Transducer :=
  let slots := stageDSlotsQ D
  let pos := packedOffset 0 slots.outputDegree
  let kQ := div pos (k 2)
  let fQ := mod pos (k 2)
  let present := eqQ (mod (framePhaseQuery D kQ) (k 2)) (k 1)
  let field := choose (eqQ fQ (k 0)) (k 1) kQ
  maskedUnaryBank 0 slots (add (baseWidthQuery D) (k 5)) present field

private def emitStageD (D : ℕ) : Transducer :=
  emitSingleClock (baseWidthQuery D) ((emitUnary (stageDCountQ D)).append (emitStageDBody D))

private theorem range_two_mul_flatMap {α : Type*} (m : ℕ) (f : ℕ → List α) :
    (List.range (2 * m)).flatMap f =
      (List.range m).flatMap fun j => f (2 * j) ++ f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
      ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem emitStageD_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageD D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, stageDProgram D p⟩ := by
  classical
  let tap := Input.ofList (encode p).bits
  let M := bellWidth D n
  let row : List GateCode :=
    ((List.finRange M).filter fun j => decide (framePhase D p j % 2 = 1)).map fun j => GateCode.S j.val
  have hrow_eq : (stageDLayer D p).gates.map GateCode.encode = row := by
    simp [stageDLayer, row, List.map_map]; rfl
  let P (j : ℕ) : Prop := ∃ hj : j < M, framePhase D p ⟨j, hj⟩ % 2 = 1
  have hcnt : (stageDCountQ D).eval tap 0 = row.length := by
    let test := fun (_ : Query) (kQ : Query) => eqQ (mod (framePhaseQuery D kQ) (k 2)) (k 1)
    have hsc := scanCount_eval 0 (bellWidthQuery D) test tap 0 M (by simp) (bellWidthQuery_eval D p 0) P
      (fun j hj _ kQ s _ _ hkQ => by
        change (eqQ (mod (framePhaseQuery D kQ) (k 2)) (k 1)).eval tap s = _
        rw [eqQ, eqQuery_eval]
        change (decide ((framePhaseQuery D kQ).eval tap s % (k 2).eval tap s = (k 1).eval tap s)).toNat = _
        rw [framePhaseQuery_eval D p kQ s ⟨j, hj⟩ hkQ, k, smallQuery_eval, smallQuery_eval]
        by_cases h : framePhase D p ⟨j, hj⟩ % 2 = 1 <;> simp [P, hj, h])
    change (scanCount 0 (bellWidthQuery D) test).eval tap 0 = _
    rw [hsc]
    have hcard : ((Finset.range M).filter P).card =
        ((List.finRange M).filter fun j => decide (framePhase D p j % 2 = 1)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      refine Finset.card_bij (fun j _ => ⟨j, (Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1)⟩)
        (fun j hj => ?_) (fun a _ b _ h => congrArg Fin.val h) (fun j hj => ?_)
      · obtain ⟨hr, _, h1⟩ := Finset.mem_filter.mp hj
        simp [h1]
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, j.isLt, hj⟩, rfl⟩
    simpa [row] using hcard
  have hbody : (emitStageDBody D).output tap = Input.ofList (row.flatMap putGate) := by
    let slots := stageDSlotsQ D
    let stride := add (baseWidthQuery D) (k 5)
    let pos := packedOffset 0 slots.outputDegree
    let kQ := div pos (k 2)
    let fQ := mod pos (k 2)
    let present := eqQ (mod (framePhaseQuery D kQ) (k 2)) (k 1)
    let field := choose (eqQ fQ (k 0)) (k 1) kQ
    have hslots : slots.eval tap 0 = 2 * M := by
      simp [slots, stageDSlotsQ, mul, k, Query.eval, Arith.eval, smallQuery_eval, bellWidthQuery_eval, M, tap]
    have hstride : stride.eval tap 0 = baseWidth D n + 5 := by
      simp [stride, add, k, Query.eval, Arith.eval, baseWidthQuery_eval, smallQuery_eval, tap]
    have hslot_eval (s : ℕ) (hs : s < 2 * M) :
        present.eval tap (addressOf tap slots.outputDegree 0 s) =
          (decide (framePhase D p ⟨s / 2, by change s / 2 < M; omega⟩ % 2 = 1)).toNat ∧
        field.eval tap (addressOf tap slots.outputDegree 0 s) = if s % 2 = 0 then 1 else s / 2 := by
      have hfit : s < (tap.length + 2) ^ slots.outputDegree :=
        hs.trans (hslots ▸ slots.eval_lt tap 0)
      have hpos : pos.eval tap (addressOf tap slots.outputDegree 0 s) = s :=
        (packedSplit_eval 0 slots.outputDegree tap 0 s (by simp) hfit).2
      have hk : kQ.eval tap (addressOf tap slots.outputDegree 0 s) = s / 2 := by
        change pos.eval tap _ / (k 2).eval tap _ = _
        rw [hpos, k, smallQuery_eval]
      have hf : fQ.eval tap (addressOf tap slots.outputDegree 0 s) = s % 2 := by
        change pos.eval tap _ % (k 2).eval tap _ = _
        rw [hpos, k, smallQuery_eval]
      constructor
      · dsimp only [present]
        rw [eqQ, eqQuery_eval]
        change (decide ((framePhaseQuery D kQ).eval tap _ % (k 2).eval tap _ = (k 1).eval tap _)).toNat = _
        rw [framePhaseQuery_eval D p kQ _ ⟨s / 2, by change s / 2 < M; omega⟩ hk,
          k, smallQuery_eval, smallQuery_eval]
      · dsimp only [field]
        rw [choose_eq_eval, hf, hk, k, smallQuery_eval, smallQuery_eval]
    have hzero : indexedOutput 0 (emitStageDBody D) tap 0 = (emitStageDBody D).output tap := by
      simp only [indexedOutput, Transducer.output, Query.requestAddress, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    rw [← hzero, emitStageDBody]
    rw [maskedUnaryBank_output 0 slots stride present field tap 0 (by simp)
      (by rw [hstride]; omega)
      (fun s hs _ => by
        rw [hslots] at hs
        rw [(hslot_eval s hs).2, hstride]
        have hM_le : M ≤ baseWidth D n := bell_le_base D n
        split_ifs <;> omega)]
    rw [hslots]
    apply congrArg Input.ofList
    have hcongr : (List.range (2 * M)).flatMap
        (fun s => if 0 < present.eval tap (addressOf tap slots.outputDegree 0 s)
          then putNat (field.eval tap (addressOf tap slots.outputDegree 0 s)) else []) =
        (List.range (2 * M)).flatMap
          (fun s => if h : s / 2 < M then
              if framePhase D p ⟨s / 2, h⟩ % 2 = 1
              then putNat (if s % 2 = 0 then 1 else s / 2) else []
            else []) := by
      refine List.flatMap_congr fun s hs => ?_
      have hlt := List.mem_range.mp hs
      obtain ⟨hp, hf⟩ := hslot_eval s hlt
      have hd : s / 2 < M := by omega
      rw [hp, hf, dite_eq_left hd]
      by_cases h1 : framePhase D p ⟨s / 2, hd⟩ % 2 = 1 <;> simp [h1]
    rw [hcongr, range_two_mul_flatMap]
    have hpair : (List.range M).flatMap (fun j =>
        (if h : (2 * j) / 2 < M then
          if framePhase D p ⟨(2 * j) / 2, h⟩ % 2 = 1
          then putNat (if (2 * j) % 2 = 0 then 1 else (2 * j) / 2) else []
        else []) ++
        (if h : (2 * j + 1) / 2 < M then
          if framePhase D p ⟨(2 * j + 1) / 2, h⟩ % 2 = 1
          then putNat (if (2 * j + 1) % 2 = 0 then 1 else (2 * j + 1) / 2) else []
        else [])) =
        (List.finRange M).flatMap fun j =>
          if framePhase D p j % 2 = 1 then putGate (GateCode.S j.val) else [] := by
      rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
      refine List.flatMap_congr fun j _ => ?_
      have hdiv0 : (2 * j.val) / 2 = j.val := by omega
      have hmod0 : (2 * j.val) % 2 = 0 := by omega
      have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
      have hmod1 : (2 * j.val + 1) % 2 = 1 := by omega
      have hj0 : (2 * j.val) / 2 < M := by omega
      have hj1 : (2 * j.val + 1) / 2 < M := by omega
      simp only [hj0, hj1, dite_true, hmod0, hmod1, ite_true, Nat.one_ne_zero, ite_false]
      have hf0 : (⟨(2 * j.val) / 2, hj0⟩ : Fin M) = j := Fin.ext hdiv0
      have hf1 : (⟨(2 * j.val + 1) / 2, hj1⟩ : Fin M) = j := Fin.ext hdiv1
      rw [hf0, hf1, hdiv1]
      by_cases h1 : framePhase D p j % 2 = 1 <;> simp [h1, putGate]
    rw [hpair]
    simp only [row, List.flatMap_map]
    generalize List.finRange M = ks
    induction ks with
    | nil => simp
    | cons j ks ih =>
      by_cases h1 : framePhase D p j % 2 = 1 <;> simp [h1, ih]
  have hrow_out : ((emitUnary (stageDCountQ D)).append (emitStageDBody D)).output tap =
      Input.ofList (putList putGate row) := by
    rw [Transducer.append_output, emitUnary_output, hcnt, hbody, Input.append_ofList]
    rfl
  refine emitSingleClock_read (baseWidthQuery D) _ tap (baseWidth D n) row
    (stageDLayer D p) (baseWidthQuery_eval D p 0) hrow_out ?_
  rw [← hrow_eq]
  exact decodeClock_encode (stageDLayer D p)

/-! ## Stage E emitter (1 clock `H` erasure, width `baseWidth D n`) -/

private def emitStageE (D : ℕ) : Transducer :=
  emitHClock (baseWidthQuery D) (bellWidthQuery D) id

private theorem emitStageE_read (D : ℕ) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageE D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, stageEProgram D n⟩ :=
  emitHClock_read _ _ _ _ _ _ (bellWire D n) (stageELayer D n)
    (baseWidthQuery_eval D p 0) (bellWidthQuery_eval D p 0) rfl (fun _ _ _ hg => hg)

/-! ## Stage F emitter (3-clock SWAP, width `baseWidth D n`) -/

private def emitSwapFwd (D : ℕ) : Transducer :=
  emitCNOTClock (baseWidthQuery D) nQuery id (fun g => add (bellWidthQuery D) g)

private def emitSwapRev (D : ℕ) : Transducer :=
  emitCNOTClock (baseWidthQuery D) nQuery (fun g => add (bellWidthQuery D) g) id

private def emitStageF (D : ℕ) : Transducer :=
  serialGen (emitSwapFwd D) (serialGen (emitSwapRev D) (emitSwapFwd D))

private theorem emitStageF_read (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n)) :
    read ((emitStageF D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, stageFProgram D n hD⟩ := by
  have h0 : ∀ (j : Fin n) (g : Query) (i : ℕ),
      g.eval (Input.ofList (encode p).bits) i = j.val →
      (id g).eval (Input.ofList (encode p).bits) i = (blockWire D n 0 (by omega) j).val := by
    intro j g i hg; simp [blockWire, hg]
  have hO : ∀ (j : Fin n) (g : Query) (i : ℕ),
      g.eval (Input.ofList (encode p).bits) i = j.val →
      (add (bellWidthQuery D) g).eval (Input.ofList (encode p).bits) i =
        (blockWire D n (2 * D) (by omega) j).val := by
    intro j g i hg
    simp [add, Query.eval, Arith.eval, bellWidthQuery_eval, hg, blockWire, bellWidth]
  have hne : ∀ q : Fin n, blockWire D n 0 (by omega) q ≠ blockWire D n (2 * D) (by omega) q := by
    intro q h; have hv := congrArg Fin.val h; dsimp [blockWire] at hv
    have := q.isLt; nlinarith
  have hfwd : read ((emitSwapFwd D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [swapFwdLayer D n hD]⟩ :=
    emitCNOTClock_read _ _ _ _ _ _ _ _ _ hne (swapFwdLayer D n hD)
      (baseWidthQuery_eval D p 0) (nQuery_eval p 0) rfl h0 hO
  have hrev : read ((emitSwapRev D).output (Input.ofList (encode p).bits)).toList =
      some ⟨baseWidth D n, [swapRevLayer D n hD]⟩ :=
    emitCNOTClock_read _ _ _ _ _ _ _ _ _ (fun q => (hne q).symm) (swapRevLayer D n hD)
      (baseWidthQuery_eval D p 0) (nQuery_eval p 0) rfl hO h0
  exact serialGen_read _ _ _ _ _ _ hfwd (serialGen_read _ _ _ _ _ _ hrev hfwd)

/-! ## Complete compiler `compileFixedClifford` -/

private def liftToFinal (D : ℕ) (m : Transducer) : Transducer :=
  prefixCircuitEmitter m (finalWidthQuery D)

private def compileFixedCliffordPos (D : ℕ) : Transducer :=
  serialGen
    (serialGen
      (serialGen
        (serialGen
          (serialGen
            (liftToFinal D (emitStageA D))
            (liftToFinal D (emitStageB D)))
          (liftToFinal D (emitStageC D)))
        (liftToFinal D (emitStageD D)))
      (liftToFinal D (emitStageE D)))
    (liftToFinal D (emitStageF D))

private def compileFixedCliffordZero : Transducer :=
  (emitUnary nQuery).append (emitUnary (k 0))

/-- Strict-logspace fixed-depth Clifford compiler for depth bound `D`. -/
@[no_expose] def compileFixedClifford : ℕ → Transducer
  | 0 => compileFixedCliffordZero
  | d + 1 => compileFixedCliffordPos (d + 1)

private theorem compileFixedCliffordPos_read (D : ℕ) (hD : 0 < D) {n : ℕ} (p : Program (Fin n)) :
    read ((compileFixedCliffordPos D).output (Input.ofList (encode p).bits)).toList =
      some ⟨finalWidth D n, combinedProgram D hD p⟩ := by
  have hf := finalWidthQuery_eval D p 0
  have hA := prefixCircuitEmitter_read (emitStageA D) (finalWidthQuery D) _
    (stageAProgram D p) (base_le_final D n) (emitStageA_read D p) hf
  have hB := prefixCircuitEmitter_read (emitStageB D) (finalWidthQuery D) _
    (stageBProgram D p) (le_max_left ..) (emitStageB_read D p) hf
  have hC := prefixCircuitEmitter_read (emitStageC D) (finalWidthQuery D) _
    (stageCProgram D p) (le_max_right ..) (emitStageC_read D p) hf
  have hD' := prefixCircuitEmitter_read (emitStageD D) (finalWidthQuery D) _
    (stageDProgram D p) (base_le_final D n) (emitStageD_read D p) hf
  have hE := prefixCircuitEmitter_read (emitStageE D) (finalWidthQuery D) _
    (stageEProgram D n) (base_le_final D n) (emitStageE_read D p) hf
  have hF := prefixCircuitEmitter_read (emitStageF D) (finalWidthQuery D) _
    (stageFProgram D n hD) (base_le_final D n) (emitStageF_read D hD p) hf
  exact serialGen_read _ _ _ _ _ _
    (serialGen_read _ _ _ _ _ _
      (serialGen_read _ _ _ _ _ _
        (serialGen_read _ _ _ _ _ _
          (serialGen_read _ _ _ _ _ _ hA hB) hC) hD') hE) hF

/-- Exact compilation theorem (prefix-embedding form). -/
theorem compileFixedClifford_exact (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (hp : p.length ≤ D) (hcl : CliffordProgram p) :
    ∃ (w : ℕ) (fits : n ≤ w) (q : Program (Fin w)),
      CircuitCode.read ((compileFixedClifford D).output (Input.ofList (CircuitCode.encode p).bits)).toList =
        some ⟨w, q⟩ ∧
      depth q ≤ cliffordFixedDepth ∧
      ∀ ψ : Ket (Fin n), run q (cleanPrefix fits ψ) = cleanPrefix fits (run p ψ) := by
  cases D with
  | zero =>
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)
    subst hp0
    refine ⟨n, le_refl n, [], ?_, by simp [depth, cliffordFixedDepth], fun ψ => rfl⟩
    change read ((compileFixedCliffordZero).output (Input.ofList (encode ([] : Program (Fin n))).bits)).toList = _
    have hout : compileFixedCliffordZero.output (Input.ofList (encode ([] : Program (Fin n))).bits) =
        Input.ofList (encode ([] : Program (Fin n))).bits := by
      rw [compileFixedCliffordZero, Transducer.append_output, emitUnary_output, emitUnary_output,
        nQuery_eval, k, smallQuery_eval, Input.append_ofList]
      rfl
    rw [hout, Input.toList_ofList, read_encode_bits]
  | succ d =>
    have hD : 0 < d + 1 := Nat.succ_pos d
    refine ⟨finalWidth (d + 1) n, data_le_final (d + 1) n, combinedProgram (d + 1) hD p,
      compileFixedCliffordPos_read (d + 1) hD p, ?_,
      combinedProgram_exact (d + 1) hD p hp hcl⟩
    rw [combinedProgram_depth (d + 1) hD p, cliffordFixedDepth]

/-- Exact compilation theorem (`relabel finSumFinEquiv (cleanInput ψ)` form). -/
theorem compileFixedClifford_exact_cleanInput (D : ℕ) {n : ℕ} (p : Program (Fin n))
    (hp : p.length ≤ D) (hcl : CliffordProgram p) :
    ∃ (a : ℕ) (q : Program (Fin (n + a))),
      CircuitCode.read ((compileFixedClifford D).output (Input.ofList (CircuitCode.encode p).bits)).toList =
        some ⟨n + a, q⟩ ∧
      depth q ≤ cliffordFixedDepth ∧
      ∀ ψ : Ket (Fin n),
        run q (relabel finSumFinEquiv (cleanInput ψ)) =
          relabel finSumFinEquiv (cleanInput (run p ψ)) := by
  obtain ⟨w, fits, q, hread, hdep, hact⟩ := compileFixedClifford_exact D p hp hcl
  obtain ⟨a, rfl⟩ : ∃ a, w = n + a := ⟨w - n, (Nat.add_sub_of_le fits).symm⟩
  refine ⟨a, q, hread, hdep, fun ψ => ?_⟩
  have hcl_eq (φ : Ket (Fin n)) :
      cleanPrefix fits φ = relabel finSumFinEquiv (cleanInput φ) := by
    have h := writePrefixLayout_numbered_clean (Equiv.refl (Fin a)) φ
    have heq : (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin a))).trans finSumFinEquiv =
        finSumFinEquiv := by
      ext x; cases x <;> rfl
    simpa [cleanPrefix, heq] using h
  rw [← hcl_eq ψ, ← hcl_eq (run p ψ)]
  exact hact ψ

/-- Strict logarithmic workspace bound. -/
theorem compileFixedClifford_workspace (D : ℕ) :
    ∃ C, ∀ m, (compileFixedClifford D).workspaceBits m ≤ C * Nat.clog 2 (m + 2) :=
  ⟨_, (compileFixedClifford D).workspaceBits_le⟩

/-- Polynomial physical width bound directly from the transducer output length degree. -/
theorem compileFixedClifford_width (D : ℕ) {t : Input} {w : ℕ} (q : Program (Fin w))
    (h : CircuitCode.read ((compileFixedClifford D).output t).toList = some ⟨w, q⟩) :
    w < (t.length + 2) ^ (compileFixedClifford D).lengthQuery.outputDegree := by
  obtain ⟨clocks, hbytes, _⟩ := decodedWidthSource (compileFixedClifford D) t q h
  have hlen : ((compileFixedClifford D).output t).length = (⟨w, clocks⟩ : CircuitCode).bits.length :=
    congrArg Input.length hbytes
  have hw_lt : w < (⟨w, clocks⟩ : CircuitCode).bits.length := by
    simp only [CircuitCode.bits, putNat, putList, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  exact hw_lt.trans (hlen ▸ (compileFixedClifford D).lengthQuery.eval_lt t 0)

end

end DepthReduction.Uniform.CliffordFixedUniform
