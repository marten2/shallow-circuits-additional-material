module

public import DepthReduction.Uniform.NativeSeedUniformSemantics
public import DepthReduction.Uniform.TerminalMergePortPrepLaterRow
public import DepthReduction.Uniform.SerializedCircuitSerial
public import DepthReduction.Uniform.ShorResidueNodeRelocate
public import DepthReduction.Uniform.ShorCountTreeGateFields
public import DepthReduction.Uniform.ShorProductReciprocalRows
public import DepthReduction.Uniform.ShorIntervalFrameDecode
public import DepthReduction.Uniform.TerminalMergePairRecord

/-! # Uniform grid arithmetic queries, clock emitters, and 35-clock preparation emitter

Provides closed-form logspace `Query` address builders for the uniform relay grid,
reusable single-clock / 3-clock physical circuit emitters (`emitOneQubitClock`,
`emitCnotClock`, `emitCzProgram`), the arbitrary-fanout Clifford Choi preparation clock
(`emitChoiCliffordClock`), and the complete 35-clock preparation transducer
`nativeSeedPrepEmit` matching `gridPrepProg` with zero `Seed.ordinary` assumption.
-/

@[expose] public section

namespace DepthReduction.Uniform.NativeSeedUniform

open Bank Circuit CircuitCode Manuscript Manuscript.Relay Manuscript.RailSwap
  Seed SerializedScan SerializedSeedNames SerializedFlagRotation SerializedNativeGateRows
  TerminalSeedSerialize TerminalMergeReceiver TerminalMergeRecords
  TerminalSerializedChain ShorProductCoefficientStream ShorProductExtensionPacking
  ShorProductReciprocalRows ShorCountTree ShorResidueSource ShorParityEmit
  SerializedCircuitSerial NativeTransferScan

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! ## Basic arithmetic query helpers for the uniform relay grid -/

@[no_expose] def notEqQuery (a b : Query) : Query :=
  .arithAt .sub (smallQuery 1) (eqQuery a b)

theorem notEqQuery_eval (a b : Query) (t : Input) (i : ℕ) :
    (notEqQuery a b).eval t i = (decide (a.eval t i ≠ b.eval t i)).toNat := by
  change (smallQuery 1).eval t i - (eqQuery a b).eval t i = _
  rw [smallQuery_eval, eqQuery_eval]
  by_cases h : a.eval t i = b.eval t i <;> simp [h]

@[no_expose] def srcM : Query := sourceWidthQuery
@[no_expose] def srcD : Query := sourceDepthQuery

theorem srcM_eval {m : ℕ} (q : Program (Fin m)) (i : ℕ) :
    srcM.eval (Input.ofList (encode q).bits) i = m := by
  simpa [srcM, encode] using (sourceHeader_eval (encode q) i).1

theorem srcD_eval {m : ℕ} (q : Program (Fin m)) (i : ℕ) :
    srcD.eval (Input.ofList (encode q).bits) i = q.length := by
  simpa [srcD, encode] using (sourceHeader_eval (encode q) i).2

@[no_expose] def blockSizeQ : Query :=
  .arithAt .mul (.arithAt .add srcD (smallQuery 1)) srcM

@[no_expose] def rowWidthQ : Query :=
  .arithAt .mul (smallQuery 4) blockSizeQ

@[no_expose] def gridWidthQ : Query :=
  .arithAt .add
    (.arithAt .add srcM (.arithAt .mul (smallQuery 20) blockSizeQ))
    (.arithAt .mul rowWidthQ rowWidthQ)

theorem blockSizeQ_eval {m : ℕ} (q : Program (Fin m)) (i : ℕ) :
    blockSizeQ.eval (Input.ofList (encode q).bits) i = blockSize m q.length := by
  change (srcD.eval _ i + (smallQuery 1).eval _ i) * srcM.eval _ i = _
  rw [srcD_eval, srcM_eval, smallQuery_eval]; rfl

theorem rowWidthQ_eval {m : ℕ} (q : Program (Fin m)) (i : ℕ) :
    rowWidthQ.eval (Input.ofList (encode q).bits) i = rowWidth m q.length := by
  change (smallQuery 4).eval _ i * blockSizeQ.eval _ i = _
  rw [smallQuery_eval, blockSizeQ_eval]; rfl

theorem gridWidthQ_eval {m : ℕ} (q : Program (Fin m)) (i : ℕ) :
    gridWidthQ.eval (Input.ofList (encode q).bits) i = gridWidth m q.length := by
  change (srcM.eval _ i + (smallQuery 20).eval _ i * blockSizeQ.eval _ i) +
    rowWidthQ.eval _ i * rowWidthQ.eval _ i = _
  rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, rowWidthQ_eval]; rfl

@[no_expose] def offChoiInQ : Query := srcM
@[no_expose] def offChoiOutQ : Query := .arithAt .add srcM blockSizeQ
@[no_expose] def offTInQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 2) blockSizeQ)
@[no_expose] def offGadgetQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 3) blockSizeQ)
@[no_expose] def offSourceQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 13) blockSizeQ)
@[no_expose] def offWriteQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 15) blockSizeQ)
@[no_expose] def offDummyReadQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 17) blockSizeQ)
@[no_expose] def offDummyTargetQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 18) blockSizeQ)
@[no_expose] def offParityWorkQ : Query := .arithAt .add srcM (.arithAt .mul (smallQuery 20) blockSizeQ)

@[no_expose] def stageQubitQ (j r : Query) : Query :=
  .arithAt .add (.arithAt .mul j srcM) r

@[no_expose] def choiInAddrQ (j r : Query) : Query :=
  .arithAt .add offChoiInQ (stageQubitQ j r)

@[no_expose] def choiOutAddrQ (j r : Query) : Query :=
  .arithAt .add offChoiOutQ (stageQubitQ j r)

@[no_expose] def tInAddrQ (j r : Query) : Query :=
  .arithAt .add offTInQ (stageQubitQ j r)

@[no_expose] def gadgetAddrQ (j r col rail : Query) : Query :=
  .arithAt .add offGadgetQ
    (.arithAt .add
      (.arithAt .mul
        (.arithAt .add (.arithAt .mul (stageQubitQ j r) (smallQuery 5)) col)
        (smallQuery 2))
      rail)

@[no_expose] def sourceAddrQ (j c : Query) : Query :=
  .arithAt .add offSourceQ (.arithAt .add (.arithAt .mul j (.arithAt .mul (smallQuery 2) srcM)) c)

@[no_expose] def writeAddrQ (j c : Query) : Query :=
  .arithAt .add offWriteQ (.arithAt .add (.arithAt .mul j (.arithAt .mul (smallQuery 2) srcM)) c)

@[no_expose] def dummyReadAddrQ (j r : Query) : Query :=
  .arithAt .add offDummyReadQ (stageQubitQ j r)

@[no_expose] def dummyTargetAddrQ (idx : Query) : Query :=
  .arithAt .add offDummyTargetQ idx

@[no_expose] def parityWorkAddrQ (idx : Query) : Query :=
  .arithAt .add offParityWorkQ idx

theorem choiInAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (choiInAddrQ jQ rQ).eval (Input.ofList (encode q).bits) pos = (choiInWire m q.length j r).val := by
  change srcM.eval _ pos + (jQ.eval _ pos * srcM.eval _ pos + rQ.eval _ pos) = _
  rw [srcM_eval, hj, hr]; rfl

theorem choiOutAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (choiOutAddrQ jQ rQ).eval (Input.ofList (encode q).bits) pos = (choiOutWire m q.length j r).val := by
  change (srcM.eval _ pos + blockSizeQ.eval _ pos) + (jQ.eval _ pos * srcM.eval _ pos + rQ.eval _ pos) = _
  rw [srcM_eval, blockSizeQ_eval, hj, hr]; rfl

theorem tInAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (tInAddrQ jQ rQ).eval (Input.ofList (encode q).bits) pos = (tInWire m q.length j r).val := by
  change (srcM.eval _ pos + (smallQuery 2).eval _ pos * blockSizeQ.eval _ pos) +
    (jQ.eval _ pos * srcM.eval _ pos + rQ.eval _ pos) = _
  rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hj, hr]; rfl

theorem gadgetAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ colQ railQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m) (col : Fin 5) (rail : Bool)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val)
    (hcol : colQ.eval (Input.ofList (encode q).bits) pos = col.val)
    (hrail : railQ.eval (Input.ofList (encode q).bits) pos = rail.toNat) :
    (gadgetAddrQ jQ rQ colQ railQ).eval (Input.ofList (encode q).bits) pos =
      (gadgetWire m q.length j r col rail).val := by
  change (srcM.eval _ pos + (smallQuery 3).eval _ pos * blockSizeQ.eval _ pos) +
    (((jQ.eval _ pos * srcM.eval _ pos + rQ.eval _ pos) * (smallQuery 5).eval _ pos + colQ.eval _ pos) *
      (smallQuery 2).eval _ pos + railQ.eval _ pos) = _
  rw [srcM_eval, smallQuery_eval, smallQuery_eval, smallQuery_eval, blockSizeQ_eval,
    hj, hr, hcol, hrail]
  rfl

theorem sourceAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ cQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (i : Seed.Coord m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hc : cQ.eval (Input.ofList (encode q).bits) pos = coordCode i) :
    (sourceAddrQ jQ cQ).eval (Input.ofList (encode q).bits) pos = (sourceWire m q.length j i).val := by
  change (srcM.eval _ pos + (smallQuery 13).eval _ pos * blockSizeQ.eval _ pos) +
    (jQ.eval _ pos * ((smallQuery 2).eval _ pos * srcM.eval _ pos) + cQ.eval _ pos) = _
  rw [srcM_eval, smallQuery_eval, smallQuery_eval, blockSizeQ_eval, hj, hc]; rfl

theorem writeAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ cQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (i : Seed.Coord m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hc : cQ.eval (Input.ofList (encode q).bits) pos = coordCode i) :
    (writeAddrQ jQ cQ).eval (Input.ofList (encode q).bits) pos = (writeWire m q.length j i).val := by
  change (srcM.eval _ pos + (smallQuery 15).eval _ pos * blockSizeQ.eval _ pos) +
    (jQ.eval _ pos * ((smallQuery 2).eval _ pos * srcM.eval _ pos) + cQ.eval _ pos) = _
  rw [srcM_eval, smallQuery_eval, smallQuery_eval, blockSizeQ_eval, hj, hc]; rfl

theorem dummyReadAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (dummyReadAddrQ jQ rQ).eval (Input.ofList (encode q).bits) pos =
      (dummyReadWire m q.length j r).val := by
  change (srcM.eval _ pos + (smallQuery 17).eval _ pos * blockSizeQ.eval _ pos) +
    (jQ.eval _ pos * srcM.eval _ pos + rQ.eval _ pos) = _
  rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hj, hr]; rfl

theorem dummyTargetAddrQ_eval {m : ℕ} (q : Program (Fin m)) (idxQ : Query) (pos : ℕ)
    (idx : Fin (2 * blockSize m q.length))
    (hidx : idxQ.eval (Input.ofList (encode q).bits) pos = idx.val) :
    (dummyTargetAddrQ idxQ).eval (Input.ofList (encode q).bits) pos =
      (dummyTargetWire m q.length idx).val := by
  change (srcM.eval _ pos + (smallQuery 18).eval _ pos * blockSizeQ.eval _ pos) + idxQ.eval _ pos = _
  rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hidx]; rfl

theorem parityWorkAddrQ_eval {m : ℕ} (q : Program (Fin m)) (idxQ : Query) (pos : ℕ)
    (idx : Fin (rowWidth m q.length * rowWidth m q.length))
    (hidx : idxQ.eval (Input.ofList (encode q).bits) pos = idx.val) :
    (parityWorkAddrQ idxQ).eval (Input.ofList (encode q).bits) pos =
      (parityWorkWire m q.length idx).val := by
  change (srcM.eval _ pos + (smallQuery 20).eval _ pos * blockSizeQ.eval _ pos) + idxQ.eval _ pos = _
  rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hidx]; rfl

/-- Query testing whether `(j, r)` is a `T`-gate site of `q`. -/
@[no_expose] def isTSiteQ (j r : Query) : Query := blockRotationQuery j r

theorem isTSiteQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (isTSiteQ jQ rQ).eval (Input.ofList (encode q).bits) pos = (isTSiteBit q j r).toNat := by
  rw [isTSiteQ, blockRotationQuery_eval q j.val r jQ rQ pos hj hr]
  unfold ordinaryBlock isTSiteBit
  split_ifs with hlt
  · simp only [Seed.ofPhysical]
    split_ifs <;> simp [rotationCode]
  · simp [rotationCode]

/-- Query computing the entry wire `(entryWire q j r).val`. -/
@[no_expose] def entryAddrQ (j r : Query) : Query :=
  let prev := Query.arithAt .sub j (smallQuery 1)
  chooseQuery (eqQuery j (smallQuery 0)) r
    (chooseQuery (isTSiteQ prev r)
      (gadgetAddrQ prev r (smallQuery 4) (smallQuery 0))
      (choiOutAddrQ prev r))

theorem entryAddrQ_eval {m : ℕ} (q : Program (Fin m)) (jQ rQ : Query) (pos : ℕ)
    (j : Fin (q.length + 1)) (r : Fin m)
    (hj : jQ.eval (Input.ofList (encode q).bits) pos = j.val)
    (hr : rQ.eval (Input.ofList (encode q).bits) pos = r.val) :
    (entryAddrQ jQ rQ).eval (Input.ofList (encode q).bits) pos = (entryWire q j r).val := by
  let t := Input.ofList (encode q).bits
  have hbit0 : (eqQuery jQ (smallQuery 0)).eval t pos ≤ 1 := by
    rw [eqQuery_eval]; exact Bool.toNat_le _
  rw [entryAddrQ, chooseQuery_eval _ _ _ _ _ hbit0, eqQuery_eval, hj, smallQuery_eval]
  unfold entryWire
  by_cases hj0 : j.val = 0
  · simp only [hj0, decide_true, Bool.toNat_true, ite_true, dite_true, dataWire]
    exact hr
  · simp only [hj0, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false, dite_false]
    let jprev : Fin (q.length + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hprev : (Query.arithAt .sub jQ (smallQuery 1)).eval t pos = jprev.val := by
      change jQ.eval t pos - (smallQuery 1).eval t pos = j.val - 1
      rw [hj, smallQuery_eval]
    have hT := isTSiteQ_eval q (Query.arithAt .sub jQ (smallQuery 1)) rQ pos jprev r hprev hr
    have hbitT : (isTSiteQ (Query.arithAt .sub jQ (smallQuery 1)) rQ).eval t pos ≤ 1 := by
      rw [hT]; exact Bool.toNat_le _
    rw [chooseQuery_eval _ _ _ _ _ hbitT, hT]
    have hprevLt : j.val - 1 < q.length := by have := j.isLt; omega
    have hTiff : isTSiteBit q jprev r = true ↔ (Seed.ofPhysical q[j.val - 1]).rotation r = .T := by
      rw [isTSiteBit_eq_true_iff]; simp [jprev, hprevLt]
    by_cases hrot : (Seed.ofPhysical q[j.val - 1]).rotation r = .T
    · have hTb : isTSiteBit q jprev r = true := hTiff.mpr hrot
      simp only [hTb, Bool.toNat_true, ite_true, hrot]
      exact gadgetAddrQ_eval q _ rQ (smallQuery 4) (smallQuery 0) pos jprev r 4 false
        hprev hr (smallQuery_eval _ _ _) (smallQuery_eval _ _ _)
    · have hTb : isTSiteBit q jprev r = false := Bool.eq_false_iff.mpr (mt hTiff.mp hrot)
      simp only [hTb, Bool.toNat_false, Nat.zero_ne_one, ite_false, hrot]
      exact choiOutAddrQ_eval q _ rQ pos jprev r hprev hr

/-- Closed-form query evaluating `seedWireToGrid m q.length (name.eval t pos)`. -/
@[no_expose] def seedWireToGridQ (name : Query) : Query :=
  let half := Query.arithAt .div name (smallQuery 2)
  let s := Query.arithAt .add (.arithAt .mul (smallQuery 12) srcM) (smallQuery 1)
  let stage := Query.arithAt .div half s
  let field := Query.arithAt .mod half s
  let twoM := Query.arithAt .mul (smallQuery 2) srcM
  let fourM := Query.arithAt .mul (smallQuery 4) srcM
  let bc := Query.arithAt .sub field fourM
  let r := Query.arithAt .div bc (smallQuery 8)
  let rem := Query.arithAt .mod bc (smallQuery 8)
  let b1 := Query.arithAt .div rem (smallQuery 4)
  let b2 := Query.arithAt .mod (Query.arithAt .div rem (smallQuery 2)) (smallQuery 2)
  let rail := Query.arithAt .mod rem (smallQuery 2)
  let col := Query.arithAt .add (Query.arithAt .mul (smallQuery 2) b1)
    (Query.arithAt .sub (smallQuery 1) b2)
  chooseQuery (lessQuery field twoM)
    (sourceAddrQ stage field)
    (chooseQuery (lessQuery field fourM)
      (writeAddrQ stage (Query.arithAt .sub field twoM))
      (gadgetAddrQ stage r col rail))

theorem seedWireToGridQ_eval {m : ℕ} (q : Program (Fin m)) (nameQ : Query) (pos : ℕ) :
    (seedWireToGridQ nameQ).eval (Input.ofList (encode q).bits) pos =
      seedWireToGrid m q.length (nameQ.eval (Input.ofList (encode q).bits) pos) := by
  let t := Input.ofList (encode q).bits
  let nm := nameQ.eval t pos
  let half := nm / 2
  let s := SerializedSeedNames.stride m
  let stage := half / s
  let field := half % s
  have hs : (Query.arithAt .add (.arithAt .mul (smallQuery 12) srcM) (smallQuery 1)).eval t pos = s := by
    change (smallQuery 12).eval t pos * srcM.eval t pos + (smallQuery 1).eval t pos = 12 * m + 1
    rw [smallQuery_eval, srcM_eval, smallQuery_eval]
  have hhalf : (Query.arithAt .div nameQ (smallQuery 2)).eval t pos = half := by
    change nameQ.eval t pos / (smallQuery 2).eval t pos = nm / 2
    rw [smallQuery_eval]
  have hstage : (Query.arithAt .div (.arithAt .div nameQ (smallQuery 2))
      (.arithAt .add (.arithAt .mul (smallQuery 12) srcM) (smallQuery 1))).eval t pos = stage := by
    change _ / _ = half / s; rw [hhalf, hs]
  have hfield : (Query.arithAt .mod (.arithAt .div nameQ (smallQuery 2))
      (.arithAt .add (.arithAt .mul (smallQuery 12) srcM) (smallQuery 1))).eval t pos = field := by
    change _ % _ = half % s; rw [hhalf, hs]
  have h2m : (Query.arithAt .mul (smallQuery 2) srcM).eval t pos = 2 * m := by
    change (smallQuery 2).eval t pos * srcM.eval t pos = _; rw [smallQuery_eval, srcM_eval]
  have h4m : (Query.arithAt .mul (smallQuery 4) srcM).eval t pos = 4 * m := by
    change (smallQuery 4).eval t pos * srcM.eval t pos = _; rw [smallQuery_eval, srcM_eval]
  unfold seedWireToGridQ seedWireToGrid
  dsimp only
  change (chooseQuery (lessQuery _ _) _ _).eval t pos =
    if field < 2 * m then offSource m q.length + (stage * (2 * m) + field)
    else if field < 4 * m then offWrite m q.length + (stage * (2 * m) + (field - 2 * m))
    else
      let bc := field - 4 * m
      let r := bc / 8
      let rem := bc % 8
      let b1 := rem / 4
      let b2 := (rem / 2) % 2
      let rail := rem % 2
      let col := 2 * b1 + (1 - b2)
      offGadget m q.length + (((stage * m + r) * 5 + col) * 2 + rail)
  rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
    lessQuery_eval, hfield, h2m]
  by_cases h1 : field < 2 * m
  · simp only [h1, decide_true, Bool.toNat_true, ite_true]
    change (srcM.eval t pos + (smallQuery 13).eval t pos * blockSizeQ.eval t pos) +
      (_ * _ + _) = _
    rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hstage, h2m, hfield]; rfl
  · simp only [h1, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
    rw [chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval, hfield, h4m]
    by_cases h2 : field < 4 * m
    · simp only [h2, decide_true, Bool.toNat_true, ite_true]
      change (srcM.eval t pos + (smallQuery 15).eval t pos * blockSizeQ.eval t pos) +
        (_ * _ + (_ - _)) = _
      rw [srcM_eval, smallQuery_eval, blockSizeQ_eval, hstage, h2m, hfield]; rfl
    · simp only [h2, decide_false, Bool.toNat_false, Nat.zero_ne_one, ite_false]
      change (srcM.eval t pos + (smallQuery 3).eval t pos * blockSizeQ.eval t pos) +
        (((_ * srcM.eval t pos + (_ - _) / (smallQuery 8).eval t pos) * (smallQuery 5).eval t pos +
          ((smallQuery 2).eval t pos * ((_ - _) % (smallQuery 8).eval t pos / (smallQuery 4).eval t pos) +
            ((smallQuery 1).eval t pos - (_ - _) % (smallQuery 8).eval t pos / (smallQuery 2).eval t pos % (smallQuery 2).eval t pos))) *
          (smallQuery 2).eval t pos + (_ - _) % (smallQuery 8).eval t pos % (smallQuery 2).eval t pos) = _
      rw [srcM_eval, blockSizeQ_eval, hstage, hfield, h4m]
      simp only [smallQuery_eval]; rfl

theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp [*]

/-! ## Generic single-clock and 3-clock physical circuit emitters -/

/-- Wrap a serialized single clock row `putList putGate codes` into a 1-clock circuit at width `W`. -/
@[no_expose] def singleClockProgram (W : Query) (row : Transducer) : Transducer :=
  (unaryStream W).append ((unaryStream (smallQuery 1)).append row)

theorem singleClockProgram_read (W : Query) (row : Transducer) (t : Input)
    {w : ℕ} (codes : List GateCode) (l : Layer (Fin w))
    (hw : W.eval t 0 = w)
    (hrow : row.output t = Input.ofList (putList putGate codes))
    (hdec : decodeClock w codes = some l) :
    CircuitCode.read ((singleClockProgram W row).output t).toList = some ⟨w, [l]⟩ := by
  rw [singleClockProgram, Transducer.append_output, Transducer.append_output,
    unaryStream_output, unaryStream_output, hw, smallQuery_eval, hrow,
    Input.append_ofList, Input.append_ofList, Input.toList_ofList]
  have hbits : (CircuitCode.mk w [codes]).bits = putNat w ++ (putNat 1 ++ putList putGate codes) := by
    simp [CircuitCode.bits, putList]
  rw [← hbits, read_bits, CircuitCode.decode, List.mapM_cons, hdec, List.mapM_nil]
  rfl

/-- Any permutation of a valid layer's gates forms a valid layer with identical quantum action. -/
theorem decodeClock_perm_layer {W : ℕ} (l : Layer (Fin W)) (gs : List (Gate (Fin W)))
    (hperm : gs.Perm l.gates) :
    ∃ l' : Layer (Fin W),
      decodeClock W (gs.map GateCode.encode) = some l' ∧
      ∀ ψ : Ket (Fin W), run [l'] ψ = run [l] ψ := by
  have hdisj : gs.Pairwise (fun g h => Disjoint g.support h.support) :=
    (hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr l.disjoint
  let l' : Layer (Fin W) := ⟨gs, hdisj⟩
  exact ⟨l', decodeClock_encode l', fun ψ => layer_perm_run l' l hperm ψ⟩

/-- Compose two transducers that each emit a program equivalent to `p₁` and `p₂`. -/
theorem serialGen_equiv_read (m₁ m₂ : Transducer) (t : Input) {W : ℕ}
    (p₁ p₂ : Program (Fin W))
    (h₁ : ∃ p₁', CircuitCode.read (m₁.output t).toList = some ⟨W, p₁'⟩ ∧
      depth p₁' = depth p₁ ∧ ∀ ψ, run p₁' ψ = run p₁ ψ)
    (h₂ : ∃ p₂', CircuitCode.read (m₂.output t).toList = some ⟨W, p₂'⟩ ∧
      depth p₂' = depth p₂ ∧ ∀ ψ, run p₂' ψ = run p₂ ψ) :
    ∃ p', CircuitCode.read ((serialGen m₁ m₂).output t).toList = some ⟨W, p'⟩ ∧
      depth p' = depth (p₁ ++ p₂) ∧ ∀ ψ, run p' ψ = run (p₁ ++ p₂) ψ := by
  obtain ⟨p₁', hr₁, hd₁, ha₁⟩ := h₁
  obtain ⟨p₂', hr₂, hd₂, ha₂⟩ := h₂
  refine ⟨p₁' ++ p₂', serialGen_read m₁ m₂ t W p₁' p₂' hr₁ hr₂, ?_, fun ψ => ?_⟩
  · simp only [depth, List.length_append] at hd₁ hd₂ ⊢; omega
  · rw [run_append, run_append, ha₁, ha₂]

/-- Construct a 1-qubit gate from its opcode tag (`0 = H`, `1 = S`, `2 = T`). -/
def oneQubitGate {W : ℕ} (tag : Fin 3) (w : Fin W) : Gate (Fin W) :=
  match tag with
  | ⟨0, _⟩ => .H w
  | ⟨1, _⟩ => .S w
  | ⟨2, _⟩ => .T w

theorem putGate_oneQubitGate {W : ℕ} (tag : Fin 3) (w : Fin W) :
    putGate (GateCode.encode (oneQubitGate tag w)) = putNat tag.val ++ putNat w.val := by
  fin_cases tag <;> rfl

/-- Emit a single clock of 1-qubit gates (`tag = 0` for `H`, `1` for `S`, `2` for `T`). -/
@[no_expose] def emitOneQubitClock (W : Query) (tag : Fin 3) (count flag wire : Query) : Transducer :=
  let k := count.outputDegree
  let payload := indexedAppend k (indexedUnary k (smallQuery tag.val)) (indexedUnary k wire)
  singleClockProgram W (selectedGateRowSerializer count flag payload)

theorem emitOneQubitClock_read (W : Query) (tag : Fin 3) (count flag wire : Query) (t : Input)
    {w n : ℕ} (l : Layer (Fin w)) (live : Fin n → Bool) (addr : Fin n → Fin w)
    (hw : W.eval t 0 = w)
    (hc : count.eval t 0 = n)
    (hflag : ∀ i : Fin n, flag.eval t i.val = (live i).toNat)
    (hwire : ∀ i : Fin n, live i = true → wire.eval t i.val = (addr i).val)
    (hperm : ((List.finRange n).flatMap fun i =>
        if live i then [oneQubitGate tag (addr i)] else []).Perm l.gates) :
    ∃ l' : Layer (Fin w),
      CircuitCode.read ((emitOneQubitClock W tag count flag wire).output t).toList = some ⟨w, [l']⟩ ∧
      depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [l] ψ := by
  let gs := (List.finRange n).flatMap fun i => if live i then [oneQubitGate tag (addr i)] else []
  obtain ⟨l', hdec, hact⟩ := decodeClock_perm_layer l gs hperm
  let codes : Fin (count.eval t 0) → List GateCode := fun i =>
    let i' : Fin n := i.cast hc
    if live i' then [GateCode.encode (oneQubitGate tag (addr i'))] else []
  let payload := indexedAppend count.outputDegree (indexedUnary count.outputDegree (smallQuery tag.val))
    (indexedUnary count.outputDegree wire)
  have hrow : (selectedGateRowSerializer count flag payload).output t =
      Input.ofList (putList putGate (gs.map GateCode.encode)) := by
    have hser := selectedGateRowSerializer_output count flag payload t codes
      (fun i => by
        have h := hflag (i.cast hc)
        rw [Fin.val_cast] at h
        rw [h]
        dsimp only [codes]
        by_cases hlive : live (i.cast hc) = true <;> simp [hlive])
      (fun i => by dsimp only [codes]; split_ifs <;> simp)
      (fun i hne => by
        have hlt : i.val < (t.length + 2) ^ count.outputDegree := i.isLt.trans (count.eval_lt t 0)
        have hlive : live (i.cast hc) = true := by
          dsimp only [codes] at hne
          cases hb : live (i.cast hc) with
          | false => simp [hb] at hne
          | true => rfl
        have hwi := hwire (i.cast hc) hlive
        rw [Fin.val_cast] at hwi
        dsimp only [payload]
        rw [indexedAppend_output _ _ _ _ _ hlt, indexedUnary_output _ _ _ _ hlt,
          indexedUnary_output _ _ _ _ hlt, smallQuery_eval, hwi,
          Input.append_ofList]
        dsimp only [codes]; rw [ite_eq_left hlive]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, putGate_oneQubitGate])
    rw [hser]
    congr 2
    rw [List.map_flatMap]
    have hfin : (List.finRange (count.eval t 0)).flatMap codes =
        (List.finRange n).flatMap fun i => (if live i then [oneQubitGate tag (addr i)] else []).map GateCode.encode := by
      subst hc
      apply List.flatMap_congr; intro i _
      dsimp only [codes]; by_cases h : live i = true <;> simp [h]
    exact hfin
  exact ⟨l', singleClockProgram_read W _ t (gs.map GateCode.encode) l' hw hrow hdec, rfl, hact⟩

/-- Emit a single clock of `CNOT` gates. -/
@[no_expose] def emitCnotClock (W : Query) (count flag ctrl tgt : Query) : Transducer :=
  let k := count.outputDegree
  let payload := indexedAppend k (indexedUnary k (smallQuery 3))
    (indexedAppend k (indexedUnary k ctrl) (indexedUnary k tgt))
  singleClockProgram W (selectedGateRowSerializer count flag payload)

theorem emitCnotClock_read (W : Query) (count flag ctrl tgt : Query) (t : Input)
    {w n : ℕ} (l : Layer (Fin w)) (live : Fin n → Bool) (u v : Fin n → Fin w)
    (hne : ∀ i : Fin n, live i = true → u i ≠ v i)
    (hw : W.eval t 0 = w)
    (hc : count.eval t 0 = n)
    (hflag : ∀ i : Fin n, flag.eval t i.val = (live i).toNat)
    (hctrl : ∀ i : Fin n, live i = true → ctrl.eval t i.val = (u i).val)
    (htgt : ∀ i : Fin n, live i = true → tgt.eval t i.val = (v i).val)
    (hperm : ((List.finRange n).flatMap fun i =>
        if h : live i = true then [Gate.cnot (u i) (v i) (hne i h)] else []).Perm l.gates) :
    ∃ l' : Layer (Fin w),
      CircuitCode.read ((emitCnotClock W count flag ctrl tgt).output t).toList = some ⟨w, [l']⟩ ∧
      depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [l] ψ := by
  let gs := (List.finRange n).flatMap fun i =>
    if h : live i = true then [Gate.cnot (u i) (v i) (hne i h)] else []
  obtain ⟨l', hdec, hact⟩ := decodeClock_perm_layer l gs hperm
  let codes : Fin (count.eval t 0) → List GateCode := fun i =>
    let i' : Fin n := i.cast hc
    if h : live i' = true then [GateCode.encode (Gate.cnot (u i') (v i') (hne i' h))] else []
  let payload := indexedAppend count.outputDegree (indexedUnary count.outputDegree (smallQuery 3))
    (indexedAppend count.outputDegree (indexedUnary count.outputDegree ctrl)
      (indexedUnary count.outputDegree tgt))
  have hrow : (selectedGateRowSerializer count flag payload).output t =
      Input.ofList (putList putGate (gs.map GateCode.encode)) := by
    have hser := selectedGateRowSerializer_output count flag payload t codes
      (fun i => by
        have h := hflag (i.cast hc)
        rw [Fin.val_cast] at h
        rw [h]
        dsimp only [codes]
        by_cases hlive : live (i.cast hc) = true <;> simp [hlive])
      (fun i => by dsimp only [codes]; split_ifs <;> simp)
      (fun i hne' => by
        have hlt : i.val < (t.length + 2) ^ count.outputDegree := i.isLt.trans (count.eval_lt t 0)
        have hlive : live (i.cast hc) = true := by
          dsimp only [codes] at hne'
          cases hb : live (i.cast hc) with
          | false => simp [hb] at hne'
          | true => rfl
        have hci := hctrl (i.cast hc) hlive
        have hti := htgt (i.cast hc) hlive
        rw [Fin.val_cast] at hci hti
        dsimp only [payload]
        rw [indexedAppend_output _ _ _ _ _ hlt, indexedAppend_output _ _ _ _ _ hlt,
          indexedUnary_output _ _ _ _ hlt, indexedUnary_output _ _ _ _ hlt,
          indexedUnary_output _ _ _ _ hlt, smallQuery_eval,
          hci, hti, Input.append_ofList, Input.append_ofList]
        dsimp only [codes]; rw [dite_eq_left hlive]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, GateCode.encode, putGate,
          List.append_assoc])
    rw [hser]
    congr 2
    rw [List.map_flatMap]
    subst hc
    apply List.flatMap_congr; intro i _
    dsimp only [codes]; by_cases h : live i = true <;> simp [h]
  exact ⟨l', singleClockProgram_read W _ t (gs.map GateCode.encode) l' hw hrow hdec, rfl, hact⟩

/-- Emit a 3-clock `CZ` program (`H(v)`, `CNOT(u, v)`, `H(v)`). -/
@[no_expose] def emitCzProgram (W : Query) (count flag u v : Query) : Transducer :=
  serialGen (emitOneQubitClock W ⟨0, by decide⟩ count flag v)
    (serialGen (emitCnotClock W count flag u v)
      (emitOneQubitClock W ⟨0, by decide⟩ count flag v))

theorem emitCzProgram_read (W : Query) (count flag uQ vQ : Query) (t : Input)
    {w n : ℕ} (l₀ l₁ l₂ : Layer (Fin w)) (live : Fin n → Bool) (u v : Fin n → Fin w)
    (hne : ∀ i : Fin n, live i = true → u i ≠ v i)
    (hw : W.eval t 0 = w) (hc : count.eval t 0 = n)
    (hflag : ∀ i : Fin n, flag.eval t i.val = (live i).toNat)
    (hu : ∀ i : Fin n, live i = true → uQ.eval t i.val = (u i).val)
    (hv : ∀ i : Fin n, live i = true → vQ.eval t i.val = (v i).val)
    (hp₀ : ((List.finRange n).flatMap fun i => if live i then [Gate.H (v i)] else []).Perm l₀.gates)
    (hp₁ : ((List.finRange n).flatMap fun i =>
        if h : live i = true then [Gate.cnot (u i) (v i) (hne i h)] else []).Perm l₁.gates)
    (hp₂ : ((List.finRange n).flatMap fun i => if live i then [Gate.H (v i)] else []).Perm l₂.gates) :
    ∃ p' : Program (Fin w),
      CircuitCode.read ((emitCzProgram W count flag uQ vQ).output t).toList = some ⟨w, p'⟩ ∧
      depth p' = 3 ∧ ∀ ψ, run p' ψ = run [l₀, l₁, l₂] ψ := by
  have h₀ := emitOneQubitClock_read W ⟨0, by decide⟩ count flag vQ t l₀ live v hw hc hflag hv hp₀
  have h₁ := emitCnotClock_read W count flag uQ vQ t l₁ live u v hne hw hc hflag hu hv hp₁
  have h₂ := emitOneQubitClock_read W ⟨0, by decide⟩ count flag vQ t l₂ live v hw hc hflag hv hp₂
  have h12 := serialGen_equiv_read _ _ t [l₁] [l₂]
    (by obtain ⟨l, h1, h2, h3⟩ := h₁; exact ⟨[l], h1, h2, h3⟩)
    (by obtain ⟨l, h1, h2, h3⟩ := h₂; exact ⟨[l], h1, h2, h3⟩)
  exact serialGen_equiv_read _ _ t [l₀] [l₁, l₂]
    (by obtain ⟨l, h1, h2, h3⟩ := h₀; exact ⟨[l], h1, h2, h3⟩) h12

/-! ## Clock 2: arbitrary-fanout Clifford Choi preparation clock -/

/-- Every disjoint layer on `Fin m` has at most `m` gates. -/
theorem layer_gates_length_le {m : ℕ} (l : Layer (Fin m)) : l.gates.length ≤ m := by
  have hpick : ∀ g : Gate (Fin m), ∃ w : Fin m, w ∈ g.support := fun g => by
    cases g with
    | H q | S q | T q => exact ⟨q, by simp [Gate.support]⟩
    | cnot c t _ => exact ⟨c, by simp [Gate.support]⟩
    | fanout c ts _ => exact ⟨c, by simp [Gate.support]⟩
  let pick (g : Gate (Fin m)) : Fin m := (hpick g).choose
  have hmem (g : Gate (Fin m)) : pick g ∈ g.support := (hpick g).choose_spec
  have hndG : l.gates.Nodup := l.disjoint.imp fun {g h} hd eq => by
    subst eq; exact Finset.disjoint_left.mp hd (hmem g) (hmem g)
  have hnd : (l.gates.map pick).Nodup := by
    rw [List.nodup_map_iff_inj_on hndG]
    intro g₁ hg₁ g₂ hg₂ heq
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg₂
    have hij : i ≠ j := fun eq => hne (by subst eq; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hd := List.pairwise_iff_getElem.mp l.disjoint i j hi hj hlt
      exact Finset.disjoint_left.mp hd (hmem _) (heq ▸ hmem _)
    · have hd := List.pairwise_iff_getElem.mp l.disjoint j i hj hi hgt
      exact Finset.disjoint_left.mp hd (heq ▸ hmem _) (hmem _)
  calc
    l.gates.length = (l.gates.map pick).length := (List.length_map ..).symm
    _ ≤ Fintype.card (Fin m) := hnd.length_le_card
    _ = m := Fintype.card_fin m

private theorem gateCode_decode_rename {w v : ℕ} (e : Fin w ↪ Fin v) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (g : Gate (Fin w)) :
    GateCode.decode v ((GateCode.encode g).mapWires f) = some (g.rename e) := by
  let l : Layer (Fin w) := ⟨[g], by simp⟩
  have hdec : [ [GateCode.encode g] ].mapM (decodeClock w) = some [l] := by
    rw [List.mapM_cons, List.mapM_nil, show [GateCode.encode g] = l.gates.map GateCode.encode from rfl,
      decodeClock_encode l]
    rfl
  have hren := ShorIntervalSource.clocks_decode_rename e f chart [[GateCode.encode g]] [l] hdec
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hren
  cases hd : decodeClock v [(GateCode.encode g).mapWires f] with
  | none => simp [hd] at hren
  | some l' =>
    rw [hd] at hren
    have hl' : l' = l.rename e := by simpa using hren
    subst hl'
    unfold decodeClock at hd
    cases hg : [(GateCode.encode g).mapWires f].mapM (GateCode.decode v) with
    | none => simp [hg] at hd
    | some gs =>
      simp only [hg, Option.bind_eq_bind, Option.bind_some] at hd
      split_ifs at hd with hp
      have hgs : gs = (l.rename e).gates := congrArg Layer.gates (Option.some.inj hd)
      subst hgs
      simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, l, Layer.rename, List.map_cons, List.map_nil] at hg
      cases hgd : GateCode.decode v ((GateCode.encode g).mapWires f) with
      | none => simp [hgd] at hg
      | some g' =>
        simp only [hgd, Option.bind_some, Option.some.injEq, List.cons.injEq, and_true] at hg
        exact congrArg some hg

private theorem nativeGateFields_lt_gridWidth_succ {m D : ℕ} (hm : 0 < m)
    (j : Fin (D + 1)) (g : Gate (Fin m)) :
    let addr := fun r => offChoiOut m D + (j.val * m + r)
    ∀ f ∈ nativeGateFields ((GateCode.encode g).mapWires addr), f < gridWidth m D + 1 := by
  intro addr f hf
  have hN : 1 ≤ blockSize m D := by
    unfold blockSize; exact Nat.mul_pos (Nat.succ_pos D) hm
  have hW : m + 20 * blockSize m D ≤ gridWidth m D := by unfold gridWidth; omega
  have haddr (r : Fin m) : addr r.val < gridWidth m D + 1 := by
    have h := stageQubit_lt j r
    dsimp only [addr]; unfold offChoiOut; omega
  cases g with
  | H q =>
    simp only [GateCode.encode, GateCode.mapWires, nativeGateFields, opcode, primary, extraFields,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · omega
    · exact haddr q
  | S q =>
    simp only [GateCode.encode, GateCode.mapWires, nativeGateFields, opcode, primary, extraFields,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · omega
    · exact haddr q
  | T q =>
    simp only [GateCode.encode, GateCode.mapWires, nativeGateFields, opcode, primary, extraFields,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · omega
    · exact haddr q
  | cnot c t _ =>
    simp only [GateCode.encode, GateCode.mapWires, nativeGateFields, opcode, primary, extraFields,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · omega
    · exact haddr c
    · exact haddr t
  | fanout c ts _ =>
    simp only [GateCode.encode, GateCode.mapWires, nativeGateFields, opcode, primary, extraFields,
      List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | rfl | rfl | ⟨r, hr, rfl⟩
    · omega
    · exact haddr c
    · have hlen : ((List.finRange m).filter (fun x => decide (x ∈ ts))).length ≤ m :=
        (List.length_filter_le _ _).trans (by simp)
      simp only [List.length_map]; omega
    · obtain ⟨q, _, rfl⟩ := hr
      exact haddr q

/-- Clock 2 of `nativeSeedPrepEmit`: apply all non-`T` gates of every stage `j < D`
(including unbounded fanout!) directly onto `choiOutWire m D j`. -/
@[no_expose] def emitChoiCliffordClock : Transducer :=
  let count := Query.arithAt .mul srcD srcM
  let k := count.outputDegree
  let s := positionQuery k
  let j := Query.arithAt .div s srcM
  let u := Query.arithAt .mod s srcM
  let flag := andQuery (lessQuery u (gateCountAt j)) (notEqQuery (gateAt 1 j u) (smallQuery 2))
  let len := nativeGateLengthAt j u
  let req := packedRequest k len.outputDegree
  let f := packedOffset k len.outputDegree
  let j' := Query.arithAt .div req srcM
  let u' := Query.arithAt .mod req srcM
  let tag := gateAt 1 j' u'
  let val := nativeGateFieldAt j' u' f
  let fieldQ := placedField tag f val (choiOutAddrQ j' val)
  let stride := Query.arithAt .add gridWidthQ (smallQuery 1)
  let payload := maskedUnaryBank k len stride (smallQuery 1) fieldQ
  singleClockProgram gridWidthQ (selectedGateRowSerializer count flag payload)

theorem emitChoiCliffordClock_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    let target := (gridPrepProg q)[2]'(by rw [show (gridPrepProg q).length = 35 from gridPrepProg_depth q]; decide)
    ∃ l' : Layer (Fin (gridWidth m q.length)),
      CircuitCode.read (emitChoiCliffordClock.output t).toList = some ⟨gridWidth m q.length, [l']⟩ ∧
      depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [target] ψ := by
  intro t target
  let D := q.length
  let W := gridWidth m D
  let count := Query.arithAt .mul srcD srcM
  let k := count.outputDegree
  let s := positionQuery k
  let jQ := Query.arithAt .div s srcM
  let uQ := Query.arithAt .mod s srcM
  let flag := andQuery (lessQuery uQ (gateCountAt jQ)) (notEqQuery (gateAt 1 jQ uQ) (smallQuery 2))
  let len := nativeGateLengthAt jQ uQ
  let req := packedRequest k len.outputDegree
  let fQ := packedOffset k len.outputDegree
  let jQ' := Query.arithAt .div req srcM
  let uQ' := Query.arithAt .mod req srcM
  let tagQ := gateAt 1 jQ' uQ'
  let valQ := nativeGateFieldAt jQ' uQ' fQ
  let fieldQ := placedField tagQ fQ valQ (choiOutAddrQ jQ' valQ)
  let stride := Query.arithAt .add gridWidthQ (smallQuery 1)
  let payload := maskedUnaryBank k len stride (smallQuery 1) fieldQ
  have hcount : count.eval t 0 = D * m := by
    change srcD.eval t 0 * srcM.eval t 0 = _; rw [srcD_eval, srcM_eval]
  have hw : gridWidthQ.eval t 0 = W := gridWidthQ_eval q 0
  let addr (j : Fin (D + 1)) (r : ℕ) : ℕ := offChoiOut m D + (j.val * m + r)
  let emb (j : Fin (D + 1)) : Fin m ↪ Fin W :=
    ⟨fun r => choiOutWire m D j r, fun _ _ h => (choiOutWire_inj h).2⟩
  let codes : Fin (count.eval t 0) → List GateCode := fun idx =>
    let j : Fin D := ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (hcount ▸ idx.isLt)⟩
    let u := idx.val % m
    if hu : u < q[j.val].gates.length then
      let g := q[j.val].gates[u]
      if FlagEncoding.keep (fun _ => false) g then
        [(GateCode.encode g).mapWires (addr j.castSucc)]
      else []
    else []
  have hkeep (g : Gate (Fin m)) :
      FlagEncoding.keep (fun _ => false) g = decide (opcode (GateCode.encode g) ≠ 2) := by
    cases g <;> rfl
  have hser : (selectedGateRowSerializer count flag payload).output t =
      Input.ofList (putList putGate ((List.finRange (count.eval t 0)).flatMap codes)) := by
    apply selectedGateRowSerializer_output count flag payload t codes
    · intro idx
      have hfit : idx.val < (t.length + 2) ^ k := idx.isLt.trans (count.eval_lt t 0)
      have hjv : jQ.eval t idx.val = idx.val / m := by
        change s.eval t idx.val / srcM.eval t idx.val = _
        rw [positionQuery_eval k t idx.val hfit, srcM_eval]
      have huv : uQ.eval t idx.val = idx.val % m := by
        change s.eval t idx.val % srcM.eval t idx.val = _
        rw [positionQuery_eval k t idx.val hfit, srcM_eval]
      let j : Fin D := ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (hcount ▸ idx.isLt)⟩
      let jc : Fin (encode q).clocks.length := ⟨j.val, by simp [encode]; exact j.isLt⟩
      have hgc : (gateCountAt jQ).eval t idx.val = q[j.val].gates.length := by
        simpa [encode, t, jc] using gateCountAt_eval (encode q) jc jQ idx.val hjv
      have hltU : (lessQuery uQ (gateCountAt jQ)).eval t idx.val =
          (decide (idx.val % m < q[j.val].gates.length)).toNat := by
        rw [lessQuery_eval, huv, hgc]
      by_cases hu : idx.val % m < q[j.val].gates.length
      · have hjlt : idx.val / m < q.length := j.isLt
        have hu' : idx.val % m < q[idx.val / m].gates.length := hu
        let gu : Fin (encode q).clocks[jc.val].length := ⟨idx.val % m, by simpa [encode, jc] using hu⟩
        have htag : (gateAt 1 jQ uQ).eval t idx.val = opcode (GateCode.encode q[j.val].gates[idx.val % m]) := by
          simpa [encode, t, jc, gu] using (gateAt_eval (encode q) jc gu jQ uQ idx.val hjv huv).1
        have hneq : (notEqQuery (gateAt 1 jQ uQ) (smallQuery 2)).eval t idx.val =
            (decide (opcode (GateCode.encode q[j.val].gates[idx.val % m]) ≠ 2)).toNat := by
          rw [notEqQuery_eval, htag, smallQuery_eval]
        have hfl : flag.eval t idx.val = (decide (opcode (GateCode.encode q[j.val].gates[idx.val % m]) ≠ 2)).toNat := by
          change (lessQuery uQ (gateCountAt jQ)).eval t idx.val *
            (notEqQuery (gateAt 1 jQ uQ) (smallQuery 2)).eval t idx.val = _
          rw [hltU, hneq, decide_eq_true hu]; simp
        rw [hfl]
        by_cases hne2 : opcode (GateCode.encode q[j.val].gates[idx.val % m]) ≠ 2
        · have hne2' : opcode (GateCode.encode q[idx.val / m].gates[idx.val % m]) ≠ 2 := hne2
          simp [codes, hu', hkeep, hne2, hne2']
        · have hne2' : ¬ opcode (GateCode.encode q[idx.val / m].gates[idx.val % m]) ≠ 2 := hne2
          simp [codes, hu', hkeep, hne2, hne2']
      · have hjlt : idx.val / m < q.length := j.isLt
        have hu' : ¬ idx.val % m < q[idx.val / m].gates.length := hu
        have hfl : flag.eval t idx.val = 0 := by
          change (lessQuery uQ (gateCountAt jQ)).eval t idx.val * _ = _
          rw [hltU, decide_eq_false hu]; simp
        rw [hfl]
        simp [codes, hu']
    · intro idx; dsimp only [codes]; split_ifs <;> simp
    · intro idx hne
      have hfit : idx.val < (t.length + 2) ^ k := idx.isLt.trans (count.eval_lt t 0)
      let j : Fin D := ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (hcount ▸ idx.isLt)⟩
      let u := idx.val % m
      have hjlt : idx.val / m < q.length := j.isLt
      have hu : u < q[j.val].gates.length := by
        dsimp only [codes] at hne
        by_cases h1 : u < q[j.val].gates.length
        · exact h1
        · simp [u, j, h1] at hne
      have hu' : idx.val % m < q[idx.val / m].gates.length := hu
      have hk_true : FlagEncoding.keep (fun _ => false) q[j.val].gates[u] = true := by
        dsimp only [codes] at hne
        rw [dite_eq_left hu'] at hne
        cases hb : FlagEncoding.keep (fun _ => false) q[j.val].gates[u] with
        | false =>
          have hb' : FlagEncoding.keep (fun _ => false) q[idx.val / m].gates[idx.val % m] = false := hb
          simp [hb'] at hne
        | true => rfl
      have hjv : jQ.eval t idx.val = j.val := by
        change s.eval t idx.val / srcM.eval t idx.val = _
        rw [positionQuery_eval k t idx.val hfit, srcM_eval]
      have huv : uQ.eval t idx.val = u := by
        change s.eval t idx.val % srcM.eval t idx.val = _
        rw [positionQuery_eval k t idx.val hfit, srcM_eval]
      let jc : Fin (encode q).clocks.length := ⟨j.val, by simp [encode]; exact j.isLt⟩
      let gu : Fin (encode q).clocks[jc.val].length := ⟨u, by simpa [encode, jc] using hu⟩
      let rawG := GateCode.encode q[j.val].gates[u]
      have hrawEq : (encode q).clocks[jc.val][gu.val] = rawG := by simp [encode, rawG, jc, gu]
      have hlen : len.eval t idx.val = (nativeGateFields rawG).length := by
        simpa only [hrawEq] using nativeGateLengthAt_eval (encode q) jc gu jQ uQ idx.val hjv huv
      have hstride : stride.eval t idx.val = W + 1 := by
        change gridWidthQ.eval t idx.val + (smallQuery 1).eval t idx.val = _
        rw [gridWidthQ_eval, smallQuery_eval]
      have hfieldAt (fi : ℕ) (hfi : fi < (nativeGateFields rawG).length) :
          fieldQ.eval t (addressOf t len.outputDegree idx.val fi) =
            (nativeGateFields (rawG.mapWires (addr j.castSucc)))[fi]'(by
              rw [nodeGateFields_length_map]; exact hfi) := by
        have hfiCap : fi < (t.length + 2) ^ len.outputDegree := hfi.trans (hlen ▸ len.eval_lt t idx.val)
        obtain ⟨hreq, hoff⟩ := packedSplit_eval k len.outputDegree t idx.val fi hfit hfiCap
        let a := addressOf t len.outputDegree idx.val fi
        have hj' : jQ'.eval t a = j.val := by
          change req.eval t a / srcM.eval t a = _; rw [hreq, srcM_eval]
        have hu' : uQ'.eval t a = u := by
          change req.eval t a % srcM.eval t a = _; rw [hreq, srcM_eval]
        have htag' : tagQ.eval t a = opcode rawG := by
          simpa only [hrawEq] using (gateAt_eval (encode q) jc gu jQ' uQ' a hj' hu').1
        have hval' : valQ.eval t a = (nativeGateFields rawG)[fi] := by
          simpa only [hrawEq] using nativeGateFieldAt_eval (encode q) jc gu jQ' uQ' fQ a hj' hu'
            ⟨fi, hrawEq.symm ▸ hfi⟩ hoff
        have hchoi' : (choiOutAddrQ jQ' valQ).eval t a = addr j.castSucc (nativeGateFields rawG)[fi] := by
          change (srcM.eval t a + blockSizeQ.eval t a) + (jQ'.eval t a * srcM.eval t a + valQ.eval t a) = _
          rw [srcM_eval, blockSizeQ_eval, hj', hval']; rfl
        rw [show fieldQ.eval t a = _ from placedField_eval tagQ fQ valQ (choiOutAddrQ jQ' valQ) t a,
          htag', hoff, hval', hchoi', nodeGateFields_map rawG (addr j.castSucc) fi hfi]
      rw [maskedUnaryBank_output k len stride (smallQuery 1) fieldQ t idx.val hfit
        (by rw [hstride]; omega) (fun fi hfi _ => by
          rw [hlen] at hfi; rw [hfieldAt fi hfi, hstride]
          exact nativeGateFields_lt_gridWidth_succ hm j.castSucc q[j.val].gates[u] _ (List.getElem_mem _))]
      dsimp only [codes]; rw [dite_eq_left hu, ite_eq_left hk_true]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, smallQuery_eval,
        Nat.zero_lt_one, ite_true]
      rw [hlen, ← nativeGateFields_bytes]
      congr 1
      have hlenMap : (nativeGateFields (rawG.mapWires (addr j.castSucc))).length =
          (nativeGateFields rawG).length := nodeGateFields_length_map rawG (addr j.castSucc)
      conv_rhs => rw [← List.ofFn_getElem (xs := nativeGateFields (rawG.mapWires (addr j.castSucc))),
        List.ofFn_eq_map, List.flatMap_map]
      rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
      rw [← hlenMap]
      apply List.flatMap_congr; intro i _
      exact congrArg putNat (hfieldAt i.val (hlenMap ▸ i.isLt))
  -- Now prove the emitted GateCode list decodes directly to `target`!
  have hdec : decodeClock W ((List.finRange (count.eval t 0)).flatMap codes) = some target := by
    have htarget : target.gates =
        (List.finRange D).flatMap fun j =>
          ((FlagEncoding.selected (fun _ => false) q[j.val]).gates).map (Gate.rename (emb j.castSucc)) := by
      have hprep : gridPrepProg q =
          (coreChoiPrepProg q).map (Layer.rename (coreToGrid q)) ++
          (coreGadgetPrepProg q).map (Layer.rename (coreToGrid q)) ++
          (coreWriteHProg q).map (Layer.rename (coreToGrid q)) := by
        simp [gridPrepProg, corePrepProg]
      have hlen1 : ((coreChoiPrepProg q).map (Layer.rename (coreToGrid q))).length = 3 := by
        simp [coreChoiPrepProg]
      have ht2 : target = ((coreChoiPrepProg q).map (Layer.rename (coreToGrid q)))[2] := by
        dsimp only [target]
        simp only [hprep, List.append_assoc]
        rw [List.getElem_append_left (by omega : 2 < ((coreChoiPrepProg q).map (Layer.rename (coreToGrid q))).length)]
      rw [ht2]
      simp only [coreChoiPrepProg, List.map_map, List.getElem_map, List.getElem_finRange,
        Function.comp_apply, Layer.rename, familyLayer, List.map_flatMap, directChoiProg,
        Fin.val_cast, List.getD_cons_succ, List.getD_cons_zero]
      have hsplit : (List.finRange ((ofOrdinary q).tDepth + 1)) =
          ((List.finRange D).map fun j : Fin D =>
            (⟨j.val, by have := ofOrdinary_tDepth q; omega⟩ : Fin ((ofOrdinary q).tDepth + 1))) ++
          [Fin.last _] := by
        have hd : (ofOrdinary q).tDepth = D := ofOrdinary_tDepth q
        apply List.ext_getElem
        · simp [hd]
        · intro i hi₁ hi₂
          simp only [List.length_finRange] at hi₁
          by_cases hilt : i < D
          · rw [List.getElem_append_left (by simpa using hilt), List.getElem_map,
              List.getElem_finRange, List.getElem_finRange]
            exact Fin.ext rfl
          · have hiD : i = D := by omega
            subst hiD
            rw [List.getElem_append_right (by simp), List.getElem_finRange]
            simp [Fin.last, hd]
      rw [hsplit, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlast : (stageCliffordLayer q ((Fin.last (ofOrdinary q).tDepth).cast
          (congrArg (· + 1) (ofOrdinary_tDepth q)))).gates = [] := by
        simp [stageCliffordLayer, Fin.last, ofOrdinary_tDepth, idle]
      simp only [hlast, List.map_nil, List.append_nil]
      apply List.flatMap_congr; intro j _
      have hjlt : j.val < q.length := j.isLt
      simp only [stageCliffordLayer, Fin.val_cast, hjlt, dite_true]
      apply List.map_congr_left; intro g _
      simp only [Function.comp_apply]
      rw [Manuscript.Pair.gate_rename_rename, Manuscript.Pair.gate_rename_rename]
      rfl
    have hmapM : ((List.finRange (count.eval t 0)).flatMap codes).mapM (GateCode.decode W) =
        some target.gates := by
      have hflat : (List.finRange (count.eval t 0)).flatMap codes =
          (List.finRange D).flatMap fun j =>
            ((FlagEncoding.selected (fun _ => false) q[j.val]).gates).map fun g =>
              (GateCode.encode g).mapWires (addr j.castSucc) := by
        have hblocks : List.finRange (count.eval t 0) =
            (List.finRange D).flatMap fun j =>
              (List.finRange m).map fun u =>
                (⟨j.val * m + u.val, by
                  rw [hcount]
                  have : j.val * m + u.val < (j.val + 1) * m := by rw [Nat.succ_mul]; omega
                  exact this.trans_le (Nat.mul_le_mul_right m j.isLt)⟩ : Fin (count.eval t 0)) := by
          apply List.ext_getElem
          · simp [List.length_flatMap, hcount]
          · intro idx h1 h2
            rw [List.getElem_finRange]
            have hidx : idx < D * m := hcount ▸ (by simpa using h1)
            have hdiv : idx / m < D := (Nat.div_lt_iff_lt_mul hm).mpr hidx
            have hmod : idx % m < m := Nat.mod_lt idx hm
            have hrec : idx = (idx / m) * m + idx % m := by
              rw [Nat.mul_comm, Nat.div_add_mod]
            -- Use List.flatMap index lemma
            have hgetFlat : ∀ (k : ℕ) (f : Fin k → Fin m → Fin (count.eval t 0)) (idx : ℕ)
                (hidx' : idx < k * m),
                ((List.finRange k).flatMap fun a => (List.finRange m).map (f a))[idx]'(by
                  simpa [List.length_flatMap] using hidx') =
                f ⟨idx / m, (Nat.div_lt_iff_lt_mul hm).mpr hidx'⟩ ⟨idx % m, Nat.mod_lt idx hm⟩ := by
              intro k
              induction k with
              | zero => intro _ _ h0; simp at h0
              | succ k ih =>
                intro f idx' hidx'
                have hsp : ((List.finRange (k + 1)).flatMap fun a => (List.finRange m).map (f a)) =
                    ((List.finRange k).flatMap fun a => (List.finRange m).map (f a.castSucc)) ++
                    (List.finRange m).map (f (Fin.last k)) := by
                  rw [List.finRange_succ_last (n := k), List.flatMap_append, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil, List.flatMap_map]
                simp only [hsp]
                by_cases hlt : idx' < k * m
                · rw [List.getElem_append_left (by simpa [List.length_flatMap] using hlt)]
                  have := ih (fun a u => f a.castSucc u) idx' hlt
                  simpa using this
                · rw [List.getElem_append_right (by simpa [List.length_flatMap] using (Nat.le_of_not_lt hlt))]
                  have hsub : idx' - k * m < m := by rw [Nat.succ_mul] at hidx'; omega
                  simp only [List.length_flatMap, List.length_map, List.length_finRange,
                    List.getElem_map, List.getElem_finRange]
                  have hdq : idx' / m = k := by
                    have : idx' = m * k + (idx' - k * m) := by rw [Nat.mul_comm]; omega
                    rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt hsub, Nat.add_zero]
                  have hmq : idx' % m = idx' - k * m := by
                    have hde : idx' = m * k + (idx' - k * m) := by rw [Nat.mul_comm]; omega
                    conv_lhs => rw [hde]
                    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
                  congr 1 <;> exact Fin.ext (by simp [Fin.last, hdq, hmq])
            rw [hgetFlat D _ idx hidx]
            exact Fin.ext (by simpa using hrec)
        rw [hblocks, List.flatMap_assoc]
        apply List.flatMap_congr; intro j _
        rw [List.flatMap_map]
        have hstep (u : Fin m) :
            codes ⟨j.val * m + u.val, by
              rw [hcount]
              have : j.val * m + u.val < (j.val + 1) * m := by rw [Nat.succ_mul]; omega
              exact this.trans_le (Nat.mul_le_mul_right m j.isLt)⟩ =
              if hu : u.val < q[j.val].gates.length then
                if FlagEncoding.keep (fun _ => false) q[j.val].gates[u.val] then
                  [(GateCode.encode q[j.val].gates[u.val]).mapWires (addr j.castSucc)]
                else []
              else [] := by
          have hd : (j.val * m + u.val) / m = j.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt u.isLt, Nat.zero_add]
          have hmod : (j.val * m + u.val) % m = u.val := by
            rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
          dsimp only [codes]
          simp only [hd, hmod]
        simp_rw [hstep]
        have hlen_le : q[j.val].gates.length ≤ m := layer_gates_length_le q[j.val]
        have hsplitM : List.finRange m =
            (List.finRange q[j.val].gates.length).map (Fin.castLE hlen_le) ++
            (List.finRange (m - q[j.val].gates.length)).map fun x =>
              ⟨q[j.val].gates.length + x.val, by have := x.isLt; omega⟩ := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            rw [List.getElem_finRange]
            by_cases hlt : idx < q[j.val].gates.length
            · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map, List.getElem_finRange]; rfl
            · rw [List.getElem_append_right (by simpa using (Nat.le_of_not_lt hlt)), List.getElem_map,
                List.getElem_finRange]
              exact Fin.ext (by simp; omega)
        rw [hsplitM, List.flatMap_append, List.flatMap_map, List.flatMap_map]
        have htail : ((List.finRange (m - q[j.val].gates.length)).flatMap fun x =>
            if hu : q[j.val].gates.length + x.val < q[j.val].gates.length then
              if FlagEncoding.keep (fun _ => false) q[j.val].gates[q[j.val].gates.length + x.val] then
                [(GateCode.encode q[j.val].gates[q[j.val].gates.length + x.val]).mapWires (addr j.castSucc)]
              else []
            else []) = [] :=
          List.flatMap_eq_nil_iff.mpr fun x _ => dite_eq_right (by omega)
        simp only [Fin.val_castLE, htail, List.append_nil]
        have hfilt : ∀ (gs : List (Gate (Fin m))),
            ((List.finRange gs.length).flatMap fun u =>
              if FlagEncoding.keep (fun _ => false) gs[u.val] then
                [(GateCode.encode gs[u.val]).mapWires (addr j.castSucc)]
              else []) =
            (gs.filter (FlagEncoding.keep (fun _ => false))).map fun g =>
              (GateCode.encode g).mapWires (addr j.castSucc) := by
          intro gs
          induction gs with
          | nil => rfl
          | cons g rest ih =>
            simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
              List.filter_cons, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
              List.getElem_cons_succ]
            cases hk : FlagEncoding.keep (fun _ => false) g <;> simp [ih]
        have hhead := hfilt q[j.val].gates
        change _ = (q[j.val].gates.filter (FlagEncoding.keep (fun _ => false))).map _
        rw [← hhead]
        exact List.flatMap_congr fun u _ => dite_eq_left u.isLt
      rw [hflat, htarget]
      have hmapM_flatMap : ∀ {A B C : Type} (ls : List A) (f : A → List B) (g : A → List C)
          (dec : B → Option C),
          (∀ a ∈ ls, (f a).mapM dec = some (g a)) →
          (ls.flatMap f).mapM dec = some (ls.flatMap g) := by
        intro A B C ls f g dec h
        induction ls with
        | nil => rfl
        | cons a ls ih =>
          rw [List.flatMap_cons, List.flatMap_cons, List.mapM_append,
            h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
          rfl
      apply hmapM_flatMap
      intro j _
      have hmapM_map : ∀ (gs : List (Gate (Fin m))),
          (gs.map fun g => (GateCode.encode g).mapWires (addr j.castSucc)).mapM (GateCode.decode W) =
          some (gs.map (Gate.rename (emb j.castSucc))) := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g rest ih =>
          rw [List.map_cons, List.map_cons, List.mapM_cons,
            gateCode_decode_rename (emb j.castSucc) (addr j.castSucc) (fun _ => rfl) g, ih]
          rfl
      exact hmapM_map _
    unfold decodeClock
    rw [hmapM]
    exact dite_eq_left target.disjoint
  exact ⟨target, singleClockProgram_read gridWidthQ _ t _ target hw hser hdec, rfl, fun _ => rfl⟩

/-! ## Helper index permutations for block `(j, r)`, `T`-sites, and `(j, i)` -/

private def stageOfBlock {m D : ℕ} (hm : 0 < m) (s : Fin (blockSize m D)) : Fin (D + 1) :=
  ⟨s.val / m, (Nat.div_lt_iff_lt_mul hm).mpr s.isLt⟩

private def qubitOfBlock {m D : ℕ} (hm : 0 < m) (s : Fin (blockSize m D)) : Fin m :=
  ⟨s.val % m, Nat.mod_lt s.val hm⟩

private theorem block_finRange_perm {m D : ℕ} (hm : 0 < m) {α : Type}
    (f : Fin (D + 1) → Fin m → α) :
    ((List.finRange (blockSize m D)).map fun s => f (stageOfBlock hm s) (qubitOfBlock hm s)).Perm
      ((List.finRange (D + 1)).flatMap fun j => (List.finRange m).map fun r => f j r) := by
  let e : Fin (D + 1) × Fin m ≃ Fin (blockSize m D) := finProdFinEquiv
  have h1 : (List.finRange (blockSize m D)).Perm
      ((List.finRange (D + 1)).flatMap fun j => (List.finRange m).map fun r => e (j, r)) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _)]
    · intro s
      simp only [List.mem_finRange, List.mem_flatMap, List.mem_map, true_and, true_iff]
      exact ⟨(e.symm s).1, (e.symm s).2, e.apply_symm_apply s⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => (List.nodup_finRange m).map fun _ _ h => (Prod.mk.inj (e.injective h)).2, ?_⟩
      exact (List.nodup_finRange (D + 1)).pairwise_of_forall_ne fun j₁ _ j₂ _ hne => by
        intro a ha hb
        obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨r₂, _, eq⟩ := List.mem_map.mp hb
        exact hne (Prod.mk.inj (e.injective eq)).1.symm
  have h2 := h1.map (fun s => f (stageOfBlock hm s) (qubitOfBlock hm s))
  rw [List.map_flatMap] at h2
  refine h2.trans (List.Perm.of_eq ?_)
  apply List.flatMap_congr; intro j _
  rw [List.map_map]
  apply List.map_congr_left; intro r _
  have hev : (e (j, r)).val = j.val * m + r.val := by
    change r.val + m * j.val = j.val * m + r.val
    rw [Nat.add_comm, Nat.mul_comm]
  have hdiv : (e (j, r)).val / m = j.val := by
    rw [hev, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (e (j, r)).val % m = r.val := by
    rw [hev, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  simp only [Function.comp_apply]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

private theorem tSite_flatMap_perm {m : ℕ} (q : Program (Fin m)) (hm : 0 < m)
    {α : Type} (F : Fin (q.length + 1) → Fin m → List α) :
    ((List.finRange (blockSize m q.length)).flatMap fun s =>
        if isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s) then
          F (stageOfBlock hm s) (qubitOfBlock hm s)
        else []).Perm
      ((Finset.univ.toList : List (ofOrdinary q).TSite).flatMap fun g =>
        F (stageOfSite q g.1) g.2.1) := by
  let D := q.length
  let toBlock (g : (ofOrdinary q).TSite) : Fin (blockSize m D) :=
    ⟨g.1.val * m + g.2.1.val, stageQubit_lt (stageOfSite q g.1) g.2.1⟩
  have htoInj : Function.Injective toBlock := by
    rintro ⟨j₁, r₁, hr₁⟩ ⟨j₂, r₂, hr₂⟩ h
    have hval := congrArg Fin.val h
    dsimp only [toBlock] at hval
    have h1 : (j₁.val * m + r₁.val) / m = j₁.val := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r₁.isLt, Nat.zero_add]
    have h2 : (j₂.val * m + r₂.val) / m = j₂.val := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r₂.isLt, Nat.zero_add]
    have hj : j₁ = j₂ := Fin.ext (by rw [← h1, ← h2, hval])
    subst hj
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr; rfl
  have hmem (s : Fin (blockSize m D)) :
      isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s) = true ↔
        s ∈ (Finset.univ.toList : List (ofOrdinary q).TSite).map toBlock := by
    rw [isTSiteBit_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨hlt, hrot⟩
      have hjS : (stageOfBlock hm s).val < (ofOrdinary q).tDepth := by
        rw [ofOrdinary_tDepth]; exact hlt
      have hne : ((ofOrdinary q).stage ⟨(stageOfBlock hm s).val, hjS⟩).rot (qubitOfBlock hm s) ≠ .identity := by
        simp [Source.stage, ofOrdinary, ordinaryStage, hrot]
      refine ⟨⟨⟨(stageOfBlock hm s).val, hjS⟩, ⟨qubitOfBlock hm s, hne⟩⟩,
        Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      apply Fin.ext
      change (s.val / m) * m + s.val % m = s.val
      rw [Nat.mul_comm, Nat.div_add_mod]
    · rintro ⟨g, _, rfl⟩
      have hd : (g.1.val * m + g.2.1.val) / m = g.1.val := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt g.2.1.isLt, Nat.zero_add]
      have hmo : (g.1.val * m + g.2.1.val) % m = g.2.1.val := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.2.1.isLt]
      have hlt : g.1.val < D := by have h1 := g.1.isLt; have h2 := ofOrdinary_tDepth q; omega
      have hst : (stageOfBlock hm (toBlock g)).val = g.1.val := hd
      have hqb : qubitOfBlock hm (toBlock g) = g.2.1 := Fin.ext hmo
      refine ⟨hst ▸ hlt, ?_⟩
      have hT : (Seed.ofPhysical q[g.1.val]).rotation g.2.1 = .T := by
        have hrot := ofOrdinary_siteRotation q g
        simpa only [Relay.siteRotation, Source.stage, ofOrdinary, ordinaryStage,
          List.get_eq_getElem, List.getElem_map] using hrot
      simpa only [hst, hqb] using hT
  have hfiltPerm : ((List.finRange (blockSize m D)).filter fun s =>
      isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s)).Perm
      ((Finset.univ.toList : List (ofOrdinary q).TSite).map toBlock) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((Finset.nodup_toList _).map htoInj)]
    intro s
    simp only [List.mem_filter, List.mem_finRange, true_and]
    exact hmem s
  have hlhs : ((List.finRange (blockSize m D)).flatMap fun s =>
      if isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s) then
        F (stageOfBlock hm s) (qubitOfBlock hm s)
      else []) =
      ((List.finRange (blockSize m D)).filter fun s =>
        isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s)).flatMap fun s =>
          F (stageOfBlock hm s) (qubitOfBlock hm s) := by
    generalize (List.finRange (blockSize m D)) = ls
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      rw [List.flatMap_cons, List.filter_cons]
      cases hb : isTSiteBit q (stageOfBlock hm a) (qubitOfBlock hm a) <;> simp [ih]
  rw [hlhs]
  have hpermF : (((List.finRange (blockSize m D)).filter fun s =>
      isTSiteBit q (stageOfBlock hm s) (qubitOfBlock hm s)).flatMap
      (fun s => F (stageOfBlock hm s) (qubitOfBlock hm s))).Perm
      ((((Finset.univ.toList : List (ofOrdinary q).TSite).map toBlock)).flatMap
        (fun s => F (stageOfBlock hm s) (qubitOfBlock hm s))) :=
    hfiltPerm.flatMap (fun _ _ => List.Perm.refl _)
  rw [List.flatMap_map] at hpermF
  refine hpermF.trans (List.Perm.of_eq ?_)
  apply List.flatMap_congr; intro g _
  have hd : (g.1.val * m + g.2.1.val) / m = g.1.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt g.2.1.isLt, Nat.zero_add]
  have hmo : (g.1.val * m + g.2.1.val) % m = g.2.1.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.2.1.isLt]
  have hsEq : stageOfBlock hm (toBlock g) = stageOfSite q g.1 := Fin.ext hd
  have hqEq : qubitOfBlock hm (toBlock g) = g.2.1 := Fin.ext hmo
  simp only [hsEq, hqEq]

private theorem coreToGrid_coreGadgetEmb_some {m : ℕ} (q : Program (Fin m))
    (g : (ofOrdinary q).TSite) (col : Fin 5) (J : Rail) :
    coreToGrid q (coreGadgetEmb q g (some (col, J))) =
      gadgetWire m q.length (stageOfSite q g.1) g.2.1 col (railBit J) := by
  dsimp only [coreGadgetEmb, Function.Embedding.coeFn_mk]
  split_ifs with h4
  · rfl
  · have hc4 : col = 4 := Fin.ext (by have := col.isLt; omega)
    subst hc4; rfl

/-! ## Complete 35-clock preparation transducer `nativeSeedPrepEmit` -/

/-- Clocks 0..2: Choi Bell pairs and arbitrary-fanout Clifford gates on `choiOut`. -/
@[no_expose] def emitChoiPrepProg : Transducer :=
  let k := blockSizeQ.outputDegree
  let s := positionQuery k
  let j := Query.arithAt .div s srcM
  let r := Query.arithAt .mod s srcM
  let c0 := emitOneQubitClock gridWidthQ ⟨0, by decide⟩ blockSizeQ (smallQuery 1) (choiInAddrQ j r)
  let c1 := emitCnotClock gridWidthQ blockSizeQ (smallQuery 1) (choiInAddrQ j r) (choiOutAddrQ j r)
  serialGen c0 (serialGen c1 emitChoiCliffordClock)

/-- Clock 6: `H` on gadget columns `1..4`, both rails `A, B`, for every `T` site. -/
@[no_expose] def emitGadgetHColsClock : Transducer :=
  let count := Query.arithAt .mul blockSizeQ (smallQuery 8)
  let k := count.outputDegree
  let s := positionQuery k
  let slot := Query.arithAt .div s (smallQuery 8)
  let rem := Query.arithAt .mod s (smallQuery 8)
  let j := Query.arithAt .div slot srcM
  let r := Query.arithAt .mod slot srcM
  let col := Query.arithAt .add (smallQuery 1) (Query.arithAt .div rem (smallQuery 2))
  let rail := Query.arithAt .mod rem (smallQuery 2)
  emitOneQubitClock gridWidthQ ⟨0, by decide⟩ count (isTSiteQ j r) (gadgetAddrQ j r col rail)

/-- Clocks 3..33: complete 31-clock `gadgetPrep .T` across all `T` sites in parallel. -/
@[no_expose] def emitGadgetPrepProg : Transducer :=
  let k := blockSizeQ.outputDegree
  let s := positionQuery k
  let j := Query.arithAt .div s srcM
  let r := Query.arithAt .mod s srcM
  let flag := isTSiteQ j r
  let c0 := emitOneQubitClock gridWidthQ ⟨0, by decide⟩ blockSizeQ flag (tInAddrQ j r)
  let c1 := emitCnotClock gridWidthQ blockSizeQ flag (tInAddrQ j r)
    (gadgetAddrQ j r (smallQuery 0) (smallQuery 0))
  let c2 := emitOneQubitClock gridWidthQ ⟨2, by decide⟩ blockSizeQ flag
    (gadgetAddrQ j r (smallQuery 0) (smallQuery 0))
  let c3 := emitGadgetHColsClock
  let sB2 := emitOneQubitClock gridWidthQ ⟨1, by decide⟩ blockSizeQ flag
    (gadgetAddrQ j r (smallQuery 2) (smallQuery 1))
  let cz (col rail : ℕ) :=
    emitCzProgram gridWidthQ blockSizeQ flag
      (gadgetAddrQ j r (smallQuery col) (smallQuery rail))
      (gadgetAddrQ j r (smallQuery (col + 1)) (smallQuery rail))
  serialGen c0 (serialGen c1 (serialGen c2 (serialGen c3
    (serialGen sB2 (serialGen sB2 (serialGen sB2
      (serialGen (cz 0 0) (serialGen (cz 0 1)
        (serialGen (cz 1 0) (serialGen (cz 1 1)
          (serialGen (cz 2 0) (serialGen (cz 2 1)
            (serialGen (cz 3 0) (cz 3 1))))))))))))))

/-- Clock 34: `H` on every label target wire `write (j, i)`. -/
@[no_expose] def emitWriteHClock : Transducer :=
  let count := Query.arithAt .mul (smallQuery 2) blockSizeQ
  let k := count.outputDegree
  let s := positionQuery k
  let twoM := Query.arithAt .mul (smallQuery 2) srcM
  let j := Query.arithAt .div s twoM
  let c := Query.arithAt .mod s twoM
  emitOneQubitClock gridWidthQ ⟨0, by decide⟩ count (smallQuery 1) (writeAddrQ j c)

/-- Complete 35-clock uniform grid preparation transducer (`gridPrepProg`). -/
@[no_expose] def nativeSeedPrepEmit : Transducer :=
  serialGen emitChoiPrepProg (serialGen emitGadgetPrepProg emitWriteHClock)

/-! ## Correctness of `nativeSeedPrepEmit` -/

private theorem emitChoiPrepProg_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    let target := (coreChoiPrepProg q).map (Layer.rename (coreToGrid q))
    ∃ P : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (emitChoiPrepProg.output t).toList = some ⟨gridWidth m q.length, P⟩ ∧
      depth P = 3 ∧ ∀ ψ, run P ψ = run target ψ := by
  intro t target
  let D := q.length
  let N := blockSize m D
  let W := gridWidth m D
  have hlen : target.length = 3 := by simp [target, coreChoiPrepProg]
  have htarget_eq : target = [target[0], target[1], target[2]] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  have hN : blockSizeQ.eval t 0 = N := blockSizeQ_eval q 0
  have hW : gridWidthQ.eval t 0 = W := gridWidthQ_eval q 0
  let k := blockSizeQ.outputDegree
  let s := positionQuery k
  let jQ := Query.arithAt .div s srcM
  let rQ := Query.arithAt .mod s srcM
  have hjs (i : Fin N) : jQ.eval t i.val = (stageOfBlock hm i).val := by
    have hfit : i.val < (t.length + 2) ^ k := by
      have hi := i.isLt; have hc := blockSizeQ.eval_lt t 0; rw [hN] at hc; exact hi.trans hc
    change s.eval t i.val / srcM.eval t i.val = _
    rw [positionQuery_eval k t i.val hfit, srcM_eval]; rfl
  have hrs (i : Fin N) : rQ.eval t i.val = (qubitOfBlock hm i).val := by
    have hfit : i.val < (t.length + 2) ^ k := by
      have hi := i.isLt; have hc := blockSizeQ.eval_lt t 0; rw [hN] at hc; exact hi.trans hc
    change s.eval t i.val % srcM.eval t i.val = _
    rw [positionQuery_eval k t i.val hfit, srcM_eval]; rfl
  have hfinD : (List.finRange ((ofOrdinary q).tDepth + 1)).map
      (fun j => j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) = List.finRange (D + 1) := by
    apply List.ext_getElem
    · simp [ofOrdinary_tDepth, D]
    · intro i _ _
      rw [List.getElem_map, List.getElem_finRange, List.getElem_finRange]; rfl
  have hc0 : ∃ l0', CircuitCode.read ((emitOneQubitClock gridWidthQ ⟨0, by decide⟩ blockSizeQ
      (smallQuery 1) (choiInAddrQ jQ rQ)).output t).toList = some ⟨W, [l0']⟩ ∧
      depth [l0'] = 1 ∧ ∀ ψ, run [l0'] ψ = run [target[0]] ψ := by
    apply emitOneQubitClock_read gridWidthQ ⟨0, by decide⟩ blockSizeQ (smallQuery 1)
      (choiInAddrQ jQ rQ) t target[0] (fun _ => true)
      (fun i => choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
      hW hN (fun _ => smallQuery_eval _ _ _)
      (fun i _ => choiInAddrQ_eval q jQ rQ i.val (stageOfBlock hm i) (qubitOfBlock hm i) (hjs i) (hrs i))
    have h0 : target[0].gates = (List.finRange (D + 1)).flatMap fun j =>
        (List.finRange m).map fun r => Gate.H (choiInWire m D j r) := by
      simp only [target, coreChoiPrepProg, List.map_map, List.getElem_map, List.getElem_finRange,
        Function.comp_apply, Layer.rename, familyLayer, List.map_flatMap, directChoiProg]
      rw [← hfinD, List.flatMap_map]
      apply List.flatMap_congr; intro j _
      simp only [Fin.val_cast, List.getD_cons_zero, List.map_map]
      apply List.map_congr_left; intro r _; rfl
    rw [h0]
    have hmap : ((List.finRange N).flatMap fun i =>
        if true then [oneQubitGate ⟨0, by decide⟩ (choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))] else []) =
        (List.finRange N).map fun i => Gate.H (choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i)) := by
      simp only [ite_true, oneQubitGate]
      exact flatMap_singleton_eq_map _ _
    rw [hmap]
    exact block_finRange_perm hm (fun j r => Gate.H (choiInWire m D j r))
  have hc1 : ∃ l1', CircuitCode.read ((emitCnotClock gridWidthQ blockSizeQ (smallQuery 1)
      (choiInAddrQ jQ rQ) (choiOutAddrQ jQ rQ)).output t).toList = some ⟨W, [l1']⟩ ∧
      depth [l1'] = 1 ∧ ∀ ψ, run [l1'] ψ = run [target[1]] ψ := by
    have hne : ∀ i : Fin N, true = true →
        choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i) ≠
          choiOutWire m D (stageOfBlock hm i) (qubitOfBlock hm i) := fun i _ h => by
      have hv := congrArg Fin.val h
      simp only [choiInWire, choiOutWire, offChoiIn, offChoiOut] at hv
      have hpos : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm
      omega
    apply emitCnotClock_read gridWidthQ blockSizeQ (smallQuery 1) (choiInAddrQ jQ rQ)
      (choiOutAddrQ jQ rQ) t target[1] (fun _ => true)
      (fun i => choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
      (fun i => choiOutWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
      hne hW hN (fun _ => smallQuery_eval _ _ _)
      (fun i _ => choiInAddrQ_eval q jQ rQ i.val _ _ (hjs i) (hrs i))
      (fun i _ => choiOutAddrQ_eval q jQ rQ i.val _ _ (hjs i) (hrs i))
    have h1 : target[1].gates = (List.finRange (D + 1)).flatMap fun j =>
        (List.finRange m).map fun r => Gate.cnot (choiInWire m D j r) (choiOutWire m D j r) (by
          intro h; have hv := congrArg Fin.val h
          simp only [choiInWire, choiOutWire, offChoiIn, offChoiOut] at hv
          have : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm; omega) := by
      simp only [target, coreChoiPrepProg, List.map_map, List.getElem_map, List.getElem_finRange,
        Function.comp_apply, Layer.rename, familyLayer, List.map_flatMap, directChoiProg]
      rw [← hfinD, List.flatMap_map]
      apply List.flatMap_congr; intro j _
      simp only [Fin.val_cast, List.getD_cons_succ, List.getD_cons_zero, List.map_map]
      apply List.map_congr_left; intro r _; rfl
    rw [h1]
    have hmap : ((List.finRange N).flatMap fun i =>
        if h : true = true then [Gate.cnot (choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
          (choiOutWire m D (stageOfBlock hm i) (qubitOfBlock hm i)) (hne i h)] else []) =
        (List.finRange N).map fun i => Gate.cnot (choiInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
          (choiOutWire m D (stageOfBlock hm i) (qubitOfBlock hm i)) (hne i rfl) := by
      simp only [dite_true]
      exact flatMap_singleton_eq_map _ _
    rw [hmap]
    exact block_finRange_perm hm (fun j r => Gate.cnot (choiInWire m D j r) (choiOutWire m D j r) (by
      intro h; have hv := congrArg Fin.val h
      simp only [choiInWire, choiOutWire, offChoiIn, offChoiOut] at hv
      have : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm; omega))
  have hc2 : ∃ l2', CircuitCode.read (emitChoiCliffordClock.output t).toList = some ⟨W, [l2']⟩ ∧
      depth [l2'] = 1 ∧ ∀ ψ, run [l2'] ψ = run [target[2]] ψ := by
    have ht2 : target[2] = (gridPrepProg q)[2]'(by rw [show (gridPrepProg q).length = 35 from gridPrepProg_depth q]; decide) := by
      have hprep : gridPrepProg q = target ++
          ((coreGadgetPrepProg q).map (Layer.rename (coreToGrid q)) ++
           (coreWriteHProg q).map (Layer.rename (coreToGrid q))) := by
        simp [gridPrepProg, corePrepProg, target]
      simp only [hprep]
      rw [List.getElem_append_left (by omega)]
    rw [ht2]
    exact emitChoiCliffordClock_read q hm
  have h12 := serialGen_equiv_read _ _ t [target[1]] [target[2]]
    (by obtain ⟨l, h1, h2, h3⟩ := hc1; exact ⟨[l], h1, h2, h3⟩)
    (by obtain ⟨l, h1, h2, h3⟩ := hc2; exact ⟨[l], h1, h2, h3⟩)
  obtain ⟨P, hr, hd, ha⟩ := serialGen_equiv_read _ _ t [target[0]] [target[1], target[2]]
    (by obtain ⟨l, h1, h2, h3⟩ := hc0; exact ⟨[l], h1, h2, h3⟩) h12
  exact ⟨P, hr, by simpa [depth] using hd, fun ψ => by rw [htarget_eq]; exact ha ψ⟩

private theorem gadgetPrep_clock0 : ((Relay.gadgetPrep .T).getD 0 idle).gates = [Gate.H none] := rfl
private theorem gadgetPrep_clock1 :
    ((Relay.gadgetPrep .T).getD 1 idle).gates = [Gate.cnot none (some (0, .A)) (by decide)] := rfl
private theorem gadgetPrep_clock2 : ((Relay.gadgetPrep .T).getD 2 idle).gates = [Gate.T (some (0, .A))] := rfl
private theorem gadgetPrep_clock3_perm :
    (((Relay.gadgetPrep .T).getD 3 idle).gates).Perm
      ((List.finRange 8).map fun idx =>
        Gate.H (some (⟨1 + idx.val / 2, by omega⟩, if idx.val % 2 = 0 then .A else .B))) := by
  let rhsW : Fin 8 → Relay.GW := fun idx =>
    some (⟨1 + idx.val / 2, by omega⟩, if idx.val % 2 = 0 then .A else .B)
  have hrhsInj : Function.Injective rhsW := by
    intro a b h
    have h1 := Prod.mk.inj (Option.some.inj h)
    have h2 := congrArg Fin.val h1.1
    dsimp only at h2
    have h3 := h1.2
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · exact Fin.ext (by omega)
    · simp [ha, hb] at h3
    · simp [ha, hb] at h3
    · exact Fin.ext (by omega)
  have hcolEq : TGadget.colWires Relay.gv [1, 2, 3, 4] = (List.finRange 8).map rhsW := rfl
  have hpermW :
      (Finset.univ.filter fun w : Relay.GW => decide (w ∈ TGadget.colWires Relay.gv [1, 2, 3, 4])).toList.Perm
        ((List.finRange 8).map rhsW) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((List.nodup_finRange 8).map hrhsInj)]
    intro w
    simp [hcolEq]
  have hpermG := hpermW.map Gate.H
  rw [List.map_map] at hpermG
  exact hpermG
private theorem gadgetPrep_clock4 : ((Relay.gadgetPrep .T).getD 4 idle).gates = [Gate.S (some (2, .B))] := rfl
private theorem gadgetPrep_clock5 : ((Relay.gadgetPrep .T).getD 5 idle).gates = [Gate.S (some (2, .B))] := rfl
private theorem gadgetPrep_clock6 : ((Relay.gadgetPrep .T).getD 6 idle).gates = [Gate.S (some (2, .B))] := rfl
private theorem gadgetPrep_clock_cz0 (col : Fin 4) (rail : Rail) :
    ((Relay.gadgetPrep .T).getD (7 + 3 * (2 * col.val + (railBit rail).toNat)) idle).gates =
      [Gate.H (some (col.succ, rail))] := by
  fin_cases col <;> cases rail <;> rfl
private theorem gadgetPrep_clock_cz1 (col : Fin 4) (rail : Rail) :
    ((Relay.gadgetPrep .T).getD (7 + 3 * (2 * col.val + (railBit rail).toNat) + 1) idle).gates =
      [Gate.cnot (some (col.castSucc, rail)) (some (col.succ, rail)) (by
        intro h
        have := congrArg (fun p : Fin 5 × Rail => p.1.val) (Option.some.inj h)
        simp at this)] := by
  fin_cases col <;> cases rail <;> rfl
private theorem gadgetPrep_clock_cz2 (col : Fin 4) (rail : Rail) :
    ((Relay.gadgetPrep .T).getD (7 + 3 * (2 * col.val + (railBit rail).toNat) + 2) idle).gates =
      [Gate.H (some (col.succ, rail))] := by
  fin_cases col <;> cases rail <;> rfl

private theorem emitGadgetPrepProg_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    let target := (coreGadgetPrepProg q).map (Layer.rename (coreToGrid q))
    ∃ P : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (emitGadgetPrepProg.output t).toList = some ⟨gridWidth m q.length, P⟩ ∧
      depth P = 31 ∧ ∀ ψ, run P ψ = run target ψ := by
  intro t target
  let D := q.length
  let N := blockSize m D
  let W := gridWidth m D
  have hlen : target.length = 31 := by simp [target, coreGadgetPrepProg]
  have hN : blockSizeQ.eval t 0 = N := blockSizeQ_eval q 0
  have hW : gridWidthQ.eval t 0 = W := gridWidthQ_eval q 0
  let k := blockSizeQ.outputDegree
  let s := positionQuery k
  let jQ := Query.arithAt .div s srcM
  let rQ := Query.arithAt .mod s srcM
  let flagQ := isTSiteQ jQ rQ
  have hjs (i : Fin N) : jQ.eval t i.val = (stageOfBlock hm i).val := by
    have hfit : i.val < (t.length + 2) ^ k := by
      have hi := i.isLt; have hc := blockSizeQ.eval_lt t 0; rw [hN] at hc; exact hi.trans hc
    change s.eval t i.val / srcM.eval t i.val = _
    rw [positionQuery_eval k t i.val hfit, srcM_eval]; rfl
  have hrs (i : Fin N) : rQ.eval t i.val = (qubitOfBlock hm i).val := by
    have hfit : i.val < (t.length + 2) ^ k := by
      have hi := i.isLt; have hc := blockSizeQ.eval_lt t 0; rw [hN] at hc; exact hi.trans hc
    change s.eval t i.val % srcM.eval t i.val = _
    rw [positionQuery_eval k t i.val hfit, srcM_eval]; rfl
  have hfl (i : Fin N) : flagQ.eval t i.val = (isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i)).toNat :=
    isTSiteQ_eval q jQ rQ i.val (stageOfBlock hm i) (qubitOfBlock hm i) (hjs i) (hrs i)
  have hclockGates (c : Fin 31) :
      (target[c.val]'(by omega)).gates =
        (Finset.univ.toList : List (ofOrdinary q).TSite).flatMap fun g =>
          (((Relay.gadgetPrep .T).getD c.val idle).gates).map
            (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) := by
    simp only [target, coreGadgetPrepProg, List.map_map, List.getElem_map, List.getElem_finRange,
      Function.comp_apply, Layer.rename, familyLayer, List.map_flatMap]
    apply List.flatMap_congr; intro g _
    apply List.map_congr_left; intro gt _
    exact Manuscript.Pair.gate_rename_rename (coreGadgetEmb q g) (coreToGrid q) gt
  let tLayer (c : Fin 31) : Layer (Fin W) := target[c.val]'(by omega)
  have hSingle1Q (c : Fin 31) (tag : Fin 3) (wireQ : Query)
      (wire : Fin (D + 1) → Fin m → Fin W)
      (hwQ : ∀ i : Fin N, isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true →
        wireQ.eval t i.val = (wire (stageOfBlock hm i) (qubitOfBlock hm i)).val)
      (hgates : ∀ g : (ofOrdinary q).TSite,
        (((Relay.gadgetPrep .T).getD c.val idle).gates).map
          (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) =
          [oneQubitGate tag (wire (stageOfSite q g.1) g.2.1)]) :
      ∃ l', CircuitCode.read ((emitOneQubitClock gridWidthQ tag blockSizeQ flagQ wireQ).output t).toList =
        some ⟨W, [l']⟩ ∧ depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [tLayer c] ψ := by
    apply emitOneQubitClock_read gridWidthQ tag blockSizeQ flagQ wireQ t (tLayer c)
      (fun i => isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i))
      (fun i => wire (stageOfBlock hm i) (qubitOfBlock hm i))
      hW hN hfl hwQ
    rw [show (tLayer c).gates = _ from hclockGates c]
    simp_rw [hgates]
    exact tSite_flatMap_perm q hm (fun j r => [oneQubitGate tag (wire j r)])
  have hc0 := hSingle1Q ⟨0, by decide⟩ ⟨0, by decide⟩ (tInAddrQ jQ rQ) (tInWire m D)
    (fun i _ => tInAddrQ_eval q jQ rQ i.val _ _ (hjs i) (hrs i))
    (fun g => by rw [gadgetPrep_clock0]; rfl)
  have hc1 : ∃ l', CircuitCode.read ((emitCnotClock gridWidthQ blockSizeQ flagQ (tInAddrQ jQ rQ)
      (gadgetAddrQ jQ rQ (smallQuery 0) (smallQuery 0))).output t).toList = some ⟨W, [l']⟩ ∧
      depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [tLayer ⟨1, by decide⟩] ψ := by
    have hne : ∀ i : Fin N, isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true →
        tInWire m D (stageOfBlock hm i) (qubitOfBlock hm i) ≠
          gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) 0 false := fun i _ h => by
      have hv := congrArg Fin.val h
      have hsq := stageQubit_lt (stageOfBlock hm i) (qubitOfBlock hm i)
      simp only [tInWire, gadgetWire, offTIn, offGadget, Fin.val_mk] at hsq hv; omega
    apply emitCnotClock_read gridWidthQ blockSizeQ flagQ (tInAddrQ jQ rQ)
      (gadgetAddrQ jQ rQ (smallQuery 0) (smallQuery 0)) t (tLayer ⟨1, by decide⟩)
      (fun i => isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i))
      (fun i => tInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
      (fun i => gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) 0 false)
      hne hW hN hfl
      (fun i _ => tInAddrQ_eval q jQ rQ i.val _ _ (hjs i) (hrs i))
      (fun i _ => gadgetAddrQ_eval q jQ rQ (smallQuery 0) (smallQuery 0) i.val _ _ 0 false
        (hjs i) (hrs i) (smallQuery_eval _ _ _) (smallQuery_eval _ _ _))
    rw [show (tLayer ⟨1, by decide⟩).gates = _ from hclockGates ⟨1, by decide⟩]
    have hg1 (g : (ofOrdinary q).TSite) :
        (((Relay.gadgetPrep .T).getD 1 idle).gates).map
          (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) =
          [Gate.cnot (tInWire m D (stageOfSite q g.1) g.2.1)
            (gadgetWire m D (stageOfSite q g.1) g.2.1 0 false) (by
              intro h; have hv := congrArg Fin.val h
              have hpos : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm
              simp only [tInWire, gadgetWire, offTIn, offGadget, Fin.val_mk] at hv; omega)] := by
      rw [gadgetPrep_clock1]; rfl
    simp_rw [hg1]
    have hperm := tSite_flatMap_perm q hm (fun j r =>
      [Gate.cnot (tInWire m D j r) (gadgetWire m D j r 0 false) (by
        intro h; have hv := congrArg Fin.val h
        have hpos : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm
        simp only [tInWire, gadgetWire, offTIn, offGadget, Fin.val_mk] at hv; omega)])
    have hlhs_eq : ((List.finRange N).flatMap fun i =>
        if h : isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true then
          [Gate.cnot (tInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
            (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) 0 false) (hne i h)]
        else []) =
        ((List.finRange (blockSize m D)).flatMap fun i =>
          if isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true then
            [Gate.cnot (tInWire m D (stageOfBlock hm i) (qubitOfBlock hm i))
              (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) 0 false) (by
                intro h; have hv := congrArg Fin.val h
                have hpos : 0 < blockSize m D := Nat.mul_pos (Nat.succ_pos D) hm
                simp only [tInWire, gadgetWire, offTIn, offGadget, Fin.val_mk] at hv; omega)]
          else []) := by
      apply List.flatMap_congr; intro i _
      by_cases h : isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true <;> simp [h]
    rw [hlhs_eq]
    exact hperm
  have hc2 := hSingle1Q ⟨2, by decide⟩ ⟨2, by decide⟩
    (gadgetAddrQ jQ rQ (smallQuery 0) (smallQuery 0))
    (fun j r => gadgetWire m D j r 0 false)
    (fun i _ => gadgetAddrQ_eval q jQ rQ (smallQuery 0) (smallQuery 0) i.val _ _ 0 false
      (hjs i) (hrs i) (smallQuery_eval _ _ _) (smallQuery_eval _ _ _))
    (fun g => by rw [gadgetPrep_clock2]; rfl)
  -- Clock 3 (`emitGadgetHColsClock`)
  have hc3 : ∃ l', CircuitCode.read (emitGadgetHColsClock.output t).toList = some ⟨W, [l']⟩ ∧
      depth [l'] = 1 ∧ ∀ ψ, run [l'] ψ = run [tLayer ⟨3, by decide⟩] ψ := by
    let count3 := Query.arithAt .mul blockSizeQ (smallQuery 8)
    let k3 := count3.outputDegree
    let s3 := positionQuery k3
    let slot3 := Query.arithAt .div s3 (smallQuery 8)
    let rem3 := Query.arithAt .mod s3 (smallQuery 8)
    let j3 := Query.arithAt .div slot3 srcM
    let r3 := Query.arithAt .mod slot3 srcM
    let col3 := Query.arithAt .add (smallQuery 1) (Query.arithAt .div rem3 (smallQuery 2))
    let rail3 := Query.arithAt .mod rem3 (smallQuery 2)
    have hcnt3 : count3.eval t 0 = N * 8 := by
      change blockSizeQ.eval t 0 * (smallQuery 8).eval t 0 = _
      rw [blockSizeQ_eval, smallQuery_eval]
    let slotOf (i : Fin (N * 8)) : Fin N := ⟨i.val / 8, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩
    let colOf (i : Fin (N * 8)) : Fin 5 := ⟨1 + (i.val % 8) / 2, by have := Nat.mod_lt i.val (by decide : 0 < 8); omega⟩
    let railOf (i : Fin (N * 8)) : Bool := decide (i.val % 8 % 2 = 1)
    have hslot3 (i : Fin (N * 8)) : slot3.eval t i.val = (slotOf i).val := by
      have hfit : i.val < (t.length + 2) ^ k3 := by
        have hi := i.isLt; have hc := count3.eval_lt t 0; rw [hcnt3] at hc; exact hi.trans hc
      change s3.eval t i.val / (smallQuery 8).eval t i.val = _
      rw [positionQuery_eval k3 t i.val hfit, smallQuery_eval]
    have hrem3 (i : Fin (N * 8)) : rem3.eval t i.val = i.val % 8 := by
      have hfit : i.val < (t.length + 2) ^ k3 := by
        have hi := i.isLt; have hc := count3.eval_lt t 0; rw [hcnt3] at hc; exact hi.trans hc
      change s3.eval t i.val % (smallQuery 8).eval t i.val = _
      rw [positionQuery_eval k3 t i.val hfit, smallQuery_eval]
    have hj3 (i : Fin (N * 8)) : j3.eval t i.val = (stageOfBlock hm (slotOf i)).val := by
      change slot3.eval t i.val / srcM.eval t i.val = _; rw [hslot3 i, srcM_eval]; rfl
    have hr3 (i : Fin (N * 8)) : r3.eval t i.val = (qubitOfBlock hm (slotOf i)).val := by
      change slot3.eval t i.val % srcM.eval t i.val = _; rw [hslot3 i, srcM_eval]; rfl
    have hcol3 (i : Fin (N * 8)) : col3.eval t i.val = (colOf i).val := by
      change (smallQuery 1).eval t i.val + rem3.eval t i.val / (smallQuery 2).eval t i.val = _
      rw [smallQuery_eval, smallQuery_eval, hrem3 i]
    have hrail3 (i : Fin (N * 8)) : rail3.eval t i.val = (railOf i).toNat := by
      change rem3.eval t i.val % (smallQuery 2).eval t i.val = _
      rw [smallQuery_eval, hrem3 i]
      dsimp only [railOf]
      have h82 : i.val % 8 % 2 = i.val % 2 := by omega
      rw [h82]
      by_cases h1 : i.val % 2 = 1
      · simp [h1]
      · simp [h1]; omega
    apply emitOneQubitClock_read gridWidthQ ⟨0, by decide⟩ count3 (isTSiteQ j3 r3)
      (gadgetAddrQ j3 r3 col3 rail3) t (tLayer ⟨3, by decide⟩)
      (fun i => isTSiteBit q (stageOfBlock hm (slotOf i)) (qubitOfBlock hm (slotOf i)))
      (fun i => gadgetWire m D (stageOfBlock hm (slotOf i)) (qubitOfBlock hm (slotOf i)) (colOf i) (railOf i))
      hW hcnt3
      (fun i => isTSiteQ_eval q j3 r3 i.val _ _ (hj3 i) (hr3 i))
      (fun i _ => gadgetAddrQ_eval q j3 r3 col3 rail3 i.val _ _ _ _ (hj3 i) (hr3 i) (hcol3 i) (hrail3 i))
    rw [show (tLayer ⟨3, by decide⟩).gates = _ from hclockGates ⟨3, by decide⟩]
    let colGates (j : Fin (D + 1)) (r : Fin m) : List (Gate (Fin W)) :=
      (List.finRange 8).map fun idx =>
        Gate.H (gadgetWire m D j r ⟨1 + idx.val / 2, by omega⟩ (decide (idx.val % 2 = 1)))
    have hg3 (g : (ofOrdinary q).TSite) :
        (colGates (stageOfSite q g.1) g.2.1).Perm
          ((((Relay.gadgetPrep .T).getD 3 idle).gates).map
            (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q)))) := by
      refine (List.Perm.of_eq ?_).trans (gadgetPrep_clock3_perm.map _).symm
      rw [List.map_map]
      apply List.map_congr_left; intro idx _
      fin_cases idx <;> rfl
    have hsplit8 : ((List.finRange (N * 8)).flatMap fun i =>
        if isTSiteBit q (stageOfBlock hm (slotOf i)) (qubitOfBlock hm (slotOf i)) then
          [oneQubitGate ⟨0, by decide⟩ (gadgetWire m D (stageOfBlock hm (slotOf i))
            (qubitOfBlock hm (slotOf i)) (colOf i) (railOf i))]
        else []) =
        (List.finRange N).flatMap fun sl =>
          if isTSiteBit q (stageOfBlock hm sl) (qubitOfBlock hm sl) then
            colGates (stageOfBlock hm sl) (qubitOfBlock hm sl)
          else [] := by
      have hfin : List.finRange (N * 8) =
          (List.finRange N).flatMap fun sl =>
            (List.finRange 8).map fun idx =>
              (⟨sl.val * 8 + idx.val, by have := sl.isLt; have := idx.isLt; omega⟩ : Fin (N * 8)) := by
        apply List.ext_getElem
        · simp [List.length_flatMap]
        · intro idx h1 h2
          rw [List.getElem_finRange]
          have hidx : idx < N * 8 := by simpa using h1
          have hget : ∀ (n : ℕ) (f : Fin n → Fin 8 → Fin (N * 8)) (i : ℕ) (hi : i < n * 8),
              ((List.finRange n).flatMap fun a => (List.finRange 8).map (f a))[i]'(by
                simpa [List.length_flatMap] using hi) =
              f ⟨i / 8, (Nat.div_lt_iff_lt_mul (by decide)).mpr hi⟩ ⟨i % 8, Nat.mod_lt i (by decide)⟩ := by
            intro n; induction n with
            | zero => intro _ _ h0; simp at h0
            | succ n ih =>
              intro f i hi
              have hsp : ((List.finRange (n + 1)).flatMap fun a => (List.finRange 8).map (f a)) =
                  ((List.finRange n).flatMap fun a => (List.finRange 8).map (f a.castSucc)) ++
                  (List.finRange 8).map (f (Fin.last n)) := by
                rw [List.finRange_succ_last (n := n), List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, List.flatMap_map]
              have hlenL : ((List.finRange n).flatMap fun a => (List.finRange 8).map (f a.castSucc)).length = n * 8 := by
                simp [List.length_flatMap]
              simp only [hsp]
              by_cases hlt : i < n * 8
              · rw [List.getElem_append_left (by omega)]
                simpa using ih (fun a b => f a.castSucc b) i hlt
              · rw [List.getElem_append_right (by omega)]
                simp only [hlenL, List.getElem_map, List.getElem_finRange]
                congr 1
                · exact Fin.ext (by simp [Fin.last]; omega)
                · exact Fin.ext (by simp; omega)
          rw [hget N _ idx hidx]
          exact Fin.ext (by simp; omega)
      rw [hfin, List.flatMap_assoc]
      apply List.flatMap_congr; intro sl _
      rw [List.flatMap_map]
      have hdiv8 (idx : Fin 8) : slotOf ⟨sl.val * 8 + idx.val, by have := sl.isLt; have := idx.isLt; omega⟩ = sl :=
        Fin.ext (by dsimp only [slotOf]; omega)
      have hmod8 (idx : Fin 8) : (sl.val * 8 + idx.val) % 8 = idx.val := by have := idx.isLt; omega
      cases hb : isTSiteBit q (stageOfBlock hm sl) (qubitOfBlock hm sl)
      · exact List.flatMap_eq_nil_iff.mpr fun idx _ => by
          simp only [hdiv8 idx, hb, Bool.false_eq_true, ite_false]
      · simp only [hdiv8, hb, ite_true, oneQubitGate, colOf, railOf, hmod8, colGates]
        exact flatMap_singleton_eq_map _ _
    rw [hsplit8]
    exact (tSite_flatMap_perm q hm colGates).trans
      ((List.Perm.refl _).flatMap fun g _ => hg3 g)
  -- Clocks 4, 5, 6 (`S` on `B₂`)
  have hS (c : Fin 31) (hc : c.val = 4 ∨ c.val = 5 ∨ c.val = 6) :=
    hSingle1Q c ⟨1, by decide⟩ (gadgetAddrQ jQ rQ (smallQuery 2) (smallQuery 1))
      (fun j r => gadgetWire m D j r 2 true)
      (fun i _ => gadgetAddrQ_eval q jQ rQ (smallQuery 2) (smallQuery 1) i.val _ _ 2 true
        (hjs i) (hrs i) (smallQuery_eval _ _ _) (smallQuery_eval _ _ _))
      (fun g => by
        rcases hc with h | h | h
        · rw [h, gadgetPrep_clock4]; rfl
        · rw [h, gadgetPrep_clock5]; rfl
        · rw [h, gadgetPrep_clock6]; rfl)
  -- Clocks 7..30 (8 straight-rail `CZ` edges × 3 clocks)
  have hCz (col : Fin 4) (rail : Rail) :
      ∃ P', CircuitCode.read ((emitCzProgram gridWidthQ blockSizeQ flagQ
        (gadgetAddrQ jQ rQ (smallQuery col.val) (smallQuery (railBit rail).toNat))
        (gadgetAddrQ jQ rQ (smallQuery (col.val + 1)) (smallQuery (railBit rail).toNat))).output t).toList =
        some ⟨W, P'⟩ ∧ depth P' = depth
          [tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat), by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩,
           tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat) + 1, by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩,
           tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat) + 2, by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩] ∧
        ∀ ψ, run P' ψ = run
          [tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat), by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩,
           tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat) + 1, by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩,
           tLayer ⟨7 + 3 * (2 * col.val + (railBit rail).toNat) + 2, by have := col.isLt; cases rail <;> simp [railBit] <;> omega⟩] ψ := by
    let e := 2 * col.val + (railBit rail).toNat
    let base := 7 + 3 * e
    have hlt0 : base < 31 := by have := col.isLt; cases rail <;> simp [base, e, railBit] <;> omega
    have hlt1 : base + 1 < 31 := by omega
    have hlt2 : base + 2 < 31 := by omega
    have hne : ∀ i : Fin N, isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true →
        gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.castSucc (railBit rail) ≠
          gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.succ (railBit rail) := fun i _ h => by
      have hcol := (gadgetWire_inj h).2.2.1
      have := congrArg Fin.val hcol; simp at this
    apply emitCzProgram_read gridWidthQ blockSizeQ flagQ
      (gadgetAddrQ jQ rQ (smallQuery col.val) (smallQuery (railBit rail).toNat))
      (gadgetAddrQ jQ rQ (smallQuery (col.val + 1)) (smallQuery (railBit rail).toNat)) t
      (tLayer ⟨base, hlt0⟩) (tLayer ⟨base + 1, hlt1⟩) (tLayer ⟨base + 2, hlt2⟩)
      (fun i => isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i))
      (fun i => gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.castSucc (railBit rail))
      (fun i => gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.succ (railBit rail))
      hne hW hN hfl
      (fun i _ => gadgetAddrQ_eval q jQ rQ (smallQuery col.val) (smallQuery (railBit rail).toNat)
        i.val _ _ col.castSucc (railBit rail) (hjs i) (hrs i) (smallQuery_eval _ _ _) (smallQuery_eval _ _ _))
      (fun i _ => gadgetAddrQ_eval q jQ rQ (smallQuery (col.val + 1)) (smallQuery (railBit rail).toNat)
        i.val _ _ col.succ (railBit rail) (hjs i) (hrs i) (smallQuery_eval _ _ _) (smallQuery_eval _ _ _))
    · rw [show (tLayer ⟨base, hlt0⟩).gates = _ from hclockGates ⟨base, hlt0⟩]
      have hg (g : (ofOrdinary q).TSite) :
          (((Relay.gadgetPrep .T).getD base idle).gates).map
            (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) =
            [Gate.H (gadgetWire m D (stageOfSite q g.1) g.2.1 col.succ (railBit rail))] := by
        rw [show base = 7 + 3 * (2 * col.val + (railBit rail).toNat) from rfl,
          gadgetPrep_clock_cz0 col rail]
        fin_cases col <;> cases rail <;> rfl
      simp_rw [hg]
      exact tSite_flatMap_perm q hm (fun j r => [Gate.H (gadgetWire m D j r col.succ (railBit rail))])
    · rw [show (tLayer ⟨base + 1, hlt1⟩).gates = _ from hclockGates ⟨base + 1, hlt1⟩]
      have hg (g : (ofOrdinary q).TSite) :
          (((Relay.gadgetPrep .T).getD (base + 1) idle).gates).map
            (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) =
            [Gate.cnot (gadgetWire m D (stageOfSite q g.1) g.2.1 col.castSucc (railBit rail))
              (gadgetWire m D (stageOfSite q g.1) g.2.1 col.succ (railBit rail)) (by
                intro h; have := congrArg Fin.val (gadgetWire_inj h).2.2.1; simp at this)] := by
        rw [show base + 1 = 7 + 3 * (2 * col.val + (railBit rail).toNat) + 1 from rfl,
          gadgetPrep_clock_cz1 col rail]
        fin_cases col <;> cases rail <;> rfl
      simp_rw [hg]
      have hperm := tSite_flatMap_perm q hm (fun j r =>
        [Gate.cnot (gadgetWire m D j r col.castSucc (railBit rail))
          (gadgetWire m D j r col.succ (railBit rail)) (by
            intro h; have := congrArg Fin.val (gadgetWire_inj h).2.2.1; simp at this)])
      have hlhs_eq : ((List.finRange N).flatMap fun i =>
          if h : isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true then
            [Gate.cnot (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.castSucc (railBit rail))
              (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.succ (railBit rail)) (hne i h)]
          else []) =
          ((List.finRange (blockSize m D)).flatMap fun i =>
            if isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true then
              [Gate.cnot (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.castSucc (railBit rail))
                (gadgetWire m D (stageOfBlock hm i) (qubitOfBlock hm i) col.succ (railBit rail)) (by
                  intro h; have := congrArg Fin.val (gadgetWire_inj h).2.2.1; simp at this)]
            else []) := by
        apply List.flatMap_congr; intro i _
        by_cases h : isTSiteBit q (stageOfBlock hm i) (qubitOfBlock hm i) = true <;> simp [h]
      rw [hlhs_eq]
      exact hperm
    · rw [show (tLayer ⟨base + 2, hlt2⟩).gates = _ from hclockGates ⟨base + 2, hlt2⟩]
      have hg (g : (ofOrdinary q).TSite) :
          (((Relay.gadgetPrep .T).getD (base + 2) idle).gates).map
            (Gate.rename ((coreGadgetEmb q g).trans (coreToGrid q))) =
            [Gate.H (gadgetWire m D (stageOfSite q g.1) g.2.1 col.succ (railBit rail))] := by
        rw [show base + 2 = 7 + 3 * (2 * col.val + (railBit rail).toNat) + 2 from rfl,
          gadgetPrep_clock_cz2 col rail]
        fin_cases col <;> cases rail <;> rfl
      simp_rw [hg]
      exact tSite_flatMap_perm q hm (fun j r => [Gate.H (gadgetWire m D j r col.succ (railBit rail))])
  have htarget_list : target = (List.finRange 31).map tLayer := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp [tLayer]
  have hseq :=
    serialGen_equiv_read _ _ t [tLayer ⟨0, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hc0; exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨1, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hc1; exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨2, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hc2; exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨3, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hc3; exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨4, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hS ⟨4, by decide⟩ (Or.inl rfl); exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨5, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hS ⟨5, by decide⟩ (Or.inr (Or.inl rfl)); exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t [tLayer ⟨6, by decide⟩] _ (by obtain ⟨l, h1, h2, h3⟩ := hS ⟨6, by decide⟩ (Or.inr (Or.inr rfl)); exact ⟨[l], h1, h2, h3⟩) <|
    serialGen_equiv_read _ _ t _ _ (hCz 0 .A) <|
    serialGen_equiv_read _ _ t _ _ (hCz 0 .B) <|
    serialGen_equiv_read _ _ t _ _ (hCz 1 .A) <|
    serialGen_equiv_read _ _ t _ _ (hCz 1 .B) <|
    serialGen_equiv_read _ _ t _ _ (hCz 2 .A) <|
    serialGen_equiv_read _ _ t _ _ (hCz 2 .B) <|
    serialGen_equiv_read _ _ t _ _ (hCz 3 .A) (hCz 3 .B)
  rw [htarget_list]
  exact hseq

private theorem emitWriteHClock_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    let target := (coreWriteHProg q).map (Layer.rename (coreToGrid q))
    ∃ P : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (emitWriteHClock.output t).toList = some ⟨gridWidth m q.length, P⟩ ∧
      depth P = 1 ∧ ∀ ψ, run P ψ = run target ψ := by
  intro t target
  let D := q.length
  let N := blockSize m D
  let W := gridWidth m D
  have hlen : target.length = 1 := by simp [target, coreWriteHProg]
  have htarget_eq : target = [target[0]] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  let count := Query.arithAt .mul (smallQuery 2) blockSizeQ
  let k := count.outputDegree
  let s := positionQuery k
  let twoM := Query.arithAt .mul (smallQuery 2) srcM
  let jQ := Query.arithAt .div s twoM
  let cQ := Query.arithAt .mod s twoM
  have h2m : 0 < 2 * m := by omega
  have hcnt : count.eval t 0 = 2 * N := by
    change (smallQuery 2).eval t 0 * blockSizeQ.eval t 0 = _
    rw [smallQuery_eval, blockSizeQ_eval]
  have hW : gridWidthQ.eval t 0 = W := gridWidthQ_eval q 0
  let stageOf (i : Fin (2 * N)) : Fin (D + 1) :=
    ⟨i.val / (2 * m), (Nat.div_lt_iff_lt_mul h2m).mpr (by have := i.isLt; dsimp only [N, blockSize] at this; linarith)⟩
  let coordOf (i : Fin (2 * N)) : Seed.Coord m :=
    (⟨(i.val % (2 * m)) / 2, by have := Nat.mod_lt i.val h2m; omega⟩,
     if (i.val % (2 * m)) % 2 = 0 then .X else .Z)
  have hcoordVal (i : Fin (2 * N)) : coordCode (coordOf i) = i.val % (2 * m) := by
    have hcc : ∀ c (hc : c < 2 * m),
        coordCode ((⟨c / 2, by omega⟩ : Fin m), if c % 2 = 0 then .X else .Z) = c := by
      intro c hc; by_cases he : c % 2 = 0 <;> simp [coordCode, he] <;> omega
    exact hcc (i.val % (2 * m)) (Nat.mod_lt i.val h2m)
  have haddr : ∀ i : Fin (2 * N), (writeAddrQ jQ cQ).eval t i.val = (writeWire m D (stageOf i) (coordOf i)).val := fun i => by
    have hfit : i.val < (t.length + 2) ^ k := by
      have hi := i.isLt; have hc := count.eval_lt t 0; rw [hcnt] at hc; exact hi.trans hc
    have h2mv : twoM.eval t i.val = 2 * m := by
      change (smallQuery 2).eval t i.val * srcM.eval t i.val = _; rw [smallQuery_eval, srcM_eval]
    have hj : jQ.eval t i.val = (stageOf i).val := by
      change s.eval t i.val / twoM.eval t i.val = _
      rw [positionQuery_eval k t i.val hfit, h2mv]
    have hc : cQ.eval t i.val = coordCode (coordOf i) := by
      change s.eval t i.val % twoM.eval t i.val = _
      rw [positionQuery_eval k t i.val hfit, h2mv, hcoordVal i]
    exact writeAddrQ_eval q jQ cQ i.val (stageOf i) (coordOf i) hj hc
  have h1 := emitOneQubitClock_read gridWidthQ ⟨0, by decide⟩ count (smallQuery 1) (writeAddrQ jQ cQ) t
    target[0] (fun _ => true) (fun i => writeWire m D (stageOf i) (coordOf i))
    hW hcnt (fun _ => smallQuery_eval _ _ _) (fun i _ => haddr i) (by
      have h0 : target[0].gates = (Finset.univ.toList : List (Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m)).map
          fun ji => Gate.H (writeWire m D (ji.1.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) ji.2) := by
        simp only [target, coreWriteHProg, List.map_map, List.getElem_map, List.getElem_finRange,
          Function.comp_apply, Layer.rename, familyLayer, List.map_flatMap, Fin.val_cast,
          List.getD_cons_zero, List.map_cons, List.map_nil]
        rw [flatMap_singleton_eq_map]
        apply List.map_congr_left; intro ji _; rfl
      rw [h0]
      have hmap : ((List.finRange (2 * N)).flatMap fun i =>
          if true then [oneQubitGate ⟨0, by decide⟩ (writeWire m D (stageOf i) (coordOf i))] else []) =
          (List.finRange (2 * N)).map fun i => Gate.H (writeWire m D (stageOf i) (coordOf i)) := by
        simp only [ite_true, oneQubitGate]
        exact flatMap_singleton_eq_map _ _
      rw [hmap]
      have hinjL : Function.Injective (fun i : Fin (2 * N) => Gate.H (writeWire m D (stageOf i) (coordOf i))) := by
        intro a b h
        obtain ⟨hs, hc⟩ := writeWire_inj (Gate.H.inj h)
        have hq1 : a.val / (2 * m) = b.val / (2 * m) := congrArg Fin.val hs
        have hq2 : coordCode (coordOf a) = coordCode (coordOf b) := congrArg coordCode hc
        rw [hcoordVal a, hcoordVal b] at hq2
        apply Fin.ext
        rw [← Nat.div_add_mod a.val (2 * m), ← Nat.div_add_mod b.val (2 * m), hq1, hq2]
      have hinjR : Function.Injective (fun ji : Fin ((ofOrdinary q).tDepth + 1) × Seed.Coord m =>
          Gate.H (writeWire m D (ji.1.cast (congrArg (· + 1) (ofOrdinary_tDepth q))) ji.2)) := by
        rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
        obtain ⟨hs, rfl⟩ := writeWire_inj (Gate.H.inj h)
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hs)) rfl
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hinjL)
        ((Finset.nodup_toList _).map hinjR)]
      intro g
      simp only [List.mem_map, List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨((stageOf i).cast (congrArg (· + 1) (ofOrdinary_tDepth q)).symm, coordOf i), by simp⟩
      · rintro ⟨⟨j, ic⟩, rfl⟩
        let j' := j.cast (congrArg (· + 1) (ofOrdinary_tDepth q))
        let idx : Fin (2 * N) := ⟨j'.val * (2 * m) + coordCode ic, stageCoord_lt j' ic⟩
        refine ⟨idx, ?_⟩
        have hs : stageOf idx = j' := Fin.ext (by
          dsimp only [stageOf, idx]
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ h2m,
            Nat.div_eq_of_lt (coordCode_lt ic), Nat.zero_add])
        have hc : coordOf idx = ic := coordCode_injective (by
          rw [hcoordVal idx]
          dsimp only [idx]
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (coordCode_lt ic)])
        rw [hs, hc])
  obtain ⟨l', hr, hd, ha⟩ := h1
  refine ⟨[l'], hr, hd, fun ψ => ?_⟩
  rw [htarget_eq]; exact ha ψ

/-- Master theorem for `nativeSeedPrepEmit`: emits a 35-clock circuit matching `gridPrepProg`
for ANY native `q : Program (Fin m)` with `0 < m` (including unbounded fanout). -/
theorem nativeSeedPrepEmit_read {m : ℕ} (q : Program (Fin m)) (hm : 0 < m) :
    let t := Input.ofList (encode q).bits
    ∃ P : Program (Fin (gridWidth m q.length)),
      CircuitCode.read (nativeSeedPrepEmit.output t).toList = some ⟨gridWidth m q.length, P⟩ ∧
      depth P = 35 ∧ ∀ ψ, run P ψ = run (gridPrepProg q) ψ := by
  intro t
  have h1 := emitChoiPrepProg_read q hm
  have h2 := emitGadgetPrepProg_read q hm
  have h3 := emitWriteHClock_read q hm
  have h23 := serialGen_equiv_read _ _ t
    ((coreGadgetPrepProg q).map (Layer.rename (coreToGrid q)))
    ((coreWriteHProg q).map (Layer.rename (coreToGrid q)))
    (by obtain ⟨P, hr, hd, ha⟩ := h2; exact ⟨P, hr, by simpa [depth, coreGadgetPrepProg] using hd, ha⟩)
    (by obtain ⟨P, hr, hd, ha⟩ := h3; exact ⟨P, hr, by simpa [depth, coreWriteHProg] using hd, ha⟩)
  have h123 := serialGen_equiv_read _ _ t
    ((coreChoiPrepProg q).map (Layer.rename (coreToGrid q))) _
    (by obtain ⟨P, hr, hd, ha⟩ := h1; exact ⟨P, hr, by simpa [depth, coreChoiPrepProg] using hd, ha⟩)
    h23
  have hprog : gridPrepProg q =
      (coreChoiPrepProg q).map (Layer.rename (coreToGrid q)) ++
      ((coreGadgetPrepProg q).map (Layer.rename (coreToGrid q)) ++
       (coreWriteHProg q).map (Layer.rename (coreToGrid q))) := by
    simp [gridPrepProg, corePrepProg]
  obtain ⟨P, hr, hd, ha⟩ := h123
  refine ⟨P, hr, ?_, fun ψ => ?_⟩
  · rw [← hprog] at hd; exact hd.trans (gridPrepProg_depth q)
  · rw [hprog]; exact ha ψ

end

end DepthReduction.Uniform.NativeSeedUniform
