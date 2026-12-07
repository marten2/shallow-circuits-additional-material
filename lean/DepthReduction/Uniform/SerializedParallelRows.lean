module

public import DepthReduction.Uniform.CounterLayout
public import DepthReduction.Uniform.SerializedGateEmit
public import DepthReduction.Uniform.SerializedParallelBounds

/-! # Bounded emission of paired clock rows

Two independent cursors scan the source rows. They share the output
length and bit latch. A missing row is empty padding and consumes no
input. The right gate fields are shifted before issuing a write.
-/

@[expose] public section

namespace DepthReduction.Uniform.SerializedEmit

open CircuitCode

def rowHeader (rows : List (List GateCode)) : List Bool :=
  match rows with
  | [] => []
  | a :: _ => putNat a.length

def rowGates (rows : List (List GateCode)) : List GateCode := rows.headD []

theorem rowTape_split (rows : List (List GateCode)) :
    rows.flatMap (putList putGate) =
      rowHeader rows ++ (rowGates rows).flatMap putGate ++ rows.tail.flatMap (putList putGate) := by
  cases rows <;> simp [rowHeader, rowGates, putList, List.append_assoc]

def readRowHeader {r : ℕ} (cursor remaining count : Fin r) : Code r :=
  .branch (.reg remaining)
    (.seq (SerializedScan.unary cursor count)
      (.set remaining (.arith .sub (.reg remaining) (.const 1))))
    (.set count (.const 0))

theorem readRowHeader_correct {r cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 1 < cap) (s : Fin r → Fin cap) (cursor remaining count : Fin r)
    (hc : cursor ≠ count) (hr : remaining ≠ cursor) (hn : remaining ≠ count)
    (rows : List (List GateCode)) (before after : List Bool)
    (tape : input = Input.ofList (before ++ rows.flatMap (putList putGate) ++ after))
    (fits : input.length < cap) (start : (s cursor).val = before.length)
    (size : (s remaining).val = rows.length) :
    let t := (readRowHeader cursor remaining count).run (by omega : 0 < cap) input position s
    (t cursor).val = (before ++ rowHeader rows).length ∧
      (t count).val = (rowGates rows).length ∧ (t remaining).val = rows.tail.length ∧
      ∀ k, k ≠ cursor → k ≠ count → k ≠ remaining → t k = s k := by
  cases rows with
  | nil =>
    simp [readRowHeader, Code.run, Expr.eval, rowHeader, rowGates, size, start,
      Function.update_of_ne hc, Function.update_of_ne hn]
    exact fun j _ jn _ => Function.update_of_ne jn ..
  | cons gates rows =>
    let u := (SerializedScan.unary cursor count).run (by omega : 0 < cap) input position s
    have hTape : input = Input.ofList
        (before ++ putNat gates.length ++ (gates.flatMap putGate ++ rows.flatMap (putList putGate) ++ after)) := by
      simpa only [rowTape_split (gates :: rows), rowHeader, rowGates, List.headD_cons,
        List.tail_cons, List.append_assoc] using tape
    obtain ⟨uc, un, frame⟩ := SerializedScan.unary_correct input position hcap s cursor count hc
      before (gates.flatMap putGate ++ rows.flatMap (putList putGate) ++ after)
      gates.length hTape fits start
    change (u cursor).val = _ at uc
    change (u count).val = _ at un
    change ∀ k, k ≠ cursor → k ≠ count → u k = s k at frame
    have size' : (u remaining).val = rows.length + 1 := by rw [frame remaining hr hn, size]; rfl
    have run : (readRowHeader cursor remaining count).run (by omega : 0 < cap) input position s =
        Function.update u remaining ⟨rows.length, by omega⟩ := by
      have small : rows.length < cap := by omega
      simp only [readRowHeader, Code.run, Expr.eval, Arith.eval, size, List.length_cons,
        Nat.succ_ne_zero, ite_false, Nat.mod_eq_of_lt hcap]
      change Function.update u remaining ⟨((u remaining).val - 1) % cap, _⟩ = _
      simp [size', Nat.mod_eq_of_lt small]
    simp only [run, Function.update_self, Function.update_of_ne hr.symm, Function.update_of_ne hn.symm,
      rowHeader, rowGates, List.headD_cons, List.tail_cons, List.length_append]
    exact ⟨uc, un, trivial, fun k kc kn kr => (Function.update_of_ne kr ..).trans (frame k kc kn)⟩

def parallelLeft : Fin 8 ↪ Fin 20 :=
  ⟨![2, 4, 6, 8, 0, 1, 10, 14], by decide⟩

def parallelRight : Fin 8 ↪ Fin 20 :=
  ⟨![3, 5, 7, 9, 0, 1, 11, 15], by decide⟩

def parallelRowCode : Code 20 :=
  .seq (readRowHeader 2 12 14) (.seq (readRowHeader 3 13 15)
    (.seq (writeSum 0 1 16 14 15) (.seq (copyGates.place parallelLeft) (copyGates.place parallelRight))))

def parallelRowsCode : Code 20 := .repeat (.reg 18) parallelRowCode

def parallelPayload (shiftL shiftR : ℕ) (left right : List (List GateCode)) : List Bool :=
  (parallelRows (left.map (List.map (GateCode.mapWires (shiftL + ·))))
    (right.map (List.map (GateCode.mapWires (shiftR + ·))))).flatMap (putList putGate)

def mergedGates (shiftL shiftR : ℕ) (left right : List (List GateCode)) : List GateCode :=
  (rowGates left).map (GateCode.mapWires (shiftL + ·)) ++
    (rowGates right).map (GateCode.mapWires (shiftR + ·))

theorem parallelPayload_split (shiftL shiftR : ℕ) (left right : List (List GateCode))
    (active : 0 < max left.length right.length) :
    parallelPayload shiftL shiftR left right =
      putList putGate (mergedGates shiftL shiftR left right) ++
        parallelPayload shiftL shiftR left.tail right.tail := by
  have nilRight (xs : List (List GateCode)) : parallelRows xs [] = xs := by
    cases xs <;> rfl
  cases left <;> cases right <;>
    simp_all [parallelPayload, mergedGates, rowGates, parallelRows]

private theorem copyGates_place_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (e : Fin 8 ↪ Fin 20) (s : Fin 20 → Fin cap)
    (gates : List GateCode) (before after emitted : List Bool)
    (tape : input = Input.ofList (before ++ gates.flatMap putGate ++ after))
    (fits : input.length < cap) (start : (s (e 0)).val = before.length)
    (offset : (s (e 4)).val = emitted.length)
    (flag : (s (e 5)).val = ((Input.ofList emitted).read position).toNat)
    (count : (s (e 7)).val = gates.length)
    (room : emitted.length + (gates.flatMap (fun g => putGate (g.mapWires ((s (e 6)).val + ·)))).length < cap) :
    let t := (copyGates.place e).run (by omega : 0 < cap) input position s
    let written := emitted ++ gates.flatMap (fun g => putGate (g.mapWires ((s (e 6)).val + ·)))
    (t (e 0)).val = before.length + (gates.flatMap putGate).length ∧ (t (e 4)).val = written.length ∧
      (t (e 5)).val = ((Input.ofList written).read position).toNat ∧
      ∀ k, (∀ j, e j = k → 6 ≤ j.val) → t k = s k := by
  let t := (copyGates.place e).run (by omega : 0 < cap) input position s
  let u := copyGates.run (by omega : 0 < cap) input position (s ∘ e)
  obtain ⟨proj, off⟩ := Code.run_place e (by omega : 0 < cap) input position s copyGates
  change t ∘ e = u at proj
  have atWire (i : Fin 8) : t (e i) = u i := congrFun proj i
  obtain ⟨consumed, produced, marked, frame⟩ :=
    copyGates_correct input position hcap hp (s ∘ e) gates before after emitted tape fits start
      offset flag count room
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · exact (congrArg Fin.val (atWire 0)).trans consumed
  · exact (congrArg Fin.val (atWire 4)).trans produced
  · exact (congrArg Fin.val (atWire 5)).trans marked
  · by_cases hr : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hr
      exact (atWire j).trans (frame j (hk j rfl))
    · exact off k hr

private theorem parallelRowCode_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 20 → Fin cap)
    (left right : List (List GateCode)) (beforeL afterL beforeR afterR emitted : List Bool)
    (tapeL : input = Input.ofList (beforeL ++ left.flatMap (putList putGate) ++ afterL))
    (tapeR : input = Input.ofList (beforeR ++ right.flatMap (putList putGate) ++ afterR))
    (fits : input.length < cap) (startL : (s 2).val = beforeL.length) (startR : (s 3).val = beforeR.length)
    (offset : (s 0).val = emitted.length) (flag : (s 1).val = ((Input.ofList emitted).read position).toNat)
    (countL : (s 12).val = left.length) (countR : (s 13).val = right.length)
    (room : (emitted ++ putList putGate (mergedGates (s 10).val (s 11).val left right)).length < cap) :
    let t := parallelRowCode.run (by omega : 0 < cap) input position s
    let written := emitted ++ putList putGate (mergedGates (s 10).val (s 11).val left right)
    (t 0).val = written.length ∧ (t 1).val = ((Input.ofList written).read position).toNat ∧
      (t 2).val = (beforeL ++ rowHeader left ++ (rowGates left).flatMap putGate).length ∧
      (t 3).val = (beforeR ++ rowHeader right ++ (rowGates right).flatMap putGate).length ∧
      t 10 = s 10 ∧ t 11 = s 11 ∧ (t 12).val = left.tail.length ∧ (t 13).val = right.tail.length := by
  have positive : 0 < cap := by omega
  let a := (readRowHeader 2 12 14).run positive input position s
  let b := (readRowHeader 3 13 15).run positive input position a
  let c := (writeSum 0 1 16 14 15).run positive input position b
  let d := (copyGates.place parallelLeft).run positive input position c
  let e := (copyGates.place parallelRight).run positive input position d
  let rowLen := (rowGates left).length + (rowGates right).length
  let header := emitted ++ putNat rowLen
  let bytesL := (rowGates left).flatMap (fun g => putGate (g.mapWires ((s 10).val + ·)))
  let bytesR := (rowGates right).flatMap (fun g => putGate (g.mapWires ((s 11).val + ·)))
  have encoded : emitted ++ putList putGate (mergedGates (s 10).val (s 11).val left right) =
      header ++ bytesL ++ bytesR := by
    simp only [putList, header, rowLen, mergedGates, List.length_append, List.length_map,
      List.flatMap_append, List.flatMap_map, List.append_assoc, bytesL, bytesR]
  rw [encoded] at room
  obtain ⟨a2, a14, a12, ak⟩ := readRowHeader_correct input position (by omega) s 2 12 14
    (by decide) (by decide) (by decide) left beforeL afterL tapeL fits startL countL
  change ∀ k, k ≠ 2 → k ≠ 14 → k ≠ 12 → a k = s k at ak
  obtain ⟨b3, b15, b13, bk⟩ := readRowHeader_correct input position (by omega) a 3 13 15
    (by decide) (by decide) (by decide) right beforeR afterR tapeR fits
    (by rw [ak 3 (by decide) (by decide) (by decide)]; exact startR)
    (by rw [ak 13 (by decide) (by decide) (by decide)]; exact countR)
  change ∀ k, k ≠ 3 → k ≠ 15 → k ≠ 13 → b k = a k at bk
  have bL : (b 14).val = (rowGates left).length :=
    (congrArg Fin.val (bk 14 (by decide) (by decide) (by decide))).trans a14
  have bR : (b 15).val = (rowGates right).length := b15
  have headerRoom : emitted.length + (putNat ((b 14).val+(b 15).val)).length < cap := by
    simp only [bL, bR, ← show rowLen = (rowGates left).length + (rowGates right).length from rfl]
    dsimp only [header] at room
    simp only [List.length_append] at room
    omega
  obtain ⟨c0, c1, ck⟩ := writeSum_correct input position (by omega) hp b 0 1 16 14 15
    (by decide) (by decide) (by decide) emitted
    (by rw [bk 0 (by decide) (by decide) (by decide), ak 0 (by decide) (by decide) (by decide)]; exact offset)
    (by rw [bk 1 (by decide) (by decide) (by decide), ak 1 (by decide) (by decide) (by decide)]; exact flag)
    headerRoom
  change ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 16 → c k = b k at ck
  have c10 : c 10 = s 10 := (ck 10 (by decide) (by decide) (by decide)).trans
    ((bk 10 (by decide) (by decide) (by decide)).trans (ak 10 (by decide) (by decide) (by decide)))
  have c11 : c 11 = s 11 := (ck 11 (by decide) (by decide) (by decide)).trans
    ((bk 11 (by decide) (by decide) (by decide)).trans (ak 11 (by decide) (by decide) (by decide)))
  have leftTape : input = Input.ofList ((beforeL ++ rowHeader left) ++ (rowGates left).flatMap putGate ++
      (left.tail.flatMap (putList putGate) ++ afterL)) := by
    simpa only [rowTape_split left, List.append_assoc] using tapeL
  have rightTape : input = Input.ofList ((beforeR ++ rowHeader right) ++ (rowGates right).flatMap putGate ++
      (right.tail.flatMap (putList putGate) ++ afterR)) := by
    simpa only [rowTape_split right, List.append_assoc] using tapeR
  have leftRoom : header.length + ((rowGates left).flatMap
      (fun g => putGate (g.mapWires ((c (parallelLeft 6)).val + ·)))).length < cap := by
    change header.length + ((rowGates left).flatMap
      (fun g => putGate (g.mapWires ((c 10).val + ·)))).length < cap
    rw [c10]
    change header.length + bytesL.length < cap
    simp only [List.length_append] at room
    omega
  obtain ⟨d2, d0, d1, dk⟩ := copyGates_place_correct input position hcap hp parallelLeft c
    (rowGates left) (beforeL ++ rowHeader left) (left.tail.flatMap (putList putGate) ++ afterL)
    header leftTape fits
    (by change (c 2).val = _; rw [ck 2 (by decide) (by decide) (by decide),
        bk 2 (by decide) (by decide) (by decide)]; exact a2)
    (by change (c 0).val = _; simpa only [header, bL, bR, rowLen] using c0)
    (by change (c 1).val = _; simpa only [header, bL, bR, rowLen] using c1)
    (by change (c 14).val = _; rw [ck 14 (by decide) (by decide) (by decide)]; exact bL)
    leftRoom
  change ∀ k, (∀ j, parallelLeft j = k → 6 ≤ j.val) → d k = c k at dk
  have d11 := (dk 11 (by decide)).trans c11
  have rightRoom : (header ++ bytesL).length + ((rowGates right).flatMap
      (fun g => putGate (g.mapWires ((d (parallelRight 6)).val + ·)))).length < cap := by
    change _ + ((rowGates right).flatMap (fun g => putGate (g.mapWires ((d 11).val + ·)))).length < cap
    rw [d11]
    exact List.length_append .. ▸ room
  obtain ⟨e3, e0, e1, ek⟩ := copyGates_place_correct input position hcap hp parallelRight d
    (rowGates right) (beforeR ++ rowHeader right) (right.tail.flatMap (putList putGate) ++ afterR)
    (header ++ bytesL) rightTape fits
    (by change (d 3).val = _; rw [dk 3 (by decide), ck 3 (by decide) (by decide) (by decide)]; exact b3)
    (by change (d 0).val = _; change (d 0).val = (header ++
          (rowGates left).flatMap (fun g => putGate (g.mapWires ((c 10).val + ·)))).length at d0
        simpa only [bytesL, c10] using d0)
    (by change (d 1).val = _; change (d 1).val = ((Input.ofList (header ++
          (rowGates left).flatMap (fun g => putGate (g.mapWires ((c 10).val + ·))))).read position).toNat at d1
        simpa only [bytesL, c10] using d1)
    (by change (d 15).val = _; rw [dk 15 (by decide), ck 15 (by decide) (by decide) (by decide)]
        exact bR)
    rightRoom
  change ∀ k, (∀ j, parallelRight j = k → 6 ≤ j.val) → e k = d k at ek
  have run : parallelRowCode.run positive input position s = e := rfl
  simp only [run, encoded]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (e 0).val = (header ++ bytesL ++
      (rowGates right).flatMap (fun g => putGate (g.mapWires ((d 11).val + ·)))).length at e0
    simpa only [bytesR, d11] using e0
  · change (e 1).val = ((Input.ofList (header ++ bytesL ++
      (rowGates right).flatMap (fun g => putGate (g.mapWires ((d 11).val + ·))))).read position).toNat at e1
    simpa only [bytesR, d11] using e1
  · change (d 2).val = _ at d2
    rw [ek 2 (by decide), List.length_append]
    exact d2
  · rwa [List.length_append]
  · exact (ek 10 (by decide)).trans ((dk 10 (by decide)).trans c10)
  · exact (ek 11 (by decide)).trans d11
  · rw [ek 12 (by decide), dk 12 (by decide), ck 12 (by decide) (by decide) (by decide),
      bk 12 (by decide) (by decide) (by decide)]
    exact a12
  · rw [ek 13 (by decide), dk 13 (by decide), ck 13 (by decide) (by decide) (by decide)]
    exact b13

private theorem parallelRows_iterate_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 20 → Fin cap)
    (left right : List (List GateCode)) (beforeL afterL beforeR afterR emitted : List Bool)
    (tapeL : input = Input.ofList (beforeL ++ left.flatMap (putList putGate) ++ afterL))
    (tapeR : input = Input.ofList (beforeR ++ right.flatMap (putList putGate) ++ afterR))
    (fits : input.length < cap) (startL : (s 2).val = beforeL.length) (startR : (s 3).val = beforeR.length)
    (offset : (s 0).val = emitted.length) (flag : (s 1).val = ((Input.ofList emitted).read position).toNat)
    (countL : (s 12).val = left.length) (countR : (s 13).val = right.length)
    (steps : ℕ) (clocks : steps = max left.length right.length)
    (room : (emitted ++ parallelPayload (s 10).val (s 11).val left right).length < cap) :
    let t := (parallelRowCode.run (by omega : 0 < cap) input position)^[steps] s
    let written := emitted ++ parallelPayload (s 10).val (s 11).val left right
    (t 0).val = written.length ∧ (t 1).val = ((Input.ofList written).read position).toNat := by
  induction steps generalizing s left right beforeL beforeR emitted with
  | zero =>
    have l : left = [] := List.length_eq_zero_iff.mp ((le_max_left ..).trans_eq clocks.symm |> Nat.eq_zero_of_le_zero)
    have r : right = [] := List.length_eq_zero_iff.mp ((le_max_right ..).trans_eq clocks.symm |> Nat.eq_zero_of_le_zero)
    simp [l, r, parallelPayload, parallelRows, offset, flag]
  | succ k ih =>
    let u := parallelRowCode.run (by omega : 0 < cap) input position s
    let preL := beforeL ++ rowHeader left ++ (rowGates left).flatMap putGate
    let preR := beforeR ++ rowHeader right ++ (rowGates right).flatMap putGate
    let written := emitted ++ putList putGate (mergedGates (s 10).val (s 11).val left right)
    have split := parallelPayload_split (s 10).val (s 11).val left right (by omega : 0 < max left.length right.length)
    have stepRoom : written.length < cap := by
      simp only [split, List.length_append] at room
      simp only [written, List.length_append]
      omega
    obtain ⟨u0, u1, u2, u3, u10, u11, u12, u13⟩ :=
      parallelRowCode_correct input position hcap hp s left right beforeL afterL beforeR afterR emitted
        tapeL tapeR fits startL startR offset flag countL countR stepRoom
    change (u 0).val = written.length at u0
    change (u 1).val = _ at u1
    change (u 2).val = preL.length at u2
    change (u 3).val = preR.length at u3
    change u 10 = s 10 at u10
    change u 11 = s 11 at u11
    have nextL : input = Input.ofList (preL ++ left.tail.flatMap (putList putGate) ++ afterL) := by
      simpa only [preL, rowTape_split left, List.append_assoc] using tapeL
    have nextR : input = Input.ofList (preR ++ right.tail.flatMap (putList putGate) ++ afterR) := by
      simpa only [preR, rowTape_split right, List.append_assoc] using tapeR
    have nextRoom : (written ++ parallelPayload (u 10).val (u 11).val left.tail right.tail).length < cap := by
      simpa only [u10, u11, written, split, List.append_assoc] using room
    have nk : k = max left.tail.length right.tail.length := by
      simp only [List.length_tail]
      omega
    obtain ⟨endLen, endBit⟩ :=
      ih u left.tail right.tail preL preR written nextL nextR u2 u3 u0 u1 u12 u13 nk nextRoom
    simp only [Function.iterate_succ_apply]
    exact ⟨by simpa only [u10, u11, written, split, List.append_assoc] using endLen,
      by simpa only [u10, u11, written, split, List.append_assoc] using endBit⟩

/-- Run the merged row loop on a shared read-only encoding with two
independent input cursors. Its bounded output offset and bit latch
realize the complete zipped, shifted payload. -/
theorem parallelRowsCode_correct {cap : ℕ} (input : Input) (position : ℕ)
    (hcap : 4 < cap) (hp : position < cap) (s : Fin 20 → Fin cap)
    (left right : List (List GateCode)) (beforeL afterL beforeR afterR emitted : List Bool)
    (tapeL : input = Input.ofList (beforeL ++ left.flatMap (putList putGate) ++ afterL))
    (tapeR : input = Input.ofList (beforeR ++ right.flatMap (putList putGate) ++ afterR))
    (fits : input.length < cap) (startL : (s 2).val = beforeL.length) (startR : (s 3).val = beforeR.length)
    (offset : (s 0).val = emitted.length) (flag : (s 1).val = ((Input.ofList emitted).read position).toNat)
    (countL : (s 12).val = left.length) (countR : (s 13).val = right.length)
    (clocks : (s 18).val = max left.length right.length)
    (room : (emitted ++ parallelPayload (s 10).val (s 11).val left right).length < cap) :
    let t := parallelRowsCode.run (by omega : 0 < cap) input position s
    let written := emitted ++ parallelPayload (s 10).val (s 11).val left right
    (t 0).val = written.length ∧ (t 1).val = ((Input.ofList written).read position).toNat :=
  parallelRows_iterate_correct input position hcap hp s left right beforeL afterL beforeR afterR emitted
    tapeL tapeR fits startL startR offset flag countL countR (s 18).val clocks room

end DepthReduction.Uniform.SerializedEmit
