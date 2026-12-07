module

public import DepthReduction.Uniform.ShorModulusTape
public import DepthReduction.Uniform.ShorWeightedCopy

/-! # Mechanical emission of remainder-incidence copies

Each input bit describes one edge of the correction lookup. Logical
wires carry the separate, broadcast copies of the interval flags.
The generated clock copies exactly the selected edges to private
occurrence wires. Both buses use the same row-major numbering.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorFinalEmit

open Circuit CircuitCode CounterEmission ShorWeightedCopy

/-- A mask bit for each occurrence, with its source and private wire
numbers obtained by canonical placement. -/
def occurrenceWeights (input : Input) (i : Fin input.length) : ℕ :=
  (input.read i.val).toNat

private def emitField (e : Expr 12) : Code 12 := .seq (.set 10 e) emitUnary

private theorem field_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (hp : pos < cap) (s : Fin 12 → Fin cap) (front : List Bool) (e : Expr 12) (v : ℕ)
    (capture : Captured front pos s)
    (val : (e.eval (by omega : 0 < cap) input pos s).val = v)
    (room : front.length+v+1 < cap) :
    let t := (emitField e).run (by omega : 0 < cap) input pos s
    Captured (front ++ putNat v) pos t ∧ t 0 = s 0 := by
  let u := Function.update s 10 (e.eval (by omega : 0 < cap) input pos s)
  have hcap : Captured front pos u := by
    simp only [Captured, u, Function.update_of_ne (show (5 : Fin 12) ≠ 10 by decide),
      Function.update_of_ne (show (7 : Fin 12) ≠ 10 by decide)] at capture ⊢
    exact capture
  have vu : (u 10).val = v := by simpa only [u, Function.update_self] using val
  obtain ⟨read, frame⟩ := emitUnary_correct input pos hc hp u front hcap (by
    simp only [vu, putNat, List.length_append, List.length_replicate, List.length_singleton]
    omega)
  refine ⟨by simpa only [emitField, Code.run, vu] using read, ?_⟩
  exact (frame 0 (by decide) (by decide)).trans (Function.update_of_ne (by decide) ..)

/-- Each iteration produces one weighted-copy descriptor with weight
zero or one, computing both block addresses from the input index. -/
private def row : Code 12 :=
  .seq (emitField (.reg 0))
    (.seq (emitField (.arith .add .length (.reg 0)))
      (.seq (emitField (.bit (.reg 0))) (SerializedScan.bump 0)))

private def descriptor (input : Input) (i : ℕ) : WeightRecord :=
  ⟨i, input.length+i, (input.read i).toNat⟩

private theorem descriptor_length (input : Input) (i : ℕ) :
    (descriptor input i).bits.length = input.length+2*i+(input.read i).toNat+3 := by
  simp [descriptor, WeightRecord.bits, record, putNat]
  omega

private theorem row_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (hp : pos < cap) (fit : input.length < cap) (i : ℕ) (step : i+1 < cap)
    (s : Fin 12 → Fin cap) (front : List Bool) (capture : Captured front pos s)
    (start : (s 0).val = i)
    (room : front.length+(descriptor input i).bits.length < cap) :
    let t := row.run (by omega : 0 < cap) input pos s
    (t 0).val = i+1 ∧ Captured (front ++ (descriptor input i).bits) pos t := by
  rw [descriptor_length] at room
  let a := (emitField (.reg 0)).run (by omega : 0 < cap) input pos s
  let b := (emitField (.arith .add .length (.reg 0))).run (by omega : 0 < cap) input pos a
  let c := (emitField (.bit (.reg 0))).run (by omega : 0 < cap) input pos b
  have ha := field_correct input pos hc hp s front (.reg 0) i capture start (by omega)
  have ai : (a 0).val = i := (congrArg Fin.val ha.2).trans start
  have hb := field_correct input pos hc hp a (front ++ putNat i)
    (.arith .add .length (.reg 0)) (input.length+i) ha.1
    (by simp [Expr.eval, Arith.eval, ai, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (show input.length+i < cap by omega)])
    (by simp [putNat]; omega)
  have bi : (b 0).val = i := (congrArg Fin.val hb.2).trans ai
  have one : (input.read i).toNat ≤ 1 := by cases input.read i <;> decide
  have hcc := field_correct input pos hc hp b (front ++ putNat i ++ putNat (input.length+i))
    (.bit (.reg 0)) (input.read i).toNat hb.1
    (by simp [Expr.eval, bi, Nat.mod_eq_of_lt (show (input.read i).toNat < cap by omega)])
    (by simp [putNat]; omega)
  have ci : (c 0).val = i := (congrArg Fin.val hcc.2).trans bi
  let u := row.run (by omega : 0 < cap) input pos s
  have ud : u = Function.update c 0 ⟨i+1, step⟩ := by
    change (SerializedScan.bump 0).run _ input pos c = _
    simp [SerializedScan.bump, Code.run, Expr.eval, Arith.eval, ci, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt step]
  change (u 0).val = i+1 ∧ _
  refine ⟨by simp [ud], ?_⟩
  change Captured (front ++ (descriptor input i).bits) pos u
  rw [ud]
  simpa only [Captured, Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
    Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0), descriptor, WeightRecord.bits,
    record, List.append_assoc] using hcc.1

private theorem rows_correct {cap : ℕ} (input : Input) (pos : ℕ) (hc : 1 < cap)
    (hp : pos < cap) (fit : input.length < cap) (s : Fin 12 → Fin cap)
    (front : List Bool) (capture : Captured front pos s)
    (base m : ℕ) (last : base+m < cap) (start : (s 0).val = base)
    (room : front.length+((List.range' base m).flatMap (WeightRecord.bits ∘ descriptor input)).length < cap) :
    let t := (row.run (by omega : 0 < cap) input pos)^[m] s
    Captured (front ++ (List.range' base m).flatMap (WeightRecord.bits ∘ descriptor input)) pos t := by
  induction m generalizing s base front with
  | zero => simpa using capture
  | succ m ih =>
    rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc, Function.iterate_succ_apply]
    simp only [List.range'_succ, List.flatMap_cons, List.length_append, Function.comp_apply] at room
    obtain ⟨next, got⟩ := row_correct input pos hc hp fit base (by omega) s front capture
      start (by omega)
    exact ih _ (front ++ (descriptor input base).bits) got (base+1) (by omega) next
      (by simp only [List.length_append]; omega)

private def emitRecords : Code 12 :=
  .seq (emitField (.arith .add .length .length))
    (.seq (emitField .length) (.repeat .length row))

private def emitQuery (reg : Fin 12) : Query :=
  .counter ⟨11, 3, .seq emitRecords (.set 0 (.reg reg))⟩

/-- Convert a raw incidence mask into weighted-copy descriptors.
The input tape contains no wire addresses or gate information. -/
@[no_expose] def describeMask : Transducer := ⟨emitQuery 5, emitQuery 7⟩

private def describeBits (input : Input) : List Bool :=
  layerRecord (2*input.length) ((List.range input.length).map (descriptor input))

private theorem descriptorBound (input : Input) (m base : ℕ) (safe : base+m ≤ input.length) :
    ((List.range' base m).flatMap (WeightRecord.bits ∘ descriptor input)).length
      ≤ m*(3*input.length+4) := by
  induction m generalizing base with
  | zero => simp
  | succ m ih =>
    simp only [List.range'_succ, List.flatMap_cons, List.length_append, Function.comp_apply]
    rw [Nat.succ_mul m (3*input.length+4), Nat.add_comm (m*(3*input.length+4))]
    apply Nat.add_le_add _ (ih (base+1) (by omega))
    rw [descriptor_length]
    have one : (input.read base).toNat ≤ 1 := by cases input.read base <;> decide
    omega

private theorem describeBounds (input : Input) :
    let cap := (input.length+2)^4
    (describeBits input).length < cap ∧ 3*input.length+2 < cap := by
  let L := input.length
  have size : (describeBits input).length =
      3*L+2+((List.range' 0 L).flatMap (WeightRecord.bits ∘ descriptor input)).length := by
    simp [describeBits, layerRecord, putList, putNat, List.flatMap_map, Function.comp_def,
      List.range_eq_range', L]
    omega
  have tail := descriptorBound input L 0 (by simp [L])
  change _ < (L+2)^4 ∧ _
  change _ ≤ L*(3*L+4) at tail
  rw [size]
  constructor <;> nlinarith

private theorem query_values (input : Input) (pos : ℕ) (hp : pos < (input.length+2)^4) :
    (emitQuery 5).eval input pos = (describeBits input).length ∧
      (pos < (describeBits input).length →
        (emitQuery 7).eval input pos = ((Input.ofList (describeBits input)).read pos).toNat) := by
  let L := input.length
  let cap := (L+2)^4
  obtain ⟨room, hroom⟩ := describeBounds input
  change _ < cap at room hroom
  have hc : 1 < cap := by omega
  have fit : L < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0, by omega⟩
  let e : Expr 12 := .arith .add .length .length
  let a := (emitField e).run (by omega : 0 < cap) input pos s
  let b := (emitField .length).run (by omega : 0 < cap) input pos a
  have ea : (e.eval (by omega : 0 < cap) input pos s).val = 2*L := by
    simp [e, Expr.eval, Arith.eval, show input.length = L from rfl, two_mul,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (show L+L < cap by omega)]
  have ha := field_correct input pos hc hp s [] e (2*L) ⟨rfl, by simp⟩ ea (by simp; omega)
  have hb := field_correct input pos hc hp a (putNat (2*L)) .length L
    (by simpa only [List.nil_append] using ha.1)
    (by simp [Expr.eval, show input.length = L from rfl, Nat.mod_eq_of_lt fit])
    (by simp [putNat]; omega)
  have step : (b 0).val = 0 := congrArg Fin.val (hb.2.trans ha.2)
  let front := putNat (2*L) ++ putNat L
  have outShape : describeBits input =
      front ++ (List.range' 0 L).flatMap (WeightRecord.bits ∘ descriptor input) := by
    simp [describeBits, front, layerRecord, putList, List.flatMap_map, Function.comp_def,
      List.range_eq_range', List.append_assoc, L]
  have handled := rows_correct input pos hc hp fit b front hb.1 0 L (by omega) step
    (by simpa only [outShape, List.length_append] using room)
  let u := (row.run (by omega : 0 < cap) input pos)^[L] b
  have result : Captured (describeBits input) pos u := by simpa only [outShape] using handled
  let v := (row.run (by omega : 0 < cap) input pos)^[(Expr.length.eval
    (by omega : 0 < cap) input pos b).val] b
  have vu : v = u := by
    have len : (Expr.length.eval (by omega : 0 < cap) input pos b).val = L :=
      Nat.mod_eq_of_lt fit
    change (row.run _ input pos)^[(Expr.length.eval _ input pos b).val] b = _
    rw [len]
  change (Function.update v 0 (v 5) 0).val = _ ∧
    (pos < (describeBits input).length → (Function.update v 0 (v 7) 0).val = _)
  simpa only [Function.update_self, vu] using And.intro result.1 result.2

private theorem describeMask_output (input : Input) :
    describeMask.output input = Input.ofList (describeBits input) := by
  have len : (describeMask.output input).length = (describeBits input).length :=
    (query_values input 0 (by positivity)).1
  apply Input.eq_of_read len
  intro i
  by_cases h : i < (describeBits input).length
  · rw [Input.read, dite_eq_left (show i < (describeMask.output input).length by rwa [len])]
    change ((emitQuery 7).eval input i).testBit 0 = _
    rw [(query_values input i (h.trans (describeBounds input).1)).2 h]
    cases (Input.ofList (describeBits input)).read i <;> rfl
  · rw [Input.read, dite_eq_right (by rwa [len]), Input.read]
    simp only [dite_eq_right (show ¬ i < (Input.ofList (describeBits input)).length from h)]

private theorem describeBits_shape (input : Input) :
    describeBits input =
      layerRecord (input.length+input.length*1) (rowRecords 1 (occurrenceWeights input)) := by
  have values : (List.finRange input.length).map Fin.val = List.range input.length := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_range]
  simp only [describeBits, Nat.mul_one, two_mul, rowRecords, occurrenceWeights]
  rw [← values, List.map_map]
  apply congrArg (layerRecord (input.length+input.length))
  apply List.map_congr_left
  intro i _
  simp [descriptor]

/-- A fixed transducer emitting one native clock directly from a raw
incidence mask. Working space is logarithmic in that mask's length. -/
def emitMask : Transducer := emitLayer.comp describeMask

theorem emitMask_workspace :
    ∃ C, ∀ size, emitMask.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, emitMask.workspaceBits_le⟩

theorem emitMask_output (input : Input) :
    emitMask.output input =
      Input.ofList (layerCode (input.length+input.length*1) (rowRecords 1 (occurrenceWeights input))).bits := by
  rw [emitMask,Transducer.comp_output,describeMask_output,describeBits_shape]
  simpa only [Transducer.compute,Input.ofList_toList] using congrArg Input.ofList (emitLayer_compute _ _)

/-- The emitted clock preserves arbitrary wires and toggles each private
slot by its logical wire exactly when the corresponding bit is set. -/
theorem emitMask_roundtrip (input : Input) :
    let n := input.length
    let c := layerCode (n+n*1) (rowRecords 1 (occurrenceWeights input))
    let e : Fin n ⊕ Fin (n*1) ≃ Fin (n+n*1) := finSumFinEquiv
    ∃ l : Layer (Fin (n+n*1)),
      parse ((emitMask.output input).toList) = some c ∧
      c.decode = some [l] ∧ l.gates.length = n ∧
      ∀ ψ : Ket (Fin n ⊕ Fin (n*1)),
        run [l] (relabel e ψ) =
          relabel e (run [Scatter.layer (rowOrigin (block := 1) (occurrenceWeights input))] ψ) := by
  have tape := describeMask_output input
  rw [describeBits_shape] at tape
  simpa only [emitMask, Transducer.comp_output, tape, Transducer.compute] using
    emitRow_roundtrip 1 (occurrenceWeights input)
      (fun i => by unfold occurrenceWeights; cases input.read i.val <;> decide)

open ShorUniform
open DepthReduction.Exact.ShorModExp DepthReduction.Exact.DyadicCatalysis
open DepthReduction.Exact.ThresholdLayer

private def incidenceLength : Query :=
  .counter ⟨0, 2, .set 0 (.arith .mul (.arith .add .length (.const 1))
    (.arith .add .length (.const 1)))⟩

/-- The virtual incidence matrix uses stride `paddedWidth+1`, as in
the indexed arithmetic query. Extra slots are padding for physical
placement. Only the subrectangle of real flags and result bits is
specified as part of the final correction. -/
@[no_expose] def sourceIncidence : Transducer :=
  ⟨.pullback incidenceLength paddedModulus.lengthQuery paddedModulus.bitQuery,
    sourceRemainderBit⟩

private theorem incidenceLength_eval (input : Input) :
    incidenceLength.eval input 0 = (input.length+1)^2 := by
  let L := input.length
  let cap := (L+2)^3
  have span : L+2 ≤ (L+2)^3 := by
    nth_rw 1 [← pow_one (L+2)]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have square : (L+1)^2 < cap := by
    calc
      _ < (L+2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  change (((L % cap + 1 % cap) % cap) * ((L % cap + 1 % cap) % cap)) % cap = (L+1)^2
  rw [Nat.mod_eq_of_lt (show L < cap by omega), Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show L+1 < cap by omega), ← pow_two, Nat.mod_eq_of_lt square]

theorem sourceIncidence_length (src : Source) :
    (sourceIncidence.output src.tape).length = (src.paddedWidth+1)^2 := by
  change incidenceLength.eval (paddedModulus.output src.tape) 0 = _
  rw [incidenceLength_eval, paddedModulus_output, ShorRemainderRows.wordInput_length, List.length_nil,
    Nat.add_zero]

private theorem incidenceIndex_lt (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    k.val*(src.paddedWidth+1)+j.val < (sourceIncidence.output src.tape).length := by
  let P := src.paddedWidth+1
  have hk : k.val+1 ≤ P := k.isLt.trans_le (Nat.succ_le_succ count)
  have hj : j.val < P := (j.isLt.trans_le width).trans (Nat.lt_succ_self _)
  rw [sourceIncidence_length, pow_two]
  calc
    _ < k.val*P+P := Nat.add_lt_add_left hj _
    _ = (k.val+1)*P := by ring
    _ ≤ P*P := Nat.mul_le_mul_right P hk

/-- The generated mask edge uses the checked source-modulus arithmetic,
with no external correction table. -/
theorem sourceIncidence_edge (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    (sourceIncidence.output src.tape).read (k.val*(src.paddedWidth+1)+j.val) =
      decide (k ∈ correctionSupport s w src.modulus.toNat j) := by
  rw [Input.read, dite_eq_left (incidenceIndex_lt src s w j k width count)]
  exact sourceRemainderBit_eval src s w j k width count

/-- The position of a real incidence in the padded physical layout. -/
@[no_expose] def edgeWire (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    Fin (sourceIncidence.output src.tape).length :=
  ⟨k.val*(src.paddedWidth+1)+j.val, incidenceIndex_lt src s w j k width count⟩

/-- A real output slot of the emitted Scatter layer reads its broadcast
flag precisely when the arithmetic supports that edge. -/
theorem sourceIncidence_origin (src : Source) (s w : ℕ) (j : Fin w) (k : Fin (s+1))
    (width : w ≤ src.paddedWidth) (count : s ≤ src.paddedWidth) :
    let bank := sourceIncidence.output src.tape
    let a := edgeWire src s w j k width count
    let b := (finProdFinEquiv : Fin bank.length × Fin 1 ≃ Fin (bank.length*1)) (a,0)
    rowOrigin (occurrenceWeights bank) b =
      if k ∈ correctionSupport s w src.modulus.toNat j then some a else none := by
  dsimp only
  rw [rowOrigin, Equiv.symm_apply_apply]
  have mask := sourceIncidence_edge src s w j k width count
  change (if 0 < ((sourceIncidence.output src.tape).read
    (k.val*(src.paddedWidth+1)+j.val)).toNat then some (edgeWire src s w j k width count)
    else none) = _
  rw [mask]
  by_cases hk : k ∈ correctionSupport s w src.modulus.toNat j <;> simp [hk]

/-- The raw supplied-square tape generates the serialized native mask
clock via two fixed transducers. -/
def emitSourceMask : Transducer := emitMask.comp sourceIncidence

theorem emitSourceMask_workspace :
    ∃ C, ∀ size, emitSourceMask.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_, emitSourceMask.workspaceBits_le⟩

theorem emitSourceMask_roundtrip (src : Source) :
    let input := sourceIncidence.output src.tape
    let n := input.length
    let c := layerCode (n+n*1) (rowRecords 1 (occurrenceWeights input))
    let e : Fin n ⊕ Fin (n*1) ≃ Fin (n+n*1) := finSumFinEquiv
    ∃ l : Layer (Fin (n+n*1)),
      parse ((emitSourceMask.output src.tape).toList) = some c ∧
        c.decode = some [l] ∧ l.gates.length = n ∧
        ∀ ψ : Ket (Fin n ⊕ Fin (n*1)),
          run [l] (relabel e ψ) =
            relabel e (run [Scatter.layer (rowOrigin (block := 1) (occurrenceWeights input))] ψ) := by
  simpa only [emitSourceMask, Transducer.comp_output] using
    emitMask_roundtrip (sourceIncidence.output src.tape)

/-- The native mask bank has one clock, at most this many gate slots,
and twice as many wires. This is polynomial in the original source tape. -/
theorem emitSourceMask_size (src : Source) :
    (sourceIncidence.output src.tape).length ≤ (2*src.tape.length+1)^2 := by
  rw [sourceIncidence_length]
  apply Nat.pow_le_pow_left
  unfold Source.paddedWidth
  have h := src.tape_length
  omega

/-- On one-hot interval flags, XOR of the selected incidences is
the very same Boolean output as the threshold correction row. -/
theorem parity_oneHot (s w N : ℕ) (j : Fin w) (selected : Fin (s+1)) :
    LinearWriteFast.rowValues (fun q => (correctionSupport s w N q).toList)
      (fun k => decide (k = selected)) j =
      (correctionRows s w N).value (fun k => decide (k = selected)) j := by
  let S := correctionSupport s w N j
  rw [LinearWriteFast.rowValues, DepthReduction.Manuscript.Pair.parity_map_eq_bodd,
    Finset.sum_map_toList, DepthReduction.Exact.ThresholdLayer.Layer.value]
  change Nat.bodd (∑ k ∈ S, (decide (k = selected)).toNat) =
    xor false (decide (1 ≤ ∑ i : Fin S.card, (decide ((S.equivFin.symm i).val = selected)).toNat))
  rw [Bool.false_xor, S.equivFin.symm.sum_comp (fun k : S => (decide (k.val = selected)).toNat),
    ← Finset.sum_subtype S (fun _ => Iff.rfl) (fun k => (decide (k = selected)).toNat)]
  have term (k : Fin (s+1)) : (decide (k = selected)).toNat = if k = selected then 1 else 0 := by
    by_cases same : k = selected <;> simp [same]
  simp only [term, Finset.sum_ite_eq']
  split <;> decide

/-- The actual remainder flags are one-hot on the checked subtotal range,
so the parallel XOR rows realize the correction before the final addition. -/
theorem parity_remainderFlags (s w N : ℕ) (x : Fin w → Bool)
    (pos : 0 < N) (bound : (wordValue x).toNat < (s+1)*N) :
    LinearWriteFast.rowValues (fun j => (correctionSupport s w N j).toList)
      (remainderFlags s w N x) =
      (correctionRows s w N).value (remainderFlags s w N x) := by
  let k : Fin (s+1) := ⟨(wordValue x).toNat/N, (Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  have hot : remainderFlags s w N x = fun j => decide (j = k) := by
    funext j
    unfold remainderFlags
    congr 1
    apply propext
    constructor
    · rintro ⟨lo, hi⟩
      apply Fin.ext
      have a := (Nat.le_div_iff_mul_le pos).mpr lo
      have b := (Nat.div_lt_iff_lt_mul pos).mpr hi
      change j.val = (wordValue x).toNat/N
      omega
    · rintro rfl
      exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩
  rw [hot]
  funext j
  exact parity_oneHot s w N j k

/-- Replacing the threshold lookup by native parity rows leaves the
checked final remainder unchanged on its valid input range. -/
theorem parity_remainderRead (s w n N : ℕ) (hn : n ≤ w) (x : Fin w → Bool)
    (pos : 0 < N) (bound : (wordValue x).toNat < (s+1)*N) :
    (fun j : Fin n => DepthReduction.Exact.Subtraction.addition
      (Sum.elim x (LinearWriteFast.rowValues (fun j => (correctionSupport s w N j).toList)
        (remainderFlags s w N x))) (.inr (Fin.castLE hn j))) =
      fun j => ((wordValue x).toNat % N).testBit j.val := by
  rw [parity_remainderFlags s w N x pos bound]
  exact remainderRead_correct s w n N hn x pos bound

end DepthReduction.Uniform.ShorFinalEmit
