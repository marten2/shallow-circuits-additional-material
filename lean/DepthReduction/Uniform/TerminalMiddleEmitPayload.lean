module

public import DepthReduction.Uniform.TerminalMiddleEmitMetadata

/-! # Raw monomial bank to native middle clocks -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMiddleEmit

open Circuit CircuitCode CounterEmission SerializedScan TerminalMiddleBank TerminalOriginTape

def middlePayload (n : ℕ) (bank : List (List ℕ)) : List Bool :=
  (middleBankCode bank).clocks.flatMap (shiftedRowBits n)

def emitPayload : Code 12 := .seq readBankMetadata emitMiddleClocks

def middlePayloadSerializer : Transducer where
  lengthQuery := .counter ⟨11, 11, .seq emitPayload (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11, 11, .seq emitPayload (.set 0 (.reg 7))⟩

theorem emitPayload_correct {cap : ℕ} (n : ℕ) (bank : List (List ℕ)) (pos : ℕ)
    (hcap : 49 < cap) (hp : pos < cap) (s : Fin 12 → Fin cap)
    (degree : ∀ term ∈ bank, term.length ≤ 12) (fit : (rawTape n bank).length < cap)
    (room : (middlePayload n bank).length < cap) (shiftFit : n + wireOffset bank < cap)
    (atClock : (s 2).val = 0) (start : (s 5).val = 0) :
    Captured (middlePayload n bank) pos (emitPayload.run (by omega : 0 < cap) (rawTape n bank) pos s) := by
  let u := readBankMetadata.run (by omega : 0 < cap) (rawTape n bank) pos s
  obtain ⟨shift, count, rawStart, _, depth, frame₂, frame₅, _⟩ :=
    readBankMetadata_correct n bank pos hcap s degree fit (by omega)
  have eShift : (u 4).val = n := shift
  have eCursor : (u 8).val = (putNat n ++ putNat bank.length).length := rawStart
  have init : Captured [] pos u := ⟨(congrArg Fin.val frame₅).trans start, by simp⟩
  have tape : rawTape n bank = Input.ofList
      ((putNat n ++ putNat bank.length) ++ bank.flatMap putTerm ++ []) := by
    simp [rawTape, putList, List.append_assoc]
  obtain ⟨_, _, _, _, out⟩ := emitMiddleClocks_correct (rawTape n bank) pos hcap hp u bank
    degree count _ [] [] depth ((congrArg Fin.val frame₂).trans atClock) tape fit eCursor init
    (by simpa only [List.nil_append, eShift, middlePayload] using room)
    (by simpa only [eShift] using shiftFit)
  simpa only [middlePayload, List.nil_append, eShift, emitPayload, Code.run] using out

private def shiftEmbedding (n w : ℕ) : Fin w ↪ Fin (n+w) :=
  ⟨fun i => ⟨n+i.val, by have := i.isLt; omega⟩, fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

private theorem shiftedEncoding_clocks (n : ℕ) (bank : List (List ℕ)) :
    (CircuitCode.encode ((numberedMiddle bank).map
      (Layer.rename (shiftEmbedding n (TerminalOrigins.bankSlots bank).length)))).clocks =
      (middleBankCode bank).clocks.map (List.map (GateCode.mapWires (n + ·))) := by
  simp only [CircuitCode.encode, middleBankCode, List.map_map, Function.comp_def, Layer.rename]
  apply List.map_congr_left
  intro l _
  apply List.map_congr_left
  intro g _
  exact encode_rename_offset n _ (fun _ => rfl) g

theorem rawTape_size_bounds (n : ℕ) (bank : List (List ℕ)) :
    let len := (rawTape n bank).length
    2 ≤ len ∧ n ≤ len ∧ bank.length ≤ len ∧ wireOffset bank ≤ 2*len := by
  have same : wireOffset bank = bankWidth bank := by
    induction bank with
    | nil => rfl
    | cons t ts ih => simp only [wireOffset_cons, bankWidth_cons, ih]
  have sub : (bank.flatMap putTerm).length ≤ (rawTape n bank).length := by
    simp [rawTape, Input.ofList, putList]
    omega
  have width := (bankWidth_bound bank).trans (Nat.mul_le_mul_left _ sub)
  refine ⟨?_, ?_, ?_, same ▸ width⟩ <;> simp [rawTape, Input.ofList, putList, putNat] <;> omega

private theorem gateSum_le (rows : List (List GateCode)) (b : ℕ)
    (hb : ∀ row ∈ rows, (row : List GateCode).length ≤ b) :
    (rows.map List.length).sum ≤ rows.length * b := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have tail := ih (fun r hr => hb r (by simp [hr]))
    have head := hb row (by simp)
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
      Nat.add_le_add head tail

set_option maxHeartbeats 800000 in
theorem middlePayload_length_bound (n : ℕ) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) :
    (middlePayload n bank).length < ((rawTape n bank).length + 2)^12 := by
  let len := (rawTape n bank).length
  obtain ⟨len₂, hn, bankLen, bw⟩ := rawTape_size_bounds n bank
  change 2 ≤ len at len₂
  change n ≤ len at hn
  change bank.length ≤ len at bankLen
  change wireOffset bank ≤ 2*len at bw
  let w := (TerminalOrigins.bankSlots bank).length
  have wEq : w = wireOffset bank := middleBankCode_width bank
  let p := (numberedMiddle bank).map (Layer.rename (shiftEmbedding n w))
  have rowsEq := shiftedEncoding_clocks n bank
  change (CircuitCode.encode p).clocks = _ at rowsEq
  have real : ((CircuitCode.encode p).clocks.flatMap (putList putGate)).length =
      (middlePayload n bank).length := by
    rw [rowsEq, List.flatMap_map]
    rfl
  have lePayload : (middlePayload n bank).length ≤ (CircuitCode.encode p).bits.length := by
    rw [← real]
    simp only [CircuitCode.bits, putList, List.length_append]
    omega
  have clocksBound := (middleBankCode_bounds bank degree).2.1
  have pLen : p.length ≤ 49 := by
    have same := congrArg List.length rowsEq
    simp only [CircuitCode.encode, List.length_map] at same
    exact same.trans_le clocksBound
  have rowBound (row : List GateCode) (mem : row ∈ (middleBankCode bank).clocks) :
      row.length ≤ 25 * bank.length := by
    obtain ⟨i, hi, atRow⟩ := List.mem_iff_getElem.mp mem
    have atRow' : (middleBankCode bank).clocks[i]? = some row := by
      rw [List.getElem?_eq_getElem hi, atRow]
    have rt := middleBankCode_row_count bank i
    simp only [atRow', Option.getD_some] at rt
    exact rt ▸ (middleBankCode_bounds bank degree).2.2 i
  have rowsSum := gateSum_le (middleBankCode bank).clocks (25 * bank.length) rowBound
  have pSumEq : (p.map fun l => l.gates.length).sum =
      (((middleBankCode bank).clocks).map List.length).sum := by
    have same := congrArg (fun rows : List (List GateCode) => (rows.map List.length).sum) rowsEq
    simpa only [CircuitCode.encode, List.map_map, Function.comp_def, List.length_map] using same
  have pSum : (p.map fun l => l.gates.length).sum ≤ 1225 * len := by
    rw [pSumEq]
    refine rowsSum.trans ?_
    have mult := Nat.mul_le_mul clocksBound (Nat.mul_le_mul_left 25 bankLen)
    convert mult using 1; ring
  have width : n + w ≤ 3 * len := by omega
  have sq := Nat.mul_le_mul width width
  have factor : (n+w)*(n+w) + 2*(n+w) + 7 ≤ 22*(len+2)^2 := by nlinarith
  have product := Nat.mul_le_mul pSum factor
  have size : (CircuitCode.encode p).bits.length ≤ 30000*(len+2)^3 := by
    have le := CircuitCode.bits_encode_length_le p
    nlinarith only [le, product, width, pLen, len₂]
  have power : 30000*(len+2)^3 < (len+2)^12 := by
    rw [show 12 = 9 + 3 by decide, Nat.pow_add]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by omega))
    exact (by decide : 30000 < 4^9).trans_le (Nat.pow_le_pow_left (by omega) 9)
  exact (lePayload.trans size).trans_lt power

theorem middlePayloadSerializer_run (n : ℕ) (bank : List (List ℕ))
    (degree : ∀ term ∈ bank, term.length ≤ 12) :
    middlePayloadSerializer.output (rawTape n bank) = Input.ofList (middlePayload n bank) := by
  let input := rawTape n bank
  let out := Input.ofList (middlePayload n bank)
  let cap := (input.length + 2)^12
  obtain ⟨len₂, hn, _, bw⟩ := rawTape_size_bounds n bank
  change 2 ≤ input.length at len₂
  change n ≤ input.length at hn
  change wireOffset bank ≤ 2*input.length at bw
  have large : (input.length+2)^3 ≤ cap :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hcap : 49 < cap := (by decide : 49 < 4^3).trans_le
    ((Nat.pow_le_pow_left (by omega : 4 ≤ input.length+2) 3).trans large)
  have grow : 3*input.length < (input.length+2)^3 := by
    rw [show 3 = 2 + 1 by decide, Nat.pow_succ]
    have base : 4 ≤ (input.length+2)^2 := (by decide : 4 ≤ 2^2).trans
      (Nat.pow_le_pow_left (by omega) 2)
    exact (show 3*input.length < 4*(input.length+2) by omega).trans_le
      (Nat.mul_le_mul_right _ base)
  have fitShift : n + wireOffset bank < cap := by omega
  have fit : input.length < cap := by omega
  have room : out.length < cap := middlePayload_length_bound n bank degree
  let ok : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0, ok⟩
  have value (pos : ℕ) (hp : pos < cap) :=
    emitPayload_correct n bank pos hcap hp s degree fit room fitShift rfl rfl
  have len : (middlePayloadSerializer.output input).length = out.length := by
    let u := emitPayload.run ok input 0 s
    change (Function.update u 0 (u 5) 0).val = _
    rw [Function.update_self]
    exact (value 0 ok).1
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have bit := (value pos (here.trans room)).2 here
    have inside : pos < (middlePayloadSerializer.output input).length := by rwa [len]
    simp only [Input.read, dite_eq_left inside]
    change ((emitPayload.run ok input pos s) 7).val.testBit 0 = out.read pos
    rw [bit]
    cases out.read pos <;> rfl
  · have h : ¬ pos < (middlePayloadSerializer.output input).length := by simpa only [len] using here
    simp only [Input.read, dite_eq_right h, dite_eq_right here]

theorem middlePayloadSerializer_workspace :
    ∃ c : ℕ, ∀ len, middlePayloadSerializer.workspaceBits len ≤ c * Nat.clog 2 (len+2) :=
  ⟨_, middlePayloadSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalMiddleEmit
