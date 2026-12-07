module

public import DepthReduction.Uniform.TerminalScatterEmitBank
public import DepthReduction.Uniform.TerminalMiddleEmitPayload

/-! # Stream a terminal bank in its numbered native layout -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSerializedBank

open Circuit CircuitCode TerminalCompose TerminalMiddle TerminalMiddleBank TerminalOriginTape TerminalScatterEmit
open TerminalOrigins

theorem middleBankCode_map_literals {α β : Type} (f : α → β) (bank : List (List α)) :
    middleBankCode (bank.map (List.map f)) = middleBankCode bank := by
  induction bank with
  | nil => rfl
  | cons t bank ih =>
    simp only [List.map_cons,middleBankCode_cons,ih,
      monomialCode_arity (t.map f),List.length_map,← monomialCode_arity t]

/-- The complete output header contains the width and the exact number
of occupied clock rows, with one load and one unload row. -/
def bankHeader (n : ℕ) (bank : List (List ℕ)) : List Bool :=
  putNat (n+bankWidth bank) ++ putNat ((middleBankCode bank).clocks.length+2)

def shiftedMiddleBytes (n : ℕ) (bank : List (List ℕ)) : List Bool :=
  (middleBankCode bank).clocks.flatMap (fun row =>
    putList putGate (row.map (GateCode.mapWires (n + ·))))

theorem terminalBankCode_bits {n : ℕ} (bank : Bank.Poly (Fin n)) :
    let raw := bank.map (List.map Fin.val)
    (terminalBankCode bank).bits =
      bankHeader n raw ++ putList putGate (bankScatterRow bank) ++
        shiftedMiddleBytes n raw ++ putList putGate (bankScatterRow bank) := by
  let raw := bank.map (List.map Fin.val)
  have mid : middleBankCode raw = middleBankCode bank := middleBankCode_map_literals Fin.val bank
  have widths : bankWidth raw = (bankSlots bank).length := by
    have typed : (middleBankCode bank).width = (bankSlots bank).length := rfl
    have rawWidth : (middleBankCode raw).width = bankWidth raw := rfl
    rw [← rawWidth,mid,typed]
  change (terminalBankCode bank).bits =
    bankHeader n raw ++ putList putGate (bankScatterRow bank) ++ shiftedMiddleBytes n raw ++
      putList putGate (bankScatterRow bank)
  unfold bankHeader shiftedMiddleBytes
  rw [widths,mid]
  have depth : 1 + ((middleBankCode bank).clocks.length + 1) =
      (middleBankCode bank).clocks.length + 2 := by omega
  simp only [terminalBankCode,CircuitCode.bits,CircuitCode.parallelCode,CircuitCode.parallelRows,
    putList,List.length_append,List.length_cons,List.length_nil,List.length_map,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map,List.append_assoc,Nat.zero_add,
    depth]
  rfl

/-- Combining the four output streams uses the fixed append scheduler:
no generated row or output prefix is retained in work space. -/
def assembleBank (header middle : Transducer) : Transducer :=
  ((header.append bankRowSerializer).append middle).append bankRowSerializer

theorem assembleBank_output {n : ℕ} (bank : Bank.Poly (Fin n)) (header middle : Transducer)
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12)
    (head : header.output (rawTape n (bank.map (List.map Fin.val))) =
      Input.ofList (bankHeader n (bank.map (List.map Fin.val))))
    (mid : middle.output (rawTape n (bank.map (List.map Fin.val))) =
      Input.ofList (shiftedMiddleBytes n (bank.map (List.map Fin.val)))) :
    (assembleBank header middle).output (rawTape n (bank.map (List.map Fin.val))) =
      Input.ofList (terminalBankCode bank).bits := by
  simp only [assembleBank,Transducer.append_output,head,mid,bankRowSerializer_nativeBank bank arity,
    Input.append_ofList,terminalBankCode_bits]

open CounterEmission

/-- Emit the wire and clock counts from their two checked metadata fields. -/
def emitHeader : Code 12 :=
  .seq (emitNumber (.arith .add (.reg 4) (.reg 6)))
    (emitNumber (.arith .add (.reg 1) (.const 2)))

theorem emitHeader_correct {cap : ℕ} (n width clocks : ℕ) (input : Input) (pos : ℕ)
    (hcap : 2 < cap) (posFits : pos < cap) (s : Fin 12 → Fin cap)
    (logical : (s 4).val = n) (work : (s 6).val = width) (depth : (s 1).val = clocks)
    (initial : Captured [] pos s) (fit : (putNat (n+width) ++ putNat (clocks+2)).length < cap) :
    let t := emitHeader.run (by omega : 0 < cap) input pos s
    Captured (putNat (n+width) ++ putNat (clocks+2)) pos t := by
  let hp : 0 < cap := by omega
  let value : Expr 12 := .arith .add (.reg 4) (.reg 6)
  let t := (emitNumber value).run hp input pos s
  have two : 2 < cap := hcap
  have wfit : n+width < cap := by simp [putNat] at fit; omega
  have dfit : clocks+2 < cap := by simp [putNat] at fit; omega
  have v : (value.eval hp input pos s).val = n+width := by
    simp only [value,Expr.eval,Arith.eval,logical,work,Nat.mod_eq_of_lt wfit]
  obtain ⟨capT,frame⟩ := emitNumber_correct input pos (by omega : 1 < cap) posFits s
    value (n+width) v [] initial (by simp only [List.length_append,List.length_nil,Nat.zero_add] at fit ⊢; omega)
  have out : Captured (putNat (n+width)) pos t := by simpa only [List.nil_append] using capT
  have dT : (t 1).val = clocks := (congrArg Fin.val (frame 1 (by decide) (by decide) (by decide))).trans depth
  have next : ((Expr.arith .add (.reg 1) (.const 2)).eval hp input pos t).val = clocks+2 := by
    simp only [Expr.eval,Arith.eval,dT,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt dfit]
  exact (emitNumber_correct input pos (by omega : 1 < cap) posFits t
    (.arith .add (.reg 1) (.const 2)) (clocks+2) next _ out (by simpa only [List.length_append] using fit)).1

theorem headerWorkspaceBounds (n : ℕ) (bank : List (List ℕ))
    (arity : ∀ t ∈ bank, (t : List ℕ).length ≤ 12) :
    let size := (rawTape n bank).length
    let cap := (size+2)^5
    49 < cap ∧ size < cap ∧ bankWidth bank < cap ∧ (bankHeader n bank).length < cap := by
  let size := (rawTape n bank).length
  let cap := (size+2)^5
  have h := bankWidth_bound bank
  have hin : n+2+(bank.flatMap putTerm).length ≤ size := by
    simp [size,rawTape,Input.ofList,putNat,putList]
    omega
  have q := (middleBankCode_bounds bank arity).2.1
  have grow : 16*(size+2) ≤ cap := by
    rw [show cap = (size+2)^4 * (size+2) from rfl]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ size+2) 4)
  change 49 < cap ∧ size < cap ∧ bankWidth bank < cap ∧ (bankHeader n bank).length < cap
  refine ⟨by omega,by omega,by omega,?_⟩
  simp [bankHeader,putNat]
  omega

/-- Run the fixed header emission after the bank metadata scan. -/
def headerSerializer (scan : Code 12) : Transducer where
  lengthQuery := .counter ⟨11,4,.seq (.seq scan emitHeader) (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11,4,.seq (.seq scan emitHeader) (.set 0 (.reg 7))⟩

theorem headerSerializer_output_of_metadata (scan : Code 12) (n : ℕ) (bank : List (List ℕ))
    (arity : ∀ t ∈ bank, (t : List ℕ).length ≤ 12)
    (fields :
      let input := rawTape n bank
      let cap := (input.length+2)^5
      ∀ (pos : ℕ), pos < cap →
      let hp : 0 < cap := by positivity
      let s := scan.run hp input pos (fun _ => ⟨0,hp⟩)
      (s 4).val = n ∧ (s 6).val = bankWidth bank ∧
        (s 1).val = (middleBankCode bank).clocks.length ∧ (s 5).val = 0) :
    (headerSerializer scan).output (rawTape n bank) = Input.ofList (bankHeader n bank) := by
  let input := rawTape n bank
  let out := Input.ofList (bankHeader n bank)
  let cap := (input.length+2)^5
  obtain ⟨large,_,_,size⟩ := headerWorkspaceBounds n bank arity
  have hcap : 49 < cap := large
  have fit : out.length < cap := size
  let hp : 0 < cap := by omega
  let step (pos : ℕ) := scan.run hp input pos (fun _ => ⟨0,hp⟩)
  have inv (pos : ℕ) (within : pos < cap) :
      Captured (bankHeader n bank) pos (emitHeader.run hp input pos (step pos)) := by
    obtain ⟨logical,work,depth,start⟩ := fields pos within
    exact emitHeader_correct n (bankWidth bank) (middleBankCode bank).clocks.length input pos
      (by omega) within (step pos) logical work depth ⟨start,fun h => (Nat.not_lt_zero _ h).elim⟩ size
  have len : ((headerSerializer scan).output input).length = out.length := by
    let s := emitHeader.run hp input 0 (step 0)
    change (Function.update s 0 (s 5) 0).val = _
    rw [Function.update_self]
    exact (inv 0 hp).1
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have before : pos < ((headerSerializer scan).output input).length := by rwa [len]
    have v := (inv pos (here.trans fit)).2 here
    simp only [Input.read,dite_eq_left before]
    change ((headerSerializer scan).bitQuery.eval input pos).testBit 0 = out.read pos
    let s := emitHeader.run hp input pos (step pos)
    change (Function.update s 0 (s 7) 0).val.testBit 0 = _
    rw [Function.update_self]
    have bit : (s 7).val = (out.read pos).toNat := v
    rw [bit]
    cases out.read pos <;> rfl
  · have before : ¬ pos < ((headerSerializer scan).output input).length := by rwa [len]
    simp only [Input.read,dite_eq_right before,dite_eq_right here]

open TerminalMiddleEmit

def bankHeaderSerializer : Transducer := headerSerializer readBankMetadata

theorem bankHeaderSerializer_output (n : ℕ) (bank : List (List ℕ))
    (arity : ∀ t ∈ bank, (t : List ℕ).length ≤ 12) :
    bankHeaderSerializer.output (rawTape n bank) = Input.ofList (bankHeader n bank) := by
  apply headerSerializer_output_of_metadata readBankMetadata n bank arity
  dsimp only
  intro pos _
  let cap := ((rawTape n bank).length+2)^5
  obtain ⟨hl,hf,hw,_⟩ := headerWorkspaceBounds n bank arity
  have high : 49 < cap := hl
  have eqWidth : bankWidth bank = wireOffset bank := middleBankCode_width bank
  let init : Fin 12 → Fin cap := fun _ => ⟨0,by omega⟩
  obtain ⟨n₄,_,_,b₆,d₁,_,f₅,_⟩ := readBankMetadata_correct n bank pos high init arity
    hf (by rwa [← eqWidth])
  exact ⟨n₄,b₆.trans eqWidth.symm,d₁,congrArg Fin.val f₅⟩


/-- Fixed raw-bank compiler for the native scatter, middle, and unload. -/
def terminalBankSerializer : Transducer :=
  assembleBank bankHeaderSerializer middlePayloadSerializer

theorem terminalBankSerializer_output {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    terminalBankSerializer.output (rawTape n (bank.map (List.map Fin.val))) =
      Input.ofList (terminalBankCode bank).bits := by
  have rawArity : ∀ t ∈ bank.map (List.map Fin.val), (t : List ℕ).length ≤ 12 := by
    intro t h
    obtain ⟨term,mem,rfl⟩ := List.mem_map.mp h
    exact (List.length_map ..).trans_le (arity term mem)
  apply assembleBank_output bank bankHeaderSerializer middlePayloadSerializer arity
  · exact bankHeaderSerializer_output n _ rawArity
  · exact middlePayloadSerializer_run n _ rawArity

theorem terminalBankSerializer_compute {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    terminalBankSerializer.compute (putNat n ++ putList putTerm (bank.map (List.map Fin.val))) =
      (terminalBankCode bank).bits := by
  change (terminalBankSerializer.output (rawTape n (bank.map (List.map Fin.val)))).toList = _
  rw [terminalBankSerializer_output bank arity,Input.toList_ofList]

/-- The emitted bits are accepted by the ordinary circuit parser and
recover the checked native terminal bank. -/
theorem terminalBankSerializer_read {n : ℕ} (bank : Bank.Poly (Fin n))
    (arity : ∀ t ∈ bank, (t : List (Fin n)).length ≤ 12) :
    CircuitCode.read (terminalBankSerializer.compute (putNat n ++
      putList putTerm (bank.map (List.map Fin.val)))) =
        some ⟨n+(bankSlots bank).length,terminalBankProgram bank⟩ := by
  rw [terminalBankSerializer_compute bank arity, ← terminalBankCode_encode,CircuitCode.read_encode_bits]

theorem terminalBankSerializer_workspace :
    ∃ C : ℕ, ∀ size, terminalBankSerializer.workspaceBits size ≤ C*Nat.clog 2 (size+2) :=
  ⟨_,terminalBankSerializer.workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSerializedBank
