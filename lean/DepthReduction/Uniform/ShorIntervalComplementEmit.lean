module

public import DepthReduction.Uniform.ShorIntervalFrameEmit

/-! # Source-driven complement clocks for native interval readout -/

@[expose] public section

namespace DepthReduction.Uniform.ShorIntervalSource

open Circuit CircuitCode ShorUniform ShorWideCorrectionTape
open ShorProductCandidateTape ShorProductCoefficientStream

private def address : Query := .counter ⟨0,6,.set 0 .position⟩

/-- Every literal receives the same H or S; all other frame wires are idle. -/
def complementClock (w : ℕ) (phase : Bool) : List GateCode :=
  (List.range (literalWires w)).map fun j =>
    if phase then .S (railWires w+j) else .H (railWires w+j)

private def literalField (phase : Bool) : Query :=
  .arithAt .add
    (.arithAt .mul (.arithAt .mod address (smallConstant 2))
      (.arithAt .add railWidthQuery (.arithAt .div address (smallConstant 2))))
    (.arithAt .mul (.arithAt .sub (smallConstant 1) (.arithAt .mod address (smallConstant 2)))
      (smallConstant phase.toNat))

private def clockPayload (phase : Bool) : Transducer :=
  (emitUnary literalWidthQuery).append
    (unaryBank (.arithAt .mul literalWidthQuery (smallConstant 2)) (literalField phase))

private theorem addressFit (src : Source) : 2*literalWires src.paddedWidth ≤ (src.tape.length+2)^7 := by
  let B := src.tape.length+2
  let w := src.paddedWidth
  have len := src.tape_length
  have b : 2 ≤ B := by dsimp [B]; omega
  have wl : w+1 ≤ 2*B := by unfold w Source.paddedWidth B; omega
  have localWidth : w+1 ≤ B^2 := wl.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ b)
  have literal : literalWires w ≤ B^6 := by
    change (w+1)*w*(w+1) ≤ _
    have lower : w ≤ B^2 := (Nat.le_succ _).trans localWidth
    exact (Nat.mul_le_mul (Nat.mul_le_mul localWidth lower) localWidth).trans_eq (by ring)
  exact (Nat.mul_le_mul b literal).trans_eq (by ring)

private theorem evenField (src : Source) (phase : Bool) (i : ℕ)
    (hi : i < literalWires src.paddedWidth) : (literalField phase).eval src.tape (i*2) = phase.toNat := by
  have ai : address.eval src.tape (i*2) = i*2 :=
    Nat.mod_eq_of_lt ((show i*2 < 2*literalWires src.paddedWidth by omega).trans_le (addressFit src))
  have tag : (smallConstant phase.toNat).eval src.tape (i*2) = phase.toNat :=
    smallConstant_eval _ _ _ (by cases phase <;> decide)
  change address.eval src.tape (i*2) % (smallConstant 2).eval src.tape (i*2) * _ +
    ((smallConstant 1).eval src.tape (i*2) - address.eval src.tape (i*2) % (smallConstant 2).eval src.tape (i*2)) *
    (smallConstant phase.toNat).eval src.tape (i*2) = _
  rw [ai,tag,smallConstant_eval _ _ _ (by decide : 2 < 32),smallConstant_eval _ _ _ (by decide : 1 < 32)]
  simp

private theorem oddField (src : Source) (phase : Bool) (i : ℕ)
    (hi : i < literalWires src.paddedWidth) : (literalField phase).eval src.tape (i*2+1) = railWires src.paddedWidth+i := by
  have ai : address.eval src.tape (i*2+1) = i*2+1 :=
    Nat.mod_eq_of_lt ((show i*2+1 < 2*literalWires src.paddedWidth by omega).trans_le (addressFit src))
  change address.eval src.tape (i*2+1) % (smallConstant 2).eval src.tape (i*2+1) *
      (railWidthQuery.eval src.tape (i*2+1) + address.eval src.tape (i*2+1) / (smallConstant 2).eval src.tape (i*2+1)) +
    ((smallConstant 1).eval src.tape (i*2+1) - address.eval src.tape (i*2+1) % (smallConstant 2).eval src.tape (i*2+1)) *
    (smallConstant phase.toNat).eval src.tape (i*2+1) = _
  rw [ai,railWidthQuery_eval,smallConstant_eval _ _ _ (by decide : 2 < 32),smallConstant_eval _ _ _ (by decide : 1 < 32)]
  have r : (i*2+1)%2 = 1 := by omega
  have q : (i*2+1)/2 = i := by omega
  simp [r,q]

private theorem split_pairs {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.range (n*2)).flatMap f = (List.range n).flatMap (fun i => f (i*2) ++ f (i*2+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : List.range (n*2+2) = List.range (n*2) ++ [n*2,n*2+1] := by
      rw [List.range_add,show List.range 2 = [0,1] by decide]
      simp
    rw [Nat.succ_mul,step,List.flatMap_append,ih]
    simp [show List.range (n+1) = List.range n ++ [n] from List.range_succ]

private theorem clockPayload_output (src : Source) (phase : Bool) :
    (clockPayload phase).output src.tape = Input.ofList (putList putGate (complementClock src.paddedWidth phase)) := by
  let t := src.tape
  let w := src.paddedWidth
  have count : (.arithAt .mul literalWidthQuery (smallConstant 2) : Query).eval t 0 = literalWires w*2 := by
    change literalWidthQuery.eval t 0 * (smallConstant 2).eval t 0 = _
    rw [literalWidthQuery_eval,smallConstant_eval _ _ _ (by decide)]
  rw [clockPayload,Transducer.append_output,emitUnary_output,unaryBank_output,Input.append_ofList,
    literalWidthQuery_eval,count]
  congr 1
  simp only [complementClock,putList,List.length_map,List.length_range,List.flatMap_map]
  congr 1
  rw [split_pairs]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [evenField src phase i (List.mem_range.mp hi),oddField src phase i (List.mem_range.mp hi)]
  cases phase <;> rfl

/-- Exactly the six-clock native X schedule, including its two empty tail clocks. -/
def complementFrameCode (src : Source) : CircuitCode :=
  let w := src.paddedWidth
  ⟨frameWidth w,[complementClock w false,complementClock w true,complementClock w true,
    complementClock w false,[],[]]⟩

@[no_expose] def emitComplementFrame : Transducer :=
  (emitUnary frameWidthQuery).append ((emitUnary (smallConstant 6)).append
    ((clockPayload false).append ((clockPayload true).append ((clockPayload true).append
      ((clockPayload false).append ((emitUnary (smallConstant 0)).append (emitUnary (smallConstant 0))))))))

theorem emitComplementFrame_output (src : Source) :
    emitComplementFrame.output src.tape = Input.ofList (complementFrameCode src).bits := by
  simp only [emitComplementFrame,Transducer.append_output,emitUnary_output,frameWidthQuery_eval,
    clockPayload_output,Input.append_ofList,smallConstant_eval _ _ _ (by decide : 0 < 32),
    smallConstant_eval _ _ _ (by decide : 6 < 32)]
  rfl

/-- The literal bank is immediately after the positive, complementary, and true rails. -/
def complementEmbedding (w : ℕ) : Fin (literalWires w) ↪ Fin (frameWidth w) where
  toFun j := ⟨railWires w + j.val, by
    change railWires w+j.val < railWires w+literalWires w+flagWidth w+rowBankWidth w
    have h := j.isLt
    omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have q := congrArg Fin.val h
    dsimp at q
    omega

/-- The frame carries the native all-X mask on the literal bank only. -/
def complementFrameProgram (w : ℕ) : Program (Fin (frameWidth w)) :=
  (NativePauli.program (fun _ : Fin (literalWires w) => true) (fun _ => false)).map
    (Layer.rename (complementEmbedding w))

private theorem nativeComplementClock (w : ℕ) (kind : NativePauli.Kind) :
    ((NativePauli.gates kind (fun _ : Fin (literalWires w) => true)).rename
      (complementEmbedding w)).gates.map GateCode.encode =
      complementClock w (match kind with | .H => false | .S => true) := by
  have ids : (List.finRange (literalWires w)).map Fin.val = List.range (literalWires w) := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_range]
  rw [complementClock,← ids]
  cases kind <;> simp only [NativePauli.gates,Layer.rename,List.filter_true,List.map_map]
  all_goals rfl

theorem complementFrameCode_encode (src : Source) :
    complementFrameCode src = encode (complementFrameProgram src.paddedWidth) := by
  simp [complementFrameCode,complementFrameProgram,encode,NativePauli.program,nativeComplementClock]
  simp [NativePauli.gates,Layer.rename]

theorem emitComplementFrame_read (src : Source) :
    read (emitComplementFrame.output src.tape).toList =
      some ⟨frameWidth src.paddedWidth,complementFrameProgram src.paddedWidth⟩ := by
  rw [emitComplementFrame_output,Input.toList_ofList,complementFrameCode_encode,read_encode_bits]

theorem emitComplementFrame_clocks (src : Source) : (complementFrameCode src).clocks.length = 6 := rfl

theorem emitComplementFrame_gates (src : Source) :
    ((complementFrameCode src).clocks.map List.length).sum = 4*literalWires src.paddedWidth := by
  simp [complementFrameCode,complementClock]
  omega

theorem emitComplementFrame_workspace : ∃ C, ∀ n,
    emitComplementFrame.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitComplementFrame.workspaceBits_le⟩

end DepthReduction.Uniform.ShorIntervalSource
