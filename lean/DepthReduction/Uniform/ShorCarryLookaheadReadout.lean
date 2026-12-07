module

public import DepthReduction.Uniform.ShorCarryLookaheadRows
public import DepthReduction.Uniform.ShorFrameSerial
public import DepthReduction.Uniform.ShorParityComposition
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Emit parity and propagate XOR readout of computed carry terms -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCarryLookahead

open Circuit CircuitCode ShorUniform
open ShorParityEmit ShorWideCorrectionTape ShorFrameSerial TerminalSeedSerialize
open ShorIntervalSource (idleFrame idleFrame_output parallelFrame parallelFrame_output clocks_decode_rename)
open TerminalSource

set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev readoutWidth (n : ℕ) := n+n*n+n

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def parityDims : Transducer :=
  (emitUnary (N 0)).append ((emitUnary len).append (emitUnary len))

private theorem parityDims_output (t : Input) : parityDims.output t = dimensions 0 t.length t.length := by
  rw [parityDims,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    Input.append_ofList,Input.append_ofList,len_eval,show (N 0).eval t 0 = 0 from smallQuery_eval 0 _ _]
  rfl

private def emitParityPad : Transducer :=
  parallelFrame (idleFrame len) (ShorParityEmit.emit.comp parityDims)

def paddedParityCode (n : ℕ) : CircuitCode :=
  ⟨readoutWidth n,(schedule 0 n n).clocks.map (List.map (GateCode.mapWires (n+·)))⟩

private theorem emitParityPad_output (t : Input) :
    emitParityPad.output t = Input.ofList (paddedParityCode t.length).bits := by
  have idle := idleFrame_output len t
  rw [len_eval] at idle
  have parity : (ShorParityEmit.emit.comp parityDims).output t = Input.ofList (schedule 0 t.length t.length).bits := by
    rw [Transducer.comp_output,parityDims_output,ShorParityEmit.emit_output]
  rw [emitParityPad,parallelFrame_output _ _ _ _ _ idle parity]
  simp only [parallelCode,parallelRows,paddedParityCode]
  have w : t.length+(schedule 0 t.length t.length).width=readoutWidth t.length := by
    change t.length+(0+t.length*t.length+t.length) = t.length+t.length*t.length+t.length
    omega
  rw [w]

def propCopyOrigin (n : ℕ) (j : Fin n) : Option (Fin (n+n*n)) :=
  some (j.castLE (Nat.le_add_right _ _))

private def emitPropCopy : Transducer :=
  emitScatter (add len (mul len len)) len (add (positionQuery 2) (N 1))

def propCopyProgram (n : ℕ) : Program (Fin (readoutWidth n)) :=
  [(generatedLayer (propCopyOrigin n)).rename finSumFinEquiv.toEmbedding]

private theorem emitPropCopy_output (t : Input) :
    emitPropCopy.output t = Input.ofList (encode (propCopyProgram t.length)).bits := by
  refine emitScatter_output _ _ _ _ _ ?_ (len_eval _ _) ?_
  · simp [add,mul,len_eval,Query.eval,Arith.eval]
  · intro j
    have eq := positionQuery_eval 2 t j.val (j.isLt.trans_le (by nlinarith : t.length ≤ (t.length+2)^2))
    simp [add,Query.eval,Arith.eval,N,eq,propCopyOrigin]

/-- First XOR the parity of the term columns, then XOR the corresponding
propagate flag, keeping both source banks intact. -/
@[no_expose] def emitAddReadout : Transducer := serialGen emitParityPad emitPropCopy

def addReadoutCode (n : ℕ) : CircuitCode :=
  ⟨readoutWidth n,(paddedParityCode n).clocks++(encode (propCopyProgram n)).clocks⟩

theorem emitAddReadout_output (t : Input) :
    emitAddReadout.output t = Input.ofList (addReadoutCode t.length).bits := by
  exact serialGen_output _ _ _ (paddedParityCode t.length) (encode (propCopyProgram t.length))
    rfl (emitParityPad_output t) (emitPropCopy_output t)

def parityPorts (n : ℕ) : Fin (0+n*n+n) ↪ Fin (readoutWidth n) where
  toFun j := ⟨n+j.val, by
    have := j.isLt
    change n+j.val < n+n*n+n
    omega⟩
  inj' := by intro i j h; apply Fin.ext; have q := congrArg Fin.val h; dsimp at q; omega

def addReadoutProgram (n : ℕ) : Program (Fin (readoutWidth n)) :=
  (nativeProgram 0 n n).map (Layer.rename (parityPorts n)) ++ propCopyProgram n

theorem addReadoutCode_decode (n : ℕ) : (addReadoutCode n).decode = some (addReadoutProgram n) := by
  have d := clocks_decode_rename (parityPorts n) (n+·) (fun _ => rfl)
    (schedule 0 n n).clocks (nativeProgram 0 n n) (schedule_decode _ _ _)
  have e := decode_encode (propCopyProgram n)
  change ((paddedParityCode n).clocks++(encode (propCopyProgram n)).clocks).mapM
    (decodeClock (readoutWidth n)) = _
  rw [List.mapM_append]
  change ((paddedParityCode n).clocks.mapM (decodeClock (readoutWidth n))).bind _ = _
  rw [show (paddedParityCode n).clocks.mapM (decodeClock (readoutWidth n)) =
    some ((nativeProgram 0 n n).map (Layer.rename (parityPorts n))) from d]
  change ((encode (propCopyProgram n)).clocks.mapM (decodeClock (readoutWidth n))) = _ at e
  rw [e]
  rfl

theorem addReadoutProgram_depth (n : ℕ) : depth (addReadoutProgram n) = 4 := by
  have d : (nativeProgram 0 n n).length = 3 := nativeProgram_depth _ _ _
  simp [addReadoutProgram,propCopyProgram,depth,d]

theorem emitAddReadout_read (t : Input) :
    read (emitAddReadout.output t).toList = some ⟨readoutWidth t.length,addReadoutProgram t.length⟩ := by
  rw [emitAddReadout_output,Input.toList_ofList,read_bits,addReadoutCode_decode]
  rfl

theorem emitAddReadout_workspace : ∃ C, ∀ n, emitAddReadout.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitAddReadout.workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorCarryLookahead
