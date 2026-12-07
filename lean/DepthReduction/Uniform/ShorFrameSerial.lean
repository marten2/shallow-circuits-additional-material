module

public import DepthReduction.Uniform.ShorIntervalFrameEmit
public import DepthReduction.Uniform.TerminalSeedSerializeBank

/-! # Source queries for native scatter and bit-flip clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorFrameSerial

open Circuit CircuitCode TerminalSource TerminalScatterEmit TerminalSeedSerialize
open ShorIntervalSource ShorWideCorrectionTape ShorProductCoefficientStream ShorProductCandidateTape

/-- Write a shared clock from its source width, destination width, and
the partial source index of each destination. Zero denotes no source. -/
def scatterTape (controls count field : Query) : Transducer :=
  (emitUnary controls).append ((emitUnary count).append (unaryBank count field))

def emitScatter (controls count field : Query) : Transducer :=
  (emitUnary (.arithAt .add controls count)).append
    ((emitUnary (smallConstant 1)).append (rowSerializer.comp (scatterTape controls count field)))

theorem scatterTape_output (controls count field : Query) (t : Input) {n m : ℕ}
    (origin : Fin m → Option (Fin n)) (hn : controls.eval t 0 = n) (hm : count.eval t 0 = m)
    (hfield : ∀ i : Fin m, field.eval t i.val = (origin i).elim 0 (fun j => j.val+1)) :
    (scatterTape controls count field).output t = originTape n (originRecords origin) := by
  have values : (List.range m).map (field.eval t) = originRecords origin := by
    apply List.ext_getElem (by simp [originRecords])
    intro j hleft hright
    have hj : j < m := by simpa using hleft
    simp only [List.getElem_map,List.getElem_range,originRecords,List.getElem_ofFn]
    exact hfield ⟨j,hj⟩
  rw [scatterTape,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    unaryBank_output,hn,hm,Input.append_ofList,Input.append_ofList]
  simp only [originTape,putList,originRecords,List.length_ofFn]
  rw [← show originRecords origin = List.ofFn _ from rfl,← values,List.flatMap_map]

theorem emitScatter_output (controls count field : Query) (t : Input) {n m : ℕ}
    (origin : Fin m → Option (Fin n)) (hn : controls.eval t 0 = n) (hm : count.eval t 0 = m)
    (hfield : ∀ i : Fin m, field.eval t i.val = (origin i).elim 0 (fun j => j.val+1)) :
    (emitScatter controls count field).output t =
      Input.ofList (encode [(generatedLayer origin).rename finSumFinEquiv.toEmbedding]).bits := by
  have add : (.arithAt .add controls count : Query).eval t 0 = n+m := by
    change controls.eval t 0 + count.eval t 0 = _
    rw [hn,hm]
  rw [emitScatter,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    Transducer.comp_output,scatterTape_output _ _ _ t origin hn hm hfield,rowSerializer_output,
    Input.append_ofList,Input.append_ofList,add,smallConstant_eval _ _ _ (by decide),scatterRows_eq_boundary]
  simp only [CircuitCode.bits,encode,List.map_cons,List.map_nil,putList,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,TerminalCompose.scatterRow_encode]

/-- Every wire in a consecutive bank receives the same native gate. -/
def allXClock (n : ℕ) (phase : Bool) : List GateCode :=
  (List.range n).map (fun i => if phase then .S i else .H i)

private def xFields (phase : Bool) : Query :=
  let pos := positionQuery 4
  .arithAt .add
    (.arithAt .mul (.arithAt .mod pos (smallConstant 2)) (.arithAt .div pos (smallConstant 2)))
    (.arithAt .mul (.arithAt .sub (smallConstant 1) (.arithAt .mod pos (smallConstant 2)))
      (smallConstant phase.toNat))

private def xPayload (width : Query) (phase : Bool) : Transducer :=
  (emitUnary width).append (unaryBank (.arithAt .mul width (smallConstant 2)) (xFields phase))

@[no_expose] def emitAllX (width : Query) : Transducer :=
  (emitUnary width).append ((emitUnary (smallConstant 6)).append
    ((xPayload width false).append ((xPayload width true).append ((xPayload width true).append
      ((xPayload width false).append ((emitUnary (smallConstant 0)).append (emitUnary (smallConstant 0))))))))

private theorem xFields_eval (t : Input) (phase : Bool) (i : ℕ)
    (fit : i < (t.length+2)^4) :
    (xFields phase).eval t i = (i%2)*(i/2)+(1-i%2)*phase.toNat := by
  simp only [xFields,Query.eval,Arith.eval]
  rw [positionQuery_eval _ _ _ fit,smallConstant_eval _ _ _ (by decide : 2<32),
    smallConstant_eval _ _ _ (by decide : 1<32),
    smallConstant_eval _ _ _ (by cases phase <;> decide : phase.toNat<32)]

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

private theorem xPayload_output (width : Query) (t : Input) (n : ℕ) (phase : Bool)
    (size : width.eval t 0 = n) (fit : n*2 ≤ (t.length+2)^4) :
    (xPayload width phase).output t = Input.ofList (putList putGate (allXClock n phase)) := by
  have count : (.arithAt .mul width (smallConstant 2) : Query).eval t 0 = n*2 := by
    change width.eval t 0 * (smallConstant 2).eval t 0 = _
    rw [size,smallConstant_eval _ _ _ (by decide)]
  rw [xPayload,Transducer.append_output,emitUnary_output,unaryBank_output,Input.append_ofList,size,count]
  congr 1
  simp only [allXClock,putList,List.length_map,List.length_range,List.flatMap_map]
  congr 1
  rw [split_pairs]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have h : i < n := List.mem_range.mp hi
  rw [xFields_eval t phase (i*2) (by omega),xFields_eval t phase (i*2+1) (by omega)]
  have ev : (i*2)%2 = 0 := by omega
  have od : (i*2+1)%2 = 1 := by omega
  have half : (i*2+1)/2 = i := by omega
  rw [ev,od,half]
  cases phase <;> simp [putGate]

private theorem allXClock_encode (n : ℕ) (kind : NativePauli.Kind) :
    (NativePauli.gates kind (fun _ : Fin n => true)).gates.map GateCode.encode =
      allXClock n (match kind with | .H => false | .S => true) := by
  have ids : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_range]
  rw [allXClock,← ids]
  cases kind <;> simp only [NativePauli.gates,List.filter_true,List.map_map] <;> rfl

/-- Serialize the phase-one six-clock X mask on the entire local bank.
The last two (identity) clocks are the native Pauli tail. -/
theorem emitAllX_output (width : Query) (t : Input) (n : ℕ)
    (size : width.eval t 0 = n) (fit : n*2 ≤ (t.length+2)^4) :
    (emitAllX width).output t =
      Input.ofList (encode (NativePauli.program (fun _ : Fin n => true) (fun _ => false))).bits := by
  simp only [emitAllX,Transducer.append_output,emitUnary_output,size,xPayload_output _ _ _ _ size fit,
    Input.append_ofList,smallConstant_eval _ _ _ (by decide : 0<32),smallConstant_eval _ _ _ (by decide : 6<32)]
  simp only [encode,NativePauli.program,List.map_cons,List.map_nil,allXClock_encode]
  simp [NativePauli.gates,CircuitCode.bits,putList,List.append_assoc]

end DepthReduction.Uniform.ShorFrameSerial
