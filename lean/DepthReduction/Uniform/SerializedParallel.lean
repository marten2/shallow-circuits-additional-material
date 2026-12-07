module

public import DepthReduction.Uniform.SerializedParallelHeader
public import DepthReduction.Uniform.SerializedParallelRows

/-! # Bounded-space serialized parallel circuit composition -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode SerializedEmit

def emitParallel : Code 20 := .seq parallelHeader parallelRowsCode

def parallelLength : Query := .counter ⟨19,1,emitParallel⟩

def parallelBit : Query := .counter ⟨19,1,.seq emitParallel (.set 0 (.reg 1))⟩

def parallelTransducer : Transducer := ⟨parallelLength,parallelBit⟩

private theorem emitParallel_correct (p q : CircuitCode) (pos : ℕ)
    (posFit : pos < ((parallelInput p q).length+2)^2) :
    let input := parallelInput p q
    let cap := (input.length+2)^2
    let hp : 0 < cap := by positivity
    let s : Fin 20 → Fin cap := fun _ => ⟨0,hp⟩
    let t := emitParallel.run hp input pos s
    (t 0).val = (parallelCode p q).bits.length ∧
      (t 1).val = ((Input.ofList (parallelCode p q).bits).read pos).toNat := by
  let input := parallelInput p q
  let cap := (input.length+2)^2
  have fits : input.length < cap := parallelInput_lt p q
  have room : (parallelCode p q).bits.length < cap := by
    simpa only [cap,input,parallelInput,Input.ofList,List.length_append] using parallelCode_bits_length_lt p q
  have hcap : 4 < cap := by
    have len : 0 < input.length := by
      change 0 < (p.bits ++ q.bits).length
      simp only [bits,putNat,List.length_append,List.length_replicate,List.length_singleton]
      omega
    exact (by decide : 4 < 3^2).trans_le (Nat.pow_le_pow_left (by omega) _)
  have hp : 0 < cap := by omega
  let s : Fin 20 → Fin cap := fun _ => ⟨0,hp⟩
  let u := parallelHeader.run hp input pos s
  obtain ⟨offset,bit,left,right,shiftL,shiftR,countL,countR,both⟩ :=
    parallelHeader_correct p q pos hcap posFit fits room
  have tapeL : input = Input.ofList (leftPrefix p ++ p.clocks.flatMap (putList putGate) ++ q.bits) := by
    simp only [input,parallelInput,leftPrefix,bits_header_payload p,payload,List.append_assoc]
  have tapeR : input = Input.ofList (rightPrefix p q ++ q.clocks.flatMap (putList putGate) ++ []) := by
    simp only [input,parallelInput,rightPrefix,leftPrefix,bits_header_payload q,payload,List.append_assoc,
      List.append_nil]
  have zeroShift (g : GateCode) : GateCode.mapWires (0+·) g = g := by
    cases g <;> simp [GateCode.mapWires]
  have unshift : p.clocks.map (List.map (GateCode.mapWires (0+·))) = p.clocks := by
    simp only [show GateCode.mapWires (0+·) = id from funext zeroShift]
    simp
  have exactTape : parallelPrefix p q ++ parallelPayload (u 10).val (u 11).val p.clocks q.clocks =
      (parallelCode p q).bits := by
    rw [shiftL,shiftR,parallelPayload,unshift,parallelCode_bits]
  change let t := parallelRowsCode.run hp input pos u
         (t 0).val = _ ∧ (t 1).val = _
  obtain ⟨length,captured⟩ := parallelRowsCode_correct input pos hcap posFit u p.clocks q.clocks
    (leftPrefix p) q.bits (rightPrefix p q) [] (parallelPrefix p q)
    tapeL tapeR fits left right offset bit countL countR both (by rwa [exactTape])
  exact ⟨length.trans (congrArg List.length exactTape),captured.trans
    (congrArg (fun bs => ((Input.ofList bs).read pos).toNat) exactTape)⟩

set_option maxHeartbeats 1000000 in
theorem parallelTransducer_length (p q : CircuitCode) :
    (parallelTransducer.output (parallelInput p q)).length = (parallelCode p q).bits.length := by
  have h := (emitParallel_correct p q 0 (by positivity)).1
  simpa only [Transducer.output,parallelTransducer,parallelLength,Query.eval,CounterMachine.eval,
    CounterMachine.capacity] using h

set_option maxHeartbeats 1000000 in
theorem parallelTransducer_read (p q : CircuitCode) (i : ℕ) :
    (parallelTransducer.output (parallelInput p q)).read i =
      (Input.ofList (parallelCode p q).bits).read i := by
  have len := parallelTransducer_length p q
  by_cases h : i < (parallelCode p q).bits.length
  · have posFit := h.trans (show (parallelCode p q).bits.length < ((parallelInput p q).length+2)^2 by
      simpa only [parallelInput,Input.ofList,List.length_append] using parallelCode_bits_length_lt p q)
    have inside : i < (parallelTransducer.output (parallelInput p q)).length := by rwa [len]
    rw [Input.read,dite_eq_left inside]
    change (parallelBit.eval (parallelInput p q) i).testBit 0 = _
    have hbit : parallelBit.eval (parallelInput p q) i =
        ((Input.ofList (parallelCode p q).bits).read i).toNat := by
      have h := (emitParallel_correct p q i posFit).2
      simpa only [parallelBit,Query.eval,CounterMachine.eval,CounterMachine.capacity,
        Code.run,Function.update_self,Expr.eval] using h
    rw [hbit]
    cases (Input.ofList (parallelCode p q).bits).read i <;> rfl
  · have outside : ¬ i < (parallelTransducer.output (parallelInput p q)).length := by rwa [len]
    rw [Input.read,dite_eq_right outside]
    simp [Input.read,Input.ofList,h]

/-- Raw canonical record composition includes the actual shifted right
wire fields and emits zip-padded clock rows. -/
theorem parallelTransducer_compute (p q : CircuitCode) :
    parallelTransducer.compute (p.bits ++ q.bits) = (parallelCode p q).bits := by
  unfold Transducer.compute
  rw [← Input.toList_ofList (parallelCode p q).bits]
  apply congrArg Input.toList
  exact Input.eq_of_read (parallelTransducer_length p q) (parallelTransducer_read p q)

open Circuit in
/-- The emitted layout decodes to the ordinary parallel schedule after
physical renaming to the numbered wire bank. -/
theorem parallelTransducer_encode {w v : ℕ} (p : Program (Fin w)) (q : Program (Fin v)) :
    read (parallelTransducer.compute ((encode p).bits ++ (encode q).bits)) =
      some ⟨w+v, (Circuit.parallel p q).map (Layer.rename finSumFinEquiv.toEmbedding)⟩ := by
  rw [parallelTransducer_compute,read_bits,decode_parallel_encode]
  rfl

theorem parallelTransducer_workspaceBits (n : ℕ) :
    parallelTransducer.workspaceBits n ≤
      (parallelLength.workWords*parallelLength.workDegree +
        parallelBit.workWords*parallelBit.workDegree + parallelLength.outputDegree)*Nat.clog 2 (n+2) :=
  parallelTransducer.workspaceBits_le n

end DepthReduction.Uniform.SerializedScan
