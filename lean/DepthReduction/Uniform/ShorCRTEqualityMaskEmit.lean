module

public import DepthReduction.Uniform.ShorCRTEqualityMaskQuery

/-! # Exact native Pauli-mask clock emission for CRT equality flags -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityMaskEmit

open Circuit CircuitCode ShorUniform
open ShorCRTEqualityFlags (maskBits maskPorts)
open ShorCRTEqualityCopyEmit ShorCRTEqualityMaskQuery ShorRawCRTArm ShorWideCorrectionTape
open ShorCRTBankRank ShorProductCoefficientStream ShorProductExtensionPacking TerminalSeedSerialize
open Manuscript.Pair (placeProg_eq map_rename_rename)

private def N := smallQuery

private def emitRow (phase : Bool) : Transducer :=
  (emitUnary activeCount).append (maskedUnaryBank 0 fields stride live (payload phase))

private def clock (phase : Bool) (src : Source) : List GateCode :=
  (selected (maskTape src) (maskTape src).length).map fun i =>
    if phase then .S (addressWidth src+2^addressWidth src+i) else .H (addressWidth src+2^addressWidth src+i)

private theorem flatMap_filter {α β} (p : α → Bool) (f : α → List β) (xs : List α) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

set_option maxHeartbeats 600000 in
private theorem emitRow_output (phase : Bool) (src : Source) :
    (emitRow phase).output src.tape = Input.ofList (putList putGate (clock phase src)) := by
  let t := src.tape
  have fw := fields_eval src
  have sw := stride_eval src
  have atZero (m : Transducer) : indexedOutput 0 m t 0 = m.output t := by
    simp only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  have small : ∀ i < fields.eval t 0,
      0 < live.eval t (addressOf t fields.outputDegree 0 i) →
      (payload phase).eval t (addressOf t fields.outputDegree 0 i) < stride.eval t 0 := by
    intro i hi _
    rw [(readField src i hi).2 phase,sw]
    split
    · have := Bool.toNat_le phase
      omega
    · rw [fw] at hi
      have z := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi
      change i/2 < 2^addressWidth src*(addressWidth src+1) at z
      dsimp [wholeWidth,tailWidth]
      omega
  have body : (maskedUnaryBank 0 fields stride live (payload phase)).output t =
      Input.ofList ((List.range (fields.eval t 0)).flatMap
        (fun i => if 0 < live.eval t (addressOf t fields.outputDegree 0 i)
          then putNat ((payload phase).eval t (addressOf t fields.outputDegree 0 i)) else [])) := by
    calc
      _ = indexedOutput 0 (maskedUnaryBank 0 fields stride live (payload phase)) t 0 := (atZero _).symm
      _ = _ := maskedUnaryBank_output _ _ _ _ _ _ _ (by simp) (by rw [sw]; omega) small
  rw [emitRow,Transducer.append_output,emitUnary_output,activeCount_eval,body,Input.append_ofList]
  simp only [putList,clock,List.length_map,List.flatMap_map]
  apply congrArg Input.ofList
  congr 1
  rw [fw,ShorManySum.rectangle]
  rw [selected,flatMap_filter]
  apply List.flatMap_congr
  intro i hi
  have il : i < (maskTape src).length := List.mem_range.mp hi
  have validField (j : ℕ) (hj : j<2) : i*2+j < fields.eval src.tape 0 := by rw [fw]; omega
  have r₀ := readField src (i*2+0) (validField 0 (by decide))
  have r₁ := readField src (i*2+1) (validField 1 (by decide))
  rw [show List.range 2 = [0,1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [r₀.1,r₁.1,r₀.2,r₁.2]
  have d₁ : (i*2+1)/2 = i := by omega
  have m₀ : (i*2+0)%2 = 0 := by omega
  cases phase <;> cases h : (maskTape src).read i <;>
    simp [d₁,m₀,h,putGate]

/-- Fixed native stream for the two Hadamard and two S layers, followed
by the two identity rows of the existing Pauli implementation. -/
@[no_expose] def emit : Transducer :=
  (emitUnary width).append ((emitUnary (N 6)).append
    ((emitRow false).append ((emitRow true).append ((emitRow true).append ((emitRow false).append
      ((emitUnary (N 0)).append (emitUnary (N 0))))))))

@[no_expose] def code (src : Source) : CircuitCode :=
  ⟨wholeWidth (addressWidth src),[clock false src,clock true src,clock true src,clock false src,[],[]]⟩

set_option maxHeartbeats 600000 in
theorem emit_output (src : Source) : emit.output src.tape = Input.ofList (code src).bits := by
  simp only [emit,Transducer.append_output,emitUnary_output,width_eval,emitRow_output,N,smallQuery_eval,
    Input.append_ofList,code,bits,putList,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_assoc]
  rfl

private theorem selected_eq (src : Source) :
    selected (maskTape src) (maskTape src).length =
      (((List.finRange _).filter (maskBits (addressWidth src))).map Fin.val) := by
  unfold selected
  rw [← List.map_coe_finRange_eq_range,List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro i _
  exact dite_eq_left i.isLt

noncomputable def flatMask (n : ℕ) : Program (Fin (wholeWidth n)) :=
  (ShorCRTEqualityFlags.mask n).map (Layer.rename (scatterChart n).toEmbedding)

private theorem maskAddress (n : ℕ) (i : Fin ((2^n)*(n+1))) :
    (scatterChart n (maskPorts n i)).val = n+2^n+i.val := by
  change n+(2^n+(finProdFinEquiv (finProdFinEquiv.symm i)).val) = _
  rw [Equiv.apply_symm_apply]
  omega

private theorem gateRows (phase : Bool) (src : Source) :
    let n := addressWidth src
    let k := if phase then NativePauli.Kind.S else NativePauli.Kind.H
    ((NativePauli.gates k (maskBits n)).rename
      ((maskPorts n).trans (scatterChart n).toEmbedding)).gates.map GateCode.encode = clock phase src := by
  dsimp only
  unfold clock NativePauli.gates Layer.rename
  rw [selected_eq]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  cases phase
  · change GateCode.H (scatterChart (addressWidth src) (maskPorts (addressWidth src) i)).val = _
    rw [maskAddress]
    rfl
  · change GateCode.S (scatterChart (addressWidth src) (maskPorts (addressWidth src) i)).val = _
    rw [maskAddress]
    rfl

set_option maxHeartbeats 600000 in
theorem code_encode (src : Source) : code src = encode (flatMask (addressWidth src)) := by
  rw [flatMask,ShorCRTEqualityFlags.mask,placeProg_eq,map_rename_rename]
  unfold code encode NativePauli.program
  simp only [List.map_cons,List.map_nil]
  have r₀ := gateRows false src
  have r₁ := gateRows true src
  simp only [Bool.false_eq_true,ite_false,ite_true] at r₀ r₁
  rw [r₀,r₁]
  have zero (k : NativePauli.Kind) :
      ((NativePauli.gates k (fun _ : Fin ((2^addressWidth src)*(addressWidth src+1)) => false)).rename
        ((maskPorts (addressWidth src)).trans (scatterChart (addressWidth src)).toEmbedding)).gates = [] := by
    simp [NativePauli.gates,Layer.rename]
  rw [zero]
  rfl

theorem emit_read (src : Source) :
    read (emit.output src.tape).toList =
      some ⟨wholeWidth (addressWidth src),flatMask (addressWidth src)⟩ := by
  rw [emit_output,code_encode,Input.toList_ofList,read_encode_bits]

theorem emit_workspace : ∃ C, ∀ n, emit.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emit.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCRTEqualityMaskEmit
