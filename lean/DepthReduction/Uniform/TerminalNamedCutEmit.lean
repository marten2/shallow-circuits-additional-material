module

public import DepthReduction.Uniform.TerminalNamedCutMask
public import DepthReduction.Uniform.CounterEmission

/-! # Emit the native Hadamard row of a sorted cut mask -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalNamedCut

open CircuitCode SerializedScan CounterEmission

def cutSites (mask : Input) (start count : ℕ) : List ℕ :=
  (List.range' start count).filter mask.read

def hadamardRow (mask : Input) : List GateCode :=
  (cutSites mask 0 mask.length).map GateCode.H

def emitCutField (value : Expr 12) : Code 12 := .seq (.set 10 value) emitUnary

theorem emitCutField_correct {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (posFit : pos < cap) (s : Fin 12 → Fin cap) (value : Expr 12) (x : ℕ)
    (val : (value.eval (by omega : 0 < cap) input pos s).val = x)
    (out : List Bool) (captured : Captured out pos s)
    (room : out.length+(putNat x).length < cap) :
    let t := (emitCutField value).run (by omega : 0 < cap) input pos s
    Captured (out++putNat x) pos t ∧ ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 10 → t k = s k := by
  let u := Function.update s 10 (value.eval (by omega : 0 < cap) input pos s)
  have inv : Captured out pos u := by simpa [u,Captured,Function.update_of_ne] using captured
  have f : (u 10).val = x := by simpa [u] using val
  obtain ⟨ok,frame⟩ := emitUnary_correct input pos large posFit u out inv (by rwa [f])
  exact ⟨by rwa [f] at ok,fun k h5 h7 h10 => (frame k h5 h7).trans (Function.update_of_ne h10 ..)⟩

theorem bumpCut_eq {cap : ℕ} (input : Input) (pos : ℕ) (large : 1 < cap)
    (s : Fin 12 → Fin cap) (i : Fin 12) (room : (s i).val+1 < cap) :
    (bump i).run (by omega : 0 < cap) input pos s =
      Function.update s i ⟨(s i).val+1,room⟩ := by
  simp [bump,Code.run,Expr.eval,Arith.eval,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt room]

def emitCutHadamard : Code 12 :=
  .seq (emitCutField (.const 0)) (emitCutField (.reg 0))

theorem emitCutHadamard_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (large : 1 < cap) (posFit : pos < cap) (s : Fin 12 → Fin cap) (out : List Bool)
    (captured : Captured out pos s) (room : out.length+(putGate (.H (s 0).val)).length < cap) :
    let t := emitCutHadamard.run (by omega : 0 < cap) input pos s
    Captured (out++putGate (.H (s 0).val)) pos t ∧ t 0 = s 0 ∧ t 4 = s 4 := by
  let hp : 0 < cap := by omega
  let u := (emitCutField (.const 0)).run hp input pos s
  simp only [putGate,List.length_append] at room
  obtain ⟨first,keep⟩ := emitCutField_correct input pos large posFit s (.const 0) 0
    (by simp [Expr.eval]) out captured (by omega)
  have u0 : u 0 = s 0 := keep 0 (by decide) (by decide) (by decide)
  obtain ⟨last,frame⟩ := emitCutField_correct input pos large posFit u (.reg 0) (u 0).val rfl (out++putNat 0) first
    (by simpa only [u0,List.length_append,Nat.add_assoc] using room)
  change Captured (out++putGate (.H (s 0).val)) pos
      ((emitCutField (.reg 0)).run hp input pos u) ∧ _
  exact ⟨by simpa only [u0,List.append_assoc,putGate] using last,
    (frame 0 (by decide) (by decide) (by decide)).trans u0,
    (frame 4 (by decide) (by decide) (by decide)).trans (keep 4 (by decide) (by decide) (by decide))⟩

def walkCutBit (write : Bool) : Code 12 :=
  .seq (.branch (.bit (.reg 0)) (if write then emitCutHadamard else bump 4) .skip) (bump 0)

def cutChunk (mask : Input) (write : Bool) (i : ℕ) : List Bool :=
  if write && mask.read i then putGate (.H i) else []

def cutCount (mask : Input) (write : Bool) (i : ℕ) : ℕ :=
  (if !write && mask.read i then 1 else 0)

theorem walkCutBit_correct {cap : ℕ} (mask : Input) (pos : ℕ) (large : 1 < cap)
    (posFit : pos < cap) (s : Fin 12 → Fin cap) (write : Bool) (i : ℕ)
    (index : (s 0).val = i) (next : i+1 < cap) (countFit : (s 4).val+1 < cap)
    (out : List Bool) (captured : Captured out pos s)
    (room : out.length+(cutChunk mask write i).length < cap) :
    let t := (walkCutBit write).run (by omega : 0 < cap) mask pos s
    (t 0).val = i+1 ∧ Captured (out++cutChunk mask write i) pos t ∧
      (t 4).val = (s 4).val+cutCount mask write i := by
  let hp : 0 < cap := by omega
  let u := if mask.read i then
    (if write then emitCutHadamard else bump 4).run hp mask pos s else s
  have branch : (walkCutBit write).run hp mask pos s = (bump 0).run hp mask pos u := by
    have bit : ((Expr.bit (.reg 0)).eval hp mask pos s).val = (mask.read i).toNat := by
      simp only [Expr.eval,index]
      cases mask.read i <;> simp [Nat.mod_eq_of_lt large]
    simp only [walkCutBit,Code.run,bit]
    cases h : mask.read i <;> simp [u,h]
  have state : (u 0).val = i ∧ Captured (out++cutChunk mask write i) pos u ∧
      (u 4).val = (s 4).val+cutCount mask write i := by
    cases hit : mask.read i
    · simp [u,hit,index,cutChunk,cutCount,captured]
    · cases write
      · have update : u = Function.update s 4 ⟨(s 4).val+1,countFit⟩ := by
          simp only [u,hit,ite_true,Bool.false_eq_true,ite_false,bumpCut_eq mask pos large s 4 countFit]
        rw [update]
        refine ⟨?_,?_,?_⟩
        · simpa [Function.update_of_ne (by decide : (0 : Fin 12) ≠ 4)] using index
        · simpa [cutChunk,Captured,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 4),
            Function.update_of_ne (by decide : (7 : Fin 12) ≠ 4)] using captured
        · simp [cutCount,hit]
      · obtain ⟨answer,u0,u4⟩ := emitCutHadamard_correct mask pos large posFit s out captured
          (by simpa [cutChunk,hit,index] using room)
        refine ⟨?_,?_,?_⟩
        · simpa only [u,hit,ite_true] using (congrArg Fin.val u0).trans index
        · simpa only [u,hit,ite_true,cutChunk,Bool.and_self,index] using answer
        · simpa [u,hit,cutCount] using congrArg Fin.val u4
  obtain ⟨u0,capU,u4⟩ := state
  rw [branch,bumpCut_eq mask pos large u 0 (by rwa [u0])]
  exact ⟨by simp [u0],
    by simpa [Captured,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0)] using capU,
    by simpa [Function.update_of_ne (by decide : (4 : Fin 12) ≠ 0)] using u4⟩

def cutPayload (mask : Input) (write : Bool) (start count : ℕ) : List Bool :=
  if write then (cutSites mask start count).flatMap (putGate ∘ GateCode.H) else []

theorem cutSites_cons (mask : Input) (i k : ℕ) :
    cutSites mask i (k+1) = (if mask.read i then [i] else []) ++ cutSites mask (i+1) k := by
  cases h : mask.read i <;> simp [cutSites,List.range',h]

theorem cutPayload_cons (mask : Input) (write : Bool) (i k : ℕ) :
    cutPayload mask write i (k+1) = cutChunk mask write i ++ cutPayload mask write (i+1) k := by
  cases write <;> cases h : mask.read i <;> simp [cutPayload,cutChunk,cutSites_cons,h]

theorem cutCount_cons (mask : Input) (write : Bool) (i k : ℕ) :
    (if write then 0 else (cutSites mask i (k+1)).length) =
      cutCount mask write i + (if write then 0 else (cutSites mask (i+1) k).length) := by
  cases write <;> cases h : mask.read i <;> simp [cutCount,cutSites_cons,h,Nat.add_comm]

theorem walkCutBits_correct {cap : ℕ} (mask : Input) (pos : ℕ) (large : 1 < cap)
    (posFit : pos < cap) (s : Fin 12 → Fin cap) (write : Bool) (start count : ℕ)
    (index : (s 0).val = start) (next : start+count < cap) (countFit : (s 4).val+count < cap)
    (out : List Bool) (captured : Captured out pos s)
    (room : out.length+(cutPayload mask write start count).length < cap) :
    let t := ((walkCutBit write).run (by omega : 0 < cap) mask pos)^[count] s
    (t 0).val = start+count ∧ Captured (out++cutPayload mask write start count) pos t ∧
      (t 4).val = (s 4).val+(if write then 0 else (cutSites mask start count).length) := by
  induction count generalizing s start out with
  | zero =>
    refine ⟨by simpa using index,?_,?_⟩
    · simpa [cutPayload,cutSites,List.range'_zero] using captured
    · simp [cutSites,List.range'_zero]
  | succ k ih =>
    let t := (walkCutBit write).run (by omega : 0 < cap) mask pos s
    let chunk := cutChunk mask write start
    rw [cutPayload_cons,List.length_append] at room
    obtain ⟨ti,tc,tn⟩ := walkCutBit_correct mask pos large posFit s write start index
      (by omega) (by omega) out captured (by omega)
    have more : (t 4).val+k < cap := by
      have h : (t 4).val = (s 4).val+cutCount mask write start := tn
      have c : cutCount mask write start ≤ 1 := by unfold cutCount; split <;> omega
      omega
    obtain ⟨done,emitted,number⟩ := ih t (start+1) ti (by omega) more (out++chunk) tc
      (by simpa only [chunk,List.length_append,Nat.add_assoc] using room)
    simp only [Function.iterate_succ_apply]
    refine ⟨by simpa only [Nat.add_assoc,Nat.add_comm 1 k] using done,
      by simpa only [cutPayload_cons,List.append_assoc,chunk] using emitted,?_⟩
    rw [number,tn,cutCount_cons,Nat.add_assoc]

def serializeHadamardRow : Code 12 :=
  .seq (.repeat .length (walkCutBit false))
    (.seq (emitCutField (.reg 4)) (.seq (.set 0 (.const 0)) (.repeat .length (walkCutBit true))))

def hadamardRowSerializer : Transducer where
  lengthQuery := .counter ⟨11,2,.seq serializeHadamardRow (.set 0 (.reg 5))⟩
  bitQuery := .counter ⟨11,2,.seq serializeHadamardRow (.set 0 (.reg 7))⟩

theorem hadamardRow_put (mask : Input) :
    putList putGate (hadamardRow mask) =
      putNat (cutSites mask 0 mask.length).length ++ cutPayload mask true 0 mask.length := by
  simp only [putList,hadamardRow,List.length_map,List.flatMap_map,cutPayload,ite_true,Function.comp_def]

theorem serializeHadamardRow_correct {cap : ℕ} (mask : Input) (pos : ℕ) (large : 1 < cap)
    (posFit : pos < cap) (fits : mask.length*2 < cap)
    (room : (putList putGate (hadamardRow mask)).length < cap) :
    let hp : 0 < cap := by omega
    let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
    Captured (putList putGate (hadamardRow mask)) pos (serializeHadamardRow.run hp mask pos s) := by
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let u := ((walkCutBit false).run hp mask pos)^[mask.length] s
  let v := (emitCutField (.reg 4)).run hp mask pos u
  let w := Function.update v 0 ⟨0,hp⟩
  let names := cutSites mask 0 mask.length
  have m : mask.length < cap := by omega
  have init : Captured [] pos s := ⟨rfl,fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨_,capU,count⟩ := walkCutBits_correct mask pos large posFit s false 0 mask.length
    rfl (by omega) (by change 0+mask.length < cap; omega) [] init (by simp [cutPayload,hp])
  have uCap : Captured [] pos u := by simpa only [cutPayload,Bool.false_eq_true,ite_false,List.append_nil] using capU
  have number : (u 4).val = names.length := by
    simpa only [s,Fin.val_mk,Bool.false_eq_true,ite_false,Nat.zero_add,names] using count
  have room' : (putNat names.length).length + (cutPayload mask true 0 mask.length).length < cap := by
    simpa only [hadamardRow_put,List.length_append,names] using room
  obtain ⟨capV,f⟩ := emitCutField_correct mask pos large posFit u (.reg 4) (u 4).val rfl [] uCap (by simp only [List.length_nil,Nat.zero_add,number]; omega)
  have vCount : (v 4).val = names.length := (congrArg Fin.val (f 4 (by decide) (by decide) (by decide))).trans number
  have wCount : (w 4).val = names.length := by simpa [w] using vCount
  have capW : Captured (putNat names.length) pos w := by
    simpa only [w,number,List.nil_append,Captured,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0)] using capV
  have n : names.length ≤ mask.length := (List.length_filter_le ..).trans_eq List.length_range'
  obtain ⟨_,output,_⟩ := walkCutBits_correct mask pos large posFit w true 0 mask.length
    (by simp [w]) (by omega) (by rw [wCount]; omega) _ capW room'
  have eq : serializeHadamardRow.run hp mask pos s = ((walkCutBit true).run hp mask pos)^[mask.length] w := by
    simp only [serializeHadamardRow,Code.run,Expr.eval,Nat.mod_eq_of_lt m,Nat.zero_mod]
    rfl
  change Captured _ pos (serializeHadamardRow.run hp mask pos s)
  rw [eq,hadamardRow_put]
  exact output

theorem hadamardRowSerializer_output (mask : Input) :
    hadamardRowSerializer.output mask = Input.ofList (putList putGate (hadamardRow mask)) := by
  let n := mask.length
  let cap := (n+2)^3
  let out := Input.ofList (putList putGate (hadamardRow mask))
  have large : 1 < cap := by
    have h : 2^3 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have square : (n+2)^2 ≤ cap := Nat.pow_le_pow_right (by omega) (by decide)
  have fits : mask.length*2 < cap := by
    change n*2 < cap
    exact (show n*2 < (n+2)^2 by nlinarith).trans_le square
  have atMost : (cutSites mask 0 n).length ≤ n := (List.length_filter_le ..).trans_eq List.length_range'
  have wires : ∀ a ∈ cutSites mask 0 n, a < n := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp (List.mem_of_mem_filter h)
    simpa using hj
  have payloadBound (wires : List ℕ) (h : ∀ a ∈ wires, a < n) :
      (wires.flatMap (putGate ∘ GateCode.H)).length ≤ wires.length*(n+2) := by
    induction wires with
    | nil => simp
    | cons a as ih =>
      have ha := h a (by simp)
      have rest := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp only [List.length_cons,List.flatMap_cons,List.length_append,Function.comp_apply,
        putGate,putNat,List.length_replicate,List.length_nil,Nat.add_mul,Nat.one_mul]
      omega
  have small := (payloadBound _ wires).trans (Nat.mul_le_mul_right _ atMost)
  have room : out.length < cap := by
    change (putList putGate (hadamardRow mask)).length < cap
    rw [hadamardRow_put]
    simp only [cutPayload,ite_true,List.length_append,putNat,List.length_replicate,List.length_cons,
      List.length_nil]
    change (cutSites mask 0 n).length+1+
      ((cutSites mask 0 n).flatMap (putGate ∘ GateCode.H)).length < cap
    have h : n+1+n*(n+2) < cap :=
      (show n+1+n*(n+2) < (n+2)^2 by nlinarith).trans_le square
    omega
  let hp : 0 < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  have len : (hadamardRowSerializer.output mask).length = out.length := by
    let t := serializeHadamardRow.run hp mask 0 s
    change (Function.update t 0 (t 5) 0).val = _
    rw [Function.update_self]
    exact (serializeHadamardRow_correct mask 0 large hp fits room).1
  apply Input.eq_of_read len
  intro pos
  by_cases here : pos < out.length
  · have inside : pos < (hadamardRowSerializer.output mask).length := by rwa [len]
    conv_lhs => simp only [Input.read,dite_eq_left inside]
    let t := serializeHadamardRow.run hp mask pos s
    change (Function.update t 0 (t 7) 0).val.testBit 0 = _
    rw [Function.update_self]
    have h : (t 7).val = (out.read pos).toNat :=
      (serializeHadamardRow_correct mask pos large (here.trans room) fits room).2 here
    rw [h]
    cases out.read pos <;> rfl
  · have outside : ¬ pos < (hadamardRowSerializer.output mask).length := by rwa [len]
    simp only [Input.read,dite_eq_right outside,dite_eq_right here]

def namedCutRowSerializer : Transducer := hadamardRowSerializer.comp cutMaskSerializer

theorem namedCutRowSerializer_output (width : ℕ) (ranks : List ℕ) :
    namedCutRowSerializer.output (cutMaskInput width ranks) =
      Input.ofList (putList putGate (hadamardRow (cutMask width ranks))) := by
  rw [namedCutRowSerializer,Transducer.comp_output,cutMaskSerializer_output,hadamardRowSerializer_output]

end DepthReduction.Uniform.TerminalNamedCut
