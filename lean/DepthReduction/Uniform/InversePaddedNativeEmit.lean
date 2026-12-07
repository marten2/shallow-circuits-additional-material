module

public import DepthReduction.Uniform.InversePaddedNative
public import DepthReduction.Uniform.SerializedCircuitRoute

/-! # A source-emitted padded native inverse -/

@[expose] public section

namespace DepthReduction.Uniform.InversePaddedNative

open Circuit CircuitCode SerializedCircuitRoute SerializedScan SerializedNativeGateRows
open ShorCountTree ShorResidueSource TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows
open ShorWideCorrectionTape (emitUnary emitUnary_output)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def N := smallQuery
private def a (op : Arith) := Query.arithAt op
private def four := N 4
private def one := N 1
private def choose (x y yes no : Query) : Query := chooseQuery (eqQuery x y) yes no

private theorem choose_eval (x y yes no : Query) (t : Input) (i : ℕ) :
    (choose x y yes no).eval t i =
      if x.eval t i = y.eval t i then yes.eval t i else no.eval t i := by
  have bit : (eqQuery x y).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
  rw [choose,chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval]
  split <;> simp_all

private def clockCount (m : Transducer) : Query := .pullback clockCountQuery m.lengthQuery m.bitQuery
private def inverseCount (m : Transducer) : Query := a .mul (clockCount m) four
private def sourceClock (m : Transducer) (t : Query) : Query :=
  a .sub (a .sub (Query.reindex (clockCount m) (N 0)) one) (a .div t four)
private def clockTick (t : Query) : Query := a .mod t four
private def sourceGates (m : Transducer) (t : Query) : Query :=
  gateCount 0 m (N 0) (sourceClock m t)
private def sourceGate (m : Transducer) (t g : Query) : Query :=
  a .sub (a .sub (sourceGates m t) one) g
private def sourceField (m : Transducer) (t g f : Query) : Query :=
  fieldValue 0 m (N 0) (sourceClock m t) (sourceGate m t g) f
private def tag (m : Transducer) (t g : Query) : Query := sourceField m t g (N 0)
private def correct (m : Transducer) (t g yes no : Query) : Query :=
  choose (tag m t g) (N 2) yes (choose (tag m t g) one
    (choose (clockTick t) (N 2) no yes) no)
private def rowLength (m : Transducer) (t g : Query) : Query :=
  choose (clockTick t) (N 3) (fieldCount 0 m (N 0) (sourceClock m t) (sourceGate m t g))
    (correct m t g (N 2) (N 3))
private def rowField (m : Transducer) (t g f : Query) : Query :=
  choose (clockTick t) (N 3) (sourceField m t g f)
    (choose f (N 0) (correct m t g one (N 4)) (choose f one (sourceField m t g one) (N 0)))
private def byteCap (m : Transducer) : Query :=
  a .add (Query.reindex m.lengthQuery (N 0)) (N 5)
private def emitClock (m : Transducer) : Transducer :=
  let d := (inverseCount m).outputDegree
  emitIndexedGateRow d (sourceGates m (positionQuery d)) (byteCap m) (byteCap m)
    (rowLength m) (rowField m)

/-- Emit four reversed clocks per source clock on the same width. Only
the source transducer and the source-derived width query are read. -/
@[no_expose] def emit (m : Transducer) (width : Query) : Transducer :=
  (emitUnary width).append (indexedRecordList (inverseCount m) (emitClock m))

theorem emit_workspace (m : Transducer) (width : Query) :
    ∃ C, ∀ n, (emit m width).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit m width).workspaceBits_le⟩

private theorem byteCap_eval (m : Transducer) (t : Input) (p : CircuitCode) (i : ℕ)
    (out : m.output t = Input.ofList p.bits) :
    (byteCap m).eval t i = p.bits.length+5 := by
  have h : m.lengthQuery.eval t 0 = p.bits.length := congrArg Input.length out
  simp only [byteCap,a,Query.eval,Arith.eval,N,smallQuery_eval,h]

private theorem clockCount_eval (m : Transducer) (t : Input) (p : CircuitCode)
    (out : m.output t = Input.ofList p.bits) : (clockCount m).eval t 0 = p.clocks.length := by
  change clockCountQuery.eval (m.output t) 0 = _
  rw [out,clockCountQuery_eval]

private theorem inverseCount_eval (m : Transducer) (t : Input) (p : CircuitCode)
    (out : m.output t = Input.ofList p.bits) : (inverseCount m).eval t 0 = p.clocks.length*4 := by
  simp only [inverseCount,a,Query.eval,Arith.eval,clockCount_eval _ _ _ out,four,N,smallQuery_eval]

private def clockGate (tick : Fin 4) (g : GateCode) : GateCode :=
  if tick.val = 3 then g else correctionCode (tick.val = 2) g

private theorem clockCode_eq (gs : List GateCode) (k : Fin 4) :
    (clockCode gs)[k.val]'(by simpa only [clockCode,List.length_cons,List.length_nil] using k.isLt) =
      gs.reverse.map (clockGate k) := by
  have late : clockGate (3 : Fin 4) = id := rfl
  fin_cases k <;> simp [clockCode,clockGate,late]

private theorem correct_eval (m : Transducer) (t g yes no : Query) (p : Input) (i : ℕ)
    (k : Fin 4) (base : GateCode) (time : (clockTick t).eval p i = k.val)
    (op : (tag m t g).eval p i = opcode base) :
    (correct m t g yes no).eval p i =
      if opcode (correctionCode (k.val = 2) base) = 1 then yes.eval p i else no.eval p i := by
  simp only [correct,choose_eval,op,time,one,N,smallQuery_eval]
  cases base <;> fin_cases k <;> rfl

private theorem correction_length (k : Fin 4) (g : GateCode) :
    (nativeGateFields (correctionCode (k.val = 2) g)).length =
      if opcode (correctionCode (k.val = 2) g) = 1 then 2 else 3 := by
  cases g <;> fin_cases k <;> rfl

private theorem clock_transform_field (k : Fin 4) (g : GateCode) (j : ℕ)
    (h : j < (nativeGateFields (correctionCode (k.val = 2) g)).length) :
    (nativeGateFields (correctionCode (k.val = 2) g))[j] =
      if j = 0 then opcode (correctionCode (k.val = 2) g)
      else if j = 1 then primary g else 0 := by
  cases g <;> fin_cases k <;>
    simp [nativeGateFields,extraFields,correctionCode,opcode,primary] at h ⊢ <;>
    interval_cases j <;> rfl

private theorem opcode_correction_le (last : Bool) (g : GateCode) :
    opcode (correctionCode last g) ≤ 4 := by cases g <;> cases last <;> simp [correctionCode,opcode]

private theorem sourceClock_eval (m : Transducer) (t : Input) (p : CircuitCode) (q : Query)
    (j : Fin p.clocks.length) (k : Fin 4) (i : ℕ)
    (out : m.output t = Input.ofList p.bits)
    (time : q.eval t i = j.val*4+k.val) :
    (sourceClock m q).eval t i = p.clocks.length-1-j.val ∧ (clockTick q).eval t i = k.val := by
  simp only [sourceClock,clockTick,a,Query.eval,Arith.eval,N,one,four,smallQuery_eval,time,
    clockCount_eval m t p out]
  have div : (j.val*4+k.val)/4 = j.val := by omega
  have rem : (j.val*4+k.val)%4 = k.val := by omega
  rw [div,rem]
  exact ⟨rfl,rfl⟩

private theorem gateSource_eval (m : Transducer) (t : Input) (p : CircuitCode) (q g : Query)
    (r : Fin p.clocks.length) (i j : ℕ)
    (out : m.output t = Input.ofList p.bits)
    (c : (sourceClock m q).eval t i = r.val) (rank : g.eval t i = j) :
    (sourceGate m q g).eval t i = p.clocks[r.val].length-1-j := by
  have size := gateCount_eval 0 m (N 0) (sourceClock m q) t p i 0 r
    (smallQuery_eval ..) c (by simp) (by simpa using out)
  change (sourceGates m q).eval t i - (one.eval t i) - g.eval t i = _
  rw [sourceGates,size,show one.eval t i = 1 from smallQuery_eval ..,rank]

private theorem emit_clock_output (m : Transducer) (t : Input) (p : CircuitCode)
    (out : m.output t = Input.ofList p.bits) (j : Fin p.clocks.length) (k : Fin 4)
    (fit : j.val*4+k.val < (t.length+2)^(inverseCount m).outputDegree) :
    let row := p.clocks[p.clocks.length-1-j.val]'(Nat.sub_one_sub_lt_of_lt j.isLt)
    indexedOutput (inverseCount m).outputDegree (emitClock m) t (j.val*4+k.val) =
      Input.ofList (putList putGate (row.reverse.map (clockGate k))) := by
  dsimp only
  let r : Fin p.clocks.length := ⟨p.clocks.length-1-j.val,Nat.sub_one_sub_lt_of_lt j.isLt⟩
  let row := p.clocks[r.val]
  let full := row.reverse.map (clockGate k)
  let time := j.val*4+k.val
  let q := positionQuery (inverseCount m).outputDegree
  have chart (g : Fin full.length) : g.val < row.length := by simpa [full] using g.isLt
  have index (g : Fin full.length) : row.length-1-g.val < row.length :=
    Nat.sub_one_sub_lt_of_lt (chart g)
  have get (i : ℕ) (h : i < full.length) :
      full[i] = clockGate k (row[row.length-1-i]'(index ⟨i,h⟩)) := by
    simp only [full,List.getElem_map,List.getElem_reverse]
  have src : indexedOutput 0 m t 0 = Input.ofList p.bits := by simpa using out
  have base : (sourceClock m q).eval t time = r.val :=
    (sourceClock_eval m t p q j k time out (positionQuery_eval _ _ _ fit)).1
  have lengthEq : (sourceGates m q).eval t time = full.length := by
    change (gateCount 0 m (N 0) (sourceClock m q)).eval t time = _
    have d := gateCount_eval 0 m (N 0) (sourceClock m q) t p time 0 r (smallQuery_eval ..) base (by simp) src
    rw [d]
    simp [full,row]
  have siteTime (tq : Query) (i : ℕ) (ct : tq.eval t i = time) :
      (sourceClock m tq).eval t i = r.val ∧ (clockTick tq).eval t i = k.val :=
    sourceClock_eval m t p tq j k i out ct
  have bounded (s : Fin row.length) (f : Fin (nativeGateFields row[s.val]).length) :
      (nativeGateFields row[s.val])[f.val] < p.bits.length :=
    originalField_lt p r s f
  have raw (s : Fin row.length) : (nativeGateFields row[s.val]).length ≤ p.bits.length :=
    (fieldSize p r s).le
  have extra (g : Fin full.length) (h : k.val ≠ 3) :
      full[g.val] = correctionCode (k.val = 2) (row[row.length-1-g.val]'(index g)) := by
    rw [get,clockGate,ite_eq_right h]
  unfold emitClock
  refine emitIndexedGateRow_output _ _ _ _ _ _ _ _ fit full (p.bits.length+5)
    lengthEq (byteCap_eval m t p time out) (by rw [byteCap_eval m t p time out]; omega) ?_ ?_ ?_ ?_
  · intro g mem
    obtain ⟨x,hx,rfl⟩ := List.getElem_of_mem mem
    by_cases same : k.val = 3
    · rw [get,clockGate,ite_eq_left same]
      exact (raw ⟨_,index ⟨x,hx⟩⟩).trans (by omega)
    · rw [extra ⟨x,hx⟩ same,correction_length]
      split <;> omega
  · intro g mem f hf
    obtain ⟨x,hx,rfl⟩ := List.getElem_of_mem mem
    let s : Fin row.length := ⟨row.length-1-x,index ⟨x,hx⟩⟩
    rw [byteCap_eval m t p time out]
    by_cases same : k.val = 3
    · rw [get,clockGate,ite_eq_left same] at hf
      obtain ⟨a,ha,eq⟩ := List.getElem_of_mem hf
      exact eq ▸ (bounded s ⟨a,ha⟩).trans (by omega)
    · rw [extra ⟨x,hx⟩ same] at hf
      obtain ⟨a,ha,eq⟩ := List.getElem_of_mem hf
      rw [clock_transform_field _ _ _ ha] at eq
      rw [← eq]
      split
      · exact (opcode_correction_le _ _).trans_lt (by omega)
      · split
        · exact (bounded s ⟨1,by simp [nativeGateFields]⟩).trans (by omega)
        · omega
  · intro g tq gq i ht hg
    have hc := (siteTime tq i ht).1
    have tk := (siteTime tq i ht).2
    let s : Fin row.length := ⟨row.length-1-g.val,index g⟩
    have qs : (sourceGate m tq gq).eval t i = s.val := gateSource_eval m t p tq gq r i _ out hc hg
    have ts : (tag m tq gq).eval t i = opcode row[s.val] :=
      fieldValue_eval 0 m (N 0) (sourceClock m tq) (sourceGate m tq gq) (N 0)
        t p i 0 r s ⟨0,by simp [nativeGateFields]⟩ (smallQuery_eval ..) hc qs
        (smallQuery_eval ..) (by simp) src
    rw [rowLength,choose_eval,tk,show (N 3).eval t i = 3 from smallQuery_eval ..]
    by_cases same : k.val = 3
    · rw [ite_eq_left same,get,clockGate,ite_eq_left same]
      exact fieldCount_eval 0 m (N 0) (sourceClock m tq) (sourceGate m tq gq) t p i 0 r s
        (smallQuery_eval ..) hc qs (by simp) src
    · rw [ite_eq_right same,extra g same,correction_length,correct_eval m _ _ _ _ _ i k _ tk ts]
      simp only [N,smallQuery_eval]
      rfl
  · intro g f tq gq fq i _ ht hg hf
    let a : ℕ := f.val
    let s : Fin row.length := ⟨row.length-1-g.val,index g⟩
    have hc := (siteTime tq i ht).1
    have tk := (siteTime tq i ht).2
    have qs : (sourceGate m tq gq).eval t i = s.val := gateSource_eval m t p tq gq r i _ out hc hg
    have ts : (tag m tq gq).eval t i = opcode row[s.val] :=
      fieldValue_eval 0 m (N 0) (sourceClock m tq) (sourceGate m tq gq) (N 0)
        t p i 0 r s ⟨0,by simp [nativeGateFields]⟩ (smallQuery_eval ..) hc qs
        (smallQuery_eval ..) (by simp) src
    have sourceAt (x : Query) (v : Fin (nativeGateFields row[s.val]).length) (hv : x.eval t i = v.val) :
        (sourceField m tq gq x).eval t i = (nativeGateFields row[s.val])[v.val] :=
      fieldValue_eval 0 m (N 0) (sourceClock m tq) (sourceGate m tq gq) x t p i 0 r s v
        (smallQuery_eval ..) hc qs hv (by simp) src
    have transport {g₁ g₂ : GateCode} (e : g₁ = g₂) (f : ℕ)
        (old : f < (nativeGateFields g₁).length) (new : f < (nativeGateFields g₂).length) :
        (nativeGateFields g₁)[f] = (nativeGateFields g₂)[f] := by subst g₂; rfl
    have young : a < (nativeGateFields full[g.val]).length := f.isLt
    rw [rowField,choose_eval,tk,show (N 3).eval t i = 3 from smallQuery_eval ..]
    by_cases same : k.val = 3
    · rw [ite_eq_left same]
      have h : full[g.val] = row[s.val] := by rw [get,clockGate,ite_eq_left same]
      have old : a < (nativeGateFields row[s.val]).length := by simpa only [h] using young
      have hh := sourceAt fq ⟨a,old⟩ hf
      exact hh.trans (transport h a young old).symm
    · rw [ite_eq_right same,choose_eval,choose_eval,hf]
      have h := extra g same
      have old : a < (nativeGateFields (correctionCode (k.val = 2) row[s.val])).length := by
        simpa only [h] using young
      have field := transport h a young old
      rw [clock_transform_field _ _ _ old] at field
      rw [field]
      simp only [N,smallQuery_eval,one]
      by_cases zero : f.val = 0
      · rw [ite_eq_left zero,show a = 0 from zero,ite_eq_left rfl,
          correct_eval m _ _ _ _ _ i k _ tk ts]
        simp only [smallQuery_eval]
        cases row[s.val] <;> fin_cases k <;> rfl
      · rw [ite_eq_right zero,ite_eq_right (show a ≠ 0 from zero)]
        by_cases onef : f.val = 1
        · rw [ite_eq_left onef,show a = 1 from onef,ite_eq_left rfl]
          exact sourceAt (N 1) ⟨1,by simp [nativeGateFields]⟩ (smallQuery_eval ..)
        · simp only [onef,show a ≠ 1 from onef,ite_false]

private theorem inverse_payload (m : Transducer) (t : Input) (p : CircuitCode)
    (out : m.output t = Input.ofList p.bits) :
    (List.range (p.clocks.length*4)).flatMap
      (fun i => (indexedOutput (inverseCount m).outputDegree (emitClock m) t i).toList) =
      (code p).clocks.flatMap (putList putGate) := by
  let F (i : Fin (p.clocks.length*4)) :=
    (indexedOutput (inverseCount m).outputDegree (emitClock m) t i.val).toList
  have every (j : Fin p.clocks.length) (k : Fin 4) :
      (indexedOutput (inverseCount m).outputDegree (emitClock m) t (j.val*4+k.val)).toList =
        putList putGate ((clockCode (p.clocks.reverse[j.val]'(by simp)))[k.val]'(by
          simp [clockCode])) := by
    have inside : j.val*4+k.val < p.clocks.length*4 := by omega
    have cap : j.val*4+k.val < (t.length+2)^(inverseCount m).outputDegree :=
      inside.trans (inverseCount_eval m t p out ▸ (inverseCount m).eval_lt t 0)
    rw [emit_clock_output m t p out j k cap,Input.toList_ofList,clockCode_eq]
    exact congrArg (fun gs => putList putGate (gs.reverse.map (clockGate k)))
      (List.getElem_reverse (show j.val < p.clocks.reverse.length by simp)).symm
  have block (j : Fin p.clocks.length) :
      (List.ofFn (fun k : Fin 4 => F ⟨j.val*4+k.val,by omega⟩)).flatten =
        (clockCode (p.clocks.reverse[j.val]'(by simp))).flatMap (putList putGate) := by
    rw [List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp [clockCode])
    intro k h₁ h₂
    simp only [List.getElem_ofFn,List.getElem_map]
    exact every j ⟨k,by simpa using h₁⟩
  calc
    _ = (List.ofFn F).flatten := by
      rw [← List.map_coe_finRange_eq_range,List.flatMap_map,List.ofFn_eq_map,List.flatMap_def]
    _ = (List.finRange p.clocks.length).flatMap (fun j =>
        (clockCode (p.clocks.reverse[j.val]'(by simp))).flatMap (putList putGate)) := by
      rw [List.ofFn_mul,List.flatten_flatten,List.ofFn_eq_map,List.map_map,← List.flatMap_def]
      apply List.flatMap_congr
      intro j _
      exact block j
    _ = _ := by
      rw [code,List.flatMap_assoc]
      have en : List.ofFn (fun j : Fin p.clocks.length => p.clocks.reverse[j.val]'(by simp)) =
          p.clocks.reverse := by
        apply List.ext_getElem (by simp)
        intro i l r
        simp only [List.getElem_ofFn]
      conv_rhs => rw [← en,List.ofFn_eq_map,List.flatMap_map]

theorem emit_output (m : Transducer) (width : Query) (t : Input) (p : CircuitCode)
    (out : m.output t = Input.ofList p.bits) (w : width.eval t 0 = p.width) :
    (emit m width).output t = Input.ofList (code p).bits := by
  have len : (code p).clocks.length = p.clocks.length*4 := by
    simp [code,clockCode,List.length_flatMap]
  rw [emit,Transducer.append_output,emitUnary_output,w,indexedRecordList_output,
    inverseCount_eval m t p out,Input.append_ofList]
  unfold bits
  rw [putList,len]
  change Input.ofList (putNat p.width ++ (putNat (p.clocks.length*4) ++ _)) =
    Input.ofList (putNat p.width ++ (putNat (p.clocks.length*4) ++ _))
  rw [inverse_payload m t p out]

theorem emit_read (m : Transducer) (width : Query) (t : Input) {w : ℕ} (p : Program (Fin w))
    (out : m.output t = Input.ofList (encode p).bits) (hs : width.eval t 0 = w) :
    read ((emit m width).output t).toList = some ⟨w,program p⟩ := by
  rw [emit_output m width t (encode p) out hs,code_encode,Input.toList_ofList,read_encode_bits]

end DepthReduction.Uniform.InversePaddedNative
