module

public import DepthReduction.Uniform.ShorCRTTruthBankClockShape
public import DepthReduction.Uniform.ShorCRTTruthSitePorts
public import DepthReduction.Uniform.ShorCRTTruthBankSiteDecode
public import DepthReduction.Uniform.SerializedCircuitRoute
public import DepthReduction.Uniform.TerminalSeedSerializeChain

/-! # Emit lockstep round and wide sites from the original tape -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBankEmit

open Circuit CircuitCode ShorUniform ShorManySum ShorRawCRTArm
open ShorCRTNativePipeline (numberedWidth sourceNumberedWidth sourceNumberedWidth_eval)
open ShorCRTTruthSitePorts (numberedAddress port port_eval)
open ShorWideCorrectionTape (emitUnary emitUnary_output)
open SerializedCircuitRoute ShorCountTree TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking ShorProductReciprocalRows

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

private def N := smallQuery
private def add := Query.arithAt .add
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

noncomputable def row (wide : Bool) (src : Source) (time : ℕ) : List GateCode :=
  (List.finRange (sourceArms src)).flatMap fun s =>
    (localRow wide src s time).map (GateCode.mapWires (numberedAddress wide src s.val))

theorem row_length (wide : Bool) (src : Source) (time : ℕ) :
    (row wide src time).length = (unplacedRow wide src time).length := by
  simp [row,unplacedRow,List.length_flatMap]

private def clockQuery (wide : Bool) : Query := packedRequest K (fieldBox wide).outputDegree
private def packedField (wide : Bool) : Query := packedOffset K (fieldBox wide).outputDegree
private def packedGate (wide : Bool) : Query := div (packedField wide) (radix wide)
private def querySite (wide : Bool) : Query := div (packedGate wide) (radix wide)
private def queryGate (wide : Bool) : Query := mod (packedGate wide) (radix wide)
private def queryField (wide : Bool) : Query := mod (packedField wide) (radix wide)

private def live (wide : Bool) : Query :=
  chooseQuery (selectors wide (clockQuery wide) (packedGate wide))
    (lessQuery (queryField wide)
      (fieldCount 1 (ShorCRTTruthSiteEmit.emit wide) (querySite wide) (clockQuery wide) (queryGate wide)))
    (N 0)

private def payload (wide : Bool) : Query :=
  routedField 1 (ShorCRTTruthSiteEmit.emit wide) (port wide (querySite wide))
    (querySite wide) (clockQuery wide) (queryGate wide) (queryField wide)

private def stride (wide : Bool) : Query := packAddress (payload wide).outputDegree (N 1) (N 0)

@[no_expose] def emitClock (wide : Bool) : Transducer :=
  indexedAppend K (indexedUnary K (emittedGateCount wide)) <|
    maskedUnaryBank K (fieldBox wide) (stride wide) (live wide) (payload wide)

/-- Stream the real lockstep schedule. The site tapes are reread through
their fixed source queries rather than stored or supplied. -/
@[no_expose] def emit (wide : Bool) : Transducer :=
  (emitUnary sourceNumberedWidth).append (indexedRecordList clockCount (emitClock wide))

theorem emit_workspace (wide : Bool) :
    ∃ C, ∀ n, (emit wide).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emit wide).workspaceBits_le⟩

private def fieldBytesAt (wide : Bool) (src : Source) (time : ℕ) (s : Fin (sourceArms src))
    (g f : ℕ) : List Bool :=
  if G : g < (localRow wide src s time).length then
    let fields := nativeGateFields ((localRow wide src s time)[g].mapWires (numberedAddress wide src s.val))
    if f<fields.length then putNat (fields[f]?.getD 0) else []
  else []

private theorem payload_at (wide : Bool) (src : Source) (time : Fin (ticks src))
    (fit : time.val < (src.tape.length+2)^K) (s : Fin (sourceArms src)) (g f : ℕ)
    (gg : g<radixNat wide src) (ff : f<radixNat wide src) :
    let B := radixNat wide src
    let ix := addressOf src.tape (fieldBox wide).outputDegree time.val ((s.val*B+g)*B+f)
    (if 0 < (live wide).eval src.tape ix then putNat ((payload wide).eval src.tape ix) else []) =
      fieldBytesAt wide src time.val s g f := by
  dsimp only
  let B := radixNat wide src
  let p := (s.val*B+g)*B+f
  let ix := addressOf src.tape (fieldBox wide).outputDegree time.val p
  have off : p < (fieldBox wide).eval src.tape time.val := by
    have q : s.val*B+g < sourceArms src*B := calc
      _ < (s.val+1)*B := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ s.isLt
    rw [fieldBox_eval]
    calc
      p < (s.val*B+g+1)*B := by dsimp [p]; rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ q
  obtain ⟨tc,pp⟩ := packedSplit_eval K (fieldBox wide).outputDegree src.tape time.val p fit
    (off.trans ((fieldBox wide).eval_lt _ _))
  have te : (clockQuery wide).eval src.tape ix = time.val := tc
  have pe : (packedField wide).eval src.tape ix = p := pp
  obtain ⟨pg,pf⟩ := pair_digits B (s.val*B+g) f ff
  obtain ⟨ps,gg'⟩ := pair_digits B s.val g gg
  have pg' : (packedGate wide).eval src.tape ix = s.val*B+g := by
    change (packedField wide).eval src.tape ix/(radix wide).eval src.tape ix = _
    rw [pe,radix_eval]
    exact pg
  have se : (querySite wide).eval src.tape ix = s.val := by
    change (packedGate wide).eval src.tape ix/(radix wide).eval src.tape ix = _
    rw [pg',radix_eval]
    exact ps
  have ge : (queryGate wide).eval src.tape ix = g := by
    change (packedGate wide).eval src.tape ix%(radix wide).eval src.tape ix = _
    rw [pg',radix_eval]
    exact gg'
  have fe : (queryField wide).eval src.tape ix = f := by
    change (packedField wide).eval src.tape ix%(radix wide).eval src.tape ix = _
    rw [pe,radix_eval]
    exact pf
  have pgfit : s.val*B+g<sourceArms src*B := by
    have q := Nat.mul_le_mul_right B s.isLt
    rw [Nat.succ_mul] at q
    omega
  have b := selectors_eval wide src time (clockQuery wide) (packedGate wide) ix _ te pg' pgfit
  have hit : gatePresent wide src time.val (s.val*B+g) ↔
      g<(localRow wide src s time.val).length := by
    change (if h : (s.val*B+g)/B < sourceArms src then
      (s.val*B+g)%B < (localRow wide src ⟨(s.val*B+g)/B,h⟩ time.val).length else False) ↔ _
    rw [ps,gg',dite_eq_left s.isLt]
  have present : (selectors wide (clockQuery wide) (packedGate wide)).eval src.tape ix =
      (decide (g < (localRow wide src s time.val).length)).toNat := by
    rw [b]
    by_cases h : g < (localRow wide src s time.val).length
    · rw [decide_eq_true h,decide_eq_true (hit.mpr h)]
    · rw [decide_eq_false h,decide_eq_false (fun h' => h (hit.mp h'))]
  let c := ShorCRTTruthSiteEmit.code wide src s
  let t := siteClock wide src s time
  have sfit := ShorCRTTruthSiteEmit.rank_fit src s
  have srcOut := ShorCRTTruthSiteEmit.emit_output wide src s
  have bit : (selectors wide (clockQuery wide) (packedGate wide)).eval src.tape ix ≤ 1 :=
    present ▸ Bool.toNat_le _
  change (if 0 < (live wide).eval src.tape ix then _ else _) = _
  rw [live,chooseQuery_eval _ _ _ _ _ bit,present]
  by_cases hg : g < (localRow wide src s time.val).length
  · have hg' : g < c.clocks[t.val].length := by rw [← localRow_eq]; exact hg
    let u : Fin c.clocks[t.val].length := ⟨g,hg'⟩
    let q := c.clocks[t.val][u.val]
    let a := numberedAddress wide src s.val
    let fields := nativeGateFields (q.mapWires a)
    have len := fieldCount_eval 1 (ShorCRTTruthSiteEmit.emit wide) (querySite wide) (clockQuery wide) (queryGate wide)
      src.tape c ix s.val t u se te ge sfit srcOut
    have eqRaw : (localRow wide src s time.val)[g] = q := by
      have l := localRow_eq wide src s time
      have e := congrArg (fun xs : List GateCode => xs[g]?) l
      rw [List.getElem?_eq_getElem hg,List.getElem?_eq_getElem hg',Option.some.injEq] at e
      exact e
    have len' : (fieldCount 1 (ShorCRTTruthSiteEmit.emit wide) (querySite wide)
        (clockQuery wide) (queryGate wide)).eval src.tape ix = fields.length := by
      rw [len]
      exact (ShorResidueSource.nodeGateFields_length_map q a).symm
    have yes : (decide (g<(localRow wide src s time.val).length)).toNat = 1 := by rw [decide_eq_true hg]; rfl
    rw [yes,ite_eq_left rfl,fieldBytesAt,dite_eq_left hg,eqRaw]
    rw [lessQuery_eval,fe,len']
    by_cases hf : f<fields.length
    · have hq : f < (nativeGateFields q).length := by rw [← ShorResidueSource.nodeGateFields_length_map q a]; exact hf
      have val := routedField_eval 1 (ShorCRTTruthSiteEmit.emit wide) (port wide (querySite wide))
        (querySite wide) (clockQuery wide) (queryGate wide) (queryField wide)
        src.tape c ix s.val t u ⟨f,hq⟩ se te ge fe sfit srcOut a (fun k => by rw [port_eval,se])
      change (payload wide).eval src.tape ix = fields[f] at val
      have trueBit : (decide (f<fields.length)).toNat = 1 := by rw [decide_eq_true hf]; rfl
      rw [trueBit,ite_eq_left (by decide : 0 < (1 : ℕ)),val]
      change _ = if f<fields.length then putNat (fields[f]?.getD 0) else []
      rw [ite_eq_left hf,List.getElem?_eq_getElem hf]
      rfl
    · have falseBit : (decide (f<fields.length)).toNat = 0 := by rw [decide_eq_false hf]; rfl
      rw [falseBit,ite_eq_right (by decide : ¬ 0 < (0 : ℕ))]
      change _ = if f<fields.length then putNat (fields[f]?.getD 0) else []
      rw [ite_eq_right hf]
  · have no : (decide (g<(localRow wide src s time.val).length)).toNat = 0 := by rw [decide_eq_false hg]; rfl
    rw [no,ite_eq_right (by decide : (0 : ℕ) ≠ 1),show (N 0).eval src.tape ix = 0 from smallQuery_eval 0 _ _,
      ite_eq_right (by decide : ¬ 0 < (0 : ℕ)),fieldBytesAt,dite_eq_right hg]


private theorem flatMap_indices {α β} (xs : List α) (f : α → List β) :
    (List.range xs.length).flatMap (fun i => (xs[i]?.map f).getD []) = xs.flatMap f := by
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map]
  have e (i : Fin xs.length) : (xs[i.val]?.map f).getD [] = f xs[i.val] := by
    simp
  simp only [e]
  conv_rhs => rw [← List.ofFn_getElem (xs := xs),List.ofFn_eq_map,List.flatMap_map]

private theorem fieldBytes_row (wide : Bool) (src : Source) (time : Fin (ticks src))
    (s : Fin (sourceArms src)) :
    let B := radixNat wide src
    (List.range B).flatMap (fun g => (List.range B).flatMap (fieldBytesAt wide src time.val s g)) =
      ((localRow wide src s time.val).map (GateCode.mapWires (numberedAddress wide src s.val))).flatMap putGate := by
  dsimp only
  let B := radixNat wide src
  let l := localRow wide src s time.val
  let a := numberedAddress wide src s.val
  have point (g : ℕ) :
      (List.range B).flatMap (fieldBytesAt wide src time.val s g) =
        if g<l.length then (l[g]?.map (putGate ∘ GateCode.mapWires a)).getD [] else [] := by
    by_cases h : g<l.length
    · rw [ite_eq_left h,List.getElem?_eq_getElem h]
      let fields := nativeGateFields (l[g].mapWires a)
      have window : fields.length ≤ B := by
        let c := ShorCRTTruthSiteEmit.code wide src s
        let j := siteClock wide src s time
        have hg : g<c.clocks[j.val].length := by rw [← localRow_eq]; exact h
        have e := congrArg (fun xs : List GateCode => xs[g]?) (localRow_eq wide src s time)
        rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem hg,Option.some.injEq] at e
        have z : fields.length = (nativeGateFields (c.clocks[j.val][g])).length := by
          change (nativeGateFields (l[g].mapWires a)).length = _
          rw [ShorResidueSource.nodeGateFields_length_map,e]
        rw [z]
        exact ((fieldSize c j ⟨g,hg⟩).trans (code_bits_bound wide src s)).le
      change ((List.range B).flatMap (fun f => fieldBytesAt wide src time.val s g f)) = putGate (l[g].mapWires a)
      have cells : ((List.range B).flatMap (fun f => fieldBytesAt wide src time.val s g f)) =
          ((List.range B).flatMap (fun f => if f<fields.length then (fields[f]?.map putNat).getD [] else [])) := by
        apply List.flatMap_congr
        intro f _
        rw [fieldBytesAt,dite_eq_left h]
        change (if f<fields.length then putNat (fields[f]?.getD 0) else []) = _
        by_cases hf : f<fields.length
        · simp only [ite_eq_left hf,List.getElem?_eq_getElem hf,Option.getD_some,Option.map_some]
        · simp only [ite_eq_right hf]
      rw [cells,clip _ _ window,flatMap_indices,nativeGateFields_bytes]
    · rw [ite_eq_right h]
      apply List.flatMap_eq_nil_iff.mpr
      intro f _
      exact dite_eq_right h
  have eq : ((List.range B).flatMap (fun g => (List.range B).flatMap (fieldBytesAt wide src time.val s g))) =
      (List.range B).flatMap (fun g => if g<l.length then (l[g]?.map (putGate ∘ GateCode.mapWires a)).getD [] else []) :=
    List.flatMap_congr (fun g _ => point g)
  change _ = (l.map (GateCode.mapWires a)).flatMap putGate
  rw [eq,clip _ _ (roughGateBound wide src s time).le,flatMap_indices,List.flatMap_map]
  rfl


private theorem slotBytes (wide : Bool) (src : Source) (time : Fin (ticks src))
    (fit : time.val < (src.tape.length+2)^K) :
    let B := radixNat wide src
    (List.range (sourceArms src*B*B)).flatMap (fun i =>
      let ix := addressOf src.tape (fieldBox wide).outputDegree time.val i
      if 0 < (live wide).eval src.tape ix then putNat ((payload wide).eval src.tape ix) else []) =
      (row wide src time.val).flatMap putGate := by
  dsimp only
  let B := radixNat wide src
  let m := sourceArms src
  let f := fun i =>
    let ix := addressOf src.tape (fieldBox wide).outputDegree time.val i
    if 0 < (live wide).eval src.tape ix then putNat ((payload wide).eval src.tape ix) else []
  change (List.range (m*B*B)).flatMap f = _
  rw [rectangle,rectangle (m := m) (n := B)]
  unfold row
  rw [← List.map_coe_finRange_eq_range (n:=m)]
  simp only [List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  have b := fieldBytes_row wide src time s
  simp only [List.flatMap_map] at b
  rw [← b]
  apply List.flatMap_congr
  intro g hg
  apply List.flatMap_congr
  intro j hj
  exact payload_at wide src time fit s g j (List.mem_range.mp hg) (List.mem_range.mp hj)

theorem emitClock_output (wide : Bool) (src : Source) (time : Fin (ticks src)) :
    indexedOutput K (emitClock wide) src.tape time.val = Input.ofList (putList putGate (row wide src time.val)) := by
  have ix : time.val < (src.tape.length+2)^K := by
    have cap := clockCount.eval_lt src.tape 0
    rw [clockCount_eval] at cap
    exact time.isLt.trans cap
  have st : (stride wide).eval src.tape time.val = (src.tape.length+2)^(payload wide).outputDegree := by
    rw [stride,packAddress_eval]
    simp [N,addressOf]
  rw [emitClock,indexedAppend_output _ _ _ _ _ ix,indexedUnary_output _ _ _ _ ix,
    emittedGateCount_eval wide src time ix,← row_length wide src time.val,maskedUnaryBank_output _ _ _ _ _ _ _ ix
      (by rw [st]; exact Nat.pow_pos (by omega))
      (fun _ _ _ => st.symm ▸ (payload wide).eval_lt _ _),
    fieldBox_eval,slotBytes wide src time ix,Input.append_ofList]
  rfl

noncomputable def code (wide : Bool) (src : Source) : CircuitCode :=
  ⟨numberedWidth src,(List.range (ticks src)).map (row wide src)⟩

theorem emit_output (wide : Bool) (src : Source) :
    (emit wide).output src.tape = Input.ofList (code wide src).bits := by
  rw [emit,Transducer.append_output,emitUnary_output,sourceNumberedWidth_eval,indexedRecordList_output,
    clockCount_eval,Input.append_ofList]
  have rows : (List.range (ticks src)).flatMap (fun j => (indexedOutput K (emitClock wide) src.tape j).toList) =
      (List.range (ticks src)).flatMap (putList putGate ∘ row wide src) := by
    apply List.flatMap_congr
    intro j hj
    rw [emitClock_output wide src ⟨j,List.mem_range.mp hj⟩,Input.toList_ofList]
    rfl
  unfold K at rows
  rw [rows]
  simp [code,bits,putList,Function.comp_def,List.flatMap_map]


/-- Parsing the full bytes yields the existing typed round or wide bank
schedule on the shared Shor frame. -/
theorem emit_read (wide : Bool) (src : Source) :
    read ((emit wide).output src.tape).toList =
      some ⟨numberedWidth src,ShorCRTTruthBankSiteAction.numberedProgram wide src⟩ := by
  rw [emit_output,Input.toList_ofList]
  change read (ShorCRTTruthBankSiteDecode.code wide src).bits = _
  rw [read_bits,ShorCRTTruthBankSiteDecode.code_decode]
  rfl

end
end DepthReduction.Uniform.ShorCRTTruthBankEmit
