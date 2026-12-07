module

public import DepthReduction.Uniform.ShorCRTEqualityTreeSlots
public import DepthReduction.Uniform.TerminalSeedSerializeChain

/-! # Source clock and gate queries for the CRT comparator AND trees -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTEqualityTreeEmit

open Circuit CircuitCode ShorUniform
open ShorRawCRTArm ShorWideCorrectionTape ShorCRTEqualityCopyEmit
open ShorCRTEqualityTreeQuery ShorCRTEqualityTreeSlots ShorCRTEqualityTreeCode
open ShorCountTree ShorIntervalTreeClock ShorProductCoefficientStream
open ShorCountingSeed (probeWidthQuery probeWidthQuery_eval)
open ShorCountingReadout (height)
open ShorCleanAdder (seek seek_eval)
open TerminalSeedSerialize ShorProductExtensionPacking

private def N := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

@[no_expose] def sourceHeight : Query :=
  .pullback probeWidthQuery sourceAddressWidth (blankLength sourceAddressWidth).bitQuery

theorem sourceHeight_eval (src : Source) (i : ℕ) :
    sourceHeight.eval src.tape i = height (addressWidth src) := by
  change probeWidthQuery.eval ((blankLength sourceAddressWidth).output src.tape) i = _
  rw [probeWidthQuery_eval]
  change Nat.clog 2 (sourceAddressWidth.eval src.tape 0+1) = _
  rw [sourceAddressWidth_eval]
  rfl

private def levelAbove (up : Bool) (t : Query) : Query :=
  if up then sub (sub sourceHeight (N 1)) (div t (N toffoliDepth)) else div t (N toffoliDepth)

private def tick (t : Query) : Query := mod t (N toffoliDepth)

private theorem levelAbove_eval (up : Bool) (t : Query) (src : Source) (i : ℕ) :
    (levelAbove up t).eval src.tape i =
      if up then height (addressWidth src)-1-t.eval src.tape i/toffoliDepth else t.eval src.tape i/toffoliDepth := by
  cases up <;> simp [levelAbove,sub,div,N,Query.eval,Arith.eval,sourceHeight_eval]

private theorem tick_eval (t : Query) (src : Source) (i : ℕ) :
    (tick t).eval src.tape i = t.eval src.tape i%toffoliDepth := by
  simp [tick,mod,N,Query.eval,Arith.eval]

private def gateCountAt (k : Query) : Query :=
  seek k ((List.range toffoliDepth).map (fun i => N (siteClockGateCount i)))

private theorem gateCountAt_eval (k : Query) (src : Source) (i : ℕ)
    (h : k.eval src.tape i < toffoliDepth) :
    (gateCountAt k).eval src.tape i = siteClockGateCount (k.eval src.tape i) := by
  rw [gateCountAt,seek_eval]
  have fit : k.eval src.tape i < (List.range toffoliDepth).length := by simpa using h
  simp [List.getElem?_eq_getElem fit,N]

/-- Number of gates in a numbered Up or Down clock. -/
@[no_expose] def rowCountAt (up : Bool) (t : Query) : Query :=
  mul sourceAddressRows (mul (levelSize (levelAbove up t)) (gateCountAt (tick t)))

theorem clockCode_length (n d p k : ℕ) :
    (clockCode n d p k).length = 2^n*(2^p*siteClockGateCount k) := by
  have aux (xs : List (Fin (2^n))) :
      (xs.flatMap fun r => rowCode n d p r.val k).length = xs.length*(2^p*siteClockGateCount k) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,rowCode_length,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [clockCode,aux,List.length_finRange]

theorem rowCountAt_eval (up : Bool) (t : Query) (src : Source) (i : ℕ)
    (lt : t.eval src.tape i / toffoliDepth < height (addressWidth src)) :
    let n := addressWidth src
    let h := height n
    let j := t.eval src.tape i / toffoliDepth
    let d := if up then j else h-1-j
    let p := if up then h-1-j else j
    let k := t.eval src.tape i % toffoliDepth
    (rowCountAt up t).eval src.tape i = (clockCode n d p k).length := by
  dsimp only
  have level : (levelAbove up t).eval src.tape i ≤ height (addressWidth src) := by
    rw [levelAbove_eval]
    cases up
    · exact lt.le
    · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have live : (tick t).eval src.tape i < toffoliDepth := by rw [tick_eval]; exact Nat.mod_lt _ (by decide)
  change sourceAddressRows.eval src.tape i*((levelSize (levelAbove up t)).eval src.tape i *
    (gateCountAt (tick t)).eval src.tape i) = _
  rw [sourceAddressRows_eval,levelSize_eval _ _ _ level,levelAbove_eval,gateCountAt_eval _ _ _ live,
    tick_eval,clockCode_length]


private def spanAt (up : Bool) (t : Query) : Query :=
  mul (levelSize (levelAbove up t)) (gateCountAt (tick t))

private def rowAt (up : Bool) (t g : Query) : Query := div g (spanAt up t)
private def withinRow (up : Bool) (t g : Query) : Query := mod g (spanAt up t)
private def siteAt (up : Bool) (t g : Query) : Query := div (withinRow up t g) (gateCountAt (tick t))
private def gateAt (up : Bool) (t g : Query) : Query := mod (withinRow up t g) (gateCountAt (tick t))

private def lenAt (k g : Query) : Query := seek k (lengths.map fun xs => seek g (xs.map N))

private def offsetAt (k g : Query) : Query :=
  seek k ((List.range toffoliDepth).map fun i =>
    seek g ((List.range 3).map fun j => N (fieldOffset i j)))

private theorem seek_small (q : Query) (xs : List ℕ) (src : Source) (i : ℕ) :
    (seek q (xs.map N)).eval src.tape i = xs[q.eval src.tape i]?.getD 0 := by
  rw [seek_eval]
  simp only [List.getElem?_map,Option.map_map,Function.comp_def,N,smallQuery_eval]
  cases xs[q.eval src.tape i]? <;> rfl

private theorem lenAt_eval (k g : Query) (src : Source) (i : ℕ) :
    (lenAt k g).eval src.tape i = ((rowWidths (k.eval src.tape i))[g.eval src.tape i]?).getD 0 := by
  rw [lenAt,seek_eval]
  simp only [rowWidths,List.getElem?_map,Option.map_map,Function.comp_def]
  cases lengths[k.eval src.tape i]? <;> simp [seek_small]

private theorem offsetAt_eval (k g : Query) (src : Source) (i : ℕ)
    (hk : k.eval src.tape i < toffoliDepth) (hg : g.eval src.tape i < 3) :
    (offsetAt k g).eval src.tape i = fieldOffset (k.eval src.tape i) (g.eval src.tape i) := by
  rw [offsetAt,seek_eval]
  simp only [List.getElem?_map,Option.map_map,Function.comp_def]
  have fit : k.eval src.tape i < (List.range toffoliDepth).length := by simpa using hk
  rw [List.getElem?_eq_getElem fit,Option.map_some,Option.getD_some,List.getElem_range]
  rw [show (List.range 3).map (fun j => N (fieldOffset (k.eval src.tape i) j)) =
    ((List.range 3).map (fieldOffset (k.eval src.tape i))).map N by simp [List.map_map]]
  rw [seek_small,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hg)]
  simp

private def groupLength (up : Bool) (t g : Query) : Query := lenAt (tick t) (gateAt up t g)

private def groupField (up : Bool) (t g f : Query) : Query :=
  fieldAt (levelAbove up t) (rowAt up t g) (siteAt up t g) (tick t)
    (add (offsetAt (tick t) (gateAt up t g)) f)

private theorem repClock (n d p k : ℕ) (g : Fin (clockCode n d p k).length) (hk : k < toffoliDepth) :
    let C := siteClockGateCount k
    let B := 2^p*C
    let r := g.val/B
    let s := g.val%B/C
    let j := g.val%B%C
    s < 2^p ∧ j < C ∧
      (clockCode n d p k)[g.val]? =
        ((toffoliCode (clockAddress n d p r s 0) (clockAddress n d p r s 1)
          (clockAddress n d p r s 2))[k]?.getD [])[j]? := by
  dsimp only
  let C := siteClockGateCount k
  let B := 2^p*C
  have Cpos : 0<C := siteClockGateCount_pos k hk
  have Bpos : 0<B := Nat.mul_pos (Nat.two_pow_pos _) Cpos
  have r : g.val/B < 2^n := (Nat.div_lt_iff_lt_mul Bpos).mpr (by simpa [B,C,clockCode_length] using g.isLt)
  have s : g.val%B/C < 2^p := (Nat.div_lt_iff_lt_mul Cpos).mpr (Nat.mod_lt _ Bpos)
  have j : g.val%B%C < C := Nat.mod_lt _ Cpos
  refine ⟨s,j,?_⟩
  have split : g.val/B*B+g.val%B/C*C+g.val%B%C = g.val := by
    calc
      _ = g.val%B%C+C*(g.val%B/C)+B*(g.val/B) := by ring
      _ = g.val%B+B*(g.val/B) := by rw [Nat.mod_add_div]
      _ = g.val := Nat.mod_add_div _ _
  have q := clockCode_get n d p k ⟨_,r⟩ ⟨_,s⟩ ⟨_,j⟩
  change (clockCode n d p k)[g.val/B*B+g.val%B/C*C+g.val%B%C]? = _ at q
  rw [split] at q
  exact q

private theorem gateCount_le (k : ℕ) (h : k<toffoliDepth) : siteClockGateCount k ≤ 3 := by
  change k<10 at h
  interval_cases k <;> decide


set_option maxHeartbeats 600000 in
private theorem groupAt_spec (up : Bool) (t g : Query) (src : Source) (i time : ℕ)
    (et : t.eval src.tape i = time) (lt : time / toffoliDepth < height (addressWidth src)) :
    let n := addressWidth src
    let h := height n
    let j := time / toffoliDepth
    let d := if up then j else h-1-j
    let p := if up then h-1-j else j
    let k := time % toffoliDepth
    let row := clockCode n d p k
    ∀ a : Fin row.length, g.eval src.tape i = a.val →
      (groupLength up t g).eval src.tape i = (nativeGateFields row[a.val]).length ∧
      ∀ (f : Query) (b : Fin (nativeGateFields row[a.val]).length), f.eval src.tape i = b.val →
        (groupField up t g f).eval src.tape i = (nativeGateFields row[a.val])[b.val] := by
  subst time
  dsimp only
  intro a ga
  let n := addressWidth src
  let h := height n
  let j := t.eval src.tape i / toffoliDepth
  let d := if up then j else h-1-j
  let p := if up then h-1-j else j
  let k := t.eval src.tape i % toffoliDepth
  let row := clockCode n d p k
  change Fin row.length at a
  have shape : d+1+p=h := by cases up <;> simp only [d,p,j,h,n,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hk : k < toffoliDepth := Nat.mod_lt _ (by decide)
  have pe : (levelAbove up t).eval src.tape i = p := levelAbove_eval _ _ _ _
  have ke : (tick t).eval src.tape i = k := tick_eval _ _ _
  let C := siteClockGateCount k
  let B := 2^p*C
  have ce : (gateCountAt (tick t)).eval src.tape i = C := by
    rw [gateCountAt_eval _ _ _ (ke.symm ▸ hk),ke]
  have se : (spanAt up t).eval src.tape i = B := by
    change (levelSize (levelAbove up t)).eval src.tape i *
      (gateCountAt (tick t)).eval src.tape i = _
    rw [levelSize_eval _ _ _ (pe.symm ▸ (show p≤h by omega)),ce,pe]
  let r := a.val/B
  let s := a.val%B/C
  let v := a.val%B%C
  have re : (rowAt up t g).eval src.tape i = r := by
    change g.eval src.tape i / (spanAt up t).eval src.tape i = _
    rw [ga,se]
  have we : (withinRow up t g).eval src.tape i = a.val%B := by
    change g.eval src.tape i % (spanAt up t).eval src.tape i = _
    rw [ga,se]
  have te : (siteAt up t g).eval src.tape i = s := by
    change (withinRow up t g).eval src.tape i / (gateCountAt (tick t)).eval src.tape i = _
    rw [we,ce]
  have ge : (gateAt up t g).eval src.tape i = v := by
    change (withinRow up t g).eval src.tape i % (gateCountAt (tick t)).eval src.tape i = _
    rw [we,ce]
  obtain ⟨ss,vv,route⟩ := repClock n d p k a hk
  change s < 2^p at ss
  change v < C at vv
  let x := clockAddress n d p r s 0
  let y := clockAddress n d p r s 1
  let z := clockAddress n d p r s 2
  let L := (toffoliCode x y z)[k]?.getD []
  have fit : v < L.length := by
    rw [show L.length = C from toffoliCode_clock_length _ _ _ _]
    exact vv
  have identify : row[a.val] = L[v] := by
    change row[a.val]? = L[v]? at route
    rw [List.getElem?_eq_getElem a.isLt,List.getElem?_eq_getElem fit,Option.some.injEq] at route
    exact route
  have cv : v<3 := vv.trans_le (gateCount_le k hk)
  have num : nativeGateFields row[a.val] = nativeGateFields L[v] := congrArg nativeGateFields identify
  constructor
  · rw [groupLength,lenAt_eval,ke,ge,identify,← rowWidths_correct x y z k hk]
    simp [L,List.getElem?_map,List.getElem?_eq_getElem fit]
  · intro f b fb
    have e : (add (offsetAt (tick t) (gateAt up t g)) f).eval src.tape i = fieldOffset k v+b.val := by
      change (offsetAt (tick t) (gateAt up t g)).eval src.tape i+f.eval src.tape i = _
      rw [offsetAt_eval _ _ _ _ (ke.symm ▸ hk) (ge.symm ▸ cv),ke,ge,fb]
    change (fieldAt _ _ _ _ _).eval src.tape i = _
    rw [fieldAt_eval _ _ _ _ _ _ _ d p pe shape (te.symm ▸ ss),re,te,ke,e]
    have bfit : b.val < (nativeGateFields L[v]).length := by rw [← num]; exact b.isLt
    have bf := fieldOffset_correct x y z k hk ⟨v,fit⟩ ⟨b.val,bfit⟩
    change (((gateFields x y z)[k]?.getD [])[fieldOffset k v+b.val]?).getD 0 = _
    change _ = (nativeGateFields L[v])[b.val] at bf
    rw [bf]
    have eq := congrArg (fun xs : List ℕ => xs[b.val]?) num
    have leftfit : b.val < (nativeGateFields row[a.val]).length := b.isLt
    rw [List.getElem?_eq_getElem leftfit,List.getElem?_eq_getElem bfit,Option.some.injEq] at eq
    exact eq.symm


private theorem rowRoom (n d p k : ℕ) (hk : k<toffoliDepth) (g : GateCode)
    (mem : g ∈ clockCode n d p k) : (nativeGateFields g).length ≤ 5 := by
  rw [clockCode,List.mem_flatMap] at mem
  obtain ⟨r,_,rs⟩ := mem
  rw [rowCode,List.mem_flatMap] at rs
  obtain ⟨s,_,inside⟩ := rs
  have bound := List.mem_map_of_mem (f := List.length ∘ nativeGateFields) inside
  rw [rowWidths_correct _ _ _ _ hk] at bound
  clear inside
  change k<10 at hk
  interval_cases k <;> simp [rowWidths,lengths] at bound <;> omega

private theorem encodedFieldsSmall {w : ℕ} (g : Gate (Fin w)) (f : ℕ)
    (mem : f ∈ nativeGateFields (GateCode.encode g)) : f < w+5 := by
  cases g with
  | H q | S q | T q =>
    have qq := q.isLt
    simp [GateCode.encode,nativeGateFields,SerializedScan.opcode,SerializedScan.primary,
      SerializedNativeGateRows.extraFields] at mem
    omega
  | cnot a b _ =>
    have aa := a.isLt
    have bb := b.isLt
    simp [GateCode.encode,nativeGateFields,SerializedScan.opcode,SerializedScan.primary,
      SerializedNativeGateRows.extraFields] at mem
    omega
  | fanout a zs _ =>
    let targets := ((List.finRange w).filter (· ∈ zs)).map Fin.val
    have aa := a.isLt
    have len : targets.length ≤ w := by
      simpa only [targets,List.length_map,List.length_finRange] using
        (List.length_filter_le (p := fun q : Fin w => decide (q ∈ zs)) (List.finRange w))
    change f ∈ nativeGateFields (.fanout a.val targets) at mem
    simp only [nativeGateFields,SerializedScan.opcode,SerializedScan.primary,
      SerializedNativeGateRows.extraFields,List.mem_cons] at mem
    rcases mem with ff|ff|ff|ff
    · omega
    · omega
    · omega
    · obtain ⟨q,_,qf⟩ := List.mem_map.mp ff
      have := q.isLt
      omega

private theorem rowFieldsSmall (up : Bool) (n d p k : ℕ) (hk : k<toffoliDepth)
    (g : GateCode) (f : ℕ) (hg : g ∈ clockCode n d p k) (hf : f ∈ nativeGateFields g) :
    f < width n (d+1+p)+5 := by
  rw [← clockCode_eq up n d p k hk] at hg
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hg
  exact encodedFieldsSmall _ _ hf

private def frameWidth : Query := add sourcePrefix (mul sourceAddressRows sourceNodeCount)

private theorem frameWidth_eval (src : Source) (i : ℕ) :
    frameWidth.eval src.tape i = width (addressWidth src) (height (addressWidth src)) := by
  simp [frameWidth,add,mul,Query.eval,Arith.eval,sourcePrefix_eval,sourceAddressRows_eval,sourceNodeCount_eval]

private def fieldStride : Query := add frameWidth (N 5)

private theorem fieldStride_eval (src : Source) (i : ℕ) :
    fieldStride.eval src.tape i = width (addressWidth src) (height (addressWidth src))+5 := by
  change frameWidth.eval src.tape i + (N 5).eval src.tape i = _
  rw [frameWidth_eval,show (N 5).eval src.tape i = 5 from smallQuery_eval 5 _ _]

/-- Bytes of one upward or downward clock, indexed on the original supplied-square tape. -/
@[no_expose] def emitClock (degree : ℕ) (up : Bool) : Transducer :=
  ShorResidueSource.emitIndexedGateRow degree (rowCountAt up (positionQuery degree)) (N 5) fieldStride
    (groupLength up) (groupField up)

set_option maxHeartbeats 600000 in
theorem emitClock_output (degree : ℕ) (up : Bool) (src : Source) (time : ℕ)
    (request : time < (src.tape.length+2)^degree)
    (live : time < toffoliDepth*height (addressWidth src)) :
    let n := addressWidth src
    let h := height n
    let j := time/toffoliDepth
    let d := if up then j else h-1-j
    let p := if up then h-1-j else j
    let k := time%toffoliDepth
    indexedOutput degree (emitClock degree up) src.tape time = Input.ofList (putList putGate (clockCode n d p k)) := by
  dsimp only
  let n := addressWidth src
  let h := height n
  let j := time/toffoliDepth
  let d := if up then j else h-1-j
  let p := if up then h-1-j else j
  let k := time%toffoliDepth
  have lt : j<h := (Nat.div_lt_iff_lt_mul (by decide : 0<toffoliDepth)).mpr (by
    simpa [n,h,Nat.mul_comm] using live)
  have shape : d+1+p=h := by cases up <;> simp only [d,p,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have kt : k<toffoliDepth := Nat.mod_lt _ (by decide)
  have pos := positionQuery_eval degree src.tape time request
  have size := rowCountAt_eval up (positionQuery degree) src time (by rw [pos]; exact lt)
  rw [pos] at size
  unfold emitClock
  refine ShorResidueSource.emitIndexedGateRow_output degree (rowCountAt up (positionQuery degree))
    (N 5) fieldStride (groupLength up) (groupField up) src.tape time request (clockCode n d p k) 5
    size (smallQuery_eval 5 _ _) (by rw [fieldStride_eval]; omega)
    (rowRoom n d p k kt) (fun g hg f hf => ?_) ?_ ?_
  · rw [fieldStride_eval]
    change f < width n h+5
    rw [← shape]
    exact rowFieldsSmall up n d p k kt g f hg hf
  · intro a timeQ g i et eg
    exact (groupAt_spec up timeQ g src i time et lt a eg).1
  · intro a b timeQ g f i _ et eg ef
    exact (groupAt_spec up timeQ g src i time et lt a eg).2 f b ef

theorem emitClock_workspace (degree : ℕ) (up : Bool) :
    ∃ C, ∀ n, (emitClock degree up).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitClock degree up).workspaceBits_le⟩

private def clockCount : Query := mul (N toffoliDepth) sourceHeight

private theorem clockCount_eval (src : Source) :
    clockCount.eval src.tape 0 = toffoliDepth*height (addressWidth src) := by
  change (N toffoliDepth).eval src.tape 0*sourceHeight.eval src.tape 0 = _
  rw [show (N toffoliDepth).eval src.tape 0 = toffoliDepth from smallQuery_eval _ _ _,sourceHeight_eval]

/-- Emit all clocks of the comparator AND-tree Up or Down pass, including the
width and clock-count header, directly from the original source tape. -/
@[no_expose] def emitPass (up : Bool) : Transducer :=
  (emitUnary frameWidth).append (indexedRecordList clockCount (emitClock clockCount.outputDegree up))

set_option maxHeartbeats 600000 in
theorem emitPass_output (up : Bool) (src : Source) :
    (emitPass up).output src.tape = Input.ofList (code up (addressWidth src)
      (height (addressWidth src))).bits := by
  let n := addressWidth src
  let h := height n
  let m := toffoliDepth*h
  let degree := clockCount.outputDegree
  have payload :
      (List.range m).flatMap (fun time => (indexedOutput degree (emitClock degree up) src.tape time).toList) =
        (code up n h).clocks.flatMap (putList putGate) := by
    unfold ShorCRTEqualityTreeCode.code
    simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro time member
    have live : time<m := List.mem_range.mp member
    have request : time < (src.tape.length+2)^degree := by
      have bound := clockCount.eval_lt src.tape 0
      rw [clockCount_eval] at bound
      exact live.trans bound
    rw [emitClock_output degree up src time request live,Input.toList_ofList]
  have len : (code up n h).clocks.length = m := by simp [ShorCRTEqualityTreeCode.code,m]
  rw [emitPass,Transducer.append_output,emitUnary_output,frameWidth_eval,
    indexedRecordList_output,clockCount_eval,Input.append_ofList]
  change Input.ofList (putNat (width n h) ++ (putNat m ++ _)) =
    Input.ofList (code up n h).bits
  rw [payload]
  simp only [CircuitCode.bits,putList,len]
  rfl

theorem emitPass_read (up : Bool) (src : Source) :
    read ((emitPass up).output src.tape).toList =
      some ⟨width (addressWidth src) (height (addressWidth src)),
        program up (addressWidth src) (height (addressWidth src))⟩ := by
  rw [emitPass_output,code_encode,Input.toList_ofList,read_encode_bits]

theorem emitPass_workspace (up : Bool) :
    ∃ C, ∀ n, (emitPass up).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitPass up).workspaceBits_le⟩


end DepthReduction.Uniform.ShorCRTEqualityTreeEmit
