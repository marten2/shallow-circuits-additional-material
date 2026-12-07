module

public import DepthReduction.Uniform.CounterLayout
public import DepthReduction.Uniform.CounterEmission
public import DepthReduction.Uniform.SerializedSource

/-! # Filtering serialized Clifford clocks -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedScan

open CircuitCode

/-- Leave the four extra caller registers available when scanning a gate. -/
def scanPorts : Fin 8 ↪ Fin 12 := Fin.castLEEmb (by decide)

def scanGate : Code 12 := gate.place scanPorts

theorem scanGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length) :
    let t := scanGate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length+(putGate g).length ∧ (t 1).val = opcode g ∧
      (t 2).val = primary g ∧ ∀ j, 5 ≤ j.val → t j = s j := by
  have hp : 0 < cap := by omega
  let t := scanGate.run hp input pos s
  let v := gate.run hp input pos (s ∘ scanPorts)
  obtain ⟨agree, off⟩ := Code.run_place scanPorts hp input pos s gate
  obtain ⟨cur,tag,port,f⟩ := gate_correct input pos hcap (s ∘ scanPorts) g front suffix tape fits start
  have endpoint (j : Fin 8) : t (scanPorts j) = v j := congrFun agree j
  refine ⟨(congrArg Fin.val (endpoint 0)).trans cur, (congrArg Fin.val (endpoint 1)).trans tag,
    (congrArg Fin.val (endpoint 2)).trans port, fun j hj => ?_⟩
  by_cases low : j.val < 8
  · let i : Fin 8 := ⟨j.val,low⟩
    have e : scanPorts i = j := Fin.ext rfl
    simpa only [e, Function.comp_apply] using (endpoint i).trans (f i hj)
  · exact off j (fun ⟨i,e⟩ => low ((congrArg Fin.val e) ▸ i.isLt))

/-- A T has opcode two. This test keeps every other native gate. -/
def isClifford : Expr 12 :=
  .arith .add (.arith .less (.reg 1) (.const 2)) (.arith .less (.const 2) (.reg 1))

theorem isClifford_eval {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (g : GateCode) (tag : (s 1).val = opcode g) :
    (isClifford.eval (by omega : 0 < cap) input pos s).val = g.tWire.isNone.toNat := by
  cases g <;> simp [isClifford,Expr.eval,Arith.eval,tag,opcode,GateCode.tWire,
    Nat.mod_eq_of_lt (show 1 < cap by omega), Nat.mod_eq_of_lt (show 2 < cap by omega)]

/-- The counting pass consumes variable length gate records and uses
one caller register for the number of survivors. -/
def countGate : Code 12 := .seq scanGate (.branch isClifford (bump 10) .skip)

private theorem countGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (g : GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (countFit : (s 10).val+1 < cap) :
    let t := countGate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length+(putGate g).length ∧
      (t 10).val = (s 10).val+g.tWire.isNone.toNat ∧
      ∀ j, 5 ≤ j.val → j ≠ 10 → t j = s j := by
  let u := scanGate.run (by omega : 0 < cap) input pos s
  obtain ⟨cur,tag,_,frame⟩ := scanGate_correct input pos hcap s g front suffix tape fits start
  have flag := isClifford_eval input pos hcap u g tag
  have count := congrArg Fin.val (frame 10 (by decide))
  simp only [countGate,Code.run]
  cases keep : g.tWire.isNone
  · rw [flag,keep]
    exact ⟨cur,by simpa using count,fun j hj _ => frame j hj⟩
  · rw [flag,keep]
    simp only [Bool.toNat_true,Nat.one_ne_zero,ite_false,bump,Code.run,Expr.eval,Arith.eval,
      Nat.mod_eq_of_lt (show 1 < cap by omega)]
    refine ⟨?_,?_,?_⟩
    · simpa only [Function.update_of_ne (by decide : (0 : Fin 12) ≠ 10)] using cur
    · rw [Function.update_self]
      change ((u 10).val+1) % cap = _
      rw [count,Nat.mod_eq_of_lt countFit]
    · intro j hj hn
      exact (Function.update_of_ne hn _ _).trans (frame j hj)

theorem countGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix : List Bool)
    (tape : input = Input.ofList (front ++ gs.flatMap putGate ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (countFit : (s 10).val+gs.length < cap) :
    let t := (countGate.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = front.length+(gs.flatMap putGate).length ∧
      (t 10).val = (s 10).val+(gs.filter fun g => g.tWire.isNone).length ∧
      ∀ j, 5 ≤ j.val → j ≠ 10 → t j = s j := by
  induction gs generalizing s front with
  | nil => exact ⟨by simpa using start,by simp,fun _ _ _ => rfl⟩
  | cons g gs ih =>
    let u := countGate.run (by omega : 0 < cap) input pos s
    have gateTape : input = Input.ofList (front ++ putGate g ++ (gs.flatMap putGate ++ suffix)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨p1,n1,f1⟩ := countGate_correct input pos hcap s g front _ gateTape fits start
      (by simp only [List.length_cons] at countFit; omega)
    have moreTape : input = Input.ofList ((front ++ putGate g) ++ gs.flatMap putGate ++ suffix) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    have nextFit : (u 10).val+gs.length < cap := by
      rw [n1]
      have h : g.tWire.isNone.toNat ≤ 1 := by cases g.tWire.isNone <;> decide
      simp only [List.length_cons] at countFit
      omega
    obtain ⟨p2,n2,f2⟩ := ih u (front ++ putGate g) moreTape
      (by simpa only [List.length_append] using p1) nextFit
    simp only [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.length_append]
    refine ⟨by simpa only [List.length_append,Nat.add_assoc] using p2,?_,fun j hj hn =>
      (f2 j hj hn).trans (f1 j hj hn)⟩
    rw [n2,n1]
    cases keep : g.tWire.isNone
    · simp [keep]
    · simp [keep]
      omega

/-- Save the input boundary, scan a complete gate, and emit its original
encoding precisely when it survives the filter. -/
def emitCliffordGate : Code 12 :=
  .seq (.set 8 (.reg 0)) (.seq scanGate (.branch isClifford CounterEmission.emitRaw .skip))

private theorem emitCliffordGate_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (g : GateCode) (front suffix out : List Bool)
    (tape : input = Input.ofList (front ++ putGate g ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (posFit : pos < cap) (captured : CounterEmission.Captured out pos s)
    (room : (out ++ if g.tWire.isNone then putGate g else []).length < cap) :
    let t := emitCliffordGate.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length+(putGate g).length ∧
      CounterEmission.Captured (out ++ if g.tWire.isNone then putGate g else []) pos t ∧
      ∀ j, 9 ≤ j.val → t j = s j := by
  have hp : 0 < cap := by omega
  let a := Function.update s 8 (s 0)
  let b := scanGate.run hp input pos a
  have ac : (a 0).val = front.length := start
  obtain ⟨cur,tag,_,stable⟩ := scanGate_correct input pos hcap a g front suffix tape fits ac
  have flag := isClifford_eval input pos hcap b g tag
  have b8 : (b 8).val = front.length := (congrArg Fin.val (stable 8 (by decide))).trans start
  have old : CounterEmission.Captured out pos b := by
    have r5 : b 5 = s 5 := stable 5 (by decide)
    have r7 : b 7 = s 7 := stable 7 (by decide)
    simpa only [CounterEmission.Captured,r5,r7] using captured
  have rest (j : Fin 12) (hj : 9 ≤ j.val) : b j = s j :=
    (stable j (by omega)).trans (Function.update_of_ne (by
      intro e; subst j; contradiction) _ _)
  simp only [emitCliffordGate,Code.run,Expr.eval]
  change let v := if (isClifford.eval hp input pos b).val = 0 then b else
      CounterEmission.emitRaw.run hp input pos b
    (v 0).val = _ ∧ CounterEmission.Captured _ pos v ∧ ∀ j, 9 ≤ j.val → v j = s j
  rw [flag]
  cases keep : g.tWire.isNone
  · simpa [keep] using And.intro cur (And.intro old rest)
  · simp only [keep,Bool.toNat_true,Nat.one_ne_zero,ite_false,ite_true] at room ⊢
    obtain ⟨ok,frame⟩ := CounterEmission.emitRaw_correct_on_append input pos (by omega : 1 < cap) posFit b
      out front (putGate g) suffix tape old b8 cur (by simpa only [List.length_append] using room)
    exact ⟨(congrArg Fin.val (frame 0 (by decide) (by decide))).trans cur,
      ok,fun j hj => (frame j (by intro e; subst j; contradiction)
        (by intro e; subst j; contradiction)).trans (rest j hj)⟩

private theorem emitCliffordGates_correct {cap : ℕ} (input : Input) (pos : ℕ) (hcap : 4 < cap)
    (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix out : List Bool)
    (tape : input = Input.ofList (front ++ gs.flatMap putGate ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (posFit : pos < cap) (captured : CounterEmission.Captured out pos s)
    (room : (out ++ ((gs.filter fun g => g.tWire.isNone).flatMap putGate)).length < cap) :
    let t := (emitCliffordGate.run (by omega : 0 < cap) input pos)^[gs.length] s
    (t 0).val = front.length+(gs.flatMap putGate).length ∧
      CounterEmission.Captured (out ++ ((gs.filter fun g => g.tWire.isNone).flatMap putGate)) pos t ∧
      ∀ j, 9 ≤ j.val → t j = s j := by
  induction gs generalizing s front out with
  | nil => exact ⟨by simpa using start,by simpa using captured,fun _ _ => rfl⟩
  | cons g gs ih =>
    let u := emitCliffordGate.run (by omega : 0 < cap) input pos s
    let record := if g.tWire.isNone then putGate g else []
    have fields : ((g::gs).filter fun a => a.tWire.isNone).flatMap putGate =
        record ++ ((gs.filter fun a => a.tWire.isNone).flatMap putGate) := by
      cases keep : g.tWire.isNone <;> simp [record,keep]
    have room' : ((out ++ record) ++ ((gs.filter fun a => a.tWire.isNone).flatMap putGate)).length < cap := by
      simpa only [fields,List.append_assoc] using room
    have gateTape : input = Input.ofList (front ++ putGate g ++ (gs.flatMap putGate ++ suffix)) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨p1,n1,f1⟩ := emitCliffordGate_correct input pos hcap s g front _ out
      gateTape fits start posFit captured (by
        change (out ++ record).length < cap
        simp only [List.length_append] at room' ⊢
        omega)
    have moreTape : input = Input.ofList ((front ++ putGate g) ++ gs.flatMap putGate ++ suffix) := by
      simpa only [List.flatMap_cons,List.append_assoc] using tape
    obtain ⟨p2,n2,f2⟩ := ih u (front ++ putGate g) (out ++ record) moreTape
      (by simpa only [List.length_append] using p1) n1 room'
    simp only [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.length_append,fields]
    exact ⟨by simpa only [List.length_append,Nat.add_assoc] using p2,
      by simpa only [List.append_assoc] using n2,fun j hj => (f2 j hj).trans (f1 j hj)⟩

/-- Make a counting pass over the row, emit the new unary gate count,
then replay the same input row to copy the surviving records. -/
def emitCliffordRow : Code 12 :=
  .seq (unary 0 6)
    (.seq (.set 9 (.reg 0))
      (.seq (.set 10 (.const 0))
        (.seq (.repeat (.reg 6) countGate)
          (.seq CounterEmission.emitUnary
            (.seq (.set 0 (.reg 9)) (.repeat (.reg 6) emitCliffordGate))))))

private theorem emitCliffordRow_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 4 < cap) (s : Fin 12 → Fin cap) (gs : List GateCode) (front suffix out : List Bool)
    (tape : input = Input.ofList (front ++ putList putGate gs ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (posFit : pos < cap) (captured : CounterEmission.Captured out pos s)
    (room : (out ++ putList putGate (gs.filter fun g => g.tWire.isNone)).length < cap) :
    let t := emitCliffordRow.run (by omega : 0 < cap) input pos s
    (t 0).val = front.length+(putList putGate gs).length ∧
      CounterEmission.Captured (out ++ putList putGate (gs.filter fun g => g.tWire.isNone)) pos t ∧
      t 11 = s 11 := by
  have hp : 0 < cap := by omega
  let front' := front ++ putNat gs.length
  let a := (unary 0 6).run hp input pos s
  let b := Function.update (Function.update a 9 (a 0)) 10 ⟨0,hp⟩
  have countTape : input = Input.ofList (front ++ putNat gs.length ++ (gs.flatMap putGate ++ suffix)) := by
    simpa only [putList,List.append_assoc] using tape
  obtain ⟨ac,gc,af⟩ := unary_correct input pos (by omega : 1 < cap) s 0 6 (by decide)
    front (gs.flatMap putGate ++ suffix) gs.length countTape fits start
  have ready : input = Input.ofList (front' ++ gs.flatMap putGate ++ suffix) := by
    simpa only [front',List.append_assoc] using countTape
  have frontLen : front'.length = front.length+(putNat gs.length).length := List.length_append
  have bc : (b 0).val = front'.length := ac.trans frontLen.symm
  have countFits : (b 10).val+gs.length < cap := by
    have le : gs.length ≤ input.length := by
      rw [tape]
      simp [Input.ofList,putList,putNat]
      omega
    change 0+gs.length < cap
    omega
  have bn : (b 6).val = gs.length := gc
  let u := (countGate.run hp input pos)^[gs.length] b
  obtain ⟨_,uc,uf⟩ := countGates_correct input pos hcap b gs front' suffix ready fits bc countFits
  let kept := gs.filter fun g => g.tWire.isNone
  have count : (u 10).val = kept.length := by simpa [b,kept] using uc
  have at9 : (u 9).val = front'.length := (congrArg Fin.val (uf 9 (by decide) (by decide))).trans bc
  have saved6 : (u 6).val = gs.length := (congrArg Fin.val (uf 6 (by decide) (by decide))).trans bn
  have u5 : u 5 = s 5 := (uf 5 (by decide) (by decide)).trans (af 5 (by decide) (by decide))
  have u7 : u 7 = s 7 := (uf 7 (by decide) (by decide)).trans (af 7 (by decide) (by decide))
  have u11 : u 11 = s 11 := (uf 11 (by decide) (by decide)).trans (af 11 (by decide) (by decide))
  have emitted : CounterEmission.Captured out pos u := by
    simpa only [CounterEmission.Captured,u5,u7] using captured
  have headerRoom : (out ++ putNat (u 10).val).length < cap := by
    rw [count]
    change (out ++ putList putGate kept).length < cap at room
    simp only [putList,List.length_append] at room ⊢
    omega
  let v := CounterEmission.emitUnary.run hp input pos u
  obtain ⟨vh,vf⟩ := CounterEmission.emitUnary_correct input pos (by omega : 1 < cap) posFit u out emitted
    (by simpa only [List.length_append] using headerRoom)
  let w := Function.update v 0 (v 9)
  have wc : (w 0).val = front'.length := by
    change (v 9).val = _
    exact (congrArg Fin.val (vf 9 (by decide) (by decide))).trans at9
  have wn : (w 6).val = gs.length :=
    (congrArg Fin.val (vf 6 (by decide) (by decide))).trans saved6
  have wh : CounterEmission.Captured (out ++ putNat kept.length) pos w := by
    simpa only [w,CounterEmission.Captured,Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 12) ≠ 0),←count] using vh
  obtain ⟨done,action,frame⟩ := emitCliffordGates_correct input pos hcap w gs front' suffix
    (out ++ putNat kept.length) ready fits wc posFit wh
    (by simpa only [putList,List.append_assoc] using room)
  simp only [emitCliffordRow,Code.run,Expr.eval,Nat.zero_mod]
  let v' := CounterEmission.emitUnary.run hp input pos ((countGate.run hp input pos)^[(b 6).val] b)
  let w' := Function.update v' 0 (v' 9)
  change let t := (emitCliffordGate.run hp input pos)^[(w' 6).val] w'
         (t 0).val = _ ∧ CounterEmission.Captured _ pos t ∧ t 11 = s 11
  have same : w' = w := by simp only [w',v',bn,w,v,u]
  rw [same]
  rw [wn]
  exact ⟨by simpa only [front',putList,List.length_append,Nat.add_assoc] using done,
    by simpa only [kept,putList,List.append_assoc] using action,
    (frame 11 (by decide)).trans ((vf 11 (by decide) (by decide)).trans u11)⟩

private theorem cliffordGateBytes_le (gs : List GateCode) :
    ((gs.filter fun g => g.tWire.isNone).flatMap putGate).length ≤ (gs.flatMap putGate).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases keep : g.tWire.isNone <;> simp [keep] at *
    · omega
    · exact ih

private theorem cliffordRowBytes_le (gs : List GateCode) :
    (putList putGate (gs.filter fun g => g.tWire.isNone)).length ≤ (putList putGate gs).length := by
  have gates := cliffordGateBytes_le gs
  have count := List.length_filter_le (fun g : GateCode => g.tWire.isNone) gs
  have field (n : ℕ) : (putNat n).length = n+1 := by simp [putNat]
  simp only [putList,List.length_append,field]
  omega

def cliffordRows (rows : List (List GateCode)) : List Bool :=
  rows.flatMap (fun gs => putList putGate (gs.filter fun g => g.tWire.isNone))

theorem cliffordRows_length_le (rows : List (List GateCode)) :
    (cliffordRows rows).length ≤ (rows.flatMap (putList putGate)).length := by
  induction rows with
  | nil => simp [cliffordRows]
  | cons gs rows ih =>
    simp only [cliffordRows,List.flatMap_cons,List.length_append] at *
    exact Nat.add_le_add (cliffordRowBytes_le gs) ih

private theorem emitCliffordRows_correct {cap : ℕ} (input : Input) (pos : ℕ)
    (hcap : 4 < cap) (s : Fin 12 → Fin cap) (rows : List (List GateCode))
    (front suffix out : List Bool)
    (tape : input = Input.ofList (front ++ rows.flatMap (putList putGate) ++ suffix))
    (fits : input.length < cap) (start : (s 0).val = front.length)
    (posFit : pos < cap) (captured : CounterEmission.Captured out pos s)
    (room : (out ++ cliffordRows rows).length < cap) :
    let t := (emitCliffordRow.run (by omega : 0 < cap) input pos)^[rows.length] s
    (t 0).val = front.length+(rows.flatMap (putList putGate)).length ∧
      CounterEmission.Captured (out ++ cliffordRows rows) pos t := by
  induction rows generalizing s front out with
  | nil => exact ⟨by simpa using start,by simpa [cliffordRows] using captured⟩
  | cons gs rows ih =>
    let body := putList putGate gs
    let filtered := putList putGate (gs.filter fun g => g.tWire.isNone)
    let u := emitCliffordRow.run (by omega : 0 < cap) input pos s
    have first : input = Input.ofList (front ++ body ++ (rows.flatMap (putList putGate) ++ suffix)) := by
      simpa only [body,List.flatMap_cons,List.append_assoc] using tape
    have more : input = Input.ofList ((front ++ body) ++ rows.flatMap (putList putGate) ++ suffix) := by
      simpa only [body,List.flatMap_cons,List.append_assoc] using tape
    have room' : (out ++ filtered ++ cliffordRows rows).length < cap := by
      simpa only [cliffordRows,List.flatMap_cons,List.append_assoc] using room
    obtain ⟨uc,uo,_⟩ := emitCliffordRow_correct input pos hcap s gs front _ out first fits
      start posFit captured (by
        change (out ++ filtered).length < cap
        simp only [List.length_append] at room' ⊢
        omega)
    obtain ⟨done,action⟩ := ih u (front ++ body) (out ++ filtered) more
      (by simpa only [body,List.length_append] using uc) uo room'
    simp only [List.length_cons,Function.iterate_succ_apply,cliffordRows,List.flatMap_cons,List.length_append]
    exact ⟨by simpa only [body,List.length_append,Nat.add_assoc] using done,
      by simpa only [cliffordRows,filtered,List.append_assoc] using action⟩

/-- The width and clock count are unchanged. Each clock is retained,
including those whose surviving gate list is empty. -/
def emitClifford : Code 12 :=
  .seq (unary 0 1) (.seq (unary 0 11)
    (.seq CounterEmission.emitRaw (.repeat (.reg 11) emitCliffordRow)))

def cliffordLength : Query := .counter ⟨11,1,.seq emitClifford (.set 0 (.reg 5))⟩

def cliffordBit : Query := .counter ⟨11,1,.seq emitClifford (.set 0 (.reg 7))⟩

def cliffordTransducer : Transducer := ⟨cliffordLength,cliffordBit⟩

private theorem cliffordBits (c : CircuitCode) :
    c.ordinaryClifford.bits = (putNat c.width ++ putNat c.clocks.length) ++ cliffordRows c.clocks := by
  simp [CircuitCode.ordinaryClifford,bits,putList,cliffordRows,List.flatMap_map,
    List.append_assoc]

theorem cliffordBits_length_le (c : CircuitCode) : c.ordinaryClifford.bits.length ≤ c.bits.length := by
  rw [cliffordBits]
  have raw : c.bits = (putNat c.width ++ putNat c.clocks.length) ++
      c.clocks.flatMap (putList putGate) := by simp [bits,putList,List.append_assoc]
  rw [raw]
  simpa only [List.length_append] using Nat.add_le_add_left (cliffordRows_length_le c.clocks)
    (putNat c.width ++ putNat c.clocks.length).length

private theorem emitClifford_correct (c : CircuitCode) (pos : ℕ)
    (posFit : pos < ((Input.ofList c.bits).length+2)^2) :
    let input := Input.ofList c.bits
    let cap := (input.length+2)^2
    let hp : 0 < cap := by positivity
    let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
    CounterEmission.Captured c.ordinaryClifford.bits pos (emitClifford.run hp input pos s) := by
  let input := Input.ofList c.bits
  let cap := (input.length+2)^2
  have large : input.length+2 ≤ cap := by
    change _ ≤ (input.length+2)^2
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hp : 0 < cap := by omega
  have len2 : 2 ≤ input.length := by
    have h : 1 ≤ (putNat c.width).length := by simp [putNat]
    have h' : 1 ≤ (putList (putList putGate) c.clocks).length := by
      simp only [putList,List.length_append,putNat,List.length_replicate,List.length_singleton]
      omega
    change 2 ≤ (putNat c.width ++ putList (putList putGate) c.clocks).length
    rw [List.length_append]
    omega
  have cap4 : 4 < cap := by
    have h : 4^2 ≤ cap := Nat.pow_le_pow_left (by omega) _
    omega
  have fits : input.length < cap := by omega
  let s : Fin 12 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 1).run hp input pos s
  let b := (unary 0 11).run hp input pos a
  let front := putNat c.width ++ putNat c.clocks.length
  let rows := c.clocks.flatMap (putList putGate)
  have tape : input = Input.ofList (front ++ rows) := by simp [input,bits,putList,front,rows,List.append_assoc]
  obtain ⟨ac,_,af⟩ := unary_correct input pos (by omega : 1 < cap) s 0 1 (by decide)
    [] (putList (putList putGate) c.clocks) c.width (by simp [input,bits]) fits rfl
  have mid : input = Input.ofList (putNat c.width ++ putNat c.clocks.length ++ rows) := tape
  obtain ⟨bc,clock,bf⟩ := unary_correct input pos (by omega : 1 < cap) a 0 11 (by decide)
    (putNat c.width) rows c.clocks.length mid fits (by simpa using ac)
  have copied : CounterEmission.Captured [] pos b := by
    refine ⟨?_,fun no => (Nat.not_lt_zero _ no).elim⟩
    exact congrArg Fin.val ((bf 5 (by decide) (by decide)).trans (af 5 (by decide) (by decide)))
  have start : (b 8).val = ([] : List Bool).length :=
    congrArg Fin.val ((bf 8 (by decide) (by decide)).trans (af 8 (by decide) (by decide)))
  have finish : (b 0).val = ([] : List Bool).length+front.length := by
    simpa only [front,List.length_nil,Nat.zero_add,List.length_append] using bc
  have headerRoom : ([] ++ front).length < cap := by
    have h : front.length ≤ input.length := by rw [tape]; simp [Input.ofList]
    simpa using h.trans_lt fits
  let u := CounterEmission.emitRaw.run hp input pos b
  obtain ⟨out,frame⟩ := CounterEmission.emitRaw_correct_on_append input pos (by omega : 1 < cap) posFit b
    [] [] front rows (by simpa using tape) copied start finish
    (by simpa only [List.length_append] using headerRoom)
  have uc : (u 0).val = front.length := (congrArg Fin.val (frame 0 (by decide) (by decide))).trans
    (by simpa using finish)
  have un : (u 11).val = c.clocks.length :=
    (congrArg Fin.val (frame 11 (by decide) (by decide))).trans clock
  have room : (front ++ cliffordRows c.clocks).length < cap := by
    rw [← cliffordBits]
    exact (cliffordBits_length_le c).trans_lt fits
  obtain ⟨_,exactBits⟩ := emitCliffordRows_correct input pos cap4 u c.clocks front [] front
    (by simpa only [List.append_nil] using tape) fits uc posFit (by simpa using out) room
  change CounterEmission.Captured _ pos ((emitCliffordRow.run hp input pos)^[(u 11).val] u)
  rw [un,cliffordBits]
  exact exactBits

theorem cliffordLength_eval (c : CircuitCode) :
    cliffordLength.eval (Input.ofList c.bits) 0 = c.ordinaryClifford.bits.length := by
  have h := emitClifford_correct c 0 (by positivity)
  exact h.1

theorem cliffordBit_eval (c : CircuitCode) (i : ℕ) (hi : i < c.ordinaryClifford.bits.length) :
    cliffordBit.eval (Input.ofList c.bits) i = ((Input.ofList c.ordinaryClifford.bits).read i).toNat := by
  have len : c.ordinaryClifford.bits.length ≤ c.bits.length := cliffordBits_length_le c
  have room : c.bits.length < ((Input.ofList c.bits).length+2)^2 := by
    change c.bits.length < (c.bits.length+2)^2
    rw [Nat.pow_two]
    nlinarith
  exact (emitClifford_correct c i (hi.trans_le len |>.trans room)).2 hi

/-- A fixed length query and a fixed bit query emit the exact canonical
serialization of the ordinary Clifford rows. -/
theorem clifford_compute (c : CircuitCode) :
    cliffordTransducer.compute c.bits = c.ordinaryClifford.bits := by
  unfold Transducer.compute
  rw [← Input.toList_ofList c.ordinaryClifford.bits]
  apply congrArg Input.toList
  have le : (cliffordTransducer.output (Input.ofList c.bits)).length =
      (Input.ofList c.ordinaryClifford.bits).length := cliffordLength_eval c
  apply Input.eq_of_read le
  intro i
  by_cases h : i < c.ordinaryClifford.bits.length
  · have h' : i < (cliffordTransducer.output (Input.ofList c.bits)).length := by rw [le]; exact h
    rw [Input.read,dite_eq_left h']
    change (cliffordBit.eval (Input.ofList c.bits) i).testBit 0 =
      (Input.ofList c.ordinaryClifford.bits).read i
    rw [cliffordBit_eval c i h]
    cases (Input.ofList c.ordinaryClifford.bits).read i <;> rfl
  · have h' : ¬ i < (cliffordTransducer.output (Input.ofList c.bits)).length := by rw [le]; exact h
    rw [Input.read,dite_eq_right h']
    simp [Input.read,Input.ofList,h]

open Circuit Manuscript in
theorem clifford_compute_ordinarySource {w : ℕ} (p : Program (Fin w)) :
    cliffordTransducer.compute (encode p).bits =
      (encode ((ofOrdinary p).stages.flatMap Stage.clifford)).bits := by
  rw [clifford_compute, CircuitCode.ordinaryClifford_encode]

theorem clifford_workspace (n : ℕ) :
    cliffordTransducer.workspaceBits n ≤
      (cliffordLength.workWords*cliffordLength.workDegree +
        cliffordBit.workWords*cliffordBit.workDegree + cliffordLength.outputDegree)*Nat.clog 2 (n+2) :=
  Transducer.workspaceBits_le _ n

end DepthReduction.Uniform.SerializedScan
