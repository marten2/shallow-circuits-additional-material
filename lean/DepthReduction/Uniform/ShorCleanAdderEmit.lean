module

public import DepthReduction.Uniform.ShorCleanAdderCode
public import DepthReduction.Uniform.ShorProductCoefficientStream
public import DepthReduction.Uniform.TerminalSeedSerializeTerm
public import DepthReduction.Uniform.ShorModulusTape

/-! # Emit all clean adder clocks from the word length -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCleanAdder

open Circuit CircuitCode ShorIntervalTreeClock TerminalSeedSerialize
open ShorProductCoefficientStream ShorProductExtensionPacking ShorWideCorrectionTape ShorUniform

inductive Atom where
  | tag (q : Fin 5)
  | left | right | out | lo | hi

def Atom.val (n j : ℕ) : Atom → ℕ
  | .tag v => v.val
  | .left => j
  | .right => n+j
  | .out => n+n+j
  | .lo => n+n+n+j
  | .hi => n+n+n+(j+1)

/-- Fields of one Toffoli, including each clock's gate count. -/
def toffoliFields (a b t : Atom) : List (List Atom) :=
  [[.tag 2,.tag 0,t,.tag 3,a,b],
    [.tag 2,.tag 1,a,.tag 3,t,b],
    [.tag 1,.tag 4,b,.tag 2,a,t],
    [.tag 3,.tag 2,a,.tag 2,b,.tag 2,t],
    [.tag 2,.tag 1,b,.tag 3,t,a],
    [.tag 2,.tag 2,a,.tag 3,b,t],
    [.tag 2,.tag 1,t,.tag 3,a,b],
    [.tag 2,.tag 1,b,.tag 3,t,a],
    [.tag 3,.tag 2,a,.tag 2,b,.tag 2,t],
    [.tag 1,.tag 0,t]]

def template (copy : Bool) : List (List Atom) :=
  if copy then
    [[.tag 1,.tag 3,.left,.out],[.tag 1,.tag 3,.right,.out],[.tag 1,.tag 3,.lo,.out]]
  else toffoliFields .left .right .hi ++ toffoliFields .left .lo .hi ++ toffoliFields .right .lo .hi

def clocksPerSite (copy : Bool) : ℕ := if copy then 3 else 30

theorem clocksPerSite_pos (copy : Bool) : 0 < clocksPerSite copy :=
  by cases copy <;> decide

theorem template_depth (copy : Bool) : (template copy).length = clocksPerSite copy :=
  by cases copy <;> rfl

theorem template_slots {copy : Bool} (k : ℕ) : ((template copy)[k]?.getD []).length ≤ 7 := by
  by_cases live : k < clocksPerSite copy
  · cases copy <;> simp only [clocksPerSite,Bool.false_eq_true,ite_false,ite_true] at live <;>
      interval_cases k <;> decide
  · rw [List.getElem?_eq_none (by rw [template_depth]; exact Nat.le_of_not_gt live)]
    decide

private theorem toffoliFields_payload (n j : ℕ) (a b t : Atom) :
    (toffoliFields a b t).flatMap (List.flatMap (fun x => putNat (x.val n j))) =
      (toffoliCode (a.val n j) (b.val n j) (t.val n j)).flatMap (putList putGate) := by
  simp [toffoliFields,toffoliCode,putList,putGate,Atom.val,List.append_assoc]

private theorem template_payload (copy : Bool) (n j : ℕ) :
    (template copy).flatMap (List.flatMap (fun x => putNat (x.val n j))) =
      (if copy then copyClocks n j else carryClocks n j).flatMap (putList putGate) := by
  cases copy
  · simp only [template,Bool.false_eq_true,ite_false,List.flatMap_append,toffoliFields_payload,
      carryClocks]
    rfl
  · simp [template,copyClocks,putList,putGate,Atom.val,List.append_assoc]

/-- Shift only wire fields. Gate tags, arities and row headers stay fixed. -/
def Atom.addressed (f : ℕ → ℕ) (n j : ℕ) (a : Atom) : ℕ :=
  match a with
  | .tag v => v.val
  | a => f (a.val n j)

theorem template_payload_addressed (copy : Bool) (f : ℕ → ℕ) (n j : ℕ) :
    (template copy).flatMap (List.flatMap (fun x => putNat (x.addressed f n j))) =
      ((if copy then copyClocks n j else carryClocks n j).map
        (List.map (GateCode.mapWires f))).flatMap (putList putGate) := by
  cases copy <;> simp [template,carryClocks,copyClocks,toffoliFields,toffoliCode,putList,putGate,
    GateCode.mapWires,Atom.addressed,Atom.val,List.append_assoc]

private def N := smallQuery
private def len : Query := .counter ⟨0,0,.set 0 .length⟩
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private theorem len_eval (t : Input) (i : ℕ) : len.eval t i = t.length := by
  change t.length%(t.length+2)^1 = _
  rw [pow_one,Nat.mod_eq_of_lt (by omega)]

private def Atom.query (j : Query) : Atom → Query
  | .tag v => N v.val
  | .left => j
  | .right => add len j
  | .out => add (add len len) j
  | .lo => add (add (add len len) len) j
  | .hi => add (add (add len len) len) (add j (N 1))

private theorem Atom.query_eval (j : Query) (t : Input) (i : ℕ) (a : Atom) :
    (a.query j).eval t i = a.val t.length (j.eval t i) := by
  cases a <;> simp [Atom.query,Atom.val,add,Query.eval,Arith.eval,N,len_eval]

def seek (slot : Query) : List Query → Query
  | [] => smallQuery 0
  | q :: qs => chooseQuery (eqQuery slot (smallQuery 0)) q (seek (Query.arithAt .sub slot (smallQuery 1)) qs)

theorem seek_eval (slot : Query) (qs : List Query) (t : Input) (i : ℕ) :
    (seek slot qs).eval t i = (qs[slot.eval t i]?.map (fun q => q.eval t i)).getD 0 := by
  induction qs generalizing slot with
  | nil => simp [seek]
  | cons q qs ih =>
    have bit : (eqQuery slot (smallQuery 0)).eval t i ≤ 1 := by rw [eqQuery_eval]; exact Bool.toNat_le _
    rw [seek,chooseQuery_eval _ _ _ _ _ bit,eqQuery_eval,ih]
    cases h : slot.eval t i <;> simp [h,Query.eval,Arith.eval]

private def fieldCount (copy : Bool) := mul len (N (clocksPerSite copy*7))
private def fieldIndex (copy : Bool) := packedOffset 0 (fieldCount copy).outputDegree
private def clockIndex (copy : Bool) := div (fieldIndex copy) (N 7)
private def slotIndex (copy : Bool) := mod (fieldIndex copy) (N 7)
private def tick (copy : Bool) := mod (clockIndex copy) (N (clocksPerSite copy))
private def siteIndex (copy : Bool) := div (clockIndex copy) (N (clocksPerSite copy))
private def site (copy reverse : Bool) :=
  if reverse then sub (sub len (N 1)) (siteIndex copy) else siteIndex copy

private def present (copy : Bool) : Query :=
  lessQuery (slotIndex copy) (seek (tick copy) ((template copy).map (fun row => N row.length)))

private def field (copy reverse : Bool) : Query :=
  seek (tick copy) ((template copy).map fun row => seek (slotIndex copy) (row.map (Atom.query (site copy reverse))))

private def stride : Query := add (mul (N 4) len) (N 9)
private def width : Query := add (add (add len len) len) (add len (N 1))
private def clocks : Query := mul (N 63) len

private theorem fieldCount_eval (copy : Bool) (t : Input) :
    (fieldCount copy).eval t 0 = t.length*(clocksPerSite copy*7) := by
  simp [fieldCount,mul,N,Query.eval,Arith.eval,len_eval]

private theorem index_eval (copy : Bool) (t : Input) (i : ℕ) (bound : i < (fieldCount copy).eval t 0) :
    (fieldIndex copy).eval t (addressOf t (fieldCount copy).outputDegree 0 i) = i :=
  (packedSplit_eval 0 (fieldCount copy).outputDegree t 0 i (by simp)
    (bound.trans ((fieldCount copy).eval_lt _ _))).2

private def selected (copy _reverse : Bool) (_n i : ℕ) : Option Atom :=
  let clock := i/7
  let row := ((template copy)[clock%clocksPerSite copy]?.getD [])
  row[i%7]?

private def siteAt (copy reverse : Bool) (n i : ℕ) : ℕ :=
  let j := i/7/clocksPerSite copy
  if reverse then n-1-j else j

private theorem selects (copy reverse : Bool) (t : Input) (i : ℕ) (bound : i < (fieldCount copy).eval t 0) :
    let a := addressOf t (fieldCount copy).outputDegree 0 i
    (present copy).eval t a = (selected copy reverse t.length i).isSome.toNat ∧
    (field copy reverse).eval t a =
      ((selected copy reverse t.length i).map (Atom.val t.length (siteAt copy reverse t.length i))).getD 0 := by
  let a := addressOf t (fieldCount copy).outputDegree 0 i
  have addr := index_eval copy t i bound
  have tickEq : (tick copy).eval t a = i/7%clocksPerSite copy := by
    simp [tick,clockIndex,mod,div,Query.eval,Arith.eval,N,addr,a]
  have slotEq : (slotIndex copy).eval t a = i%7 := by
    simp [slotIndex,mod,N,Query.eval,Arith.eval,addr,a]
  have siteEq : (site copy reverse).eval t
      (addressOf t (fieldCount copy).outputDegree 0 i) = siteAt copy reverse t.length i := by
    cases reverse <;> simp [site,siteAt,siteIndex,clockIndex,Query.eval,Arith.eval,sub,div,N,len_eval,addr]
  constructor
  · rw [present,lessQuery_eval,seek_eval,tickEq,slotEq]
    simp only [List.getElem?_map,Option.map_map,Function.comp_def,selected]
    cases h : (template copy)[i/7%clocksPerSite copy]? with
    | none => simp
    | some row =>
      by_cases good : i%7 < row.length
      · simp [N,good]
      · simp [N,good]
  · rw [field,seek_eval,tickEq]
    simp only [List.getElem?_map,Option.map_map,Function.comp_def,selected]
    cases h : (template copy)[i/7%clocksPerSite copy]? with
    | none => simp
    | some row =>
      simp only [Option.map_some,Option.getD_some]
      rw [seek_eval,slotEq]
      simp only [List.getElem?_map,Option.map_map,Function.comp_def,Atom.query_eval,siteEq]

private theorem scalar_bound (n j : ℕ) (b : j < n) (x : Atom) : x.val n j < 4*n+9 := by
  cases x <;> simp [Atom.val] <;> omega

private theorem selector_bound (copy reverse : Bool) (t : Input) (i : ℕ) (bound : i < (fieldCount copy).eval t 0)
    (live : 0 < (present copy).eval t (addressOf t (fieldCount copy).outputDegree 0 i)) :
    (field copy reverse).eval t (addressOf t (fieldCount copy).outputDegree 0 i) < stride.eval t 0 := by
  have q := selects copy reverse t i bound
  rw [q.1] at live
  rw [q.2]
  have width : stride.eval t 0 = 4*t.length+9 := by
    simp [stride,mul,add,N,Query.eval,Arith.eval,len_eval]
  rw [width]
  have j : i/7/clocksPerSite copy < t.length := by
    rw [fieldCount_eval] at bound
    apply (Nat.div_lt_iff_lt_mul (clocksPerSite_pos copy)).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mpr
    simpa only [Nat.mul_assoc] using bound
  have inside : siteAt copy reverse t.length i < t.length := by
    cases reverse
    · exact j
    · change t.length-1-i/7/clocksPerSite copy < t.length
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt j) (by decide))
  cases hs : selected copy reverse t.length i with
  | none => simp [hs] at live
  | some x => exact scalar_bound _ _ inside x

private def emitSites (copy reverse : Bool) : Transducer :=
  maskedUnaryBank 0 (fieldCount copy) stride (present copy) (field copy reverse)

private theorem rangeRectangle (m n : ℕ) (f : ℕ → List α) :
    (List.range (m*n)).flatMap f =
      (List.range m).flatMap (fun i => (List.range n).flatMap (fun j => f (i*n+j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,ih,
      List.range_succ,List.flatMap_append]
    simp

private theorem paddedRow (xs : List Atom) (le : xs.length ≤ 7) (f : Atom → List α) :
    (List.range 7).flatMap (fun i => (xs[i]?.map f).getD []) = xs.flatMap f := by
  have total : List.range 7 = List.range (xs.length+(7-xs.length)) := by rw [Nat.add_sub_of_le le]
  rw [total,List.range_add,List.flatMap_append,List.flatMap_map]
  have empty : (List.range (7-xs.length)).flatMap
      (fun i => (xs[xs.length+i]?.map f).getD []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    rw [List.getElem?_eq_none (by omega)]
    rfl
  rw [empty,List.append_nil]
  have same : (List.range xs.length).map (fun i => xs[i]?.getD (Atom.tag 0)) = xs := by
    apply List.ext_getElem (by simp)
    intro i hi hx
    simp [List.getElem?_eq_getElem hx]
  conv_rhs => rw [← same,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  rw [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  rfl

private theorem clock_bits (copy reverse : Bool) (n : ℕ) :
    (List.range (n*(clocksPerSite copy*7))).flatMap
      (fun i => ((selected copy reverse n i).map (fun x => putNat (x.val n (siteAt copy reverse n i)))).getD []) =
      (List.range n).flatMap (fun j =>
        let k := if reverse then n-1-j else j
        (if copy then copyClocks n k else carryClocks n k).flatMap (putList putGate)) := by
  rw [rangeRectangle n (clocksPerSite copy*7)]
  apply List.flatMap_congr
  intro j hj
  let C := clocksPerSite copy
  let k := if reverse then n-1-j else j
  rw [rangeRectangle C 7,← template_payload copy n k]
  have same : (List.range C).map (fun i => (template copy)[i]?.getD []) = template copy := by
    apply List.ext_getElem (by simp [C,template_depth])
    intro i hi hx
    simp [List.getElem?_eq_getElem hx]
  conv_rhs => rw [← same,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have ilt : i < C := List.mem_range.mp hi
  rw [← paddedRow _ (template_slots i) (fun x => putNat (x.val n k))]
  apply List.flatMap_congr
  intro q hq
  have qlt : q < 7 := List.mem_range.mp hq
  let p := j*(C*7)+(i*7+q)
  have pd : p/7 = j*C+i := by
    rw [show p = 7*(j*C+i)+q from by dsimp [p]; ring,Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt qlt,Nat.add_zero]
  have pm : p%7 = q := by
    rw [show p = 7*(j*C+i)+q from by dsimp [p]; ring,Nat.mul_add_mod,Nat.mod_eq_of_lt qlt]
  have dm : (j*C+i)%C = i := by
    rw [Nat.mul_comm j C,Nat.mul_add_mod,Nat.mod_eq_of_lt ilt]
  have dd : (j*C+i)/C = j := by
    rw [Nat.mul_comm j C,Nat.mul_add_div (clocksPerSite_pos copy),Nat.div_eq_of_lt ilt,Nat.add_zero]
  change ((selected copy reverse n p).map (fun x => putNat (x.val n (siteAt copy reverse n p)))).getD [] = _
  simp [selected,siteAt,pd,pm,show clocksPerSite copy = C from rfl,dm,dd,k]

private theorem emitSites_output (copy reverse : Bool) (t : Input) :
    (emitSites copy reverse).output t =
      Input.ofList ((List.range t.length).flatMap (fun j =>
        let k := if reverse then t.length-1-j else j
        (if copy then copyClocks t.length k else carryClocks t.length k).flatMap (putList putGate))) := by
  have useIndexed (m : Transducer) : indexedOutput 0 m t 0 = m.output t := by
    simp only [indexedOutput,Transducer.output,Query.requestAddress,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [emitSites,← useIndexed,maskedUnaryBank_output _ _ _ _ _ _ _ (by simp)
    (by simp [stride,mul,add,N,Query.eval,Arith.eval,len_eval]) (selector_bound copy reverse t)]
  rw [← clock_bits copy reverse,← fieldCount_eval]
  apply congrArg Input.ofList
  apply List.flatMap_congr
  intro i hi
  have q := selects copy reverse t i (List.mem_range.mp hi)
  rw [q.1,q.2]
  cases selected copy reverse t.length i <;> simp

private theorem range_reverse_as_map (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun k => n-1-k) := by
  apply List.ext_getElem (by simp)
  intro k a b
  simp [List.getElem_reverse]

/-- Emits the exact fixed-layout adder. Only the input length is read. -/
@[no_expose] def emitWidth : Transducer :=
  (emitUnary width).append ((emitUnary clocks).append
    ((emitSites false false).append ((emitSites true false).append (emitSites false true))))

theorem emitWidth_output (t : Input) :
    emitWidth.output t = Input.ofList (encode (flatProgram t.length)).bits := by
  let n := t.length
  have head : width.eval t 0 = flatWidth n := by
    simp [width,flatWidth,N,add,len_eval,n,Query.eval,Arith.eval]
  have clockCount : clocks.eval t 0 = 63*n := by
    simp [clocks,mul,N,len_eval,n,Query.eval,Arith.eval]
  have dep : (code n).clocks.length = 63*n := by
    rw [code_encode]
    have h := program_depth n
    simpa [flatProgram,encode,depth] using h
  rw [← code_encode]
  rw [emitWidth]
  simp only [Transducer.append_output,emitUnary_output,head,clockCount,emitSites_output,Input.append_ofList,
    Bool.false_eq_true,ite_false,ite_true]
  apply congrArg Input.ofList
  rw [bits,putList,dep]
  simp only [code,List.flatMap_append,range_reverse_as_map,List.flatMap_map,List.flatMap_assoc,
    List.append_assoc]
  rfl

theorem emitWidth_read (t : Input) :
    read (emitWidth.output t).toList = some ⟨flatWidth t.length,flatProgram t.length⟩ := by
  rw [emitWidth_output,Input.toList_ofList,read_encode_bits]

theorem emitWidth_workspace : ∃ C, ∀ n, emitWidth.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitWidth.workspaceBits_le⟩

/-- Select the adder width from the same source dimensions as the Shor interval stage. -/
@[no_expose] def emitSource : Transducer :=
  emitWidth.comp (blankLength paddedModulus.lengthQuery)

theorem emitSource_output (src : Source) :
    emitSource.output src.tape = Input.ofList (encode (flatProgram src.paddedWidth)).bits := by
  let localTape := (blankLength paddedModulus.lengthQuery).output src.tape
  have len : localTape.length = src.paddedWidth := by
    have h := congrArg Input.length (paddedModulus_output src)
    change paddedModulus.lengthQuery.eval src.tape 0 = _ at h
    rw [ShorRemainderRows.wordInput_length,List.length_nil,Nat.add_zero] at h
    exact h
  rw [emitSource,Transducer.comp_output]
  change emitWidth.output localTape = _
  rw [emitWidth_output,len]

theorem emitSource_read (src : Source) :
    read (emitSource.output src.tape).toList = some ⟨flatWidth src.paddedWidth,flatProgram src.paddedWidth⟩ := by
  rw [emitSource_output,Input.toList_ofList,read_encode_bits]

theorem emitSource_workspace : ∃ C, ∀ n, emitSource.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitSource.workspaceBits_le⟩

end DepthReduction.Uniform.ShorCleanAdder
