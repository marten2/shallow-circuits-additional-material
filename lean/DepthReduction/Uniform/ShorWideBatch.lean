module

public import DepthReduction.Uniform.ShorWideArithmetic
public import DepthReduction.Uniform.ShorArithmeticTape

/-! # Virtual answer grid for wide CRT arithmetic

The grid stores a bit query at every polynomially bounded request
position. It is appended virtually to the original operands. A caller
can read one answer without retaining any other row or bit.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideBatch

open ShorWideArithmetic ShorArithmeticTape ShorUniform
open CircuitCode SerializedScan ShorPowerTape

def gridSize (t : Input) : ℕ := (t.length+2)^4

def gridLength : Query :=
  let base : Expr 1 := .arith .add .length (.const 2)
  let square := .arith .mul base base
  .counter ⟨0, 4, .set 0 (.arith .mul square square)⟩

theorem gridLength_eval (t : Input) : gridLength.eval t 0 = gridSize t := by
  let a := t.length+2
  let c := a^5
  have a2 : 2 ≤ a := by dsimp [a]; omega
  have e (d : ℕ) (hd : d < 5) : a^d < c := Nat.pow_lt_pow_right (by omega) hd
  have one : a < c := by simpa only [pow_one] using e 1 (by decide)
  have two : a*a < c := by simpa only [pow_two] using e 2 (by decide)
  have four : a*a*(a*a) < c := by
    have eq : a*a*(a*a) = a^4 := by ring
    rw [eq]
    exact e 4 (by decide)
  have n : t.length < c := by dsimp [a] at one; omega
  have b : 2 < c := by omega
  change (((((t.length%c+2%c)%c)*((t.length%c+2%c)%c))%c)*
    ((((t.length%c+2%c)%c)*((t.length%c+2%c)%c))%c))%c = a^4
  rw [Nat.mod_eq_of_lt n, Nat.mod_eq_of_lt b]
  change ((a%c*(a%c))%c*((a%c*(a%c))%c))%c = a^4
  rw [Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt four]
  ring

def answerGrid (kernel : Query) : Transducer := ⟨gridLength, kernel⟩

def keepTape : Transducer :=
  ⟨.counter ⟨0,1,.set 0 .length⟩, .counter ⟨0,1,.set 0 (.bit .position)⟩⟩

theorem keepTape_output (t : Input) : keepTape.output t = t := by
  let c := (t.length+2)^2
  have big : t.length+1 < c := by dsimp [c]; nlinarith
  have h : t.length%c = t.length := Nat.mod_eq_of_lt (by omega)
  have len : (keepTape.output t).length = t.length := h
  apply Input.eq_of_read len
  intro i
  by_cases inside : i < t.length
  · have li : i < (keepTape.output t).length := by rwa [len]
    rw [Input.read, dite_eq_left li]
    change ((t.read (i%c)).toNat % c).testBit 0 = t.read i
    rw [Nat.mod_eq_of_lt (show i < c by omega)]
    cases t.read i <;> simp [Nat.mod_eq_of_lt (show 1 < c by omega)]
  · have li : ¬i < (keepTape.output t).length := by rwa [len]
    rw [Input.read, dite_eq_right li, Input.read, dite_eq_right inside]

def wideBatch (kernel : Query) : Transducer := keepTape.append (answerGrid kernel)

theorem wideBatch_output (kernel : Query) (t : Input) :
    (wideBatch kernel).output t = t.append ((answerGrid kernel).output t) := by
  rw [wideBatch, Transducer.append_output, keepTape_output]

theorem wideBatch_length (kernel : Query) (t : Input) :
    ((wideBatch kernel).output t).length = t.length + gridSize t := by
  rw [wideBatch_output]
  change t.length + gridLength.eval t 0 = _
  rw [gridLength_eval]

theorem wideBatch_read_prefix (kernel : Query) (t : Input) (i : ℕ) (hi : i < t.length) :
    ((wideBatch kernel).output t).read i = t.read i := by
  rw [wideBatch_output, Input.read_append, ite_eq_left hi]

theorem wideBatch_read (kernel : Query) (t : Input) (i : ℕ) (hi : i < gridSize t) :
    ((wideBatch kernel).output t).read (t.length+i) = (kernel.eval t i).testBit 0 := by
  rw [wideBatch_output, Input.read_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have inside : i < ((answerGrid kernel).output t).length := by
    change i < gridLength.eval t 0
    rwa [gridLength_eval]
  rw [Input.read, dite_eq_left inside]
  rfl

theorem wideBatch_read_request (kernel : Query) (t : Input) (deleted scale bit : ℕ)
    (negative : Bool) (hd : deleted ≤ t.length) (hs : scale ≤ t.length) (hb : bit ≤ t.length) :
    ((wideBatch kernel).output t).read (t.length+requestPosition t deleted scale negative bit) =
      (kernel.eval t (requestPosition t deleted scale negative bit)).testBit 0 :=
  wideBatch_read kernel t _ (requestPosition_lt t deleted scale bit negative hd hs hb)

def sourceWideBatch (kernel : Query) : Transducer := (wideBatch kernel).comp candidateTapeTransducer

theorem sourceWideBatch_output (kernel : Query) (src : Source) :
    (sourceWideBatch kernel).output src.tape = (wideBatch kernel).output (candidateTape src) := by
  rw [sourceWideBatch, Transducer.comp_output, candidateTapeTransducer_output]

theorem sourceWideBatch_read_request (kernel : Query) (src : Source)
    (deleted scale bit : ℕ) (negative : Bool) (hd : deleted ≤ (candidateTape src).length)
    (hs : scale ≤ (candidateTape src).length) (hb : bit ≤ (candidateTape src).length) :
    let t := candidateTape src
    ((sourceWideBatch kernel).output src.tape).read
      (t.length+requestPosition t deleted scale negative bit) =
      (kernel.eval t (requestPosition t deleted scale negative bit)).testBit 0 := by
  rw [sourceWideBatch_output]
  exact wideBatch_read_request kernel (candidateTape src) deleted scale bit negative hd hs hb

theorem sourceWideBatch_workspace (kernel : Query) :
    ∃ C : ℕ, ∀ n, (sourceWideBatch kernel).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (sourceWideBatch kernel).workspaceBits_le⟩


/-- Parse the two matrix dimensions, skip its rectangular cells and
parse the width of the original target modulus. -/
def readOperandHead : Code 4 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq
    (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 1) (.reg 2)))) (unary 0 3)))

def operandSize : Expr 4 := .arith .add (.reg 0) (.reg 3)

def operandStride : Expr 4 := .arith .add operandSize (.const 1)

def correctionColumns (drop : ℕ) : Expr 4 := .arith .sub (.reg 3) (.const drop)

def correctionRequestWith (drop : ℕ) : Expr 4 :=
  let row : Expr 4 := .arith .div .position (correctionColumns drop)
  let bit : Expr 4 := .arith .mod .position (correctionColumns drop)
  let base := .arith .add (.arith .mul (.reg 1) operandStride) row
  let signed := .arith .add (.arith .mul base (.const 2)) (.const 1)
  .arith .add (.arith .mul signed operandStride) bit

/-- The caller uses the original modulus width to pack a correction row
and bit. The query recovers the width, row-count sentinel and answer
offset from the existing operand prefix. -/
def correctionSelectorWith (drop : ℕ) : Query :=
  .counter ⟨3, 1, .seq readOperandHead
    (.set 0 (.bit (.arith .add operandSize (correctionRequestWith drop))))⟩

def correctionSelector : Query := correctionSelectorWith 0

def correctionPosition (b row bit : ℕ) : ℕ := row*b+bit

theorem readOperandHead_correct {r w b : ℕ} (matrix modulus suffix : List Bool)
    (matLen : matrix.length = r*w) (v : Input)
    (shape : v = Input.ofList (putNat r ++ putNat w ++ matrix ++ putNat b ++ modulus ++ suffix))
    (request : ℕ) (cap : ℕ) (large : 1 < cap) (fits : v.length < cap) :
    let hp : 0 < cap := by omega
    let z : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
    let a := readOperandHead.run hp v request z
    (a 0).val = r+w+3+r*w+b ∧ (a 1).val = r ∧ (a 3).val = b := by
  let hp : 0 < cap := by omega
  let z : Fin 4 → Fin cap := fun _ => ⟨0,hp⟩
  let a := (unary 0 1).run hp v request z
  let d := (unary 0 2).run hp v request a
  let front := putNat r ++ putNat w ++ matrix
  let after := modulus ++ suffix
  have t1 : v = Input.ofList ([] ++ putNat r ++ (putNat w ++ matrix ++ putNat b ++ after)) := by
    simpa [after, List.append_assoc] using shape
  have t2 : v = Input.ofList (putNat r ++ putNat w ++ (matrix ++ putNat b ++ after)) := by
    simpa [after, List.append_assoc] using shape
  have t3 : v = Input.ofList (front ++ putNat b ++ after) := by
    simpa [front, after, List.append_assoc] using shape
  obtain ⟨a0,a1,_⟩ := unary_correct v request large z 0 1 (by decide) [] _ r t1 fits rfl
  obtain ⟨d0,d2,df⟩ := unary_correct v request large a 0 2 (by decide)
    (putNat r) _ w t2 fits (by simpa only [List.length_nil, Nat.zero_add] using a0)
  have d1 : (d 1).val = r := (congrArg Fin.val (df 1 (by decide) (by decide))).trans a1
  have fl : front.length = r+w+2+r*w := by
    simp only [front, putNat, matLen, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  have d0' : (d 0).val = r+w+2 := by
    rw [d0]
    simp only [putNat, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have flt : front.length < cap := by
    have len : v.length = front.length + (putNat b).length + after.length := by
      rw [t3]
      simp only [Input.ofList, List.length_append]
    omega
  have mlt : r*w < cap := by omega
  let e := (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 1) (.reg 2))) : Code 4).run
    hp v request d
  have e0 : (e 0).val = front.length := by
    change (((d 0).val+((d 1).val*(d 2).val)%cap)%cap) = _
    rw [d0', d1, d2, Nat.mod_eq_of_lt mlt, ← fl, Nat.mod_eq_of_lt flt]
  obtain ⟨f0,f3,ff⟩ := unary_correct v request large e 0 3 (by decide) front after b t3 fits e0
  have e1 : (e 1).val = r := (congrArg Fin.val (Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0) _ _)).trans d1
  change (((unary 0 3).run hp v request e) 0).val = _ ∧ _ ∧ _
  refine ⟨?_,(congrArg Fin.val (ff 1 (by decide) (by decide))).trans e1,f3⟩
  rw [f0, fl]
  simp only [putNat, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem correctionSelector_eval_with {r w b : ℕ} (kernel : Query)
    (factors : Fin r → BitVec w) (divisor : BitVec b) (row : ℕ) (bit : Fin b)
    (drop : ℕ) (columnFits : bit.val < b-drop) (rowFits : row ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    ((correctionSelectorWith drop).eval ((wideBatch kernel).output t)
      (correctionPosition (b-drop) row bit.val)).testBit 0 =
      (kernel.eval t (requestPosition t r row true bit.val)).testBit 0 := by
  let t := operandTape factors divisor
  let L := t.length
  let v := (wideBatch kernel).output t
  let c := (v.length+2)^2
  let req := correctionPosition (b-drop) row bit.val
  have vlen : v.length = L+gridSize t := wideBatch_length kernel t
  have tlen : L = r+w+3+r*w+2*b := operandTape_length factors divisor
  have big : v.length+1 < c := by dsimp [c]; nlinarith
  have hp : 0 < c := by omega
  have bc : 0 < b-drop := columnFits.pos
  have jlt := bit.isLt
  have rq : requestPosition t r row true bit.val < gridSize t :=
    requestPosition_lt t _ _ _ _ (by change r ≤ L; omega) rowFits (by change _ ≤ L; omega)
  have addr : L+requestPosition t r row true bit.val < v.length := by omega
  have reqLt : req < c := calc
    req < (row+1)*(b-drop) := by unfold req correctionPosition; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left columnFits _
    _ ≤ (v.length+2)*(v.length+2) := Nat.mul_le_mul (by change row ≤ L at rowFits; omega) (by omega)
    _ = _ := (pow_two _).symm
  let matrix := List.ofFn ((fun ij : Fin r × Fin w => (factors ij.1).getLsbD ij.2.val) ∘ finProdFinEquiv.symm)
  let word := List.ofFn (fun j : Fin b => divisor.getLsbD j.val)
  let answers := ((answerGrid kernel).output t).toList
  have shape : v = Input.ofList (putNat r ++ putNat w ++ matrix ++ putNat b ++ word ++ answers) := by
    change (wideBatch kernel).output t = _
    rw [wideBatch_output, ← Input.ofList_toList ((answerGrid kernel).output t)]
    change (Input.ofList (putNat r ++ putNat w ++ matrix ++ (putNat b ++ word))).append
      (Input.ofList answers) = _
    rw [Input.append_ofList]
    simp only [List.append_assoc]
  let z : Fin 4 → Fin c := fun _ => ⟨0,hp⟩
  let a := readOperandHead.run hp v req z
  obtain ⟨a0,a1,a3⟩ := readOperandHead_correct matrix word answers List.length_ofFn v
    shape req c (by omega) (by omega)
  have sz : (operandSize.eval hp v req a).val = L := by
    change ((a 0).val+(a 3).val)%c = _
    rw [show (a 0).val = _ from a0, show (a 3).val = b from a3]
    rw [show r+w+3+r*w+b+b = L by omega, Nat.mod_eq_of_lt (show L < c by omega)]
  have stride : (operandStride.eval hp v req a).val = L+1 := by
    change ((operandSize.eval hp v req a).val+1%c)%c = _
    rw [sz, Nat.mod_eq_of_lt (show 1 < c by omega), Nat.mod_eq_of_lt (show L+1 < c by omega)]
  have divEq : req / (b-drop) = row := by
    dsimp [req, correctionPosition]
    rw [Nat.mul_comm row, Nat.mul_add_div bc, Nat.div_eq_of_lt columnFits, Nat.add_zero]
  have modEq : req % (b-drop) = bit.val := by
    dsimp [req, correctionPosition]
    rw [Nat.mul_comm row, Nat.mul_add_mod, Nat.mod_eq_of_lt columnFits]
  have rowc : row < c := by change row ≤ L at rowFits; omega
  have bitc : bit.val < c := by omega
  have widthEval : ((correctionColumns drop).eval hp v req a).val = b-drop := by
    change ((a 3).val-drop%c)%c = _
    rw [a3, Nat.mod_eq_of_lt (show drop < c by omega), Nat.mod_eq_of_lt (show b-drop < c by omega)]
  have rawRow : ((.arith .div .position (correctionColumns drop) : Expr 4).eval hp v req a).val = row := by
    change ((req%c)/((correctionColumns drop).eval hp v req a).val)%c = _
    rw [widthEval, Nat.mod_eq_of_lt reqLt, divEq, Nat.mod_eq_of_lt rowc]
  have rawBit : ((.arith .mod .position (correctionColumns drop) : Expr 4).eval hp v req a).val = bit.val := by
    change ((req%c)%((correctionColumns drop).eval hp v req a).val)%c = _
    rw [widthEval, Nat.mod_eq_of_lt reqLt, modEq, Nat.mod_eq_of_lt bitc]
  let m := r*(L+1)
  let k := (m+row)*2+1
  have atReq : requestPosition t r row true bit.val = k*(L+1)+bit.val := rfl
  have rqCap : k*(L+1)+bit.val < c := by rw [← atReq]; omega
  have kCap : k < c := ((Nat.le_mul_of_pos_right _ (by omega : 0 < L+1)).trans
    (Nat.le_add_right (k*(L+1)) bit.val)).trans_lt rqCap
  have mCap : m < c := by dsimp [k] at kCap; omega
  have sumCap : m+row < c := by dsimp [k] at kCap; omega
  have doubleCap : (m+row)*2 < c := by dsimp [k] at kCap; omega
  have mulCap : k*(L+1) < c := by omega
  have two : 2 < c := by dsimp [c]; nlinarith
  let baseExpr : Expr 4 := .arith .add (.arith .mul (.reg 1) operandStride)
    (.arith .div .position (correctionColumns drop))
  let taggedExpr : Expr 4 := .arith .add (.arith .mul baseExpr (.const 2)) (.const 1)
  have baseEval : (baseExpr.eval hp v req a).val = m+row := by
    change (((a 1).val*(operandStride.eval hp v req a).val)%c +
      ((.arith .div .position (correctionColumns drop) : Expr 4).eval hp v req a).val)%c = _
    rw [a1, stride, rawRow]
    change (m%c+row)%c = _
    rw [Nat.mod_eq_of_lt mCap, Nat.mod_eq_of_lt sumCap]
  have taggedEval : (taggedExpr.eval hp v req a).val = k := by
    change ((((baseExpr.eval hp v req a).val*(2%c))%c)+(1%c))%c = _
    rw [baseEval, Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt (show 1 < c by omega),
      Nat.mod_eq_of_lt doubleCap]
    exact Nat.mod_eq_of_lt kCap
  have expr : ((correctionRequestWith drop).eval hp v req a).val = requestPosition t r row true bit.val := by
    change (((taggedExpr.eval hp v req a).val*(operandStride.eval hp v req a).val)%c +
      ((.arith .mod .position (correctionColumns drop) : Expr 4).eval hp v req a).val)%c = _
    rw [taggedEval, stride, rawBit, Nat.mod_eq_of_lt mulCap, Nat.mod_eq_of_lt rqCap, atReq]
  have key : ((.arith .add operandSize (correctionRequestWith drop) : Expr 4).eval hp v req a).val =
      L+requestPosition t r row true bit.val := by
    change ((operandSize.eval hp v req a).val+((correctionRequestWith drop).eval hp v req a).val)%c = _
    rw [sz, expr, Nat.mod_eq_of_lt (show L+requestPosition t r row true bit.val < c by omega)]
  have real := wideBatch_read kernel t _ rq
  have br : (v.read (L+requestPosition t r row true bit.val)).toNat < c := by
    cases v.read (L+requestPosition t r row true bit.val) <;> simp <;> omega
  change ((v.read (((.arith .add operandSize (correctionRequestWith drop) : Expr 4).eval hp v req a).val)).toNat%c).testBit 0 = _
  rw [key, Nat.mod_eq_of_lt br, ← real]
  cases v.read (L+requestPosition t r row true bit.val) <;> rfl

theorem correctionSelector_eval {r w b : ℕ} (kernel : Query)
    (factors : Fin r → BitVec w) (divisor : BitVec b) (row : ℕ) (bit : Fin b)
    (rowFits : row ≤ (operandTape factors divisor).length) :
    let t := operandTape factors divisor
    (correctionSelector.eval ((wideBatch kernel).output t)
      (correctionPosition b row bit.val)).testBit 0 =
      (kernel.eval t (requestPosition t r row true bit.val)).testBit 0 := by
  simpa only [Nat.sub_zero, correctionSelector] using
    correctionSelector_eval_with kernel factors divisor row bit 0 (by simpa using bit.isLt) rowFits

def sourceCorrectionSelector (kernel : Query) : Query :=
  .pullback correctionSelector (sourceWideBatch kernel).lengthQuery (sourceWideBatch kernel).bitQuery

theorem sourceCorrectionSelector_eval {r w b : ℕ} (kernel : Query) (src : Source)
    (factors : Fin r → BitVec w) (divisor : BitVec b) (shape : candidateTape src = operandTape factors divisor)
    (row : ℕ) (bit : Fin b) (rowFits : row ≤ (candidateTape src).length) :
    ((sourceCorrectionSelector kernel).eval src.tape (correctionPosition b row bit.val)).testBit 0 =
      (kernel.eval (candidateTape src) (requestPosition (candidateTape src) r row true bit.val)).testBit 0 := by
  change (correctionSelector.eval ((sourceWideBatch kernel).output src.tape)
    (correctionPosition b row bit.val)).testBit 0 = _
  rw [sourceWideBatch_output, shape]
  rw [shape] at rowFits
  exact correctionSelector_eval kernel factors divisor row bit rowFits

theorem sourceCorrectionSelector_workspace (kernel : Query) :
    ∃ C : ℕ, ∀ n, (sourceCorrectionSelector kernel).workspaceBits n ≤ C * Nat.clog 2 (n+2) :=
  ⟨_, (sourceCorrectionSelector kernel).workspaceBits_le⟩

end DepthReduction.Uniform.ShorWideBatch
