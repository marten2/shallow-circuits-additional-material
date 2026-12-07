module

public import DepthReduction.Uniform.ShorWideSubtract
public import DepthReduction.Uniform.ShorArithmeticTape

/-! # Streamed subtraction and unsigned comparison

Two little-endian words of equal width are concatenated. A fixed
formatter presents the existing column-carry query with its three
rows, obtaining every cell from the two input streams.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorWideSubtractStream

open CircuitCode ShorWideSubtract ShorColumnSum ShorPowerTape ShorRemainderRows ShorArithmeticTape

def pairTape {w : ℕ} (x y : BitVec w) : Input :=
  (wordInput x []).append (wordInput y [])

theorem pairTape_length {w : ℕ} (x y : BitVec w) : (pairTape x y).length = w+w := by
  change (wordInput x []).length+(wordInput y []).length = _
  rw [wordInput_length,wordInput_length]
  rfl

theorem pairTape_left {w : ℕ} (x y : BitVec w) (i : Fin w) :
    (pairTape x y).read i.val = x.getLsbD i.val := by
  rw [pairTape,Input.read_append,ite_eq_left (by simpa only [wordInput_length,List.length_nil,Nat.add_zero] using i.isLt)]
  exact wordInput_read x [] i

theorem pairTape_right {w : ℕ} (x y : BitVec w) (i : Fin w) :
    (pairTape x y).read (w+i.val) = y.getLsbD i.val := by
  rw [pairTape,Input.read_append,wordInput_length,List.length_nil,Nat.add_zero,
    ite_eq_right (by omega),Nat.add_sub_cancel_left]
  exact wordInput_read y [] i

def widthExpr : Expr 1 := .arith .div .length (.const 2)
def pairWidth : Query := .counter ⟨0,1,.set 0 widthExpr⟩

theorem pairWidth_eval {w : ℕ} (x y : BitVec w) (position : ℕ) :
    pairWidth.eval (pairTape x y) position = w := by
  let t := pairTape x y
  let cap := (t.length+2)^2
  have len : t.length = w+w := pairTape_length x y
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  change ((t.length%cap)/(2%cap))%cap = _
  rw [Nat.mod_eq_of_lt (show t.length < cap by omega),Nat.mod_eq_of_lt (show 2 < cap by omega),
    len,show (w+w)/2 = w by omega,Nat.mod_eq_of_lt (show w < cap by omega)]

def threeRows : Query := .counter ⟨0,1,.set 0 (.const 3)⟩

def unaryHeader (offset : ℕ) (n : Query) : Transducer :=
  (unaryLengthOutput offset).comp ⟨n,.counter ⟨0,1,.skip⟩⟩

private theorem unaryHeader_output (offset : ℕ) (small : offset ≤ 1) (q : Query) (t : Input) :
    (unaryHeader offset q).output t = Input.ofList (putNat (q.eval t 0+offset)) := by
  rw [unaryHeader,Transducer.comp_output,unaryLengthOutput_correct offset small]
  rfl

def extendedWidth : Expr 1 := .arith .add widthExpr (.const 1)
def matrixRow : Expr 1 := .arith .div .position extendedWidth
def matrixColumn : Expr 1 := .arith .mod .position extendedWidth

def leftCell : Expr 1 :=
  .arith .mul (.arith .less matrixColumn widthExpr) (.bit matrixColumn)

def rightCell : Expr 1 :=
  .arith .mul (.arith .less matrixColumn widthExpr)
    (.arith .sub (.const 1) (.bit (.arith .add widthExpr matrixColumn)))

def subtractionCell : Code 1 :=
  .branch (.arith .less matrixRow (.const 1)) (.set 0 leftCell)
    (.branch (.arith .less matrixRow (.const 2)) (.set 0 rightCell)
      (.set 0 (.arith .less matrixColumn (.const 1))))

def subtractionMatrix : Transducer :=
  ⟨.counter ⟨0,1,.set 0 (.arith .mul (.const 3) extendedWidth)⟩,
    .counter ⟨0,1,subtractionCell⟩⟩

def prepareSubtraction : Transducer :=
  ((unaryHeader 0 threeRows).append (unaryHeader 1 pairWidth)).append subtractionMatrix

private theorem subtractionMatrix_length {w : ℕ} (x y : BitVec w) :
    (subtractionMatrix.output (pairTape x y)).length = 3*(w+1) := by
  let t := pairTape x y
  let cap := (t.length+2)^2
  let h : 0 < cap := by positivity
  let z : Fin 1 → Fin cap := fun _ => ⟨0,h⟩
  have len : t.length = w+w := pairTape_length x y
  have big : 3*(w+1) < cap := by dsimp [cap]; rw [len,pow_two]; nlinarith
  have ext : (widthExpr.eval h t 0 z).val = w := pairWidth_eval x y 0
  change (3%cap * (((widthExpr.eval h t 0 z).val+1%cap)%cap))%cap = _
  rw [ext,Nat.mod_eq_of_lt (show 3 < cap by omega),Nat.mod_eq_of_lt (show 1 < cap by omega),
    Nat.mod_eq_of_lt (show w+1 < cap by omega),Nat.mod_eq_of_lt big]

private theorem cell_eval {w : ℕ} (x y : BitVec w) (row : Fin 3) (col : Fin (w+1)) :
    ((subtractionMatrix.bitQuery.eval (pairTape x y) (row.val*(w+1)+col.val)).testBit 0) =
      (subtractionRows x y row).getLsbD col.val := by
  let t := pairTape x y
  let cap := (t.length+2)^2
  let pos := row.val*(w+1)+col.val
  have len : t.length = w+w := pairTape_length x y
  have big : 3*(w+1) < cap := by dsimp [cap]; rw [len,pow_two]; nlinarith
  have pFit : pos < cap := calc
    pos < (row.val+1)*(w+1) := by
      change row.val*(w+1)+col.val < _
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left col.isLt _
    _ ≤ _ := (Nat.mul_le_mul_right _ row.isLt).trans (by omega : 3*(w+1) ≤ cap-1)
    _ < cap := by omega
  have h : 0 < cap := by omega
  have one : 1 < cap := by omega
  have two : 2 < cap := by omega
  let z : Fin 1 → Fin cap := fun _ => ⟨0,h⟩
  have wid : (widthExpr.eval h t pos z).val = w := pairWidth_eval x y pos
  have ext : (extendedWidth.eval h t pos z).val = w+1 := by
    change ((widthExpr.eval h t pos z).val+1%cap)%cap = _
    rw [wid,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt (show w+1 < cap by omega)]
  have rowEq : pos/(w+1) = row.val := by
    dsimp only [pos]
    rw [Nat.mul_comm row.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt col.isLt,Nat.add_zero]
  have colEq : pos%(w+1) = col.val := by
    dsimp only [pos]
    rw [Nat.mul_comm row.val,Nat.mul_add_mod,Nat.mod_eq_of_lt col.isLt]
  have r : (matrixRow.eval h t pos z).val = row.val := by
    change ((pos%cap)/(extendedWidth.eval h t pos z).val)%cap = _
    rw [ext,Nat.mod_eq_of_lt pFit,rowEq,Nat.mod_eq_of_lt (show row.val < cap by have := row.isLt; omega)]
  have c : (matrixColumn.eval h t pos z).val = col.val := by
    change ((pos%cap)%(extendedWidth.eval h t pos z).val)%cap = _
    rw [ext,Nat.mod_eq_of_lt pFit,colEq,Nat.mod_eq_of_lt (show col.val < cap by have := col.isLt; omega)]
  have leftRead : (leftCell.eval h t pos z).val =
      if col.val < w then (t.read col.val).toNat else 0 := by
    have size : (t.read col.val).toNat < cap := by cases t.read col.val <;> simp <;> omega
    change (((if (matrixColumn.eval h t pos z).val < (widthExpr.eval h t pos z).val then 1 else 0)%cap)*
      ((t.read (matrixColumn.eval h t pos z).val).toNat%cap))%cap = _
    rw [c,wid,Nat.mod_eq_of_lt size]
    split <;> simp [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt size]
  have rightRead : (rightCell.eval h t pos z).val =
      if col.val < w then 1-(t.read (w+col.val)).toNat else 0 := by
    have bit : (t.read (w+col.val)).toNat ≤ 1 := by cases t.read (w+col.val) <;> decide
    have size : (t.read (w+col.val)).toNat < cap := by omega
    have addFit : w+col.val < cap := by have := col.isLt; omega
    change (((if (matrixColumn.eval h t pos z).val < (widthExpr.eval h t pos z).val then 1 else 0)%cap)*
      (((1%cap)-((t.read (((widthExpr.eval h t pos z).val+(matrixColumn.eval h t pos z).val)%cap))).toNat%cap)%cap))%cap = _
    rw [c,wid,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt addFit,Nat.mod_eq_of_lt size]
    have dif : 1-(t.read (w+col.val)).toNat < cap := by omega
    split <;> simp [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt dif]
  have first : ((.arith .less matrixRow (.const 1) : Expr 1).eval h t pos z).val =
      if row.val = 0 then 1 else 0 := by
    change ((if (matrixRow.eval h t pos z).val < 1%cap then 1 else 0)%cap) = _
    rw [r,Nat.mod_eq_of_lt one]
    by_cases hr : row.val = 0 <;> simp [hr,Nat.mod_eq_of_lt one,show row.val < 1 ↔ row.val = 0 by omega]
  have second : ((.arith .less matrixRow (.const 2) : Expr 1).eval h t pos z).val =
      if row.val < 2 then 1 else 0 := by
    change ((if (matrixRow.eval h t pos z).val < 2%cap then 1 else 0)%cap) = _
    rw [r,Nat.mod_eq_of_lt two]
    split <;> simp [Nat.mod_eq_of_lt one]
  have last : ((.arith .less matrixColumn (.const 1) : Expr 1).eval h t pos z).val =
      if col.val = 0 then 1 else 0 := by
    change ((if (matrixColumn.eval h t pos z).val < 1%cap then 1 else 0)%cap) = _
    rw [c,Nat.mod_eq_of_lt one]
    by_cases hr : col.val = 0 <;> simp [hr,Nat.mod_eq_of_lt one,show col.val < 1 ↔ col.val = 0 by omega]
  change (subtractionCell.run h t pos z 0).val.testBit 0 = _
  simp only [subtractionCell,Code.run,first,second]
  fin_cases row
  · change ((Function.update z 0 (leftCell.eval h t pos z)) 0).val.testBit 0 =
      (x.setWidth (w+1)).getLsbD col.val
    rw [Function.update_self,leftRead,BitVec.getLsbD_setWidth]
    simp only [col.isLt,decide_true,Bool.true_and]
    by_cases within : col.val < w
    · have source := pairTape_left x y ⟨col.val,within⟩
      change t.read col.val = x.getLsbD col.val at source
      rw [ite_eq_left within,source]
      cases x.getLsbD col.val <;> rfl
    · rw [ite_eq_right within,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt within)]
      rfl
  · change ((Function.update z 0 (rightCell.eval h t pos z)) 0).val.testBit 0 =
      ((~~~y).setWidth (w+1)).getLsbD col.val
    rw [Function.update_self,rightRead,BitVec.getLsbD_setWidth,BitVec.getLsbD_not]
    simp only [col.isLt,decide_true,Bool.true_and]
    by_cases within : col.val < w
    · have source := pairTape_right x y ⟨col.val,within⟩
      change t.read (w+col.val) = y.getLsbD col.val at source
      rw [ite_eq_left within,source]
      simp only [within,decide_true,Bool.true_and]
      cases y.getLsbD col.val <;> rfl
    · simp [within]
  · change ((Function.update z 0 ((.arith .less matrixColumn (.const 1) : Expr 1).eval h t pos z)) 0).val.testBit 0 =
      (BitVec.ofNat (w+1) 1).getLsbD col.val
    rw [Function.update_self,last,BitVec.getLsbD_ofNat]
    simp only [col.isLt,decide_true,Bool.true_and]
    by_cases zero : col.val = 0
    · simp [zero]
    · rw [ite_eq_right zero]
      change false = (1 : ℕ).testBit col.val
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt (show 1 < 2^col.val from
        Nat.one_lt_pow (by omega) (by decide))]
      rfl

private theorem subtractionMatrix_output {w : ℕ} (x y : BitVec w) :
    (subtractionMatrix.output (pairTape x y)) = Input.ofList
      (List.ofFn ((fun cell : Fin 3 × Fin (w+1) =>
        (subtractionRows x y cell.1).getLsbD cell.2.val) ∘ finProdFinEquiv.symm)) := by
  let f := ((fun cell : Fin 3 × Fin (w+1) =>
    (subtractionRows x y cell.1).getLsbD cell.2.val) ∘ finProdFinEquiv.symm)
  let out := subtractionMatrix.output (pairTape x y)
  let spec := Input.ofList (List.ofFn f)
  have len : out.length = 3*(w+1) := subtractionMatrix_length x y
  have size : spec.length = 3*(w+1) := List.length_ofFn
  change out = spec
  apply Input.eq_of_read (len.trans size.symm)
  intro i
  by_cases hi : i < 3*(w+1)
  · have lh : i < out.length := by rwa [len]
    have rh : i < spec.length := by rwa [size]
    rw [Input.read,dite_eq_left lh,Input.read,dite_eq_left rh]
    let cell := (finProdFinEquiv : (Fin 3 × Fin (w+1)) ≃ Fin (3*(w+1))).symm ⟨i,hi⟩
    have idx : cell.1.val*(w+1)+cell.2.val = i := by
      have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i,hi⟩)
      change cell.2.val+(w+1)*cell.1.val = i at e
      rwa [Nat.add_comm,Nat.mul_comm (w+1)] at e
    have hf : i < (List.ofFn f).length := rh
    change (subtractionMatrix.bitQuery.eval (pairTape x y) i).testBit 0 = (List.ofFn f)[i]'hf
    have data := cell_eval x y cell.1 cell.2
    rw [idx] at data
    rw [List.getElem_ofFn]
    exact data
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [size])]

/-- The checked subtraction rows are now generated from the encoded operands. -/
theorem prepareSubtraction_output {w : ℕ} (x y : BitVec w) :
    prepareSubtraction.output (pairTape x y) = subtractionTape x y := by
  have three : threeRows.eval (pairTape x y) 0 = 3 := by
    change 3%((pairTape x y).length+2)^2 = _
    have lower : 2^2 ≤ ((pairTape x y).length+2)^2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [prepareSubtraction,Transducer.append_output,Transducer.append_output,
    unaryHeader_output 0 (by decide),unaryHeader_output 1 (by decide),
    three,pairWidth_eval,subtractionMatrix_output]
  simp only [Input.append_ofList,subtractionTape,sumTape,factorTape,List.append_nil,List.append_assoc]

def differenceBit : Query :=
  .pullback sumBitQuery prepareSubtraction.lengthQuery prepareSubtraction.bitQuery

def compare : Query := .reindex differenceBit pairWidth

theorem differenceBit_eval {w : ℕ} (x y : BitVec w) (i : Fin w) (order : y.toNat ≤ x.toNat) :
    (differenceBit.eval (pairTape x y) i.val).testBit 0 = (x.toNat-y.toNat).testBit i.val := by
  change (sumBitQuery.eval (prepareSubtraction.output (pairTape x y)) _).testBit 0 = _
  rw [prepareSubtraction_output]
  exact ShorWideSubtract.differenceBit_eval x y i order

theorem compare_eval {w : ℕ} (x y : BitVec w) (position : ℕ) :
    (compare.eval (pairTape x y) position).testBit 0 = decide (y.toNat ≤ x.toNat) := by
  change (sumBitQuery.eval (prepareSubtraction.output (pairTape x y))
    (pairWidth.eval (pairTape x y) position)).testBit 0 = _
  rw [prepareSubtraction_output,pairWidth_eval]
  exact ShorWideSubtract.compare_eval x y

theorem compare_value {w : ℕ} (x y : BitVec w) (position : ℕ) :
    compare.eval (pairTape x y) position = (decide (y.toNat ≤ x.toNat)).toNat := by
  let v := (∑ j, (subtractionRows x y j).toNat).testBit w
  have fit : w ≤ (subtractionTape x y).length := by
    unfold subtractionTape sumTape
    rw [factorTape_length]
    omega
  have raw : compare.eval (pairTape x y) position = v.toNat := by
    change sumBitQuery.eval (prepareSubtraction.output (pairTape x y))
      (pairWidth.eval (pairTape x y) position) = _
    rw [prepareSubtraction_output,pairWidth_eval,subtractionTape,sumBitQuery_eval _ _ _ fit]
  have bit := compare_eval x y position
  have boolBit (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
  rw [raw,boolBit] at bit
  exact raw.trans (congrArg Bool.toNat bit)

/-- Saturating natural subtraction for all input pairs. -/
def naturalDifferenceBit : Query := .arithAt .mul compare differenceBit

theorem naturalDifferenceBit_eval {w : ℕ} (x y : BitVec w) (i : Fin w) :
    (naturalDifferenceBit.eval (pairTape x y) i.val).testBit 0 = (x.toNat-y.toNat).testBit i.val := by
  change ((compare.eval (pairTape x y) i.val)*(differenceBit.eval (pairTape x y) i.val)).testBit 0 = _
  rw [compare_value]
  by_cases h : y.toNat ≤ x.toNat
  · simp only [h,decide_true,Bool.toNat_true,Nat.one_mul]
    exact differenceBit_eval x y i h
  · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]

/-- The raw little-endian stream for the natural difference. -/
def differenceWord : Transducer := ⟨pairWidth,naturalDifferenceBit⟩

theorem differenceWord_output {w : ℕ} (x y : BitVec w) :
    differenceWord.output (pairTape x y) = wordInput (BitVec.ofNat w (x.toNat-y.toNat)) [] := by
  let t := pairTape x y
  let out := differenceWord.output t
  let v := BitVec.ofNat w (x.toNat-y.toNat)
  let target := wordInput v []
  have len : out.length = w := pairWidth_eval x y 0
  have width : target.length = w := by simp [target,wordInput_length]
  apply Input.eq_of_read (len.trans width.symm)
  intro j
  by_cases inside : j < w
  · have lhs : j < out.length := by rwa [len]
    rw [Input.read,dite_eq_left lhs]
    change (naturalDifferenceBit.eval t j).testBit 0 = target.read j
    rw [show (naturalDifferenceBit.eval t j).testBit 0 = _ from naturalDifferenceBit_eval x y ⟨j,inside⟩,
      show target.read j = v.getLsbD j from wordInput_read v [] ⟨j,inside⟩]
    change (x.toNat-y.toNat).testBit j = (BitVec.ofNat w (x.toNat-y.toNat)).getLsbD j
    rw [BitVec.getLsbD_ofNat]
    simp only [inside,decide_true,Bool.true_and]
  · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [width])]

theorem subtractStream_workspace (n : ℕ) :
    differenceBit.workspaceBits n ≤ differenceBit.workWords*differenceBit.workDegree*Nat.clog 2 (n+2) ∧
      compare.workspaceBits n ≤ compare.workWords*compare.workDegree*Nat.clog 2 (n+2) :=
  ⟨differenceBit.workspaceBits_le n,compare.workspaceBits_le n⟩

end DepthReduction.Uniform.ShorWideSubtractStream
